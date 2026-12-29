//! Notification-area icons. Programs send them to whatever window is called `Shell_TrayWnd`;
//! this one stands in front of Explorer's, keeps a copy, and passes every message on.
use crate::image::{self, Pixels};
use crate::util::{hwnd, id, text};
use crate::Post;
use std::cell::RefCell;
use std::ffi::c_void;
use std::sync::atomic::{AtomicIsize, Ordering::Relaxed};
use std::sync::{Mutex, OnceLock};
use windows::core::*;
use windows::Win32::Foundation::*;
use windows::Win32::Graphics::Gdi::{GetMonitorInfoW, MonitorFromPoint, MonitorFromRect, HMONITOR, MONITORINFO, MONITOR_DEFAULTTONEAREST, MONITOR_DEFAULTTOPRIMARY};
use windows::Win32::System::DataExchange::COPYDATASTRUCT;
use windows::Win32::System::LibraryLoader::{GetModuleHandleW, GetProcAddress, LoadLibraryExW, LOAD_LIBRARY_SEARCH_SYSTEM32};
use windows::Win32::UI::Input::KeyboardAndMouse::GetDoubleClickTime;
use windows::Win32::UI::Shell::*;
use windows::Win32::UI::WindowsAndMessaging::*;

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Icon {
    pub hwnd: isize,
    pub uid: u32,
    guid: u128,
    /// Window handles, list positions and tooltips can all change during a session.
    pub pin_key: String,
    pub tip: String,
    pub image: Option<std::sync::Arc<Pixels>>,
    pub hidden: bool,
    callback: u32,
    version: u32,
    /// Its program has introduced it to us. Else we only know what happened to come later, or what Windows remembers.
    whole: bool,
}

impl Icon {
    pub fn available(&self) -> bool {
        !self.hidden && !self.of_windows() && self.image.is_some()
    }

    /// Volume, network, battery and notifications, which Windows itself puts there.
    pub fn of_windows(&self) -> bool {
        (0x7820_AE73..=0x7820_AE76).contains(&(self.guid as u32))
    }

    /// Whether its program can be told about a click. Of an icon that was only found, see `lost`, nobody knows how.
    pub fn answers(&self) -> bool {
        self.callback != 0
    }

    fn matches(&self, guid: u128, hwnd: isize, uid: u32) -> bool {
        if guid != 0 {
            self.guid == guid
        } else {
            self.hwnd == hwnd && self.uid == uid
        }
    }
}

/// `guid` is 0 for an icon that goes by its window and number.
fn pin_key(guid: u128, window: isize, uid: u32) -> String {
    if guid != 0 {
        return format!("guid:{guid:032x}");
    }
    let h = hwnd(window);
    if let Some(path) = crate::util::process_path(crate::wins::pid(h)) {
        return format!("app:{}:{uid}", crate::util::file_stem(&path).to_lowercase());
    }
    // A higher-integrity process may not allow a query for its executable.
    let mut name = [0u16; 256];
    let len = unsafe { GetClassNameW(h, &mut name) };
    format!("class:{}:{uid}", String::from_utf16_lossy(&name[..len as usize]))
}

#[derive(Clone, Debug, PartialEq)]
pub enum Event {
    Icons(Vec<Icon>),
    /// An old-style balloon: icon owner, title, text.
    Balloon {
        hwnd: isize,
        title: String,
        body: String,
    },
}

/// One request to add, change or remove an icon, as it travels between processes.
#[derive(Debug, PartialEq)]
struct Request {
    what: u32,
    hwnd: isize,
    uid: u32,
    flags: u32,
    callback: u32,
    hicon: isize,
    tip: String,
    state: u32,
    mask: u32,
    info: String,
    version: u32,
    title: String,
    guid: u128,
}
fn parse(b: &[u8]) -> Option<Request> {
    let u = |at: usize| b.get(at..at + 4).map(|x| u32::from_le_bytes(x.try_into().unwrap()));
    let s = |at: usize, n: usize| b.get(at..at + n * 2).map(|x| text(&x.as_chunks::<2>().0.iter().map(|c| u16::from_le_bytes(*c)).collect::<Vec<_>>())).unwrap_or_default();
    if u(0)? != 0x3475_3423 {
        return None;
    }
    const N: usize = 8;
    Some(Request {
        what: u(4)?,
        // Handles travel as 32 bits and are sign-extended.
        hwnd: u(N + 4)? as i32 as isize,
        uid: u(N + 8)?,
        flags: u(N + 12)?,
        callback: u(N + 16)?,
        hicon: u(N + 20)? as i32 as isize,
        tip: s(N + 24, 128),
        state: u(N + 280).unwrap_or(0),
        mask: u(N + 284).unwrap_or(0),
        info: s(N + 288, 256),
        version: u(N + 800).unwrap_or(0),
        title: s(N + 804, 64),
        guid: b.get(N + 936..N + 952).map_or(0, |x| u128::from_le_bytes(x.try_into().unwrap())),
    })
}

/// The icon clicked last and its place on screen.
struct Clicked {
    hwnd: isize,
    uid: u32,
    guid: u128,
    place: RECT,
}
static CLICKED: Mutex<Option<Clicked>> = Mutex::new(None);

/// A program asks where its icon is (`Shell_NotifyIconGetRect`), often to put a menu there. It asks
/// twice, for the corner and for the size. Explorer would name a place on its hidden taskbar.
/// Only the icon clicked last is known. Questions about others still go to Explorer.
fn whereabouts(b: &[u8], clicked: &Clicked) -> Option<isize> {
    let u = |at: usize| b.get(at..at + 4).map(|x| u32::from_le_bytes(x.try_into().unwrap()));
    if u(0)? != 0x3475_3423 {
        return None;
    }
    let guid = u128::from_le_bytes(b.get(24..40)?.try_into().unwrap());
    let same = if guid != 0 { guid == clicked.guid } else { (u(16)? as i32 as isize, u(20)?) == (clicked.hwnd, clicked.uid) };
    let (x, y) = match u(4)? {
        1 => (clicked.place.left, clicked.place.top),
        2 => (clicked.place.right - clicked.place.left, clicked.place.bottom - clicked.place.top),
        _ => return None,
    };
    same.then_some(((y as i16 as i32) << 16 | x as u16 as i32) as isize)
}

const ADD: u32 = 0;
const MODIFY: u32 = 1;
const DELETE: u32 = 2;
const SETVERSION: u32 = 4;

/// Apply a request. Returns whether the list changed, or `None` if there was no such icon. `elsewhere`: Explorer knows
/// the icon, so it is there, even if it was added before we came or while Explorer's window was in front.
fn apply(list: &mut Vec<Icon>, r: &Request, elsewhere: bool, image: impl Fn(isize) -> Option<Pixels>, removed: impl FnOnce(Icon)) -> Option<bool> {
    let by_guid = r.flags & NIF_GUID.0 != 0 && r.guid != 0;
    let guid = if by_guid { r.guid } else { 0 };
    let at = list.iter().position(|i| i.matches(guid, r.hwnd, r.uid));
    match r.what {
        DELETE => at.map(|i| {
            removed(list.remove(i));
            true
        }),
        SETVERSION => at.map(|i| {
            list[i].version = r.version;
            false
        }),
        ADD | MODIFY => {
            if r.what == MODIFY && at.is_none() && !(elsewhere && r.hwnd != 0) {
                return None;
            }
            let i = at.unwrap_or_else(|| {
                list.push(Icon { hwnd: r.hwnd, uid: r.uid, guid, pin_key: pin_key(guid, r.hwnd, r.uid), ..Default::default() });
                list.len() - 1
            });
            let before = list[i].clone();
            let o = &mut list[i];
            o.whole |= r.what == ADD;
            // A program that names its icon by GUID may leave its window out of later requests.
            // Keep the one we know, or the icon is taken for dead and removed.
            if r.hwnd != 0 {
                (o.hwnd, o.uid) = (r.hwnd, r.uid);
            }
            if r.flags & NIF_MESSAGE.0 != 0 {
                o.callback = r.callback;
            }
            if r.flags & NIF_TIP.0 != 0 {
                o.tip = r.tip.clone();
            }
            if r.flags & NIF_ICON.0 != 0 {
                if let Some(p) = image(r.hicon) {
                    if o.image.as_deref() != Some(&p) {
                        o.image = Some(p.into());
                    }
                }
            }
            if r.flags & NIF_STATE.0 != 0 && r.mask & NIS_HIDDEN.0 != 0 {
                o.hidden = r.state & NIS_HIDDEN.0 != 0;
            }
            Some(before != list[i] || at.is_none())
        }
        _ => Some(false),
    }
}

/// Whether to say that a change has failed, although it was applied. Of an icon that its program has not introduced to us
/// we may lack what is told only once. Many programs start over when a change fails, and then tell everything.
fn refused(list: &[Icon], r: &Request) -> bool {
    let guid = if r.flags & NIF_GUID.0 != 0 { r.guid } else { 0 };
    r.what == MODIFY && list.iter().any(|i| !i.whole && i.matches(guid, r.hwnd, r.uid))
}

/// An icon as Windows remembers it for its settings, whether its program runs or not.
struct Remembered {
    /// In small letters. The folder in front of it may be written as the number of a known folder.
    file: String,
    uid: u32,
    guid: u128,
    tip: String,
    /// Where the picture is.
    key: String,
}
/// `{699E423D-73DA-42BA-B94E-881FF8672467}` as the bytes that travel in a request.
fn guid_of(s: &str) -> Option<u128> {
    let digits: String = s.chars().filter(|c| !matches!(c, '{' | '}' | '-')).collect();
    if digits.len() != 32 {
        return None;
    }
    let g = GUID::from_u128(u128::from_str_radix(&digits, 16).ok()?);
    let mut b = [0u8; 16];
    b[..4].copy_from_slice(&g.data1.to_le_bytes());
    b[4..6].copy_from_slice(&g.data2.to_le_bytes());
    b[6..8].copy_from_slice(&g.data3.to_le_bytes());
    b[8..].copy_from_slice(&g.data4);
    Some(u128::from_le_bytes(b))
}
fn remembered() -> Vec<Remembered> {
    use crate::util::{reg_keys, reg_text, reg_u32};
    use windows::Win32::System::Registry::HKEY_CURRENT_USER as USER;
    const ALL: &str = r"Control Panel\NotifyIconSettings";
    let one = |k: String| {
        let key = format!("{ALL}\\{k}");
        let path = reg_text(USER, &key, "ExecutablePath")?;
        let guid = reg_text(USER, &key, "IconGuid").and_then(|g| guid_of(&g)).unwrap_or(0);
        let uid = reg_u32(USER, &key, "UID");
        if guid == 0 && uid.is_none() {
            return None;
        }
        let file = path.rsplit('\\').next()?.to_lowercase();
        Some(Remembered { file, uid: uid.unwrap_or(0), guid, tip: reg_text(USER, &key, "InitialTooltip").unwrap_or_default(), key })
    };
    reg_keys(USER, ALL).into_iter().filter_map(one).collect()
}
/// The file name of every process.
fn process_names() -> std::collections::HashMap<u32, String> {
    use windows::Win32::System::Diagnostics::ToolHelp::*;
    let mut out = std::collections::HashMap::new();
    unsafe {
        let Ok(s) = CreateToolhelp32Snapshot(TH32CS_SNAPPROCESS, 0) else { return out };
        let mut e = PROCESSENTRY32W { dwSize: size_of::<PROCESSENTRY32W>() as u32, ..Default::default() };
        let mut more = Process32FirstW(s, &mut e).is_ok();
        while more {
            out.insert(e.th32ProcessID, text(&e.szExeFile));
            more = Process32NextW(s, &mut e).is_ok();
        }
        let _ = CloseHandle(s);
    }
    out
}
/// All windows on the desktop, shown or not. They are the ones that a broadcast reaches.
fn on_desktop() -> Vec<isize> {
    unsafe extern "system" fn add(h: HWND, l: LPARAM) -> BOOL {
        unsafe { (*(l.0 as *mut Vec<isize>)).push(id(h)) };
        true.into()
    }
    let mut all: Vec<isize> = vec![];
    let _ = unsafe { EnumWindows(Some(add), LPARAM(&mut all as *mut _ as isize)) };
    all
}
/// Those and the ones that only receive messages, with their processes.
fn windows() -> Vec<(isize, u32)> {
    let mut all = on_desktop();
    unsafe {
        let mut after = None;
        // The list may change meanwhile, but it never goes on forever.
        for _ in 0..10_000 {
            let Ok(h) = FindWindowExW(Some(HWND_MESSAGE), after, None, None) else { break };
            all.push(id(h));
            after = Some(h);
        }
    }
    all.into_iter().map(|h| (h, window_pid(h))).collect()
}
/// Icons that Explorer has and we do not. Some programs do not send theirs again when asked, or cannot hear us because
/// they run as administrator. Explorer tells nobody what it has, but says whether it has a certain one, and Windows
/// remembers which ones there have ever been.
fn lost(have: &[Icon]) -> Vec<Icon> {
    if explorer().is_none() {
        return vec![];
    }
    let (known, names) = (remembered(), process_names());
    let mut files: std::collections::HashMap<u32, Option<(String, String)>> = Default::default();
    let mut out: Vec<Icon> = vec![];
    for (window, pid) in windows() {
        let program = files.entry(pid).or_insert_with(|| {
            // Of a service nobody learns where it is, only what it is called.
            let path = crate::util::process_path(pid).or_else(|| names.get(&pid).cloned())?;
            let file = path.rsplit('\\').next()?.to_lowercase();
            // What Explorer itself puts there is part of Windows.
            (file != "explorer.exe" && pid != std::process::id() && known.iter().any(|k| k.file == file)).then_some((path, file))
        });
        let Some((path, file)) = program else { continue };
        for k in known.iter().filter(|k| k.file == *file) {
            if have.iter().chain(&out).any(|i| i.matches(k.guid, window, k.uid)) {
                continue;
            }
            let ask = NOTIFYICONIDENTIFIER {
                cbSize: size_of::<NOTIFYICONIDENTIFIER>() as u32,
                hWnd: if k.guid == 0 { hwnd(window) } else { HWND::default() },
                uID: k.uid,
                guidItem: unsafe { std::mem::transmute::<[u8; 16], GUID>(k.guid.to_le_bytes()) },
            };
            if unsafe { Shell_NotifyIconGetRect(&ask) }.is_err() {
                continue;
            }
            let kept = crate::util::reg_bytes(windows::Win32::System::Registry::HKEY_CURRENT_USER, &k.key, "IconSnapshot");
            let picture = kept.and_then(|b| image::decode(&b, 64).ok()).or_else(|| crate::wins::icon(window)).or_else(|| crate::apps::icon(path, 32));
            let tip = if k.tip.trim().is_empty() { crate::util::file_stem(path) } else { k.tip.clone() };
            out.push(Icon { hwnd: window, uid: k.uid, guid: k.guid, pin_key: pin_key(k.guid, window, k.uid), tip, image: picture.map(Into::into), ..Default::default() });
        }
    }
    out
}
/// What `lost` has found, for the thread that keeps the list.
static FOUND: Mutex<Vec<Icon>> = Mutex::new(vec![]);
/// Add what was found, unless its program has sent it in the meantime.
fn take_in(list: &mut Vec<Icon>, found: Vec<Icon>) -> bool {
    let n = list.len();
    for i in found {
        if !list.iter().any(|o| o.matches(i.guid, i.hwnd, i.uid)) {
            list.push(i);
        }
    }
    n != list.len()
}
/// Programs whose icons we know only in part, each once. Asked again, now that we are in front, most introduce them.
/// `asked` are the icons this was done for.
fn strangers(icons: &[Icon], asked: &mut Vec<(isize, u32)>, owner: impl Fn(isize) -> u32) -> Vec<u32> {
    asked.retain(|a| icons.iter().any(|i| (i.hwnd, i.uid) == *a));
    let mut out = vec![];
    for i in icons.iter().filter(|i| !i.whole) {
        if !asked.contains(&(i.hwnd, i.uid)) {
            asked.push((i.hwnd, i.uid));
            let pid = owner(i.hwnd);
            if pid != 0 && !out.contains(&pid) {
                out.push(pid);
            }
        }
    }
    out
}

/// Whether we wait for a moment at which programs can be asked for their icons.
///
/// Explorer raises its taskbar when we hide it, which happens just as we start: the icons then go to Explorer.
struct Early {
    /// Looks that are left.
    left: u8,
    missed: bool,
}
impl Early {
    /// `behind`: Explorer is in front and gets what is sent now. Returns whether to ask everybody once more, which is
    /// as soon as we have been in front for one look.
    fn look(&mut self, behind: bool) -> bool {
        self.left = self.left.saturating_sub(1);
        let ask = self.missed && !behind;
        self.missed = behind;
        ask
    }
    fn over(&self) -> bool {
        self.left == 0 && !self.missed
    }
}

/// On TaskbarCreated some programs (e.g. Proton VPN) delete their icon before adding it
/// again. The delete can come to us and the add go to Explorer's new window.
#[derive(Default)]
struct Restart {
    bar: isize,
    wait: u8,
    removed: Vec<Removed>,
}
struct Removed {
    guid: u128,
    hwnd: isize,
    uid: u32,
    pid: u32,
}
impl Restart {
    fn remember(&mut self, i: &Icon, owner: impl Fn(isize) -> u32) {
        // A delete can precede the first tick of a restart. Ignore ordinary deletes
        // while the taskbar from the last tick is still alive.
        if !i.available() || (self.wait == 0 && owner(self.bar) != 0) {
            return;
        }
        let pid = owner(i.hwnd);
        if pid != 0 && pid != std::process::id() {
            self.removed.push(Removed { guid: i.guid, hwnd: i.hwnd, uid: i.uid, pid });
        }
    }

    /// Once the new taskbar has settled, ask only owners whose icons never came back.
    fn tick(&mut self, bar: isize, in_front: bool, icons: &[Icon], pid: impl Fn(isize) -> u32) -> Vec<isize> {
        if bar != self.bar {
            self.bar = bar;
            self.wait = 2;
            return vec![];
        }
        if self.wait == 0 {
            self.removed.clear();
            return vec![];
        }
        self.wait -= 1;
        if self.wait > 0 {
            return vec![];
        }
        let mut ask = vec![];
        for r in self.removed.drain(..) {
            if bar == 0 || !in_front || icons.iter().any(|i| i.matches(r.guid, r.hwnd, r.uid)) {
                continue;
            }
            if !ask.contains(&r.hwnd) && pid(r.hwnd) == r.pid {
                ask.push(r.hwnd);
            }
        }
        ask
    }
}

struct Host {
    icons: Vec<Icon>,
    post: Post<Event>,
    restart: Restart,
    /// In how many ticks to look for icons that nobody sent; 0 for not at all.
    search: u8,
    early: Early,
    asked: Vec<(isize, u32)>,
}
thread_local!(static HOST: RefCell<Option<Host>> = const { RefCell::new(None) });
static WINDOW: AtomicIsize = AtomicIsize::new(0);

fn explorer() -> Option<HWND> {
    crate::taskbar::explorer_bars().into_iter().next()
}
/// Explorer sends this to whichever window is called `Shell_TrayWnd` while it starts its taskbar.
/// Forwarded with `SendMessage`, Explorer runs the startup inside our synchronous send and
/// aborts; posted, Explorer handles it in its own loop, as it expects.
const START_TASKBAR: u32 = 0x574;
fn forward(m: u32, w: WPARAM, l: LPARAM) -> LRESULT {
    let Some(h) = explorer() else { return LRESULT(0) };
    if m == START_TASKBAR {
        let _ = unsafe { PostMessageW(Some(h), m, w, l) };
        return LRESULT(0);
    }
    let mut out = 0usize;
    unsafe {
        SendMessageTimeoutW(h, m, w, l, SMTO_ABORTIFHUNG | SMTO_NOTIMEOUTIFNOTHUNG, 1500, Some(&mut out));
    }
    LRESULT(out as isize)
}

#[repr(C)]
#[derive(Clone, Copy)]
struct AppBarDataV2 {
    size: u32,
    hwnd: u32,
    callback: u32,
    edge: u32,
    rect: RECT,
    param: i64,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct AppBarMsg {
    data: AppBarDataV2,
    message: u32,
    _pad0: u32,
    shared: i64,
    source_pid: u32,
    _pad1: u32,
}

type FarProc = unsafe extern "system" fn() -> isize;
type ShAllocSharedFn = unsafe extern "system" fn(*const c_void, u32, u32) -> *mut c_void;
type ShLockSharedFn = unsafe extern "system" fn(*mut c_void, u32) -> *mut c_void;
type ShUnlockSharedFn = unsafe extern "system" fn(*mut c_void) -> BOOL;
type ShFreeSharedFn = unsafe extern "system" fn(*mut c_void, u32) -> BOOL;

struct ShShared {
    alloc: ShAllocSharedFn,
    lock: ShLockSharedFn,
    unlock: ShUnlockSharedFn,
    free: ShFreeSharedFn,
}

fn sh_shared() -> Option<&'static ShShared> {
    static API: OnceLock<Option<ShShared>> = OnceLock::new();
    API.get_or_init(|| unsafe {
        let m = LoadLibraryExW(w!("shlwapi.dll"), None, LOAD_LIBRARY_SEARCH_SYSTEM32).ok()?;
        let alloc = std::mem::transmute::<FarProc, ShAllocSharedFn>(GetProcAddress(m, s!("SHAllocShared"))?);
        let lock = std::mem::transmute::<FarProc, ShLockSharedFn>(GetProcAddress(m, s!("SHLockShared"))?);
        let unlock = std::mem::transmute::<FarProc, ShUnlockSharedFn>(GetProcAddress(m, s!("SHUnlockShared"))?);
        let free = std::mem::transmute::<FarProc, ShFreeSharedFn>(GetProcAddress(m, s!("SHFreeShared"))?);
        Some(ShShared { alloc, lock, unlock, free })
    })
    .as_ref()
}

fn appbar_needs_remarshal(cb_data: u32, msg: &AppBarMsg) -> bool {
    cb_data as usize == size_of::<AppBarMsg>() && msg.data.size as usize == size_of::<AppBarDataV2>() && msg.shared != 0 && msg.source_pid != 0
}

/// `SHAppBarMessage` allocates its shared `APPBARDATA` block for whichever process owns the
/// topmost `Shell_TrayWnd` (us). Re-allocate it for Explorer's process before forwarding so
/// in-process, elevated, and third-party AppBar calls (`ABM_QUERYPOS`, `ABM_SETPOS`, etc.) all
/// succeed and receive Explorer's updated rectangle back.
unsafe fn forward_appbar(w: WPARAM, c: &COPYDATASTRUCT) -> LRESULT {
    let raw = || forward(WM_COPYDATA, w, LPARAM(c as *const _ as isize));
    if c.lpData.is_null() || c.cbData as usize != size_of::<AppBarMsg>() {
        return raw();
    }
    let mut msg = unsafe { std::ptr::read_unaligned(c.lpData as *const AppBarMsg) };
    if !appbar_needs_remarshal(c.cbData, &msg) {
        return raw();
    }
    let (Some(eh), Some(sh)) = (explorer(), sh_shared()) else {
        return raw();
    };
    let mut explorer_pid = 0u32;
    unsafe { GetWindowThreadProcessId(eh, Some(&mut explorer_pid)) };
    if explorer_pid == 0 {
        return raw();
    }
    let old = unsafe { (sh.lock)(msg.shared as *mut c_void, msg.source_pid) };
    if old.is_null() {
        return raw();
    }
    let new_h = unsafe { (sh.alloc)(old, size_of::<AppBarDataV2>() as u32, explorer_pid) };
    if new_h.is_null() {
        unsafe {
            let _ = (sh.unlock)(old);
        }
        return raw();
    }
    msg.shared = new_h as isize as i64;
    msg.source_pid = explorer_pid;
    let fwd = COPYDATASTRUCT { dwData: c.dwData, cbData: size_of::<AppBarMsg>() as u32, lpData: &mut msg as *mut _ as *mut c_void };
    let mut out = 0usize;
    let sent = unsafe { SendMessageTimeoutW(eh, WM_COPYDATA, w, LPARAM(&fwd as *const _ as isize), SMTO_ABORTIFHUNG | SMTO_NOTIMEOUTIFNOTHUNG, 1500, Some(&mut out)) };
    if sent.0 != 0 {
        let back = unsafe { (sh.lock)(new_h, explorer_pid) };
        if !back.is_null() {
            unsafe {
                std::ptr::copy_nonoverlapping(back as *const u8, old as *mut u8, size_of::<AppBarDataV2>());
                let _ = (sh.unlock)(back);
            }
        }
    }
    unsafe {
        let _ = (sh.free)(new_h, explorer_pid);
        let _ = (sh.unlock)(old);
    }
    LRESULT(out as isize)
}

/// Programs look on the first taskbar for the window that keeps the list of tasks. Without it `ITaskbarList` refuses to
/// work at all, which some programs do not survive. Explorer still has one, and a new one whenever it starts again.
unsafe fn lend_tasks(h: HWND) -> isize {
    const NAME: PCWSTR = w!("TaskbandHWND");
    unsafe {
        let bar = explorer();
        let real = bar.map(|e| GetPropW(e, NAME)).unwrap_or_default();
        if real != GetPropW(h, NAME) {
            let _ = if real.is_invalid() { RemovePropW(h, NAME).map(|_| ()) } else { SetPropW(h, NAME, Some(real)) };
        }
        bar.map_or(0, id)
    }
}

const RAISE: usize = 1;
const EARLY: usize = 2;

/// Is another taskbar in front of ours? Then we go in front of it.
fn raise(h: HWND) -> bool {
    unsafe {
        let behind = FindWindowW(w!("Shell_TrayWnd"), None).is_ok_and(|f| f != h);
        if behind {
            let _ = SetWindowPos(h, Some(HWND_TOPMOST), 0, 0, 0, 0, SWP_NOMOVE | SWP_NOSIZE | SWP_NOACTIVATE);
        }
        behind
    }
}
/// Ask all programs to send their icons again.
fn ask_all() {
    unsafe {
        let _ = SendNotifyMessageW(HWND_BROADCAST, RegisterWindowMessageW(w!("TaskbarCreated")), WPARAM(0), LPARAM(0));
    }
}

unsafe extern "system" fn proc(h: HWND, m: u32, w: WPARAM, l: LPARAM) -> LRESULT {
    unsafe {
        match m {
            WM_COPYDATA => {
                let c = &*(l.0 as *const COPYDATASTRUCT);
                if c.dwData == 3 && !c.lpData.is_null() {
                    let bytes = std::slice::from_raw_parts(c.lpData as *const u8, c.cbData as usize);
                    if let Some(at) = CLICKED.lock().unwrap().as_ref().and_then(|i| whereabouts(bytes, i)) {
                        return LRESULT(at);
                    }
                }
                let through = if c.dwData == 0 { forward_appbar(w, c) } else { forward(m, w, l) };
                if c.dwData != 1 || c.lpData.is_null() {
                    return through;
                }
                let bytes = std::slice::from_raw_parts(c.lpData as *const u8, c.cbData as usize);
                let Some(r) = parse(bytes) else { return through };
                let mut ok = through;
                let mut events = vec![];
                HOST.with_borrow_mut(|host| {
                    let Some(host) = host else { return };
                    match apply(&mut host.icons, &r, through.0 != 0, |i| image::from_hicon(HICON(i as _)), |i| host.restart.remember(&i, window_pid)) {
                        Some(changed) => {
                            ok = LRESULT(!refused(&host.icons, &r) as isize);
                            if changed {
                                events.push((host.post.clone(), Event::Icons(host.icons.clone())));
                            }
                        }
                        None => ok = LRESULT(0),
                    }
                    if r.what <= MODIFY && r.flags & NIF_INFO.0 != 0 && !r.info.is_empty() {
                        events.push((host.post.clone(), Event::Balloon { hwnd: r.hwnd, title: r.title.clone(), body: r.info.clone() }));
                    }
                });
                for (p, e) in events {
                    p(e);
                }
                ok
            }
            WM_TIMER if w.0 == EARLY => {
                let behind = raise(h);
                let (ask, over) = HOST.with_borrow_mut(|host| {
                    let Some(host) = host else { return (false, true) };
                    let ask = host.early.look(behind);
                    if ask {
                        host.search = 2;
                    }
                    (ask, host.early.over())
                });
                if over {
                    let _ = KillTimer(Some(h), EARLY);
                }
                if ask {
                    ask_all();
                }
                LRESULT(0)
            }
            WM_TIMER => {
                let bar = lend_tasks(h);
                // Explorer raises its own window now and then; whoever is in front gets the icons.
                let behind = raise(h);
                let first = FindWindowW(w!("Shell_TrayWnd"), None).ok();
                let (mut ask, mut again) = (vec![], vec![]);
                let dead = HOST.with_borrow_mut(|host| {
                    let host = host.as_mut()?;
                    let more = take_in(&mut host.icons, std::mem::take(&mut *FOUND.lock().unwrap()));
                    let n = host.icons.len();
                    host.icons.retain(|i| IsWindow(Some(hwnd(i.hwnd))).as_bool());
                    ask = host.restart.tick(bar, first == Some(h), &host.icons, window_pid);
                    // What was sent while Explorer was in front has not come here.
                    if behind {
                        host.early.missed |= !host.early.over();
                        host.search = host.search.max(2);
                    } else {
                        again = strangers(&host.icons, &mut host.asked, window_pid);
                    }
                    if host.search > 0 {
                        host.search -= 1;
                        if host.search == 0 {
                            // Explorer is asked through this very window, so not from its thread.
                            let have = host.icons.clone();
                            crate::util::thread("lost icons", move || {
                                let v = lost(&have);
                                *FOUND.lock().unwrap() = v;
                            });
                        }
                    }
                    (more || n != host.icons.len()).then(|| (host.post.clone(), host.icons.clone()))
                });
                if let Some((p, i)) = dead {
                    p(Event::Icons(i));
                }
                again.retain(|p| !crate::wins::is_shell(*p));
                if !again.is_empty() {
                    ask.extend(on_desktop().into_iter().filter(|w| again.contains(&window_pid(*w))));
                }
                for owner in ask {
                    let _ = PostMessageW(Some(hwnd(owner)), RegisterWindowMessageW(w!("TaskbarCreated")), WPARAM(0), LPARAM(0));
                }
                LRESULT(0)
            }
            // It has a place on the screen, see `stand_at`, but programs that bring the taskbar back must not show it.
            WM_WINDOWPOSCHANGING => {
                (*(l.0 as *mut WINDOWPOS)).flags &= !SWP_SHOWWINDOW;
                LRESULT(0)
            }
            WM_CLOSE => {
                let _ = DestroyWindow(h);
                LRESULT(0)
            }
            WM_DESTROY => {
                let _ = RemovePropW(h, w!("TaskbandHWND"));
                PostQuitMessage(0);
                LRESULT(0)
            }
            // Everything else that programs ask of the taskbar goes to the real one.
            _ if m >= WM_USER => forward(m, w, l),
            _ => DefWindowProcW(h, m, w, l),
        }
    }
}

/// Start collecting icons. Programs are asked to send theirs again.
pub fn start(post: Post<Event>) {
    if WINDOW.load(Relaxed) != 0 {
        return;
    }
    crate::util::thread("tray", move || unsafe {
        let Ok(hi) = GetModuleHandleW(None) else { return };
        let wc = WNDCLASSW { lpfnWndProc: Some(proc), hInstance: hi.into(), lpszClassName: w!("Shell_TrayWnd"), ..Default::default() };
        RegisterClassW(&wc);
        // Two ticks are enough for those who answer.
        HOST.set(Some(Host { icons: vec![], post, restart: Restart::default(), search: 2, early: Early { left: 20, missed: false }, asked: vec![] }));
        let Ok(h) = CreateWindowExW(WS_EX_TOPMOST | WS_EX_TOOLWINDOW | WS_EX_NOACTIVATE, w!("Shell_TrayWnd"), None, WS_POPUP, 0, 0, 0, 0, None, None, Some(hi.into()), None) else { return };
        // Programs look for the notification area inside.
        let _ = CreateWindowExW(Default::default(), w!("Static"), None, WS_CHILD, 0, 0, 0, 0, Some(h), None, Some(hi.into()), None);
        // Programs running as administrator are allowed to talk to us, and so are the ones below.
        let _ = ChangeWindowMessageFilterEx(h, WM_COPYDATA, MSGFLT_ALLOW, None);
        let bar = lend_tasks(h);
        HOST.with_borrow_mut(|host| {
            if let Some(host) = host {
                host.restart.bar = bar;
            }
        });
        let _ = SetWindowPos(h, Some(HWND_TOPMOST), 0, 0, 0, 0, SWP_NOMOVE | SWP_NOSIZE | SWP_NOACTIVATE);
        WINDOW.store(id(h), Relaxed);
        SetTimer(Some(h), RAISE, 2000, None);
        SetTimer(Some(h), EARLY, 200, None);
        ask_all();
        let mut m = MSG::default();
        while GetMessageW(&mut m, None, 0, 0).as_bool() {
            DispatchMessageW(&m);
        }
        WINDOW.store(0, Relaxed);
        let _ = UnregisterClassW(w!("Shell_TrayWnd"), Some(hi.into()));
    });
}
pub fn stop() {
    let h = WINDOW.load(Relaxed);
    if h != 0 {
        unsafe {
            let _ = PostMessageW(Some(hwnd(h)), WM_CLOSE, WPARAM(0), LPARAM(0));
        }
        for _ in 0..100 {
            if WINDOW.load(Relaxed) == 0 {
                break;
            }
            std::thread::sleep(std::time::Duration::from_millis(2));
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Click {
    Left,
    /// The second click; the first was already sent.
    Double,
    Right,
    Middle,
}

/// Where a taskbar would be, and as high as what is kept free there. `screen` and `work` as `GetMonitorInfoW` tells them.
fn strip(top: bool, screen: RECT, work: RECT) -> RECT {
    let kept = if top { work.top - screen.top } else { screen.bottom - work.bottom };
    let high = if kept > 0 { kept } else { 48 };
    if top {
        RECT { bottom: screen.top + high, ..screen }
    } else {
        RECT { top: screen.bottom - high, ..screen }
    }
}
/// Some programs (e.g. Logitech G HUB) put their menu next to the taskbar, for which they take our window. Without a
/// size it sends them to the corner of the screen. They know that the first taskbar is always on the main screen, and end
/// up in the corner again if it is not. `place`: where the icon is, on any screen; it decides between top and bottom.
fn stand_at(place: RECT) {
    let bar = WINDOW.load(Relaxed);
    if bar == 0 {
        return;
    }
    let info = |m: HMONITOR| {
        let mut i = MONITORINFO { cbSize: size_of::<MONITORINFO>() as u32, ..Default::default() };
        unsafe { GetMonitorInfoW(m, &mut i) }.as_bool().then_some(i)
    };
    unsafe {
        let (Some(here), Some(main)) = (info(MonitorFromRect(&place, MONITOR_DEFAULTTONEAREST)), info(MonitorFromPoint(POINT::default(), MONITOR_DEFAULTTOPRIMARY))) else { return };
        let top = place.top + place.bottom < here.rcMonitor.top + here.rcMonitor.bottom;
        let r = strip(top, main.rcMonitor, main.rcWork);
        // Not waiting: its thread may be busy with Explorer.
        let _ = SetWindowPos(hwnd(bar), None, r.left, r.top, r.right - r.left, r.bottom - r.top, SWP_NOZORDER | SWP_NOACTIVATE | SWP_ASYNCWINDOWPOS);
    }
}

/// Tell the icon's owner it was clicked at a point on screen. `place`: where the icon itself is.
pub fn click(i: &Icon, c: Click, x: i32, y: i32, place: RECT) {
    unsafe {
        if i.callback == 0 || !IsWindow(Some(hwnd(i.hwnd))).as_bool() {
            return;
        }
        *CLICKED.lock().unwrap() = Some(Clicked { hwnd: i.hwnd, uid: i.uid, guid: i.guid, place });
        stand_at(place);
        let mut pid = 0;
        GetWindowThreadProcessId(hwnd(i.hwnd), Some(&mut pid));
        let _ = AllowSetForegroundWindow(pid);
        let modern = i.version >= 4;
        let send = |msg: u32| {
            let (w, l) = if modern { (((y as u16 as usize) << 16) | x as u16 as usize, ((i.uid << 16) | msg) as isize) } else { (i.uid as usize, msg as isize) };
            let _ = SendNotifyMessageW(hwnd(i.hwnd), i.callback, WPARAM(w), LPARAM(l));
        };
        send(WM_MOUSEMOVE);
        match c {
            Click::Left => {
                send(WM_LBUTTONDOWN);
                send(WM_LBUTTONUP);
                if i.version >= 3 {
                    send(NIN_SELECT);
                }
            }
            Click::Double => {
                send(WM_LBUTTONDBLCLK);
                send(WM_LBUTTONUP);
            }
            Click::Right => {
                send(WM_RBUTTONDOWN);
                send(WM_RBUTTONUP);
                if i.version >= 3 {
                    send(WM_CONTEXTMENU);
                }
            }
            Click::Middle => {
                send(WM_MBUTTONDOWN);
                send(WM_MBUTTONUP);
            }
        }
    }
}
fn window_pid(w: isize) -> u32 {
    crate::wins::pid(hwnd(w))
}
pub fn owner_pid(i: &Icon) -> u32 {
    window_pid(i.hwnd)
}
pub fn double_click_time() -> std::time::Duration {
    std::time::Duration::from_millis(unsafe { GetDoubleClickTime() } as u64)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn wire(what: u32, uid: u32, flags: u32, tip: &str) -> Vec<u8> {
        let mut b = vec![0u8; 8 + 956];
        let mut put = |at: usize, v: u32| b[at..at + 4].copy_from_slice(&v.to_le_bytes());
        put(0, 0x3475_3423);
        put(4, what);
        put(8 + 4, 0xFFFF_FF00);
        put(8 + 8, uid);
        put(8 + 12, flags);
        put(8 + 16, 1234);
        for (i, u) in tip.encode_utf16().enumerate() {
            b[8 + 24 + i * 2..][..2].copy_from_slice(&u.to_le_bytes());
        }
        b
    }
    #[test]
    fn life_of_an_icon() {
        let mut l = vec![];
        let go = |l: &mut Vec<Icon>, b: Vec<u8>| apply(l, &parse(&b).unwrap(), false, |_| None, drop);
        assert_eq!(go(&mut l, wire(MODIFY, 7, 5, "x")), None, "changing an unknown icon fails");
        assert_eq!(go(&mut l, wire(ADD, 7, 5, "Zażółć")), Some(true));
        assert_eq!((l[0].tip.as_str(), l[0].hwnd, l[0].callback), ("Zażółć", -256, 1234));
        assert_eq!(go(&mut l, wire(MODIFY, 7, 4, "Zażółć")), Some(false), "same tip, nothing to redraw");
        assert_eq!(go(&mut l, wire(DELETE, 7, 0, "")), Some(true));
        assert!(l.is_empty());
    }
    #[test]
    fn an_icon_that_only_explorer_knows_is_taken_in() {
        let mut l = vec![];
        let go = |l: &mut Vec<Icon>, b: Vec<u8>| apply(l, &parse(&b).unwrap(), true, |_| None, drop);
        assert_eq!(go(&mut l, wire(MODIFY, 7, NIF_TIP.0, "Steam")), Some(true));
        assert_eq!((l[0].tip.as_str(), l[0].answers()), ("Steam", false), "how to tell it about clicks is not known yet");
        assert_eq!(go(&mut l, wire(MODIFY, 7, NIF_MESSAGE.0, "")), Some(true));
        assert!(l.len() == 1 && l[0].answers());
        // Found by looking for it. The program was faster with the first one.
        let found = |uid| Icon { hwnd: -256, uid, ..Default::default() };
        assert!(take_in(&mut l, vec![found(7), found(8)]));
        assert_eq!(l.iter().map(|i| (i.uid, i.answers())).collect::<Vec<_>>(), [(7, true), (8, false)]);
        assert!(!take_in(&mut l, vec![found(8)]));
        // Once it sends something it is like any other.
        assert_eq!(go(&mut l, wire(MODIFY, 8, NIF_MESSAGE.0, "")), Some(true));
        assert!(l.len() == 2 && l[1].answers());
    }
    #[test]
    fn whoever_did_not_introduce_an_icon_is_asked_once() {
        let mut l = vec![];
        let go = |l: &mut Vec<Icon>, b: Vec<u8>| apply(l, &parse(&b).unwrap(), true, |_| None, drop);
        go(&mut l, wire(ADD, 1, NIF_MESSAGE.0, ""));
        go(&mut l, wire(MODIFY, 2, NIF_MESSAGE.0, ""));
        take_in(&mut l, vec![Icon { hwnd: 5, uid: 3, ..Default::default() }, Icon { hwnd: 6, uid: 4, ..Default::default() }]);
        let mut asked = vec![];
        let owner = |h| if h == -256 { 70 } else { 80 };
        assert_eq!(strangers(&l, &mut asked, owner), [70, 80], "each program once, whatever it is that we do not know");
        assert!(strangers(&l, &mut asked, owner).is_empty(), "who stays silent is left alone");
        let change = parse(&wire(MODIFY, 2, NIF_MESSAGE.0, "")).unwrap();
        assert!(refused(&l, &change));
        go(&mut l, wire(ADD, 2, NIF_MESSAGE.0, ""));
        assert!(l[1].whole && !refused(&l, &change));
        // The same number for a new window is another icon.
        l[2].hwnd = 9;
        assert_eq!(strangers(&l, &mut asked, owner), [80]);
    }
    #[test]
    fn everybody_is_asked_again_once_explorer_has_calmed_down() {
        let mut e = Early { left: 3, missed: false };
        assert!(!e.look(false), "in front from the start: they were asked already");
        assert!(!e.look(true) && !e.look(true));
        assert!(!e.over(), "not while something is missing");
        assert!(e.look(false));
        assert!(!e.look(false) && e.over());
    }
    #[test]
    fn our_window_stands_where_the_taskbar_would_be() {
        let r = |left, top, right, bottom| RECT { left, top, right, bottom };
        let (screen, work) = (r(0, 0, 2560, 1440), r(0, 0, 2560, 1380));
        assert_eq!(strip(false, screen, work), r(0, 1380, 2560, 1440));
        assert_eq!(strip(true, screen, work), r(0, 0, 2560, 48), "nothing is kept free there");
    }
    #[test]
    fn a_guid_reads_the_same_from_both_places() {
        let wire: [u8; 16] = [0x3D, 0x42, 0x9E, 0x69, 0xDA, 0x73, 0xBA, 0x42, 0xB9, 0x4E, 0x88, 0x1F, 0xF8, 0x67, 0x24, 0x67];
        assert_eq!(guid_of("{699E423D-73DA-42BA-B94E-881FF8672467}"), Some(u128::from_le_bytes(wire)));
        assert_eq!(guid_of("{699E423D}"), None);
        assert_eq!(guid_of("ż"), None);
    }
    /// As Proton VPN does it: the window comes with the icon and is left out afterwards.
    #[test]
    fn an_icon_named_by_guid_keeps_its_window() {
        let named = |what: u32, window: u32, state: u32| {
            let mut b = wire(what, 0, NIF_GUID.0 | NIF_STATE.0, "");
            let mut put = |at: usize, v: u32| b[8 + at..][..4].copy_from_slice(&v.to_le_bytes());
            put(4, window);
            put(280, state);
            put(284, NIS_HIDDEN.0);
            put(936, 0x5048_7227);
            b
        };
        let mut l = vec![];
        let go = |l: &mut Vec<Icon>, b: Vec<u8>| apply(l, &parse(&b).unwrap(), false, |_| None, drop);
        assert_eq!(go(&mut l, named(ADD, 67296, NIS_HIDDEN.0)), Some(true));
        let key = l[0].pin_key.clone();
        assert_eq!(go(&mut l, named(MODIFY, 0, 0)), Some(true), "it comes out of hiding");
        assert_eq!((l.len(), l[0].hwnd, l[0].hidden), (1, 67296, false));
        go(&mut l, named(DELETE, 67296, 0));
        go(&mut l, named(ADD, 72951, 0));
        assert_eq!(l[0].pin_key, key);
    }
    #[test]
    fn ask_once_for_an_icon_that_went_to_explorer() {
        let mut restart = Restart { bar: 10, ..Default::default() };
        let owner = |h| if h == 42 { 7 } else { 0 };
        let icon = Icon { hwnd: 42, guid: 123, image: Some(Pixels { w: 1, h: 1, bgra: vec![0; 4] }.into()), ..Default::default() };
        let mut list = vec![icon.clone()];
        let mut delete = parse(&wire(DELETE, 0, NIF_GUID.0, "")).unwrap();
        delete.hwnd = 0;
        delete.guid = 123;
        // The old bar is gone, but we haven't had a timer tick yet.
        assert_eq!(apply(&mut list, &delete, true, |_| None, |i| restart.remember(&i, owner)), Some(true));
        assert!(list.is_empty());
        assert_eq!(restart.removed.len(), 1);
        assert!(restart.tick(0, true, &list, owner).is_empty());
        assert!(restart.tick(0, true, &list, owner).is_empty());
        assert!(restart.tick(11, false, &list, owner).is_empty());
        restart.remember(&Icon { guid: 456, ..icon }, owner);
        assert!(restart.tick(12, false, &list, owner).is_empty());
        assert!(restart.tick(12, true, &list, owner).is_empty());
        assert_eq!(restart.tick(12, true, &list, owner), [42], "one message even for two icons");
        assert!(restart.tick(12, true, &list, owner).is_empty());
    }
    #[test]
    fn skip_normal_deletes_returned_icons_and_reused_windows() {
        let mut restart = Restart { bar: 10, ..Default::default() };
        let icon = Icon { hwnd: 42, guid: 123, image: Some(Pixels { w: 1, h: 1, bgra: vec![0; 4] }.into()), ..Default::default() };
        restart.remember(&icon, |_| 7);
        assert!(restart.removed.is_empty(), "old taskbar still alive");
        let owner = |h| if h == 10 { 0 } else { 7 };
        restart.remember(&icon, owner);
        restart.remember(&Icon { hwnd: 43, guid: 0, ..icon.clone() }, owner);
        assert_eq!(restart.removed.len(), 2);
        let list = [Icon { hwnd: 44, ..icon }];
        for _ in 0..3 {
            assert!(restart.tick(11, true, &list, |h| if h == 43 { 8 } else { 7 }).is_empty());
        }
        assert!(restart.removed.is_empty());
    }
    #[test]
    fn a_program_learns_where_its_icon_was_clicked() {
        let ask = |what: u32, window: u32, uid: u32, guid: u128| {
            let mut b: Vec<u8> = [0x3475_3423, what, 40, 0, window, uid].iter().flat_map(|v: &u32| v.to_le_bytes()).collect();
            b.extend(guid.to_le_bytes());
            b
        };
        // On a screen to the left of the main one.
        let mut i = Clicked { hwnd: -256, uid: 7, guid: 0, place: RECT { left: -300, top: 1030, right: -268, bottom: 1062 } };
        let pair = |v: Option<isize>| v.map(|v| (v as i16, (v >> 16) as i16));
        assert_eq!(pair(whereabouts(&ask(1, 0xFFFF_FF00, 7, 0), &i)), Some((-300, 1030)));
        assert_eq!(pair(whereabouts(&ask(2, 0xFFFF_FF00, 7, 0), &i)), Some((32, 32)), "the size and not the other corner");
        assert_eq!(whereabouts(&ask(1, 0xFFFF_FF00, 8, 0), &i), None, "another icon");
        assert_eq!(whereabouts(&ask(1, 0, 0, 5), &i), None);
        i.guid = 5;
        assert_eq!(pair(whereabouts(&ask(1, 0, 0, 5), &i)), Some((-300, 1030)));
        assert_eq!(whereabouts(&ask(1, 0, 0, 5)[..30], &i), None);
        assert_eq!(whereabouts(&[], &i), None);
    }
    #[test]
    fn rubbish_is_refused() {
        assert_eq!(parse(&[]), None);
        assert_eq!(parse(&[1; 40]), None);
        assert!(parse(&wire(ADD, 1, 0, "a")[..40]).is_some_and(|r| r.tip.is_empty()));
    }
    #[test]
    fn appbar_wire_layout_matches_windows() {
        assert_eq!(size_of::<AppBarDataV2>(), 40);
        assert_eq!(size_of::<AppBarMsg>(), 64);
        assert_eq!(std::mem::offset_of!(AppBarDataV2, rect), 16);
        assert_eq!(std::mem::offset_of!(AppBarMsg, message), 40);
        assert_eq!(std::mem::offset_of!(AppBarMsg, shared), 48);
        assert_eq!(std::mem::offset_of!(AppBarMsg, source_pid), 56);
        let mut msg =
            AppBarMsg { data: AppBarDataV2 { size: 40, hwnd: 1, callback: 0, edge: 3, rect: RECT::default(), param: 0 }, message: ABM_SETPOS, _pad0: 0, shared: 0x1234, source_pid: 42, _pad1: 0 };
        assert!(appbar_needs_remarshal(64, &msg));
        assert!(!appbar_needs_remarshal(32, &msg));
        msg.shared = 0;
        assert!(!appbar_needs_remarshal(64, &msg));
        msg.shared = 0x1234;
        msg.data.size = 48;
        assert!(!appbar_needs_remarshal(64, &msg));
    }
}
