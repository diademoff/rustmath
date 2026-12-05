//! C-ABI entry points for future native targets (such as iOS via Kotlin cinterop).

use std::ffi::{CStr, CString, c_char};

use crate::{FALLBACK_PARSE_ERROR, FALLBACK_SOLVE_ERROR, parse_json, solve_json};

fn into_c_string(text: &str) -> *mut c_char {
    let sanitized = text.replace('\0', "");
    match CString::new(sanitized) {
        Ok(cstr) => cstr.into_raw(),
        Err(_) => std::ptr::null_mut(),
    }
}

unsafe fn from_c_ptr<'a>(ptr: *const c_char) -> Option<&'a str> {
    if ptr.is_null() {
        return None;
    }
    // SAFETY: Caller guarantees `ptr` points to a valid NUL-terminated C string.
    unsafe { CStr::from_ptr(ptr) }.to_str().ok()
}

/// Solves a JSON request string; caller must free the returned pointer with `rustmath_free_string`.
///
/// # Safety
/// `request_json` must be either null or a valid NUL-terminated UTF-8 C string.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rustmath_solve_json(request_json: *const c_char) -> *mut c_char {
    // SAFETY: Forwarded precondition from function contract.
    let output = match unsafe { from_c_ptr(request_json) } {
        Some(json) => solve_json(json),
        None => FALLBACK_SOLVE_ERROR.to_owned(),
    };
    into_c_string(&output)
}

/// Parses a protocol expression string; caller must free the returned pointer with `rustmath_free_string`.
///
/// # Safety
/// `protocol_input` must be either null or a valid NUL-terminated UTF-8 C string.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rustmath_parse_json(protocol_input: *const c_char) -> *mut c_char {
    // SAFETY: Forwarded precondition from function contract.
    let output = match unsafe { from_c_ptr(protocol_input) } {
        Some(proto) => parse_json(proto),
        None => FALLBACK_PARSE_ERROR.to_owned(),
    };
    into_c_string(&output)
}

/// Frees a string allocated by `rustmath_solve_json` or `rustmath_parse_json`.
///
/// # Safety
/// `ptr` must be null or a pointer previously returned by this library and not yet freed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rustmath_free_string(ptr: *mut c_char) {
    if ptr.is_null() {
        return;
    }
    // SAFETY: Pointer was produced by `CString::into_raw` in this library.
    let _ = unsafe { CString::from_raw(ptr) };
}
