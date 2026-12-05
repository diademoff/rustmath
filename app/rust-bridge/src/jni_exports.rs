//! JNI entry points for `org.rustmath.bridge.NativeBridge` (Android and Desktop JVM).

use jni::JNIEnv;
use jni::objects::{JClass, JString};
use jni::sys::jstring;

use crate::{FALLBACK_PARSE_ERROR, FALLBACK_SOLVE_ERROR, bridge_version, parse_json, solve_json};

fn to_jstring(env: &mut JNIEnv<'_>, value: &str) -> jstring {
    match env.new_string(value) {
        Ok(s) => s.into_raw(),
        Err(_) => std::ptr::null_mut(),
    }
}

fn read_input(env: &mut JNIEnv<'_>, input: &JString<'_>) -> Option<String> {
    env.get_string(input).ok().map(String::from)
}

#[unsafe(no_mangle)]
pub extern "system" fn Java_org_rustmath_bridge_NativeBridge_solveJson<'local>(
    mut env: JNIEnv<'local>,
    _class: JClass<'local>,
    request_json: JString<'local>,
) -> jstring {
    let output = match read_input(&mut env, &request_json) {
        Some(json) => solve_json(&json),
        None => FALLBACK_SOLVE_ERROR.to_owned(),
    };
    to_jstring(&mut env, &output)
}

#[unsafe(no_mangle)]
pub extern "system" fn Java_org_rustmath_bridge_NativeBridge_parseJson<'local>(
    mut env: JNIEnv<'local>,
    _class: JClass<'local>,
    protocol_input: JString<'local>,
) -> jstring {
    let output = match read_input(&mut env, &protocol_input) {
        Some(proto) => parse_json(&proto),
        None => FALLBACK_PARSE_ERROR.to_owned(),
    };
    to_jstring(&mut env, &output)
}

#[unsafe(no_mangle)]
pub extern "system" fn Java_org_rustmath_bridge_NativeBridge_bridgeVersion<'local>(
    mut env: JNIEnv<'local>,
    _class: JClass<'local>,
) -> jstring {
    to_jstring(&mut env, bridge_version())
}
