#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
APP_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
BRIDGE_DIR="$APP_DIR/rust-bridge"
JNILIBS_DIR="$APP_DIR/androidApp/src/main/jniLibs"
MIN_SDK="${RUSTMATH_ANDROID_MIN_SDK:-24}"
PROFILE="${RUSTMATH_RUST_PROFILE:-release}"
TARGETS="${RUSTMATH_ANDROID_ABIS:-arm64-v8a x86_64}"

if [[ -z "${ANDROID_NDK_HOME:-}" ]]; then
  if [[ -n "${ANDROID_SDK_ROOT:-}" && -d "$ANDROID_SDK_ROOT/ndk" ]]; then
    ANDROID_NDK_HOME="$(find "$ANDROID_SDK_ROOT/ndk" -mindepth 1 -maxdepth 1 -type d | sort -V | tail -n 1)"
    export ANDROID_NDK_HOME
  else
    echo "Error: set ANDROID_NDK_HOME or ANDROID_SDK_ROOT with an installed NDK" >&2
    exit 1
  fi
fi

mkdir -p "$JNILIBS_DIR"

NDK_ARGS=()
for abi in $TARGETS; do
  NDK_ARGS+=(-t "$abi")
done

CARGO_FLAGS=()
if [[ "$PROFILE" == "release" ]]; then
  CARGO_FLAGS+=(--release)
fi

echo "Building rustmath-bridge ($PROFILE) for [$TARGETS] with NDK=$ANDROID_NDK_HOME"
(
  cd "$BRIDGE_DIR"
  cargo ndk "${NDK_ARGS[@]}" --platform "$MIN_SDK" -o "$JNILIBS_DIR" build --lib "${CARGO_FLAGS[@]}"
)

# Remove transitive unused cdylib artifacts if cargo-ndk copied them alongside librustmath_bridge.so
find "$JNILIBS_DIR" -name 'libmath_ffi.so' -delete

ls -lh "$JNILIBS_DIR"/*/*.so
