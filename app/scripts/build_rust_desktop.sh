#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
APP_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
BRIDGE_DIR="$APP_DIR/rust-bridge"
PROFILE="${RUSTMATH_RUST_PROFILE:-release}"
OUT_DIR="${RUSTMATH_DESKTOP_NATIVE_DIR:-$APP_DIR/desktopApp/native}"

CARGO_FLAGS=()
if [[ "$PROFILE" == "release" ]]; then
  CARGO_FLAGS+=(--release)
fi

cargo build --manifest-path "$BRIDGE_DIR/Cargo.toml" "${CARGO_FLAGS[@]}"

mkdir -p "$OUT_DIR"
TARGET_DIR="${CARGO_TARGET_DIR:-$BRIDGE_DIR/target}/$PROFILE"

for ext in so dylib dll; do
  if [[ -f "$TARGET_DIR/librustmath_bridge.$ext" ]]; then
    cp "$TARGET_DIR/librustmath_bridge.$ext" "$OUT_DIR/"
    echo "Copied $TARGET_DIR/librustmath_bridge.$ext -> $OUT_DIR/"
    exit 0
  fi
done

echo "Error: compiled librustmath_bridge not found in $TARGET_DIR" >&2
exit 1
