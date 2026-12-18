#!/bin/sh
# One fresh proof-only build, no installation or calibration.
set -eu
if [ "$#" -lt 1 ] || [ "$#" -gt 2 ]; then
  echo "usage: $0 NEW_OUTPUT_DIRECTORY [cold|direct|stock]" >&2
  exit 2
fi
arm=${2:-cold}
case "$arm" in
  cold|direct|stock) ;;
  *) echo "unknown builder $arm" >&2; exit 2 ;;
esac
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
base=$(dirname "$here")
src=$(dirname "$base")/TinyVM/source/TinyVM
# Resolve an installed release before leaving the project directory.
# A new output directory has no lean-toolchain file of its own.
toolchain=$(cat "$base/lean-toolchain")
if [ -d "${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---v4.36.0/bin" ]; then
  PATH="${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
fi
export PATH ELAN_TOOLCHAIN="$toolchain"
command -v lean >/dev/null || { echo "Install $toolchain or put its bin directory on PATH" >&2; exit 1; }
mkdir -- "$1"
cd -- "$1"
export LEAN_PATH="$PWD" LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1
exec python3 -B "$here/bundle.py" "$arm" standard "$base/DirectSeven.lean" \
    "$base/Control.lean" "$src/BroadAlgDefs.lean" "$src/BenchDefs.lean" "$src/SHA256.lean"
