#!/bin/sh
# Build all original goals with the current source compiler in a new directory.
set -eu
if [ "$#" -ne 2 ]; then
  echo "usage: $0 NEW_DIRECTORY direct|cold" >&2
  exit 2
fi
case "$2" in direct|cold) ;; *) exit 2 ;; esac
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
base=$(dirname "$here")
src=$(dirname "$base")/TinyVM/source/TinyVM
export ELAN_TOOLCHAIN="$(cat "$base/lean-toolchain")"
if [ -d "${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---v4.36.0/bin" ]; then
  PATH="${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
fi
command -v lean >/dev/null || { echo "Lean 4.36.0 is required" >&2; exit 1; }
mkdir -- "$1"
cd -- "$1"
export LEAN_PATH="$PWD" LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1
exec python3 -S -B "$here/emit.py" "$2" "$base/DirectSeven.lean" \
    "$base/Control.lean" "$src/BroadAlgDefs.lean" "$src/BenchDefs.lean" "$src/SHA256.lean"
