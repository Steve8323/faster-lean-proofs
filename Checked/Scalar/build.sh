#!/bin/sh
# Use stock Lean unless the caller supplies a launcher for comparison.
set -eu
if [ "$#" -lt 2 ] || [ "$#" -gt 3 ]; then
  echo "usage: $0 NEW_DIRECTORY direct|cold [LAUNCHER_DIRECTORY]" >&2
  exit 2
fi
case "$2" in direct|cold) ;; *) exit 2 ;; esac
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
base=$(dirname "$here")
src=$(dirname "$base")/TinyVM/source/TinyVM
ELAN_TOOLCHAIN=$(cat "$base/lean-toolchain")
export ELAN_TOOLCHAIN
LEAN_SYSROOT=$(lean --print-prefix)
export LEAN_SYSROOT
root=$LEAN_SYSROOT
if [ "$#" -eq 3 ]; then
  root=$(CDPATH="" cd "$3" && pwd)
fi
test -x "$root/bin/lean"
mkdir -- "$1"
cd -- "$1"
export LEAN_PATH="$PWD" LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1
exec perl "$here/prepare.pl" "$2" "$root" "$base/DirectSeven.lean" \
  "$base/Control.lean" "$src/BroadAlgDefs.lean" "$src/BenchDefs.lean" "$src/SHA256.lean"
