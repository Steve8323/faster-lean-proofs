#!/bin/sh
# Both proof methods use the same stock Lean distribution.
set -eu
if [ "$#" -ne 2 ]; then
  echo "usage: $0 NEW_DIRECTORY direct|optimized|previous" >&2
  exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
base=$(dirname "$here")
case "$2" in
  direct) generator="$base/Scalar/prepare.pl"; mode=direct ;;
  previous) generator="$base/Scalar/prepare.pl"; mode=cold ;;
  optimized) generator="$here/prepare.pl"; mode=cold ;;
  *) exit 2 ;;
esac
src=$(dirname "$base")/TinyVM/source/TinyVM
ELAN_TOOLCHAIN=$(cat "$base/lean-toolchain")
export ELAN_TOOLCHAIN
LEAN_SYSROOT=$(lean --print-prefix)
export LEAN_SYSROOT
test -x "$LEAN_SYSROOT/bin/lean"
mkdir -- "$1"
cd -- "$1"
export LEAN_PATH="$PWD" LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1
exec perl "$generator" "$mode" "$LEAN_SYSROOT" "$base/DirectSeven.lean" \
  "$base/Control.lean" "$src/BroadAlgDefs.lean" "$src/BenchDefs.lean" "$src/SHA256.lean"
