#!/bin/sh
# Stock Lean, with a fresh project directory. The optional input list is
# useful for isolated goals. These paths must be absolute before changing cwd.
set -eu
if [ "$#" -lt 2 ] || [ "$#" -eq 3 ]; then
  echo "usage: $0 NEW_DIRECTORY direct|optimized|serialDirect|serialOptimized [GOALS DEFINITIONS...]" >&2
  exit 2
fi
dest=$1
method=$2
shift 2
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
base=${here%/*}
case "$method" in
  direct|serialDirect) mode=direct ;;
  optimized|serialOptimized) mode=cold ;;
  *) exit 2 ;;
esac
if [ "$#" -eq 0 ]; then
  src=${base%/*}/TinyVM/source/TinyVM
  set -- "$base/DirectSeven.lean" "$base/Control.lean" \
    "$src/BroadAlgDefs.lean" "$src/BenchDefs.lean" "$src/SHA256.lean"
fi
for file do
  case "$file" in /*) ;; *) echo 'use absolute input paths' >&2; exit 2 ;; esac
done
IFS= read -r ELAN_TOOLCHAIN < "$base/lean-toolchain" || test -n "$ELAN_TOOLCHAIN"
export ELAN_TOOLCHAIN
case "$method" in
  serial*)
    # Reproduce the v0.7.0 shell entry point, including its prefix query.
    LEAN_SYSROOT=$(lean --print-prefix)
    if [ "$mode" = direct ]; then
      generator="$base/Scalar/prepare.pl"
    else
      generator="$base/Rapid/prepare.pl"
    fi ;;
  *)
    # A distribution on PATH already tells us the prefix. For the usual
    # elan shim, ask elan where the pinned binary is, without running Lean.
    bin=$(command -v lean)
    if [ "$bin" = "${ELAN_HOME:-$HOME/.elan}/bin/lean" ] && command -v elan >/dev/null; then
      bin=$(elan which lean)
    fi
    case "$bin" in
      /*/bin/lean)
        prefix=${bin%/bin/lean}
        if [ ! -L "$bin" ] && [ -r "$prefix/lib/lean/Init/Prelude.olean" ]; then
          LEAN_SYSROOT=$prefix
        else
          LEAN_SYSROOT=$(lean --print-prefix)
        fi ;;
      *) LEAN_SYSROOT=$(lean --print-prefix) ;;
    esac
    generator="$here/pipeline.pl" ;;
esac
export LEAN_SYSROOT
test -x "$LEAN_SYSROOT/bin/lean"
mkdir -- "$dest"
cd -- "$dest"
export LEAN_PATH="$PWD" LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1
exec perl "$generator" "$mode" "$LEAN_SYSROOT" "$@"
