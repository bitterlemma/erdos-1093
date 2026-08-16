#!/bin/sh
# Reproducible, non-interactive build of the certificate emitter.
#
# The reviewer asked for "a clean build and rerun under a supplied
# noninteractive script" and for "the exact build command" to be recorded
# rather than described in prose.  This script IS that command: it computes the
# source hash, compiles with it and with a record of the compile line, and
# prints what it did.  The emitter then hashes its own executable image at run
# time and prints all of it on the PROV/PROVCC/PROVBUILD lines.
#
# None of this authenticates anything -- see the PROVENANCE note in
# enumerate256_cert.c's main() and our internal audit notes.  It makes a rebuild
# comparable, which is a different and weaker thing.
#
# usage: ./build_cert.sh [output-binary]
set -e
cd "$(dirname "$0")"

SRC=enumerate256_cert.c
OUT=${1:-enumerate256_cert}
SHA=$(shasum -a 256 "$SRC" | cut -d' ' -f1)

# The recorded build line, with the two -D values shown as what they are.
# It cannot literally contain itself, so BUILD_CMD is written as a placeholder;
# this script is the authoritative form and is committed alongside the source.
CMD="cc -O3 -DSRC_SHA256=<sha256 of $SRC> -DBUILD_CMD=<this line> -o $OUT $SRC  [build_cert.sh]"

cc -O3 -DSRC_SHA256="\"$SHA\"" -DBUILD_CMD="\"$CMD\"" -o "$OUT" "$SRC"

echo "source     $SRC"
echo "src_sha256 $SHA"
echo "binary     $OUT"
echo "exe_sha256 $(shasum -a 256 "$OUT" | cut -d' ' -f1)"
echo "compiler   $(cc --version | head -1)"
echo "uname      $(uname -srm)"
