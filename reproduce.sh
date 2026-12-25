#!/bin/sh
# Run in the directory containing the paper. Keep all scratch files local.
set -eu
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
d=$(mktemp -d ./test.XXXXXX)
export TMPDIR="$PWD/${d#./}"
cleanup_reproduction() {
    rm -f "$d/crosscheck" "$d/native" "$d/output" "$d/xcrun_db"
    rmdir "$d"
}
trap cleanup_reproduction EXIT
cc -std=c11 -O2 -fno-fast-math -ffp-contract=off native.c -lm -o "$d/native"
"$d/native" < vectors.csv > "$d/output"
python3 -B check.py "$d/output"
cc -std=c11 -O2 -fno-fast-math -ffp-contract=off crosscheck.c -lm -o "$d/crosscheck"
"$d/crosscheck"
