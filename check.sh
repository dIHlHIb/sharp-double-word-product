#!/bin/sh
# Compile a fresh copy of the Lean sources and check what the proofs depend on.
# Needs Lean 4.19.0 on PATH, or its absolute path in LEAN. No downloads.
set -eu
case "$0" in */*) cd "${0%/*}" ;; esac
export LC_ALL=C LEAN_NUM_THREADS=1
LEAN=${LEAN:-lean}
case "$("$LEAN" --version)" in
    *"version 4.19.0,"*) ;;
    *) echo "Use Lean 4.19.0 or set LEAN to its absolute path." >&2; exit 1 ;;
esac

modules='Binary Fast Scale Evaluation Product Attainment Limit Region Uniform Compare Narrow Signs Maximum'
main='Product.atThree Product.witness Product.difference Product.lower Product.upperFive Product.maximum Product.six'

banned='sorry|sorryAx|admit|axiom|unsafe|unsafeCast|implemented_by|extern|opaque|partial'
banned="$banned|native_decide|ofReduceBool|ofReduceNat|notation|infix|infixl|infixr|postfix|prefix"
banned="$banned|syntax|macro|macro_rules|elab|elab_rules|run_tac|run_cmd|initialize|builtin_initialize"
if grep -nE "(^|[^[:alnum:]_])($banned)([^[:alnum:]_]|$)" lean/*.lean; then
    echo "Unexpected Lean construct." >&2
    exit 1
else
    test "$?" -eq 1 || exit 1
fi

work=$(mktemp -d "$PWD/lean-check.XXXXXX")
cleanup() {
    cd "$work/.."
    rm -f "$work"/*.lean "$work"/*.olean "$work"/output "$work"/reports
    rmdir "$work"
}
trap cleanup EXIT
trap 'exit 1' HUP INT TERM
cp lean/*.lean "$work/"
cd "$work"
export LEAN_PATH=.
set -- *.lean
count=$#
set -- $modules
test "$#" -eq "$count" || { echo "Unexpected source count." >&2; exit 1; }
: >reports
for mod in $modules; do
    echo "Checking $mod"
    if ! "$LEAN" -j1 -o "$mod.olean" "$mod.lean" >output 2>&1; then
        cat output
        exit 1
    fi
    cat output
    cat output >>reports
    awk '
        /warning:|sorry|admit/ {bad = 1}
        /depends on axioms:/ {
            sub(/^.*depends on axioms: /, "")
            if ($0 !~ /^\[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$/)
                bad = 1
        }
        END {exit bad ? 1 : 0}
    ' output || { echo "Unexpected diagnostic or dependency in $mod" >&2; exit 1; }
done
for name in $main; do
    grep -qE "^'$name' (depends on axioms:|does not depend on any axioms)" reports ||
        { echo "Missing axiom report for $name" >&2; exit 1; }
done
echo "Lean checks passed."
