#!/usr/bin/env bash
# Run with Lean 4.33.1 and the pinned Mathlib on the search path.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .lake
out=$(mktemp -d "$PWD/.lake/check-XXXXXXXX")
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
lean --version
for mod in Bound Sharp; do
  lean -j2 -o "$out/$mod.olean" "$mod.lean"
done
lean -j2 Audit.lean | tee "$out/audit.txt"
test "$(grep -c '^#print axioms ' Audit.lean)" -eq 24
for name in $(sed -n 's!^#print axioms !!p' Audit.lean); do
  case "$name" in
    BinomialSteps.combine) axioms='propext' ;;
    BinomialSteps.repeating) axioms='propext, Quot.sound' ;;
    *) axioms='propext, Classical.choice, Quot.sound' ;;
  esac
  grep -Fxq "'$name' depends on axioms: [$axioms]" "$out/audit.txt"
done
for mod in Bound Sharp; do
  LEAN_NUM_THREADS=1 leanchecker -v "$mod"
done
echo 'Kernel replay completed.'
