#!/bin/sh
# End-to-end verification script for:
#   "Nonlinearity Barriers for Flat Modifications of Bent Functions"
# Requires Lean 4.15.0 & Lake on PATH (see lean-toolchain) and python3.
set -eu
cd "$(dirname "$0")"
fail() { echo "FAIL: $*" >&2; exit 1; }

PROOF_FILES="FlatBentRigidity GeneralRigidityExtensions D3AndPlateauedRigidity D3BentConeOneThird D3BentConeComplete AllDPlateauedRigidity"

echo "== 1. Lean version"
lean --version | grep -q 'version 4\.15\.0' || fail "need Lean 4.15.0, found: $(lean --version)"
lean --version

echo "== 2. SHA-256 checksums of Lean files"
if command -v sha256sum >/dev/null 2>&1; then
  (cd lean && sha256sum -c SHA256SUMS) || fail "checksum mismatch"
else
  (cd lean && shasum -a 256 -c SHA256SUMS) || fail "checksum mismatch"
fi

echo "== 3. Forbidden tokens outside comments"
for f in lean/ChallengeDefs.lean lean/Solution.lean $(for m in $PROOF_FILES; do echo "lean/$m.lean"; done); do
  hits=$(PYTHONDONTWRITEBYTECODE=1 python3 tools/strip_comments.py "$f" | grep -n -E \
    '(^|[^A-Za-z0-9_.])(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|set_option|opaque)([^A-Za-z0-9_]|$)' || true)
  [ -z "$hits" ] || { echo "$hits"; fail "forbidden token in $f"; }
  echo "$f: clean"
done
for m in $PROOF_FILES; do
  f="lean/$m.lean"
  imp=$(PYTHONDONTWRITEBYTECODE=1 python3 tools/strip_comments.py "$f" | grep -n -E '^\s*import\b' || true)
  [ -z "$imp" ] || { echo "$imp"; fail "unexpected import in standalone file $f"; }
done

echo "== 4. Lake build (all 6 standalone modules + ChallengeDefs + Challenge + Solution)"
start=$(date +%s)
lake build || fail "lake build failed"
echo "lake build completed in $(( $(date +%s) - start )) s"

echo "== 5. Comparator check (Solution proves exact Challenge statements over identical definitions)"
lean/check_comparator.sh || fail "comparator check failed"

echo "== ALL CHECKS PASSED"
