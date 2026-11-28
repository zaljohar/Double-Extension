#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
sha256sum -c specification.sha256
if grep -En '\b(sorry|admit|sorryAx)\b|^[[:space:]]*(axiom|constant)[[:space:]]' DESTHU/*.lean Solution.lean VerificationAudit.lean; then
  echo 'Forbidden proof placeholder or custom axiom found.' >&2
  exit 1
fi
# Regenerate the formula fixtures and fail if they differ.
cp DESTHU/Instances.lean /tmp/desthu-instances-$$.lean
trap 'rm -f /tmp/desthu-instances-$$.lean' EXIT
python3 scripts/generate.py
cmp DESTHU/Instances.lean /tmp/desthu-instances-$$.lean
lake build Solution
lake env lean --trust=0 VerificationAudit.lean 2>&1 | tee axiom-audit.log
python3 scripts/semantic_report.py axiom-audit.log /tmp/desthu-semantic-$$.tsv
rm -f /tmp/desthu-semantic-$$.tsv
