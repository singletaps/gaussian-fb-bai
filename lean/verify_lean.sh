#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"
tmp="$(mktemp -d "${TMPDIR:-/tmp}/gaussian-bai.XXXXXXXX")"
trap 'rm -f "$tmp/"{build,exe,named,library,assembly,k4.json} && rmdir "$tmp"' EXIT
export PYTHONDONTWRITEBYTECODE=1

echo '[1/5] Checking the certificate files'
python3 ../verification/check_release.py

check_log() {
  local log="$1"
  shift
  "$@" 2>&1 | tee "$log"
  if grep -Eiq '(^|: )(warning|error):' "$log"; then
    echo "Lean reported a warning or error" >&2
    exit 1
  fi
}

echo '[2/5] Building the library and both native readers'
check_log "$tmp/build" lake build GaussianBAI
check_log "$tmp/exe" lake build k4_replay k4_review

echo '[3/5] Checking named declarations and imported library modules'
check_log "$tmp/named" lake env lean -DwarningAsError=true Audit.lean
check_log "$tmp/library" lake env lean -DwarningAsError=true LibraryAudit.lean
check_log "$tmp/assembly" lake env lean -DwarningAsError=true ReviewAssembly.lean
if grep -q 'sorryAx' "$tmp/assembly"; then exit 1; fi
python3 ../verification/check_release.py --audit "$tmp/named" "$tmp/library"

echo '[4/5] Checking failure cases'
python3 ../verification/test_checks.py

echo '[5/5] Replaying the K=4 slice and interior certificates'
gzip -dc ../verification/small_k/k4_certificate.json.gz > "$tmp/k4.json"
.lake/build/bin/k4_replay "$tmp/k4.json"
.lake/build/bin/k4_review "$tmp/k4.json"
echo 'PASS — Lean library, axiom checks and both K=4 replays'
