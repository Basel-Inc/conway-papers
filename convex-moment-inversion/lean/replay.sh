#!/bin/sh
# Repeats the checks of the accepted proofs. See README.md.
#
#   sh replay.sh                 every proof in proofs/
#   sh replay.sh <target> ...    only the named targets
#
# Run `lake exe cache get` once beforehand, so that Mathlib is downloaded
# prebuilt instead of being compiled. Output goes to .lake/replay/.
set -eu
cd "$(dirname "$0")"

if command -v sha256sum >/dev/null 2>&1; then
  sha256sum -c SHA256SUMS.txt >/dev/null
else
  shasum -a 256 -c SHA256SUMS.txt >/dev/null
fi
echo "file hashes match SHA256SUMS.txt"

lake build
mkdir -p .lake/replay
[ "$#" -gt 0 ] || set -- $(ls proofs | sed 's/\.lean$//')

failed=0
for id in "$@"; do
  out=".lake/replay/$id"
  if lake env lean -o "$out.olean" "proofs/$id.lean" >"$out.log" 2>&1; then
    lake env lean --run check/Check.lean "$out.olean" "$id" | tee "$out.json"
    grep -qE '"status":"(verified_proof|conditional_proof)"' "$out.json" || failed=1
  else
    echo "{\"status\":\"rejected\",\"target\":\"$id\",\"error\":\"Lean reported errors; see $out.log\"}"
    failed=1
  fi
done
exit $failed
