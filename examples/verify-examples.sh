#!/usr/bin/env bash
# Run in a pinned Lean/Mathlib environment, after the complete core replay.
set -euo pipefail
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
core="$(cd "${1:?supply build directory ending in Q10.olean}" && pwd)"
test -f "$core/Q10.olean"
out="$(mktemp -d "$here/check-XXXXXXXX")"
cp "$here/UnitCube.lean" "$here/ExtraAudit.lean" "$out/"
cd "$out"
export LEAN_PATH="$out:$core:$LEAN_PATH"
echo "$out"
date -u > start.txt
for m in UnitCube ExtraAudit; do
  lean --trust=0 -o "$m.olean" "$m.lean" > "$m.compile" 2>&1 || { cat "$m.compile"; exit 1; }
  if grep -En 'warning:|sorryAx|declaration uses .sorry.|error:' "$m.compile"; then exit 1; fi
  leanchecker -v "$m" > "$m.replay" 2>&1 || { cat "$m.replay"; exit 1; }
  grep -Fx "replaying $m" "$m.replay"
done
python3 - <<'PY'
from pathlib import Path
import re
seen=set()
for f in Path().glob("*.compile"):
  s=f.read_text()
  for m in re.finditer(r"'([^\s]+?)' depends on axioms:\s*\[([^\]]*)\]",s):
    assert set(map(str.strip,m.group(2).split(","))) <= {"propext","Classical.choice","Quot.sound"}
    seen.add(m.group(1))
assert len(seen)==20 and {'Oda.Sanity.unit_cube_idp','Oda.Concrete.Tangent.oda_four'}<=seen
print("20 independent presentations/probes checked")
PY
sha256sum *.lean *.olean > hashes.txt
date -u > end.txt
echo PASS > status
cat status

