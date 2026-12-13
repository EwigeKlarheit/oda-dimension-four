# Verification record

## What was checked

1. Starting with no precompiled project modules, 1,055 Lean sources were
   compiled with `lean --trust=0` and checked individually with
   `leanchecker -v`. The ten geometric interface files Q1–Q10 and
   AuditVertexCones were then compiled and checked over only those freshly
   built objects and the pinned dependencies. Both stages used identical
   copies of the 1,055 shared sources. The distributed
   [replay script](src/replay.sh) checks all 1,066 in one run.
2. All 1,066 source and object digests and all compiler and replay logs
   matched an earlier incremental build. There were no compiler warnings or
   errors. This is an internal reproducibility check, not an independent
   proof assistant.
3. The core has **2,848** `#print axioms` reports covering **2,847** distinct
   names. The check on `OdaXII.idp_of_twoNormal` occurs twice. The allowlist
   is `propext`, `Classical.choice` and `Quot.sound`. The transitive check
   on the exact theorem in Q10 reports only those three. The replay script
   also checks the source for explicit proof holes and new axioms.
4. Two separate examples were compiled and replayed over the cold build.
   [ExtraAudit](examples/ExtraAudit.lean) prints the theorem, repeats its
   axiom check and additionally checks 18 early lemmas.
   [UnitCube](examples/UnitCube.lean) proves all the hypotheses for the
   four-dimensional unit cube and applies the theorem without assuming a split.

## Environment

* Lean 4.30.0, x86-64 Linux, commit
  `d024af099ca4bf2c86f649261ebf59565dc8c622`.
* Mathlib v4.30.0, commit
  `c5ea00351c28e24afc9f0f84379aa41082b1188f`,
  `lake-manifest.json` SHA-256
  `1ffeaefb8feffb4ea9c4826b952882bfc54df39fd8c9952acb066eccb841b1a8`.
* [Direct Mathlib imports](receipts/proof-imports.txt).
  The project was built from source; Lean and upstream Mathlib dependencies
  need not be rebuilt from source.

## Inspect the receipts

The [core record](receipts/cold/status) is accompanied by
[source hashes](receipts/cold/sources.sha256), [object hashes](receipts/cold/objects.sha256),
[axiom reports](receipts/cold/axioms.txt), UTC timestamps and
[per-module logs](receipts/cold/modules.jsonl). The latter is UTF-8 JSON Lines:
each row has a module name, the complete combined compiler output and the
complete checker output. Empty compiler output is represented by the empty
string. The [example logs](receipts/examples) are individual text files.

To compare a fresh replay with the archived logs, run from the Mathlib
checkout with the `project` and `run` variables from the [README](README.md):

```bash
(cd "$run/build" && sha256sum -c "$project/receipts/cold/sources.sha256")
python3 - "$project" "$run" <<'PY'
from pathlib import Path
import json, sys
root, run = map(Path, sys.argv[1:])
logs = (root / "receipts/cold/modules.jsonl").read_text(encoding="utf-8")
rows = [json.loads(row) for row in logs.splitlines()]
assert len(rows) == len({r["module"] for r in rows}) == 1066
for row in rows:
    for kind in ("compile", "replay"):
        path = run / (row["module"] + "." + kind)
        assert path.read_bytes() == row[kind].encode("utf-8"), path
print("All 1,066 compiler and checker logs agree.")
PY
```

Byte identity of compiled objects across operating systems is not a premise
of the proof. Use the actual checker exit codes and axiom report to evaluate
a reproduction. Both the compiler and the replay utility use Lean's kernel.
These checks cannot rule out bugs in that kernel or settle the interpretation
of a different mathematical assertion.
