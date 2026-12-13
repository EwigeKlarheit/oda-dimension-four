# Integer decomposition for smooth lattice polytopes in dimension four

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25148734.svg)](https://doi.org/10.5281/zenodo.25148734)

This repository contains a Lean 4 proof of the four-dimensional integer
decomposition property for smooth lattice polytopes. The main theorem is
[`Oda.Concrete.Tangent.oda_four`](src/Q10.lean).
Its statement uses real and integer four-tuples, convexity, extreme points,
a lattice basis and an ordinary list sum.

## The theorem

Suppose $P$ is a nonempty compact convex subset of $\mathbb{R}^4$ with integral
extreme points. Assume that at every extreme point $x$ there is a basis
$b_1,\dots,b_4$ of $\mathbb{Z}^4$ such that

$$
\{t(y-x): y\in P,\ t\geq0\}
= \left\{\sum_{j=1}^4 c_j b_j : c_j\in\mathbb R,\ c_j\geq0\right\}.
$$

For every positive integer $k$ and every $z\in kP\cap\mathbb Z^4$,
there are **exactly $k$** points of $P\cap\mathbb Z^4$ whose sum is $z$.
Repetitions are allowed. Here $kP$ means dilation, not a sum of lattice points.

The hypothesis is the unimodular tangent-cone formulation of smoothness.
For a full-dimensional polytope the extreme rays of a vertex cone are its
edge directions. The displayed condition thus says that the primitive edge
directions form a lattice basis. The Lean statement uses the cone equality
directly; the equivalence with a separate face-lattice definition of an edge
is not part of the formalization. No finite vertex list or half-space
presentation is required as input.

The theorem concerns rank four. It does not assert arbitrary mixed addition,
higher-dimensional normality or an algorithm for finding the decomposition.

## Read the proof

- [Exact statement and proof](src/Q10.lean) · [printed type and axioms](receipts/examples/ExtraAudit.compile)
- [Proof map](PROOF-MAP.md) · [linked source index](INDEX.md) · [machine-readable imports](MODULES.tsv)
- [Vertex-cone reduction](src/Q8.lean) · [degree-two split](src/M286.lean) · [all positive degrees](src/OdaXII.lean)
- [Unit cube application](examples/UnitCube.lean) · [verification record](VERIFICATION.md)

The core contains 1,066 Lean modules. The transitive project import graph of
Q10, including Q10 itself, contains 1,002; the other 64 are inspection and
audit modules. The two files in `examples/` are separate checks. Use the
linked index rather than relying on a web client's directory listing.

## Reproduce

Tested on x86-64 Linux with Lean 4.30.0, Lake, git, Bash, Python 3 and GNU
coreutils. The repository contains no precompiled project objects. Start
in the repository root with a clean Lean environment and the pinned toolchain
installed. On a new checkout:

```bash
set -euo pipefail
sha256sum -c SHA256SUMS
project="$PWD"
git clone --depth=1 --branch v4.30.0 https://github.com/leanprover-community/mathlib4.git mathlib4
cd mathlib4
lake --no-cache exe cache get $(cat "$project/receipts/proof-imports.txt")
lake env bash "$project/src/replay.sh" "$PWD" | tee "$project/my-replay.log"
run="$(sed -n 's/^PASS: //p' "$project/my-replay.log" | tail -1)"
test -n "$run" && test "$(cat "$run/status")" = PASS
lake env bash "$project/examples/verify-examples.sh" "$run/build"
```

If the pinned Mathlib checkout already has its compiled dependencies, set
`project` to the absolute directory of these sources, change into that
checkout and start at the replay command. The base `LEAN_PATH` must not
include other Oda builds. The replay script verifies the Lean commit,
Mathlib commit and dependency manifest, then creates an empty build
directory. A full run compiles and rechecks over a thousand modules.

For an additional, more expensive check that also replays transitive imports
into an empty environment, run from the Mathlib checkout after the above:

```bash
lake env bash -c 'cd "$1"; export LEAN_PATH="$PWD:$LEAN_PATH"; leanchecker -v --fresh Q10' _ "$run/build"
```

The verification record concerns the formal statement and the indicated
toolchain. It is not a claim of publication priority or mathematical peer review.
