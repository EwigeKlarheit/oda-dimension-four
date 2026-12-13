# A reading map for the formal argument

Start at [Q10](src/Q10.lean), [M286](src/M286.lean) and [K197](src/K197.lean), then
read backwards only along the branch of interest. A machine-generated direct-import
index appears in [MODULES.tsv](MODULES.tsv). A [linked source index](INDEX.md) lists every
module in build order. The printed statement and dependency
check at [ExtraAudit.compile](receipts/examples/ExtraAudit.compile) were obtained from
the compiled theorem itself.

## 1. From vertex cones to the finite presentation

* **Q9–Q10.** A compact body meets the lattice in finitely many points, since each
  coordinate is bounded. Integral extreme points therefore form a finite set.
  Krein–Milman identifies its closed convex hull with the body. The hull of a finite
  set is already compact, removing the closure.
* **Q1–Q3.** At each vertex use a lattice basis generating the tangent cone.
  Every dual coordinate is nonnegative on the cone. If a supporting functional
  has positive weight on a basis vector, the corresponding local coordinate
  vanishes everywhere on the exposed face.
* **Q4–Q5.** Suppose a coordinate support transported from one chart is active at
  a second vertex. Some weight in that second chart is positive. The vanishing
  argument applies back at the original chart along all transverse rays. The
  two integral primitive forms are proportional and their evaluations on their
  own basis vectors force the factor to be one. This avoids duplicating one
  facet when building the active basis.
* **Q6–Q8.** Strict separation identifies the intersection of these supporting
  half-spaces with the body. At a maximizing vertex of a separating objective,
  all of its weights have the sign determined by the local edge directions.
  A point satisfying all chart inequalities cannot be strictly separated.
  The remaining active-row hypotheses of [Smooth](src/Smooth.lean) are supplied
  by the same basis, not assumed in Q10.

## 2. Why degree two suffices

The key issue is cancellation. If several copies of a lattice point decompose,
one cannot simply divide the list by the number of copies.
[Geometry](src/Geometry.lean) defines the monoid $S$ of sums of degree-one
columns $(1,v)$, where $v$ runs over **all** lattice points of the polytope.
[OdaXII](src/OdaXII.lean), `OdaXII.idp_of_twoNormal`, proves that in ambient
rank four, membership for degree two suffices for all positive degrees. This
part does not require smoothness.

1. **Halving.** Suppose $2h$ is in $S$. Give each occurrence in its list of
   columns weight $1/2$. [BoxRank](src/BoxRank.lean) changes the weights in
   the unit box without changing the sum $h$, until the strictly fractional
   columns are linearly independent. There are at most five, since the
   columns live in dimension five. The complementary weights represent the
   *same* $h$. Remove each side's unit weights: the remaining degrees are
   nonnegative integers whose sum is at most five. One is at most two,
   so its remainder decomposes. This proves $h$ belongs to $S$.
   See [Halving](src/Halving.lean).
2. **Consecutive multiples.** Take a hypothetical least-degree hole $h$,
   of degree at least three. Represent it with positive weights on at most
   five independent columns $a_i$. A weight at least one would let us peel
   off a column. Otherwise $W=\sum_i a_i-h$ has degree at most two, hence
   lies in $S$. Clear denominators with [Rational](src/Rational.lean):
   $bh=\sum_i c_i a_i$ with all $c_i$ positive integers. Now
   $(b-1)h=W+\sum_i(c_i-1)a_i$ also lies in $S$.
3. **Descent.** Every sufficiently large integer is a nonnegative combination
   of $b$ and $b-1$. In particular some power of two is. Apply the halving
   lemma repeatedly to contradict the hole. This last step is
   [Arithmetic](src/Arithmetic.lean), `dyadic_descent`.

## 3. How a degree-two point is split

For each facet inequality $u_i(x)\le b_i$, put
$s_i(x)=b_i-u_i(x)$ and $D_i=2b_i-u_i(z)$. The $D_i$ are nonnegative
integers for $z\in 2P$. The question is whether $P\cap(z-P)$ contains a
lattice point. Equivalently, can we find a lattice vector $w=2x-z$
satisfying

$$
w\equiv z\pmod{2\mathbb Z^4},\qquad |u_i(w)|\le D_i\quad\text{for every }i?
$$

The two summands would then be $(z+w)/2$ and $(z-w)/2$. The integers
$D_i$ measure slack; they are **not** dilation degrees. [M286](src/M286.lean)
first checks whether *any* row has slack one. If not,
[K197](src/K197.lean) dispatches the other cases as follows.

| Slack pattern | Where the proof goes |
| --- | --- |
| All $D_i\ge 4$ | [Deep](src/Deep.lean) and [Strip](src/Strip.lean). Support at least four in each integral direction odd on $z$ permits a four-term budget of $1/4$ per term for the parity argument. |
| A zero, no one | [Boundary](src/Boundary.lean). The corresponding normal must vanish on $w$, and the argument works in a kernel of rank three. |
| Minimum two | [Wide](src/Wide.lean) handles a minimum facet with no vertex above height two. For the rest, see [Unique](src/Unique.lean) for a unique minimum and [Tied](src/Tied.lean) for tied minima and the planar section at the unit adjoint. |
| Minimum three | [J21](src/J21.lean) and [K196](src/K196.lean). This case needs a separate geometric argument. |

### The minimum-three case

Two independent pairs of opposite minimum walls give a split with two
prescribed coordinates in [H55](src/H55.lean). More generally,
[J21](src/J21.lean) proves that a failure forces either a special relation
among slacks or two distinct, nonopposite minimum facets meeting at a vertex.

* The relation called a [label](src/J18.lean) includes an identity
  $\sum_{j\in T}s_j(x)=1+b\,s_i(x)$ valid on the whole lattice.
  [J90](src/J90.lean) closes the label case.
* For meeting facets $i,j$, the proof asks for a stronger split: the first
  summand has slacks $(1,2)$ on those facets, the second $(2,1)$.
  This is [MixedHit](src/K50.lean). [K72](src/K72.lean) uses induction on
  the number of rows to remove eligible extra rows and lift the result back.
  [K77](src/K77.lean) reduces the terminal geometry to two local obligations.
  [K196](src/K196.lean) discharges both and proves `third_split`.

### The unit-slack case

Now $s_i(x)+s_i(z-x)=1$ forces one summand on the facet and the other at
primitive height one. This is precisely a mixed sum for that facet and its
actual first slice, not for two arbitrary input polytopes. See
[Exterior](src/Exterior.lean), [ExteriorReduction](src/ExteriorReduction.lean)
and [Assembly](src/Assembly.lean).

1. **Two colors.** Put the facet and the reflection of its first slice in the
   same affine three-space. A failure means they have no common lattice point.
   [M1](src/M1.lean) encodes strict inequalities, each valid for one of the
   two sets, that together exclude every lattice point in this space. A
   contact is a lattice point attaining equality in one inequality and
   satisfying all the others strictly.
2. **Why eight?** The two ray prescriptions in [L86](src/L86.lean) force at
   least four inequalities of each color, by [M2](src/M2.lean) and
   [M3](src/M3.lean). But two distinct contacts cannot have the same parity:
   their midpoint would be a lattice point satisfying all inequalities
   strictly. There are only eight parity classes in rank three.
   [M4](src/M4.lean) and [M5](src/M5.lean) prove this bound;
   [M12](src/M12.lean) constructs a system attaining it.
3. **Two levels.** [M53](src/M53.lean) and [M69](src/M69.lean) put the eight
   contacts on two consecutive integral levels, each a basic parallelogram.
   [M216](src/M216.lean) proves that each level has two contacts of each
   color. The pair of a given color must be adjacent or diagonal.
4. **No placement survives.** [M283](src/M283.lean) excludes adjacent
   pairs on both levels. If one level has a diagonal, [P145](src/P145.lean)
   excludes the case with no shared signed step and [P175](src/P175.lean)
   excludes the shared case. [M284](src/M284.lean) and [M285](src/M285.lean)
   assemble the contradiction. [M286](src/M286.lean) concludes
   `Outside.impossible`, `first_slice`, `two_normal` and finally
   `integer_decomposition`.

## How to use the earlier reductions

Some source comments refer to numbered calculations from working notes.
The notes are not dependencies: each formal lemma states its own hypotheses.
The conditional forms of intermediate lemmas are deliberate. For example,
the facet presentation required by M286 is constructed in Q7, and the
degree-two hypothesis of OdaXII is proved in M286. The public endpoint
[Q10](src/Q10.lean) needs neither as an additional input.
