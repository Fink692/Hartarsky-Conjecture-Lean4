# A guide to the proof

[Main theorem](Hartarsky/Main.lean) · [Exact model](Hartarsky/Spec.lean) · [Checking the proof](verification/README.md)

Hartarsky’s [2018 paper](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v25i3p10/pdf/)
reduces the lower bound on percolation time to finding long paths with a
separation property. The construction below produces these paths directly.
It also proves a version of the reduction that accepts arbitrary endpoints.
All page numbers refer to the journal version.

## 1. The process and its maximum

[Spec](Hartarsky/Spec.lean) represents $Q_d$ by functions from `Fin d` to
`Bool`. The Hamming distance counts differing coordinates.
[Metric](Hartarsky/Metric.lean) proves that there are $2^d$ vertices and that
flipping one coordinate gives a bijection onto the $d$ neighbours of a vertex.

For an initial set $A$, the update is

$$
A_0=A,\qquad A_{t+1}=A_t\cup\lbrace x : |N(x)\cap A_t|\ge r\rbrace.
$$

A set percolates if some round is full. Its completion time is the least
such round. [Dynamics](Hartarsky/Dynamics.lean) proves that the family of
percolating sets contains the full cube, the maximum is attained and all
percolating times are bounded by it. The fallback time for a nonpercolating
set is excluded from this maximum.

There are two additional ways to check the model.

* [Semantics](Hartarsky/Semantics.lean) uses arbitrary subsets and chooses
  $r$ distinct coordinate flips. The first full round has a missing vertex
  at every earlier round. `Paper.greatest_iff` proves that this definition
  selects precisely $M_r(d)$.
* [Clocks](Hartarsky/Clocks.lean) assigns each vertex a time, with time
  zero marking seeds. At a positive time $t$, at least $r$ neighbours must have
  smaller times. If $t\gt 1$, fewer than $r$ may have time at most $t-2$.
  `ActivationTimes.realize` reconstructs the synchronous process.
  `ActivationTimes.unique_maximum` proves equality of the two maxima.

Both characterizations hold for every threshold and dimension. The
[boundary cases](Hartarsky/Examples.lean) include a concrete example in
$Q_4$ where three missing vertices on a two-edge path finish in two rounds.

## 2. Count incidences for the upper bound

[Upper](Hartarsky/Upper.lean) supplies an alternative to Lemma 12 on p. 9.
Write $T$ for the completion time of any percolating set and $t(x)$ for
the first active round of $x$. A stationary round would remain stationary.
Choose one newly active vertex $v_i$ in every round $1\le i\le T$.

For each $x$ there are at most $r-1$ neighbours $y$ with $t(y)+2\le t(x)$.
For $t(x)\lt 2$ there are none. Otherwise $r$ such neighbours would activate
$x$ one round too soon. Count the $dT$ pairs consisting of a representative
and one of its neighbours.

* If the neighbour is at least two rounds earlier than the representative,
  charge the pair to the representative, at most $r-1$ times.
* If the representative is at least two rounds earlier, charge the pair to
  the neighbour, also at most $r-1$ times.
* For a fixed neighbour, at most three representative times are within
  one round of its activation time.

Thus $dT\le (r-1)T+(r+2)2^d$. The representatives are distinct, so
$T\le2^d$. Maximizing gives $dM_r(d)\le(2r+1)2^d$ for $r\ge1$.

### A sharper count along successive activations

[TraceBound](Hartarsky/TraceBound.lean) uses extra structure of the cube to
sharpen the estimate. Assume $r\ge1$. If $T=0$ there are no incidences.
Otherwise start at a vertex born in round $T$ and work backwards. A vertex
born in round $i\ge2$ has at least $r$ neighbours active by round $i-1$
and fewer than $r$ by round $i-2$. At least one was born in round $i-1$.
Choosing that vertex gives a path $v_1,\ldots,v_T$ with $t(v_i)=i$.
Distinct activation times ensure that the path visits distinct vertices.

**Two intersections.** Consecutive representatives cannot share a
neighbour. Otherwise those distinct vertices would differ in two
coordinates by `two_neighbours`, whereas they differ in one.
Any two distinct centres $u,v$ have at most two common neighbours.
Choose one coordinate $j$ on which they differ. A common neighbour must
disagree with at least one of the centres there. It is therefore obtained
by flipping coordinate $j$ in one of the two centres.

**Count the incidences.** Use one row for each $v_i$ and one column for
each vertex $x$. Enter an incidence exactly when $x$ is adjacent to $v_i$.

1. In row $i$, discard neighbours with $t(x)+2\le i$. There are at most
   $r-1$ by the argument above.
2. For $i\ge3$, also discard each neighbour shared by $v_i$ and $v_{i-2}$.
   This costs at most two more per row. Counting a deletion twice can
   only increase this upper estimate.
3. In column $x$, at most $r-1$ remaining representatives have
   $i+2\le t(x)$. All others have $t(x)-1\le i\le t(x)+1$.
   Two distinct indices in this three-round window would be one or two
   steps apart. The first case is impossible by adjacency. In the second
   case step 2 discarded the later incidence. At most one remains.

Thus the rows lose at most $(r+1)T$ incidences, while the columns retain
at most $r2^d$. Maximizing over initial sets gives

$
dT\le (r+1)T+r2^d,
\qquad (d-r-1)M_r(d)\le r2^d.
$

Lean uses truncated natural subtraction in the second estimate. When
$d\le r+1$ the left side is zero. For $d\gt r+1$ it gives an explicit
finite upper bound. At $d=64,r=3$, for example, it yields
$60M_3(64)\le 3\cdot 2^{64}$.

**Asymptotic constant.** Fix an integer $k\ge1$. If
$d\ge(kr+1)(r+1)$, then $d-r-1\ge kr(r+1)$. Substituting this inequality
in the finite bound and cancelling $r$ gives $k(r+1)M_r(d)\le 2^d$.
Multiplying the incidence estimate by $k$ now gives

$
k d M_r(d)\le(kr+1)2^d.
$

This is the integer statement of `upper_asymptotic`. Equivalently the
normalized upper bound is $r+1/k$ beyond the stated cutoff. Since $k$
is arbitrary, the limit superior is at most $r$. The argument leaves
the sharp leading constant open.

## 3. Build long 3-snakes

A 3-snake of length $L$ has $L+1$ distinct vertices, with consecutive
vertices adjacent and Hamming distance at least three for index gaps
of at least three. [SnakeMetric](Hartarsky/SnakeMetric.lean) proves
equivalence with the formal spread condition, including exact distance
two at index gap two. See Definition 1 and Remark 2 on p. 3.

### Encode groups of four input bits

Start with $m\ge7$ raw coordinates. Choose the least $h$ with $m\lt 2^h$.
Use distinct nonempty subsets of $h$ check positions as column labels.
[Build the table](Hartarsky/BasisLabels.lean) by starting with singletons
and prepending a smallest unused nonempty set. Any new set splits into
a singleton and its complement within that set, both already present.

Each such triple supplies a [generator row](Hartarsky/BasisRows.lean) with
a pivot followed by two later positions. Every parity check vanishes on
each row. A first differing pivot proves injectivity. No word of weight
one or two can be a nonzero difference of encoded words, since the column
labels are nonempty and distinct.

Use $b=\lfloor(m-h)/4\rfloor$ four-bit digits. There are $k=16^b\ge16$
inputs, with $2^m\le16(m+1)k$. Reserve the union of the four row supports
for each digit. This costs at most twelve positions. With earlier digits
zero, the four pivot bits of the current digit are a bijective function
of that digit. [Basis](Hartarsky/Basis.lean) chooses two different nonzero
symbols whose pivot patterns each have at least three ones.

### Change one digit at a time

[Traversal](Hartarsky/Traversal.lean) recursively orders all $k$ inputs.
It traverses a lower-dimensional list inside each of sixteen rows. Internal
joins alternate the two designated symbols of the preceding digit.
The outer boundaries use zero. A transition changes one digit, possibly
all four of its bits. At a change of digit $i\gt 0$ the preceding digit has
at least three pivot ones, with every earlier digit zero.

[Storage](Hartarsky/Storage.lean) copies the *entire* reserved patch of the
changed digit to common scratch positions in increasing coordinate order.
For the same digit this gives the same copying permutation. For different
positive digit indices, the guard preceding the smaller index supplies
three unchanged disagreements outside both patches. A triplicated flag
distinguishes changes of digit zero from all other changes.

[Cue](Cue.lean) and [Schedule](Hartarsky/Schedule.lean) turn each
transition into ten ordered labels. The phase pattern uses four bits
repeated three times. For a pair of labels, its **mixing face** lets
coordinates that differ vary freely and fixes the others. For any two
disjoint index intervals, each a singleton or an edge, the corresponding
faces disagree on at least three fixed coordinates. This includes the
join between the last phase and the next first phase.

### Expand the labels to unit steps

Between consecutive labels, [flip each differing coordinate once](Hartarsky/ExpansionPath.lean).
Keep three additional bits constant during each data run. At its endpoint,
flip those three bits one at a time, alternating the constant pattern of
successive data runs. The final connector is retained.

[Expansion](Hartarsky/Expansion.lean) handles unequal run lengths by
induction from the end of the list. Points on disjoint faces already
differ in at least three data coordinates. Adjacent data runs have
opposite auxiliary patterns. A connector and an incident data run trace
a geodesic through their common endpoint. The [join](Hartarsky/ExpansionRun.lean)
uses that endpoint only once.

There are $10(k-1)$ labels. Each step between labels contributes at least
three data flips and three auxiliary flips. This gives
$L\ge 6(10(k-1)-1)\ge32k$. The coordinate count is

$$
n=m+\underbrace{12}_{\text{scratch}}+\underbrace{3}_{\text{flag}}
+\underbrace{12}_{\text{phase}}+\underbrace{3}_{\text{connector}}=m+30.
$$

Combining the counts gives [`long_snake_for`](Hartarsky/LongSnake.lean),
with $2^n\le 2^{29}nL$ for every $n\ge37$. This supplies the long paths
needed in place of the logarithmic-loss estimate in Proposition 4.

## 4. Make the process slow and prove it finishes

[SlowProcess](Hartarsky/SlowProcess.lean) replaces the endpoint arrangement
of Lemmas 10–11 on pp. 5–9. For even $n$ translate the snake so its last
point is zero. Add a flag pair, three helper pairs and a three-bit prefix.
Pair the $n$ data coordinates too. The [cube isomorphism](Hartarsky/SlowGraph.lean)
gives dimension $n+11$. Write $y_i$ for the translated path
tail with just the first flag bit set in the added coordinates.

| Prefix | Initially active tails |
| --- | --- |
| 110, 111 | All tails |
| 011, 101 | The empty tail |
| 010, 100 | Each matched pair by itself |
| 000 | $y_0$ and, for every $i$, two copies of $y_i$ with one bit of helper pair $i\bmod 3$ added |
| 001 | None |

**Delay.** [SlowTrail](Hartarsky/SlowTrail.lean) shows that two helper
seeds sharing a neighbour must come from the same path index. Different
residues already consume two flips on the helpers. Equal residues at
distinct indices force a path gap of at least three. Together with the
matched-pair separation and the prefix cases, [`Slow.exact_stage`](Hartarsky/SlowDelay.lean)
shows that through round $L-2$ the only additions are successive path
vertices in prefix 000. Prefix 001 remains empty through round $L-1$.

**Completion.** Each path vertex eventually activates from its predecessor
and its two helper seeds. At the endpoint only the first flag remains.
This initiates the two matched-pair layers. Singletons activate and then
larger tails activate by induction on support size. Once two adjacent
layers provide two neighbours, a seed spreads throughout a connected
layer. Finally every site of prefix 001 has three active neighbours.
[`Slow.eventual`](Hartarsky/SlowFill.lean) and finiteness yield a common
full round. Hence $L\le M_3(n+11)$ for even $n$ and $L\ge2$.

## 5. Restore dimensions and thresholds

Take $q=d-(r-3)$ and $n=2\lfloor(q-11)/2\rfloor$. If $d\ge r+46$,
then $q\ge49$, $n\ge38$ is even and $q-n$ is 11 or 12.
[Dimension](Hartarsky/Dimension.lean) duplicates both layers when a parity
adjustment is needed. A vacant vertex then has a vacant counterpart.
Filling a new opposite layer instead gives exactly one additional active
neighbour and raises the threshold by one. Both operations preserve the
completion time round by round, as in the proof of Theorem 9 on p. 9.

After $r-3$ threshold increases, $L\le M_r(d)$. Since $d\le n+r+9$,

$$
2^d\le2^{r+9}2^n\le 2^{r+38} nL\le 2^{r+38}dM_r(d).
$$

[Lower](Hartarsky/Lower.lean) proves this natural-number inequality.
[Main](Hartarsky/Main.lean) handles the casts and positive real divisors.

## Related work

Hartarsky identifies long 3-snakes as the route to Conjecture 14.
Earlier work on paths and circuit codes includes Evdokimov’s
[1976 paper](https://www.mathnet.ru/eng/dan40164) and
[2009 construction](https://www.mathnet.ru/eng/uzku747). The use of
backup data on the support of a changing generator row also appears in
Guruswami and Wang’s [*Capacity-Achieving Gray Codes*, §2.2](https://drops.dagstuhl.de/storage/00lipics/lipics-vol317-approx-random2024/LIPIcs.APPROX-RANDOM.2024.65/LIPIcs.APPROX-RANDOM.2024.65.pdf#page=7).
These references give context for the construction. The Lean proof
discharges its mathematical dependencies inside the stated environment.
