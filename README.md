# Hartarsky’s Conjecture 14 in Lean 4

[Theorem](Hartarsky/Main.lean) · [Definitions](Hartarsky/Spec.lean) · [Proof guide](PROOF.md) · [Single Lean file](standalone/Hartarsky14.lean) · [Axiom report](verification/axioms.txt)

How slowly can an infection fill a hypercube if it eventually reaches every vertex?

Start with any infected set in the graph of binary strings of length $d$. Two strings
are neighbours when they differ in exactly one bit. At each round, all vertices with
at least $r$ infected neighbours become infected simultaneously. Infection is permanent.
Let $M_r(d)$ be the **largest first completion time** among initial sets that fill
the cube.

This repository gives a Lean 4 proof of
[Conjecture 14, p. 10](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v25i3p10/pdf/#page=10)
from Ivailo Hartarsky’s 2018 paper. For every fixed integer $r \ge 3$,

$$
M_r(d) = \Theta_r\!\left(\frac{2^d}{d}\right).
$$

More explicitly, for all $d \ge r+46$ the proof establishes

$$
\frac{1}{2^{r+38}}\,\frac{2^d}{d}
\;\le\; M_r(d) \;\le\;
(2r+1)\,\frac{2^d}{d}.
$$

Both parities of $d$ are covered, including the threshold $r=3$. The constants
are explicit and have not been optimized.

## Verify the proof

Use Git and [Elan](https://github.com/leanprover/elan). The project pins Lean
**4.19.0** and [Mathlib v4.19.0](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b).
Run from a new checkout.

```sh
git clone https://github.com/Fink692/Hartarsky-Conjecture-Lean4.git
cd Hartarsky-Conjecture-Lean4
lake exe cache get
lake build
lake env lean -t0 -DwarningAsError=true Hartarsky/Audit.lean
```

The default build includes the theorem and [audit](Hartarsky/Audit.lean).
The last command prints the proof term, the definitions, a direct restatement
and the dependency reports. The final theorem has the following dependencies.

```text
'Hartarsky.conjecture14' depends on axioms: [propext, Classical.choice, Quot.sound]
```

For a second way to check the same proof, compile the
[single-file version](standalone/Hartarsky14.lean). It imports only Mathlib.

```sh
lake env lean -t0 -DwarningAsError=true standalone/Hartarsky14.lean
```

For the full [verification procedure](verification/README.md), run
`python3 scripts/verify.py` after fetching the cache. This optional check
uses Python 3.12 and the standard library. It recompiles the local sources
in a fresh directory, checks agreement with the single file, and replays
the logical declarations using Lean’s kernel.

## How the proof works

The hard direction is the lower bound. The construction builds a long path
that stays at Hamming distance at least three from itself whenever the path
indices are at least three steps apart. This prevents distant parts of the
path from triggering each other early. A separate argument shows that the
delayed infection eventually reaches **every** vertex.

| Result | What Lean proves |
| --- | --- |
| [`long_snake_for`](Hartarsky/LongSnake.lean) | For every $n\ge37$, an open 3-snake exists with $L\ge4$ edges and $2^n\le2^{29}nL$. |
| [`slow_process_bound`](Hartarsky/SlowProcess.lean) | Every such path in even dimension gives $L\le M_3(n+11)$. The reduction already works for $L\ge2$. |
| [`lower`](Hartarsky/Lower.lean) | Layer duplication and threshold increases give the lower bound in every sufficiently large dimension. |
| [`upper`](Hartarsky/Upper.lean) | Counting neighbour incidences of one new vertex per round yields $d M_r(d)\le(2r+1)2^d$ for $r\ge1$. |
| [`conjecture14`](Hartarsky/Main.lean) | The two integer estimates imply the real-valued statement with positive denominators. |

Two further Lean proofs check the meaning of the maximum. One uses
[arbitrary subsets and distinct coordinate flips](Hartarsky/Semantics.lean).
The other characterizes valid [vertex activation times](Hartarsky/Clocks.lean)
by local inequalities. Both are equivalent to the main specification for
every dimension and threshold.

## Scope and provenance

The reference is Ivailo Hartarsky, [*Maximal Bootstrap Percolation Time on the
Hypercube via Generalised Snake-in-the-Box*](https://doi.org/10.37236/7307),
Electronic Journal of Combinatorics 25(3), P3.10 (2018).
[The preprint places Conjecture 14 on page 11](https://arxiv.org/pdf/1707.09214#page=11).

This formalization was developed with substantial AI assistance in proof
construction, Lean implementation and internal checks. The mathematical
statement and verification procedure are available for scrutiny. No claim
of historical priority or external peer review is made.
