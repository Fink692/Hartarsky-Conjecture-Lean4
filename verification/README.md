# Verification record

[Theorem](../Hartarsky/Main.lean) · [Printed definitions and proof](audit.txt) · [50 dependency reports](axioms.txt) · [Source hashes and replay inventory](summary.json)

## Reproduce the check

From the repository root with [Elan](https://github.com/leanprover/elan) and Git installed, run

```sh
lake exe cache get
lake build
lake env lean -t0 -DwarningAsError=true Hartarsky/Audit.lean
```

The library entry point imports the main theorem, the path equivalence and
the set-based semantics. The Lake target also builds the audit, including
the two-round example and the characterization by local activation times.
The audit contains the literal target with a proof by one application of
`Hartarsky.conjecture14`. Its final command displays the fully elaborated type.

After fetching the dependency cache, the stricter check runs independently
of the local Lake build. Use Python 3.12 with no additional Python packages.

```sh
python3 scripts/verify.py --jobs 4
```

On Windows the equivalent command is `py -3.12 -B scripts/verify.py --jobs 4`.
The output path is printed at startup. Pass `--output PATH` to select a new
directory. Use fewer jobs if memory is limited.

1. [verify.py](../scripts/verify.py) checks the Lean version, manifest,
   dependency Git revisions and tracked changes in dependency checkouts.
   It copies the proof sources and configuration into a fresh directory.
2. The script checks that the audit reaches the main theorem, the transition
   construction and every local proof file. It invokes Lean with trust level
   zero and warnings as errors. The search path contains the empty output
   library and the pinned dependency libraries.
3. It checks each named axiom report and the standalone file. That file
   contains the same bodies in import order, each scoped in a section, with
   the Mathlib imports collected at the top. To regenerate it after changes,
   use `python3 scripts/verify.py --write-standalone`.
4. [Replay.lean](../scripts/Replay.lean) reloads each module against its
   direct imports and sends its logical declarations through Lean's kernel
   replay. It checks for local postulates and duplicate declarations.
   For every module it collects the dependencies of all logical declarations,
   including private lemmas. The import-only entry point is checked separately.
5. Source hashes are checked again before writing the summary. Compare
   hashes and dependency lists with the recorded run. Elapsed time and the
   platform string depend on the local machine.

## Recorded run

Lean 4.19.0, commit `6caaee842e94`, with Mathlib
`c44e0c8ee63ca166450922a373c7409c5d26b00b`. The modular build,
the standalone compilation and the replay all passed. There were
33 library and audit modules, including the import-only entry point,
and a separate replay program. Replay covered 1,017 logical declarations.
The 552 additional compiler-generated entries are for execution and
are counted separately. No local proof depends on those entries.

All 50 named reports list exactly `propext`, `Classical.choice` and
`Quot.sound`. The same allowed set suffices for the union of the logical
dependencies in every module. The [full Lean output](audit.txt) includes
the actual real arithmetic, casts and quantifier order.

The five supplemental reports cover the bound on common neighbours,
the path through consecutive activations, the incidence count, and
the two estimates in [TraceBound](../Hartarsky/TraceBound.lean). The
original 45 reports and the specification retain their dependencies.

These checks use the same Lean kernel and reuse built third-party libraries.
They establish the formal result for the recorded sources. Matching the
mathematical intent also requires reading the [specification](../Hartarsky/Spec.lean)
along with the [bit-flip](../Hartarsky/Semantics.lean) and
[activation-time](../Hartarsky/Clocks.lean) characterizations.

## Independent finite checks

From the repository root, run the following with Python 3.10 or later.

```sh
python scripts/check_small_cubes.py
python scripts/test_verify.py
```

The [enumerator](../scripts/check_small_cubes.py) generates neighbours
by bit flips. It checks all initial subsets for $0\le d\le4$ and
$1\le r\le d+1$, with synchronous updates. Of 328,762 combinations,
155,489 fill the cube. Across these sets it checks all 869,833 paths
of adjacent vertices born in rounds $1$ through $T$, including the
empty path when $T=0$. Each row and column satisfies the incidence
inequalities. Omitting the second deletion breaks the column bound
on 4,656 paths. On the 3-cube at threshold one, starting from 000,
the path $001,011,111$ would count $011$ in rows one and three.
These finite checks exercise the reasoning independently of Lean.

The [verifier tests](../scripts/test_verify.py) reject missing, duplicated
and unauthorized dependency reports, a missing theorem printout, a
standalone file with a one-byte change, and an unreachable module.
They operate on in-memory transcript variants and temporary copies.
