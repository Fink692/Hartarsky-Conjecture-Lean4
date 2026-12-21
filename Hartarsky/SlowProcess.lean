import Hartarsky.SlowFill

/-!
Reduction from a 3-snake to slow threshold-three bootstrap percolation.
The paired tail construction gives the required bound with room to spare:
the empty prefix 001 has no active site even one round past the exact
description of the state. No assumption on the later order is needed.
-/

namespace Hartarsky

open Slow

theorem slow_process_bound {n L : ℕ} (hn : Even n) (hL : 2 ≤ L)
    (P : Fin (L+1) → Q n) (hs : IsThreeSnake n L P) : L ≤ M 3 (n+11) := by
  let m := pairing hn
  have prev : ∀ v, reach Edge (seed P m) (L-2) v → Stage P m (L-2) v :=
    fun _ => delayed hs (by omega)
  have late' : ∃ v, ¬ reach Edge (seed P m) (L-2+1) v := by
    refine ⟨(Zone.hole,∅), ?_⟩
    rintro (old | ⟨a,b,c,ab,ac,bc,ea,eb,ec,sa,sb,sc⟩)
    · exact prev _ old
    · exact hole_quiet (P := P) (m := m) (X := ∅) (t := L-2)
        ⟨a,b,c,ab,ac,bc,ea,eb,ec,prev _ sa,prev _ sb,prev _ sc⟩
  have bound := slow_transfer Edge (seed P m) (standard n) edge_iff late' (eventual hs m)
  omega

/-- A paired-tail variant of the slow-process reduction. -/
theorem slow_process {n L : ℕ} (hn : Even n) (hL : 4 ≤ L)
    (P : Fin (L+1) → Q n) (hs : IsThreeSnake n L P) : L ≤ M 3 (n+11) + 2 :=
  (slow_process_bound hn (by omega) P hs).trans (Nat.le_add_right _ _)

end Hartarsky
