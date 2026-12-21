import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Find

/-!
# The synchronous r-neighbour process on the Boolean cube

The specification uses all initial subsets. It contains no geometric
construction, dimension lower bound or additional seed condition.
-/

namespace Hartarsky

abbrev Q (d : ℕ) := Fin d → Bool

def hamming {ι : Type} [Fintype ι] (x y : ι → Bool) : ℕ :=
  (Finset.univ.filter fun i => x i ≠ y i).card

variable {d : ℕ}

def neighbours (x : Q d) : Finset (Q d) :=
  Finset.univ.filter fun y => hamming x y = 1

def update (r : ℕ) (A : Finset (Q d)) : Finset (Q d) :=
  Finset.univ.filter fun x => x ∈ A ∨ r ≤ ((neighbours x) ∩ A).card

def state (r : ℕ) (A : Finset (Q d)) : ℕ → Finset (Q d)
  | 0 => A
  | t+1 => update r (state r A t)

def Percolates (r : ℕ) (A : Finset (Q d)) : Prop :=
  ∃ t, state r A t = Finset.univ

open scoped Classical

/-- Non-percolating seeds are excluded from the maximum below. -/
noncomputable def time (r : ℕ) (A : Finset (Q d)) : ℕ :=
  if h : Percolates r A then Nat.find h else 0

noncomputable def seeds (r d : ℕ) : Finset (Finset (Q d)) :=
  Finset.univ.filter (Percolates r)

noncomputable def M (r d : ℕ) : ℕ :=
  (seeds r d).sup (time r)

end Hartarsky
