import Hartarsky.Spec
import Mathlib.Data.Nat.Dist

namespace Hartarsky

/-- Length is counted in edges. The separate unit-step condition also
bounds distances from above at small index separations. -/
structure IsThreeSnake (n L : ℕ) (P : Fin (L+1) → Q n) : Prop where
  step : ∀ i j : Fin (L+1), i.val + 1 = j.val → hamming (P i) (P j) = 1
  spread : ∀ i j : Fin (L+1), min 3 (Nat.dist i.val j.val) ≤ hamming (P i) (P j)

def Between {ι : Type} (x y z : ι → Bool) : Prop :=
  ∀ i, x i = y i → z i = x i

/-- The entire mixing faces of disjoint singletons or edges are separated. -/
def Separated {ι : Type} [Fintype ι] {k : ℕ} (f : Fin k → ι → Bool) : Prop :=
  ∀ i j p q : Fin k, i.val ≤ j.val → j.val ≤ i.val + 1 →
    p.val ≤ q.val → q.val ≤ p.val + 1 → j.val < p.val →
    ∀ x y, Between (f i) (f j) x → Between (f p) (f q) y → 3 ≤ hamming x y

theorem IsThreeSnake.injective {n L : ℕ} {P : Fin (L+1) → Q n}
    (h : IsThreeSnake n L P) : Function.Injective P := by
  intro i j he
  have bound := h.spread i j
  rw [he] at bound
  simp [hamming, Nat.dist] at bound
  exact Fin.ext (by omega)

end Hartarsky
