import Hartarsky.Lower
import Hartarsky.TraceBound
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Hartarsky, Conjecture 14

The lower construction uses 30 extra snake coordinates, eleven for
the delayed process, at most one for parity and r−3 for the threshold.
The bounds are uniform in d for each fixed r.
-/
namespace Hartarsky

/-- Maximal completion time for the synchronous r-neighbour process
on the d-dimensional hypercube, for every fixed r at least three. -/
theorem conjecture14 (r : ℕ) (hr : 3 ≤ r) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
        c * ((2 : ℝ) ^ d / (d : ℝ)) ≤ (M r d : ℝ) ∧
        (M r d : ℝ) ≤ C * ((2 : ℝ) ^ d / (d : ℝ)) := by
  refine ⟨1 / (2 : ℝ)^(r+38), 2 * (r : ℝ) + 1, by positivity, by positivity,
    r+46, by omega, ?_⟩
  intro d hd
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk : 0 < (2 : ℝ)^(r+38) := by positivity
  constructor
  · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hk, div_le_iff₀ hd',
      mul_assoc, mul_comm (M r d : ℝ)]
    exact_mod_cast lower r d hr hd
  · rw [← mul_div_assoc, le_div_iff₀ hd', mul_comm (M r d : ℝ)]
    exact_mod_cast upper r d (by omega)

end Hartarsky
