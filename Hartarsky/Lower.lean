import Hartarsky.LongSnake
import Hartarsky.SlowProcess
import Hartarsky.Dimension

namespace Hartarsky

/-- Discard at most one dimension for parity. Grow that dimension back
by duplication before filling outside the threshold-three subcube. -/
theorem lower (r d : ℕ) (hr : 3 ≤ r) (hd : r+46 ≤ d) :
    2^d ≤ 2^(r+38) * d * M r d := by
  let q := d - (r-3)
  let n := 2 * ((q-11) / 2)
  have hq : 49 ≤ q := by unfold q; omega
  have hn : 37 ≤ n := by unfold n; omega
  have even : Even n := ⟨(q-11)/2, two_mul _⟩
  have parity : q = n+11 ∨ q = n+12 := by unfold n; omega
  have eq : d = q+(r-3) := by unfold q; omega
  obtain ⟨L,hL,hsize,P,hP⟩ := long_snake_for n hn
  have step₁ : M 3 (n+11) ≤ M 3 q := by
    rcases parity with e | e
    · rw [e]
    · rw [e]
      exact duplicate 3 (n+11)
  have step₂ : M 3 q ≤ M r d := by
    have h := raise_threshold 3 q (r-3)
    rw [show 3+(r-3) = r by omega, ← eq] at h
    exact h
  have length : L ≤ M r d :=
    (slow_process_bound even (by omega) P hP).trans (step₁.trans step₂)
  calc
    2^d ≤ 2^(r+9+n) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 2^(r+9) * 2^n := pow_add _ _ _
    _ ≤ 2^(r+9) * (2^29 * n * L) := Nat.mul_le_mul_left _ hsize
    _ = 2^(r+38) * n * L := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← pow_add]
    _ ≤ 2^(r+38) * d * M r d := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) length

end Hartarsky
