import Hartarsky.Schedule
import Hartarsky.Basis
import Hartarsky.Traversal
import Hartarsky.Expansion
import Mathlib.Tactic.Ring

namespace Hartarsky

private theorem length_of_labels {ι : Type} [Fintype ι] {k : ℕ}
    (a : Fin k → ι → Bool) (h : Separated a) (hk : 0 < k) :
    ∃ L, 6 * (k-1) ≤ L ∧ ∃ P, IsThreeSnake (Fintype.card ι + 3) L P := by
  cases k with
  | zero => omega
  | succ n => exact expand_six a h

private theorem encode_walk {b m k : ℕ} (B : BlockCode b m)
    (f : Fin k → Input b) (hf : Function.Injective f)
    (jump : ∀ i j : Fin k, i.val+1 = j.val → ∃ u, Jump B.good (f i) (f j) u)
    (hk : 16 ≤ k) :
    ∃ L, 32*k ≤ L ∧ ∃ P, IsThreeSnake (m+30) L P := by
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨a,h⟩ := Schedule.labels B f hf jump
    obtain ⟨L,hL,s⟩ := length_of_labels a h (by omega)
    rw [Schedule.width] at s
    exact ⟨L,by omega,s⟩

/-- The finite, unconditional spread-three bound, in every dimension from 37. -/
theorem long_snake_for (n : ℕ) (hn : 37 ≤ n) :
    ∃ L, 4 ≤ L ∧ 2^n ≤ 2^29 * n * L ∧ ∃ P, IsThreeSnake n L P := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+30 := ⟨n-30,by omega⟩
  obtain ⟨b,hb,hsize,⟨B⟩⟩ := basis_for m (by omega)
  obtain ⟨f,hf,jumps⟩ := traversal hb B.good B.rich
  have hk : 16 ≤ 16^b := by
    simpa only [pow_one] using Nat.pow_le_pow_right (n := 16) (by decide) hb
  obtain ⟨L,hl,s⟩ := encode_walk B f hf jumps hk
  refine ⟨L,by omega,?_,s⟩
  calc
    2^(m+30) = 2^m * 2^30 := pow_add _ _ _
    _ ≤ 16 * (m+1) * 16^b * 2^30 := Nat.mul_le_mul_right _ hsize
    _ = 2^29 * (m+1) * (32 * 16^b) := by ring
    _ ≤ 2^29 * (m+30) * L := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hl

theorem long_snake : ∃ K n₀ : ℕ, 1 ≤ K ∧ 1 ≤ n₀ ∧
    ∀ n, n₀ ≤ n → ∃ L, 4 ≤ L ∧ 2^n ≤ K * n * L ∧ ∃ P, IsThreeSnake n L P :=
  ⟨2^29,37,by decide,by decide,long_snake_for⟩

end Hartarsky
