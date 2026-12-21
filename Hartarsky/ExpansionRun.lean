import Hartarsky.ExpansionPath
import Hartarsky.Metric

/-!
# Concatenation on ordered natural times

A two-part prefix changes data along one geodesic and then changes the
three extra bits along a second geodesic. Its length is allowed to depend
on the actual data endpoints. The time at their common endpoint is used
only once, as is the endpoint shared with the rest of the snake.
-/

namespace Hartarsky.Expansion

variable {ι : Type} [Fintype ι]

abbrev Node (ι : Type) := (ι → Bool) × Q 3

def gap (x y : Node ι) : ℕ := hamming x.1 y.1 + hamming x.2 y.2

def tag (b : Bool) : Q 3 := fun _ => b

theorem tag_gap (b : Bool) : hamming (tag b) (tag (!b)) = 3 := by
  cases b <;> simp [hamming, tag]

/-- The invariants needed only on the finite prefix through time L. -/
structure Good (L : ℕ) (P : ℕ → Node ι) : Prop where
  step : ∀ i, i < L → gap (P i) (P (i+1)) = 1
  spread : ∀ i j, i ≤ j → j ≤ L → min 3 (j-i) ≤ gap (P i) (P j)

/-- Use the second path at the common endpoint. -/
def join {α : Type} (d : ℕ) (P Q : ℕ → α) (t : ℕ) : α :=
  if t < d then P t else Q (t-d)

theorem join_left {α : Type} {d : ℕ} {P Q : ℕ → α} (he : P d = Q 0)
    {t : ℕ} (ht : t ≤ d) : join d P Q t = P t := by
  rcases ht.eq_or_lt with rfl | lt
  · simp [join, he]
  · exact if_pos lt

theorem join_right {α : Type} {d : ℕ} {P Q : ℕ → α} {t : ℕ} (ht : d ≤ t) :
    join d P Q t = Q (t-d) :=
  if_neg (Nat.not_lt.mpr ht)

/-- Prepend a geodesic. Only spread across the joint needs to be checked. -/
theorem prepend {d L : ℕ} {P Q : ℕ → Node ι} (he : P d = Q 0)
    (geo : ∀ i j : ℕ, i ≤ j → j ≤ d → gap (P i) (P j) = j-i)
    (tail : Good L Q)
    (cross : ∀ i j, i ≤ d → j ≤ L → min 3 (d-i+j) ≤ gap (P i) (Q j)) :
    Good (d+L) (join d P Q) := by
  constructor
  · intro i hi
    by_cases hd : i < d
    · rw [join_left he hd.le, join_left he hd, geo i (i+1) (by omega) hd]
      omega
    · rw [join_right (by omega : d ≤ i), join_right (by omega : d ≤ i+1),
        show i+1-d = i-d+1 by omega]
      exact tail.step _ (by omega)
  · intro i j hij hj
    by_cases h : j ≤ d
    · rw [join_left he (hij.trans h), join_left he h, geo i j hij h]
      exact min_le_right _ _
    by_cases h' : d ≤ i
    · rw [join_right h', join_right (h'.trans hij), show j-i = (j-d)-(i-d) by omega]
      exact tail.spread _ _ (by omega) (by omega)
    · rw [join_left he (by omega : i ≤ d), join_right (by omega : d ≤ j),
        show j-i = d-i+(j-d) by omega]
      exact cross _ _ (by omega) (by omega)

/-- Metadata retained for crossing the next joint. -/
structure Run (x y : ι → Bool) (b : Bool) (P : ℕ → Node ι) : Prop where
  first : P 0 = (x, tag b)
  last : P (hamming x y + 3) = (y, tag (!b))
  geo : ∀ s t, s ≤ t → t ≤ hamming x y + 3 → gap (P s) (P t) = t-s
  data : ∀ t, t ≤ hamming x y → Between x y (P t).1 ∧ (P t).2 = tag b
  aux : ∀ t, hamming x y ≤ t → t ≤ hamming x y + 3 →
    (P t).1 = y ∧ hamming (P t).2 (tag (!b)) = hamming x y + 3 - t

/-- The sum metric makes the entire two-part prefix geodesic. -/
theorem run_exists (x y : ι → Bool) (b : Bool) : ∃ P, Run x y b P := by
  obtain ⟨D, d0, de, face, dg⟩ := geodesic x y
  obtain ⟨A, a0, ae, _, ag⟩ := geodesic (tag b) (tag (!b))
  rw [tag_gap] at ae ag
  let d := hamming x y
  let P (t : ℕ) : Node ι := (D (min t d), A (t-d))
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · simp [P, d0, a0]
  · simp [P, d, de, ae]
  · intro s t hst ht
    change hamming (D (min s d)) (D (min t d)) + hamming (A (s-d)) (A (t-d)) = t-s
    rw [dg _ _ (by omega) (min_le_right _ _), ag _ _ (by omega) (by omega)]
    omega
  · intro t ht
    exact ⟨face _, by simp [P, d, Nat.sub_eq_zero_of_le ht, a0]⟩
  · intro t lo hi
    refine ⟨by simp [P, d, min_eq_right lo, de], ?_⟩
    change hamming (A (t-d)) (tag (!b)) = d + 3 - t
    rw [← ae, ag _ _ (by omega) le_rfl]
    omega

end Hartarsky.Expansion
