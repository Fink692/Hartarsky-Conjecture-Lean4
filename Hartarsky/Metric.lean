import Hartarsky.Spec
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum

namespace Hartarsky
open Finset

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem hamming_eq_sum (x y : ι → Bool) :
    hamming x y = ∑ i, if x i ≠ y i then 1 else 0 := by
  exact Finset.card_filter _ _

@[simp] theorem hamming_self (x : ι → Bool) : hamming x x = 0 := by
  simp [hamming]

@[simp] theorem hamming_eq_zero {x y : ι → Bool} : hamming x y = 0 ↔ x = y := by
  rw [hamming, card_eq_zero, filter_eq_empty_iff]
  simp [funext_iff]

theorem hamming_comm (x y : ι → Bool) : hamming x y = hamming y x := by
  simp only [hamming, ne_comm]

theorem hamming_reindex (e : ι ≃ κ) (x y : κ → Bool) :
    hamming (fun i => x (e i)) (fun i => y (e i)) = hamming x y := by
  rw [hamming_eq_sum, hamming_eq_sum]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

theorem hamming_sum (x y : ι ⊕ κ → Bool) :
    hamming x y = hamming (fun i : ι => x (.inl i)) (fun i => y (.inl i)) +
      hamming (fun i : κ => x (.inr i)) (fun i => y (.inr i)) := by
  simp only [hamming_eq_sum, Fintype.sum_sum_type]

theorem hamming_triangle (x y z : ι → Bool) :
    hamming x z ≤ hamming x y + hamming y z := by
  classical
  unfold hamming
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro i hi
  simp only [mem_filter, mem_univ, true_and, mem_union] at hi ⊢
  exact or_iff_not_imp_left.mpr fun e => (not_not.mp e) ▸ hi

theorem hamming_one {x y : ι → Bool} : hamming x y = 1 ↔
    ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j := by
  rw [hamming, card_eq_one]
  constructor
  · rintro ⟨i,h⟩
    have eq : ∀ j, x j ≠ y j ↔ j = i := by
      intro j
      simpa using (Finset.ext_iff.mp h j)
    exact ⟨i, (eq i).mpr rfl, fun j hj => Classical.byContradiction fun ne => hj ((eq j).mp ne)⟩
  · rintro ⟨i,hi,h⟩
    refine ⟨i, ?_⟩
    ext j
    by_cases hj : j = i
    · simp [hj, hi]
    · simp [hj, h j hj]

@[simp] theorem mem_neighbours {d : ℕ} {x y : Q d} :
    y ∈ neighbours x ↔ hamming x y = 1 := by
  simp [neighbours]

@[simp] theorem self_not_neighbour {d : ℕ} (x : Q d) : x ∉ neighbours x := by
  simp

theorem card_cube (d : ℕ) : Fintype.card (Q d) = 2^d := by
  simp [Q, Fintype.card_fun]

/-- Flipping each distinct coordinate gives exactly one distinct neighbour. -/
def flip {d : ℕ} (x : Q d) (i : Fin d) : Q d := fun j =>
  if j = i then !(x j) else x j

theorem eq_flip_iff {d : ℕ} {x y : Q d} {i : Fin d} :
    flip x i = y ↔ x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j := by
  constructor
  · rintro rfl
    exact ⟨by simp [flip], fun j hj => by simp [flip, hj]⟩
  · rintro ⟨hne, heq⟩
    funext j
    by_cases hj : j = i
    · subst j
      simp only [flip, if_pos rfl]
      cases hx : x i <;> cases hy : y i <;> simp_all
    · simp [flip, hj, heq j hj]

theorem flip_adj {d : ℕ} (x : Q d) (i : Fin d) :
    hamming x (flip x i) = 1 :=
  hamming_one.mpr ⟨i, eq_flip_iff.mp rfl⟩

theorem flip_injective {d : ℕ} (x : Q d) : Function.Injective (flip x) := by
  intro i j h
  by_contra ne
  exact (eq_flip_iff.mp h).1 ((eq_flip_iff.mp (rfl : flip x j = _)).2 i ne)

theorem degree {d : ℕ} (x : Q d) : (neighbours x).card = d := by
  refine Eq.trans ?_ (show (univ : Finset (Fin d)).card = d by simp)
  symm
  refine card_bij (fun i _ => flip x i) (fun i _ => mem_neighbours.mpr (flip_adj x i))
    (fun _ _ _ _ h => flip_injective x h) ?_
  intro y hy
  obtain ⟨i,h⟩ := hamming_one.mp (mem_neighbours.mp hy)
  exact ⟨i,mem_univ _,eq_flip_iff.mpr h⟩

end Hartarsky
