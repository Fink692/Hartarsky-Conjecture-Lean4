import Hartarsky.Snake
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Interval.Finset.Nat

/-!
# Geodesics and coordinates for the three-bit expansion

Order exactly the coordinates where two labels disagree. A point at time
t has changed precisely the first t of them. The distance between two such
points counts an interval of ranks. Coordinates outside the disagreement
set are unchanged throughout the run.
-/

namespace Hartarsky.Expansion

open Finset

variable {ι : Type} [Fintype ι]

/-- Equal coordinates get the sentinel value d. The smaller ranks enumerate
the differing coordinates, with no collisions or omissions. -/
private theorem ranks (x y : ι → Bool) :
    ∃ r : ι → ℕ,
      (∀ i, r i < hamming x y ↔ x i ≠ y i) ∧
      (∀ i j, r i < hamming x y → r i = r j → i = j) ∧
      (∀ t, t < hamming x y → ∃ i, r i = t) := by
  let e : {i // x i ≠ y i} ≃ Fin (hamming x y) :=
    Fintype.equivFinOfCardEq (Fintype.card_subtype _)
  let r (i : ι) := if hi : x i ≠ y i then (e ⟨i, hi⟩).val else hamming x y
  have hr (i : ι) : r i < hamming x y ↔ x i ≠ y i := by
    by_cases hi : x i ≠ y i
    · simp only [r, dif_pos hi, iff_true_intro hi, iff_true]
      exact (e ⟨i, hi⟩).isLt
    · simp only [r, dif_neg hi, lt_self_iff_false, iff_false_intro hi, iff_self]
  refine ⟨r, hr, ?_, ?_⟩
  · intro i j hi eq
    have hxi := (hr i).mp hi
    have hxj := (hr j).mp (eq ▸ hi)
    simp only [r, dif_pos hxi, dif_pos hxj] at eq
    exact congrArg Subtype.val (e.injective (Fin.ext eq))
  · intro t ht
    let a := e.symm ⟨t, ht⟩
    refine ⟨a.val, ?_⟩
    simp only [r, dif_pos a.property, Subtype.coe_eta, a, Equiv.apply_symm_apply]

/-- A shortest path in the mixing face. The parameter beyond the last
vertex is immaterial. -/
theorem geodesic (x y : ι → Bool) :
    ∃ G : ℕ → ι → Bool, G 0 = x ∧ G (hamming x y) = y ∧
      (∀ t, Between x y (G t)) ∧
      ∀ s t : ℕ, s ≤ t → t ≤ hamming x y → hamming (G s) (G t) = t - s := by
  obtain ⟨r, hr, hinj, hsur⟩ := ranks x y
  let G (t : ℕ) (i : ι) := if r i < t then y i else x i
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · funext i
    simp [G]
  · funext i
    by_cases hi : x i ≠ y i
    · exact if_pos ((hr i).mpr hi)
    · simp [G, not_ne_iff.mp hi]
  · intro t i hi
    simp [G, hi]
  · intro s t hst ht
    have mem (i : ι) : i ∈ univ.filter (fun j => G s j ≠ G t j) ↔ r i ∈ Ico s t := by
      rw [mem_filter, mem_Ico, and_iff_right (mem_univ _)]
      by_cases hs : r i < s
      · simp [G, hs, hs.trans_le hst, not_le.mpr hs]
      · by_cases h : r i < t
        · have hd := (hr i).mp (h.trans_le ht)
          simp only [G, if_neg hs, if_pos h]
          exact iff_of_true hd ⟨Nat.le_of_not_lt hs, h⟩
        · simp [G, hs, h]
    unfold hamming
    rw [← Nat.card_Ico]
    refine card_bij (fun i _ => r i) (fun i hi => (mem i).mp hi) ?_ ?_
    · intro i hi j _ he
      exact hinj i j ((mem_Ico.mp ((mem i).mp hi)).2.trans_le ht) he
    · intro m hm
      obtain ⟨i, hi⟩ := hsur m ((mem_Ico.mp hm).2.trans_le ht)
      exact ⟨i, (mem i).mpr (hi.symm ▸ hm), hi⟩

end Hartarsky.Expansion
