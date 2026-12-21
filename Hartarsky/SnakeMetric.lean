import Hartarsky.Snake
import Hartarsky.Metric

/-!
# Equivalence with an injective unit path and separation at gap three

This also covers short paths, for which a proof by extending to three
steps could run past an endpoint.
-/
namespace Hartarsky
open Finset

variable {d L : ℕ} {P : Fin (L+1) → Q d}

/-- Two different neighbours of the same vertex differ at exactly two sites. -/
theorem two_neighbours {x y z : Q d} (xy : hamming x y = 1)
    (yz : hamming y z = 1) (ne : x ≠ z) : hamming x z = 2 := by
  rw [hamming_comm] at xy
  obtain ⟨i,hi⟩ := hamming_one.mp xy
  obtain ⟨j,hj⟩ := hamming_one.mp yz
  have ij : i ≠ j := by
    rintro rfl
    exact ne ((eq_flip_iff.mpr hi).symm.trans (eq_flip_iff.mpr hj))
  apply le_antisymm
  · have t := hamming_triangle x y z
    rw [hamming_comm x y, xy, yz] at t
    exact t
  · refine le_trans (card_pair ij).symm.le (card_le_card ?_)
    intro k hk
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_insert.mp hk with e|e
    · subst k
      rw [← hj.2 i ij]
      exact Ne.symm hi.1
    · have kj := mem_singleton.mp e
      subst k
      rw [← hi.2 j ij.symm]
      exact hj.1

theorem unit_path_two (inj : Function.Injective P)
    (step : ∀ i j : Fin (L+1), i.val + 1 = j.val → hamming (P i) (P j) = 1)
    (i j : Fin (L+1)) (h : i.val + 2 = j.val) :
    hamming (P i) (P j) = 2 := by
  let k : Fin (L+1) := ⟨i.val+1,by omega⟩
  exact two_neighbours (step i k rfl) (step k j h) (inj.ne (by omega))

theorem IsThreeSnake.distance_two (p : IsThreeSnake d L P)
    (i j : Fin (L+1)) (h : Nat.dist i.val j.val = 2) : hamming (P i) (P j) = 2 := by
  unfold Nat.dist at h
  rcases le_total i.val j.val with le|le
  · exact unit_path_two p.injective p.step i j (by omega)
  · rw [hamming_comm]
    exact unit_path_two p.injective p.step j i (by omega)

/-- Hartarsky's open path convention, indices 0 through L inclusive. -/
theorem snake_iff :
    IsThreeSnake d L P ↔
    Function.Injective P ∧
    (∀ i j : Fin (L+1), i.val+1 = j.val → hamming (P i) (P j) = 1) ∧
    (∀ i j : Fin (L+1), i.val+3 ≤ j.val → 3 ≤ hamming (P i) (P j)) := by
  constructor
  · intro h
    refine ⟨h.injective,h.step,fun i j hi => ?_⟩
    have b := h.spread i j
    unfold Nat.dist at b
    omega
  · rintro ⟨inj, step, far⟩
    have ordered (i j : Fin (L+1)) (le : i.val ≤ j.val) :
        min 3 (Nat.dist i.val j.val) ≤ hamming (P i) (P j) := by
      rw [Nat.dist_eq_sub_of_le le]
      by_cases close : i.val+1 = j.val
      · rw [step i j close]
        omega
      by_cases two : i.val+2 = j.val
      · rw [unit_path_two inj step i j two]
        omega
      by_cases large : i.val+3 ≤ j.val
      · exact (min_le_left _ _).trans (far i j large)
      omega
    refine ⟨step,fun i j => ?_⟩
    rcases le_total i.val j.val with le|le
    · exact ordered i j le
    · rw [hamming_comm,Nat.dist_comm]
      exact ordered j i le

end Hartarsky
