import Cue
import Hartarsky.Blocks
import Hartarsky.Metric
import Mathlib.Data.Finset.Sort

/-!
# A common copying permutation for an entire digit

Four sparse rows have union of size at most twelve. We save this
whole union, including positions that happen to stay unchanged.
Thus the copy map depends only on the digit. The extra scratch
space is offset by requiring a single triplicated tag bit.
-/
namespace Hartarsky
namespace Storage
open Finset

abbrev Wire (m : ℕ) := Fin m ⊕ Fin 12

variable {b m : ℕ}

/-- Order the patch by raw coordinate and pair it with the first slots. -/
def slot (s : Finset (Fin m)) (hs : s.card ≤ 12) : Wire m → Wire m
  | .inl i => if h : i ∈ s then
      .inr (Fin.castLE hs ((s.orderIsoOfFin rfl).symm ⟨i,h⟩)) else .inl i
  | .inr j => if h : j.val < s.card then
      .inl ((s.orderIsoOfFin rfl) ⟨j.val,h⟩).val else .inr j

theorem restore (s : Finset (Fin m)) (hs : s.card ≤ 12) :
    Function.Involutive (slot s hs) := by
  rintro (i|j)
  · by_cases h : i ∈ s
    · let a := (s.orderIsoOfFin rfl).symm ⟨i,h⟩
      rw [slot, dif_pos h, slot, dif_pos (show (Fin.castLE hs a).val < s.card from a.isLt)]
      change Sum.inl ((s.orderIsoOfFin rfl) a).val = _
      simp [a]
    · simp [slot,h]
  · by_cases h : j.val < s.card
    · let a := s.orderIsoOfFin rfl ⟨j.val,h⟩
      rw [slot, dif_pos h, slot, dif_pos a.property]
      change Sum.inr (Fin.castLE hs ((s.orderIsoOfFin rfl).symm a)) = _
      simp [a]
    · simp [slot,h]

def data (w : Q m) : Wire m → Bool := Sum.elim w (fun _ => false)

def scratch : Wire m → Bool := Sum.elim (fun _ => false) (fun _ => true)

def changing (s : Finset (Fin m)) : Wire m → Bool :=
  Sum.elim (fun i => decide (i ∈ s)) (fun _ => false)

def step (B : BlockCode b m) (x y : Input b) (i : Fin b) (jump : Jump B.good x y i) :
    Cue.Step (Wire m) where
  src := data (B.encode x)
  dst := data (B.encode y)
  saved z := data (B.encode x) (slot (B.patch i) (B.size i) z)
  area := scratch
  patch := changing (B.patch i)
  slot := slot (B.patch i) (B.size i)
  inj := (restore _ _).injective
  zero := by
    rintro (p|p) h
    · contradiction
    · exact ⟨rfl,rfl⟩
  stable := by
    rintro (p|p) h
    · exact B.stable i x y jump.1 p (by simpa [changing] using h)
    · rfl
  keep := by
    rintro (p|p) ha hp
    · have out : p ∉ B.patch i := by simpa [changing] using hp
      simp [slot,out]
    · contradiction
  copy := by
    rintro (p|p) h
    · have inside : p ∈ B.patch i := by simpa [changing] using h
      refine ⟨by simp [slot,inside,scratch], ?_⟩
      exact congrArg (data (B.encode x)) (restore _ _ _)
    · contradiction

theorem data_distance (x y : Q m) :
    (Cue.differs (data x) (data y)).card = hamming x y := by
  change hamming (data x) (data y) = _
  rw [hamming_sum]
  simp [data]

end Storage
end Hartarsky
