import Hartarsky.BasisRows
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A guarded family of binary words

All four rows of one digit share one reserved patch. Earlier guard positions
lie outside every later patch. We obtain the two rich symbols by inverting
the finite map from a single input digit to its four pivot bits.
-/

namespace Hartarsky

open Finset

namespace Sparse.Rows

variable {b m : ℕ} (R : Rows b m)

/-- All twelve possible writes are reserved, independently of the symbol. -/
def patch (i : Fin b) : Finset (Fin m) :=
  univ.biUnion fun u => R.support (i,u)

/-- The four pivot bits of a digit. -/
def guard (i : Fin b) : Finset (Fin m) :=
  univ.image fun u => pivot R.fit (i,u)

lemma size (i : Fin b) : (R.patch i).card ≤ 12 := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _ : Fin 4, 3 := sum_le_sum (fun u _ => R.thin (i,u))
    _ ≤ 12 := by simp

lemma stable (i : Fin b) (x y : Input b) (same : ∀ j, j ≠ i → x j = y j)
    (p : Fin m) (out : p ∉ R.patch i) : R.encode x p = R.encode y p := by
  apply congrArg bit
  apply sum_congr rfl
  intro r _
  by_cases e : r.1 = i
  · have away : p ∉ R.support r := by
      intro member
      exact out (mem_biUnion.mpr ⟨r.2,mem_univ _,by rw [← e]; exact member⟩)
    simp [addend, away]
  · simp [addend, same r.1 e]

lemma outside (i j : Fin b) (lt : i.val < j.val) (p : Fin m)
    (hp : p ∈ R.guard i) : p ∉ R.patch j := by
  obtain ⟨u,_,rfl⟩ := mem_image.mp hp
  intro member
  obtain ⟨v,_,hv⟩ := mem_biUnion.mp member
  exact not_le.mpr (pos_lt lt u v) (R.later (j,v) _ hv)

lemma on_guard (i : Fin b) (x y : Input b)
    (same : ∀ j : Fin b, j.val ≤ i.val → x j = y j)
    (p : Fin m) (hp : p ∈ R.guard i) : R.encode x p = R.encode y p := by
  apply congrArg bit
  apply sum_congr rfl
  intro r _
  rcases le_or_gt r.1.val i.val with le|gt
  · simp [addend, same _ le]
  · have away : p ∉ R.support r := fun mem =>
      R.outside i r.1 gt p hp (mem_biUnion.mpr ⟨r.2,mem_univ _,mem⟩)
    simp [addend, away]

lemma blank_word (p : Fin m) : R.encode (fun _ => blank) p = false := by
  have z : R.raw (fun _ => blank) p = 0 := by
    apply sum_eq_zero
    intro r _
    simp [addend, blank, value]
  rw [encode, z]
  decide

lemma zero (i : Fin b) (x : Input b)
    (prior : ∀ j : Fin b, j.val ≤ i.val → x j = blank)
    (p : Fin m) (hp : p ∈ R.guard i) : R.encode x p = false :=
  (R.on_guard i x (fun _ => blank) prior p hp).trans (R.blank_word p)

/-- Turn on just digit i. -/
def single (i : Fin b) (d : Digit) : Input b :=
  fun j => if j = i then d else blank

def diagonal (i : Fin b) (d : Digit) : Digit :=
  fun u => R.encode (single i d) (pivot R.fit (i,u))

lemma diagonal_blank (i : Fin b) : R.diagonal i blank = blank := by
  have e : single i blank = fun _ => blank := by funext j; simp [single]
  funext u
  unfold diagonal
  rw [e]
  exact R.blank_word (pivot R.fit (i,u))

lemma diagonal_inj (i : Fin b) : Function.Injective (R.diagonal i) := by
  intro d e same
  by_contra ne
  have changed : single i d ≠ single i e := by
    intro eq
    apply ne
    simpa [single] using congrFun eq i
  obtain ⟨⟨j,u⟩,diff,move⟩ := R.movement changed
  have ji : j = i := by
    by_contra other
    exact diff (by simp [single,other])
  subst j
  exact move (congrFun same u)

/-- The first three pivot bits are set. The fourth one is available to
distinguish two symbols. -/
def good (i : Fin b) (d : Digit) : Prop :=
  ∀ u : Fin 3, R.diagonal i d u.castSucc = true

lemma rich : Rich R.good := by
  intro i
  have onto := Finite.surjective_of_injective (R.diagonal_inj i)
  obtain ⟨u,hu⟩ := onto (fun _ => true)
  obtain ⟨v,hv⟩ := onto (fun a => decide (a.val < 3))
  refine ⟨u,v,?_,?_,?_,?_,?_⟩
  · intro eq
    rw [eq, R.diagonal_blank] at hu
    exact (by decide : (false : Bool) ≠ true) (congrFun hu 0)
  · intro eq
    rw [eq, R.diagonal_blank] at hv
    exact (by decide : (false : Bool) ≠ true) (congrFun hv 0)
  · intro eq
    rw [eq, hv] at hu
    exact (by decide : (false : Bool) ≠ true) (congrFun hu 3)
  · intro a
    exact congrFun hu a.castSucc
  · intro a
    rw [hv]
    exact decide_eq_true a.isLt

lemma heavy (i : Fin b) (x : Input b)
    (prior : ∀ j : Fin b, j.val < i.val → x j = blank)
    (ready : R.good i (x i)) :
    3 ≤ ((R.guard i).filter fun p => R.encode x p = true).card := by
  have same (j : Fin b) (le : j.val ≤ i.val) : x j = single i (x i) j := by
    by_cases e : j = i
    · simp [single,e]
    · rw [prior j (lt_of_le_of_ne le (fun h => e (Fin.ext h)))]
      simp [single,e]
  have three : (univ : Finset (Fin 3)).card = 3 := by simp
  apply three.ge.trans
  apply card_le_card_of_injOn (fun a : Fin 3 => pivot R.fit (i,a.castSucc)) _
    (by
      intro u _ v _ e
      have pair := pivot_inj R.fit e
      have eq : u.castSucc = v.castSucc := congrArg Prod.snd pair
      have valEq := congrArg Fin.val eq
      exact Fin.ext valEq)
  intro u _
  have mem : pivot R.fit (i,u.castSucc) ∈ R.guard i :=
    mem_image.mpr ⟨u.castSucc,mem_univ _,rfl⟩
  exact mem_filter.mpr ⟨mem,
    (R.on_guard i x (single i (x i)) same _ mem).trans (ready u)⟩

def code : BlockCode b m where
  encode := R.encode
  guard := R.guard
  patch := R.patch
  good := R.good
  rich := R.rich
  distance := R.distance
  size := R.size
  stable := R.stable
  outside := R.outside
  zero := R.zero
  heavy := R.heavy

end Sparse.Rows

/-- Explicit parameters for the sparse-word construction. -/
theorem basis_for (m : ℕ) (hm : 7 ≤ m) :
    ∃ b : ℕ, 1 ≤ b ∧ 2^m ≤ 16 * (m+1) * 16^b ∧ Nonempty (BlockCode b m) := by
  obtain ⟨h,b,fit,room,positive,count⟩ := Sparse.parameters hm
  obtain ⟨t⟩ := Sparse.table_exists (by omega : h ≤ m) room
  obtain ⟨R⟩ := Sparse.rows_exist t fit
  exact ⟨b,positive,count,⟨R.code⟩⟩

/-- Guarded distance-three words in every sufficiently large raw dimension. -/
theorem basis : ∃ A m₀ : ℕ, 1 ≤ A ∧ 1 ≤ m₀ ∧ ∀ m, m₀ ≤ m →
    ∃ b, 1 ≤ b ∧ 2^m ≤ A * (m+1) * 16^b ∧ Nonempty (BlockCode b m) :=
  ⟨16,7,by decide,by decide,basis_for⟩

end Hartarsky
