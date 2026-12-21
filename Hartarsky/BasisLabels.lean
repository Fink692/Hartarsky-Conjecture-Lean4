import Hartarsky.Blocks
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Shortened parity checks by inclusion order

A coordinate label is a nonempty subset of the check positions. We add
coordinates at the front, always choosing a smallest missing label. Any
one-element deletion then has an existing coordinate, as does the removed
singleton. This produces the required triangular triples without fixing a
binary numeral convention.
-/

namespace Hartarsky.Sparse

open Finset

/-- The first m-h labels split as a disjoint union of two later labels. -/
structure Table (h m : ℕ) where
  label : Fin m → Finset (Fin h)
  inj : Function.Injective label
  live : ∀ i, (label i).Nonempty
  unit : ∀ a, ∃ i, label i = {a}
  split : ∀ i : Fin m, i.val + h < m →
    ∃ (p q : Fin m) (a : Fin h), i < p ∧ i < q ∧ a ∈ label i ∧
      label p = {a} ∧ label q = (label i).erase a

variable {h m : ℕ}

private def initial (h : ℕ) : Table h h where
  label a := {a}
  inj := by intro i j eq; simpa using eq
  live a := singleton_nonempty _
  unit a := ⟨a,rfl⟩
  split i hi := by omega

/-- If space remains for one more raw position, a new splittable label exists. -/
private lemma extendible (t : Table h m) (room : m + 1 < 2 ^ h) :
    ∃ (s : Finset (Fin h)) (p q : Fin m) (a : Fin h),
      (∀ i, s ≠ t.label i) ∧ a ∈ s ∧ t.label p = {a} ∧ t.label q = s.erase a := by
  let avail := (univ : Finset (Fin h)).powerset
  let used := insert ∅ (univ.image t.label)
  have sz : used.card ≤ m + 1 := by
    apply (card_insert_le _ _).trans
    exact Nat.add_le_add_right (card_image_le.trans (by simp)) _
  have large : used.card < avail.card := by simpa [avail] using sz.trans_lt room
  have someLeft : (avail \ used).Nonempty := by
    by_contra no
    have sub : avail ⊆ used := by
      intro s hs
      by_contra hu
      exact no ⟨s, mem_sdiff.mpr ⟨hs, hu⟩⟩
    exact not_lt.mpr (card_le_card sub) large
  obtain ⟨s, hs, small⟩ := exists_min_image _ Finset.card someLeft
  have fresh := (mem_sdiff.mp hs).2
  have nonempty : s.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    exact fun eq => fresh (mem_insert.mpr (.inl eq))
  have newLabel : ∀ i, s ≠ t.label i := fun i eq =>
    fresh (mem_insert.mpr (.inr (mem_image.mpr ⟨i,mem_univ _,eq.symm⟩)))
  obtain ⟨a, ha⟩ := nonempty
  obtain ⟨p, hp⟩ := t.unit a
  have known : s.erase a ∈ used := by
    by_contra miss
    have member : s.erase a ∈ avail \ used :=
      mem_sdiff.mpr ⟨mem_powerset.mpr (subset_univ _), miss⟩
    exact not_lt.mpr (small _ member) (card_erase_lt_of_mem ha)
  rcases mem_insert.mp known with empty | old
  · exact (newLabel p ((insert_erase ha).symm.trans (by rw [empty, hp]; rfl))).elim
  obtain ⟨q, _, hq⟩ := mem_image.mp old
  exact ⟨s,p,q,a,newLabel,ha,hp,hq⟩

private lemma extend (t : Table h m) (room : m + 1 < 2 ^ h) :
    Nonempty (Table h (m+1)) := by
  obtain ⟨s,p,q,a,fresh,ha,hp,hq⟩ := extendible t room
  let L : Fin (m+1) → Finset (Fin h) := Fin.cons s t.label
  have z : L 0 = s := Fin.cons_zero _ _
  have step (i : Fin m) : L i.succ = t.label i := Fin.cons_succ _ _ _
  refine ⟨⟨L, ?_, ?_, ?_, ?_⟩⟩
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact fun _ => rfl
    · intro e; rw [z, step] at e; exact (fresh _ e).elim
    · intro e; rw [step, z] at e; exact (fresh _ e.symm).elim
    · intro e; rw [step, step] at e; exact congrArg Fin.succ (t.inj e)
  · intro i
    cases i using Fin.cases with
    | zero => exact ⟨a,z.symm ▸ ha⟩
    | succ i => rw [step]; exact t.live _
  · intro u
    obtain ⟨i,hi⟩ := t.unit u
    exact ⟨i.succ,(step i).trans hi⟩
  · intro i hi
    cases i using Fin.cases with
    | zero =>
      exact ⟨p.succ, q.succ, a, Nat.succ_pos _, Nat.succ_pos _, by rwa [z],
        (step p).trans hp, by rwa [step, z]⟩
    | succ i =>
      change i.val.succ + h < m + 1 at hi
      obtain ⟨u,v,w,hu,hv,hw,h₁,h₂⟩ := t.split i (by omega)
      exact ⟨u.succ,v.succ,w,Fin.succ_lt_succ_iff.mpr hu,
        Fin.succ_lt_succ_iff.mpr hv, by rwa [step],
        (step u).trans h₁, by rwa [step, step]⟩

/-- Any h through m coordinates can be used without rounding to a full cube. -/
lemma table_exists (low : h ≤ m) (room : m < 2 ^ h) : Nonempty (Table h m) := by
  induction m, low using Nat.le_induction with
  | base => exact ⟨initial h⟩
  | succ n _ ih =>
    obtain ⟨t⟩ := ih (by omega)
    exact extend t room

private lemma enough (hm : 7 ≤ m) : m < 2 ^ (m - 4) := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [show n + 1 - 4 = (n - 4).succ by omega, Nat.pow_succ]
    omega

/-- The h check positions and at most three skipped pivots lose only a
factor of sixteen times the raw width in the number of represented inputs. -/
lemma parameters (hm : 7 ≤ m) :
    ∃ h b : ℕ, 4 * b + h ≤ m ∧ m < 2 ^ h ∧ 1 ≤ b ∧
      2 ^ m ≤ 16 * (m + 1) * 16 ^ b := by
  have existsH : ∃ n : ℕ, m < 2 ^ n := ⟨m - 4,enough hm⟩
  let h := Nat.find existsH
  have room : m < 2 ^ h := Nat.find_spec existsH
  have low : h ≤ m - 4 := Nat.find_min' existsH (enough hm)
  have upper : 2 ^ h ≤ 2 * (m+1) := by
    have hn : h ≠ 0 := by
      intro e
      rw [e, Nat.pow_zero] at room
      omega
    have small : ¬ m < 2 ^ (h-1) := Nat.find_min existsH (by change h - 1 < h; omega)
    calc
      2 ^ h = 2 ^ (h-1).succ := congrArg (2 ^ ·) (by omega)
      _ = 2 ^ (h-1) * 2 := Nat.pow_succ _ _
      _ ≤ _ := by omega
  let b := (m-h) / 4
  have rem : m ≤ (3+h) + 4*b := by unfold b; omega
  refine ⟨h,b,by unfold b; omega, room, by unfold b; omega, ?_⟩
  calc
    2 ^ m ≤ 2 ^ ((3+h) + 4*b) := Nat.pow_le_pow_right (by decide) rem
    _ = (2^3 * 2^h) * (2^4)^b := by rw [Nat.pow_add, Nat.pow_add, Nat.pow_mul]
    _ ≤ 16 * (m+1) * 16^b := Nat.mul_le_mul_right _ (by omega)

end Hartarsky.Sparse
