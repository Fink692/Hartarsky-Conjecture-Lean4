import Hartarsky.BasisLabels
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Prod

/-!
# Sparse rows and parity

The two-element additive group records bits. Every check position belongs
to zero or two of the three labels in a row. Thus the total contribution
of each row to each check is zero.
-/

namespace Hartarsky.Sparse

open Finset

variable {b h m : ℕ}

abbrev Place (b : ℕ) := Fin b × Fin 4

def pos (r : Place b) : ℕ := 4 * r.1.val + r.2.val

lemma pos_inj : Function.Injective (@pos b) := by
  intro a c e
  unfold pos at e
  apply Prod.ext <;> apply Fin.ext <;> omega

lemma pos_lt {i j : Fin b} (ij : i.val < j.val) (u v : Fin 4) :
    pos (i,u) < pos (j,v) := by
  change 4 * i.val + u.val < 4 * j.val + v.val
  omega

def pivot (fit : 4*b + h ≤ m) (r : Place b) : Fin m :=
  ⟨pos r, by unfold pos; omega⟩

lemma pivot_inj (fit : 4*b + h ≤ m) : Function.Injective (pivot fit) := by
  intro i j e
  exact pos_inj (congrArg Fin.val e)

private lemma twice (v : Fin 2) : v + v = 0 := by revert v; decide

lemma Table.triple (t : Table h m) (i : Fin m) (hi : i.val + h < m) :
    ∃ s : Finset (Fin m), i ∈ s ∧ s.card ≤ 3 ∧
      (∀ j ∈ s, i.val ≤ j.val) ∧
      ∀ (a : Fin h) (v : Fin 2), (∑ j ∈ s, if a ∈ t.label j then v else 0) = 0 := by
  obtain ⟨p,q,u,ip,iq,hu,hp,hq⟩ := t.split i hi
  have pq : p ≠ q := by
    intro eq
    have hmem : u ∈ t.label p := hp.symm ▸ mem_singleton_self _
    rw [eq,hq] at hmem
    exact (mem_erase.mp hmem).1 rfl
  refine ⟨{i,p,q}, by simp, card_le_three, ?_, ?_⟩
  · intro j hj
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl|rfl|rfl
    · exact le_rfl
    · exact ip.le
    · exact iq.le
  · intro a v
    rw [sum_insert (by simp [ip.ne, iq.ne]), sum_insert (by simp [pq]),
      sum_singleton, hp, hq]
    by_cases eq : a = u
    · subst a; simp [hu, twice]
    · by_cases ha : a ∈ t.label i <;> simp [eq, ha, twice]

/-- A digit has four pivots. No support meets a smaller pivot. -/
structure Rows (b m : ℕ) where
  h : ℕ
  table : Table h m
  fit : 4*b + h ≤ m
  support : Place b → Finset (Fin m)
  owns : ∀ r, pivot fit r ∈ support r
  thin : ∀ r, (support r).card ≤ 3
  later : ∀ r, ∀ j ∈ support r, pos r ≤ j.val
  even : ∀ r (a : Fin h) (v : Fin 2),
    (∑ j ∈ support r, if a ∈ table.label j then v else 0) = 0

lemma rows_exist (t : Table h m) (fit : 4*b + h ≤ m) : Nonempty (Rows b m) := by
  have rows := fun (r : Place b) => t.triple (pivot fit r)
    (by change pos r + h < m; unfold pos; omega)
  exact ⟨⟨h,t,fit,fun r => (rows r).choose,
    fun r => (rows r).choose_spec.1,
    fun r => (rows r).choose_spec.2.1,
    fun r => (rows r).choose_spec.2.2.1,
    fun r => (rows r).choose_spec.2.2.2⟩⟩

def value (z : Bool) : Fin 2 := if z then 1 else 0

def bit (z : Fin 2) : Bool := decide (z = 1)

lemma bit_inj : Function.Injective bit := by
  intro x y
  revert x y
  decide

lemma value_inj : Function.Injective value := by
  intro x y
  revert x y
  decide

/-- Equal totals with a single possibly unequal entry force that entry equal. -/
lemma isolate {ι : Type} [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∈ s)
    {f g : ι → Fin 2} (totals : ∑ j ∈ s, f j = ∑ j ∈ s, g j)
    (other : ∀ j ∈ s, j ≠ i → f j = g j) : f i = g i := by
  have rest : ∑ j ∈ s.erase i, f j = ∑ j ∈ s.erase i, g j := by
    apply sum_congr rfl
    intro j hj
    exact other j (mem_erase.mp hj).2 (mem_erase.mp hj).1
  rw [← add_sum_erase s f hi, ← add_sum_erase s g hi, rest] at totals
  exact add_right_cancel totals

namespace Rows

variable (R : Rows b m)

def addend (x : Input b) (j : Fin m) (r : Place b) : Fin 2 :=
  if j ∈ R.support r then value (x r.1 r.2) else 0

def raw (x : Input b) (j : Fin m) : Fin 2 :=
  ∑ r, R.addend x j r

def encode (x : Input b) : Q m := fun j => bit (R.raw x j)

def checks (a : Fin R.h) : Finset (Fin m) :=
  univ.filter fun j => a ∈ R.table.label j

lemma parity (x : Input b) (a : Fin R.h) :
    ∑ j ∈ R.checks a, R.raw x j = 0 := by
  unfold raw
  rw [sum_comm]
  apply sum_eq_zero
  intro r _
  unfold checks addend
  rw [sum_filter]
  calc
    _ = ∑ j : Fin m, if j ∈ R.support r then
          (if a ∈ R.table.label j then value (x r.1 r.2) else 0) else 0 := by
        apply sum_congr rfl
        intro j _
        by_cases hj : j ∈ R.support r <;> simp [hj]
    _ = 0 := by
        rw [← sum_filter, show (univ.filter fun j => j ∈ R.support r) = R.support r by
          ext j; simp]
        exact R.even _ _ _

/-- The earliest changed input bit changes its pivot. -/
lemma movement {x y : Input b} (ne : x ≠ y) :
    ∃ r : Place b, x r.1 ≠ y r.1 ∧
      R.encode x (pivot R.fit r) ≠ R.encode y (pivot R.fit r) := by
  let D := univ.filter fun r : Place b => x r.1 r.2 ≠ y r.1 r.2
  have live : D.Nonempty := by
    by_contra missing
    apply ne
    funext i u
    by_contra diff
    exact missing ⟨(i,u),mem_filter.mpr ⟨mem_univ _,diff⟩⟩
  obtain ⟨r, hr, first⟩ := exists_min_image D pos live
  have diff := (mem_filter.mp hr).2
  refine ⟨r, fun e => diff (congrFun e r.2), ?_⟩
  intro same
  have sums : R.raw x (pivot R.fit r) = R.raw y (pivot R.fit r) := bit_inj same
  unfold raw at sums
  have equal : R.addend x (pivot R.fit r) r = R.addend y (pivot R.fit r) r := by
    apply isolate (mem_univ r) sums
    intro u _ ur
    by_cases hu : pivot R.fit r ∈ R.support u
    · have eu : x u.1 u.2 = y u.1 u.2 := by
        by_contra du
        have lower := first u (mem_filter.mpr ⟨mem_univ _,du⟩)
        have upper : pos u ≤ pos r := R.later u _ hu
        exact ur (pos_inj (le_antisymm upper lower))
      simp [addend, eu]
    · simp [addend, hu]
  simp only [addend, if_pos (R.owns r)] at equal
  exact diff (value_inj equal)

/-- A check meeting one disagreement must meet another. -/
lemma companion {x y : Input b} {i : Fin m} (ne : R.encode x i ≠ R.encode y i)
    {a : Fin R.h} (ha : a ∈ R.table.label i) :
    ∃ j, j ≠ i ∧ R.encode x j ≠ R.encode y j ∧ a ∈ R.table.label j := by
  by_contra none
  have hi : i ∈ R.checks a := mem_filter.mpr ⟨mem_univ _,ha⟩
  apply ne
  apply congrArg bit
  apply isolate hi ((R.parity x a).trans (R.parity y a).symm)
  intro j hj ji
  apply bit_inj
  by_contra diff
  exact none ⟨j,ji,diff,(mem_filter.mp hj).2⟩

/-- A singleton disagreement violates a nonempty check, and for two
disagreements every check would force the two coordinate labels equal. -/
lemma distance (x y : Input b) (ne : x ≠ y) :
    3 ≤ hamming (R.encode x) (R.encode y) := by
  obtain ⟨r, _, diff⟩ := R.movement ne
  let i := pivot R.fit r
  let D := univ.filter fun j => R.encode x j ≠ R.encode y j
  change 3 ≤ D.card
  obtain ⟨a, ha⟩ := R.table.live i
  obtain ⟨j,ji,dj,_⟩ := R.companion diff ha
  have hi : i ∈ D := mem_filter.mpr ⟨mem_univ _, diff⟩
  have hj : j ∈ D := mem_filter.mpr ⟨mem_univ _, dj⟩
  by_contra low
  have sub : ∀ u v, u ≠ v → u ∈ D → v ∈ D → R.table.label u ⊆ R.table.label v := by
    intro u v uv hu hv t ht
    have pair : ({u,v} : Finset (Fin m)) = D := by
      apply eq_of_subset_of_card_le
      · intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl|rfl
        · exact hu
        · exact hv
      · rw [card_pair uv]; omega
    obtain ⟨w,wu,dw,hw⟩ := R.companion (mem_filter.mp hu).2 ht
    have hwD : w ∈ D := mem_filter.mpr ⟨mem_univ _,dw⟩
    rw [← pair, mem_insert, mem_singleton] at hwD
    exact (hwD.resolve_left wu) ▸ hw
  exact ji (R.table.inj (Subset.antisymm (sub j i ji hj hi) (sub i j ji.symm hi hj)))

end Rows

end Hartarsky.Sparse
