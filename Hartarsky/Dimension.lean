import Hartarsky.Dynamics
import Mathlib.Algebra.BigOperators.Fin

/-!
# Adding one coordinate

Duplicate the process on both layers, or fill the second layer and
raise the threshold by one. Both transformations preserve every time
of completion.
-/
namespace Hartarsky
open Finset
namespace Layer

variable {d : ℕ} {A : Finset (Q d)} {b c : Bool} {x y : Q d}

def join (b : Bool) (x : Q d) : Q (d+1) := Fin.cons b x

theorem decompose (v : Q (d+1)) : ∃ b x, v = join b x :=
  ⟨v 0, Fin.tail v, (Fin.cons_self_tail v).symm⟩

@[simp] theorem join_eq : join b x = join c y ↔ b = c ∧ x = y := by
  constructor
  · intro h
    have e := congrFun h 0
    have f := congrArg (fun w : Q (d+1) => Fin.tail w) h
    simp only [join, Fin.cons_zero, Fin.tail_cons] at e f
    exact ⟨e,f⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem inj (b : Bool) : Function.Injective (join (d := d) b) :=
  fun _ _ h => (join_eq.mp h).2

theorem distance (b c : Bool) (x y : Q d) :
    hamming (join b x) (join c y) = (if b ≠ c then 1 else 0) + hamming x y := by
  rw [hamming_eq_sum, Fin.sum_univ_succ, hamming_eq_sum x y]
  simp only [join, Fin.cons_zero, Fin.cons_succ]

theorem adjacent : join c y ∈ neighbours (join b x) ↔
    (c = b ∧ y ∈ neighbours x) ∨ (c ≠ b ∧ y = x) := by
  rw [mem_neighbours, distance]
  by_cases h : b = c
  · simp [h]
  · simp [h, Ne.symm h, eq_comm]

theorem in_image : join c y ∈ A.image (join b) ↔ c = b ∧ y ∈ A := by
  rw [mem_image]
  constructor
  · rintro ⟨z,hz,h⟩
    obtain ⟨rfl,rfl⟩ := join_eq.mp h
    exact ⟨rfl,hz⟩
  · rintro ⟨rfl,hy⟩
    exact ⟨_, hy, rfl⟩

def extend (fill : Bool) (A : Finset (Q d)) : Finset (Q (d+1)) :=
  univ.filter fun v => (fill = true ∧ v 0 = true) ∨ Fin.tail v ∈ A

@[simp] theorem in_extend {fill : Bool} :
    join b x ∈ extend fill A ↔ (fill = true ∧ b = true) ∨ x ∈ A := by
  simp [extend,join]

theorem full (fill : Bool) (A : Finset (Q d)) : extend fill A = univ ↔ A = univ := by
  constructor
  · intro h
    apply eq_univ_iff_forall.mpr
    intro x
    have a : join false x ∈ extend fill A := by rw [h]; exact mem_univ _
    simpa using a
  · intro h
    apply eq_univ_iff_forall.mpr
    intro v
    obtain ⟨c,y,rfl⟩ := decompose v
    simp [h]

/-- Exactly one additional active neighbour when the opposite layer is filled. -/
theorem vacant_count (fill b : Bool) (x : Q d) (hx : join b x ∉ extend fill A) :
    (neighbours (join b x) ∩ extend fill A).card =
      (neighbours x ∩ A).card + fill.toNat := by
  let I := (neighbours x ∩ A).image (join b)
  have descr : neighbours (join b x) ∩ extend fill A =
      if fill then insert (join (!b) x) I else I := by
    ext v
    obtain ⟨c,y,rfl⟩ := decompose v
    rw [in_extend] at hx
    cases fill <;> cases b <;> cases c <;>
      simp [I, -mem_neighbours, adjacent, in_image] at hx ⊢ <;> (rintro rfl; exact hx)
  have hnot : join (!b) x ∉ I := by simp [I, in_image]
  have hc : I.card = (neighbours x ∩ A).card := card_image_of_injective _ (inj b)
  rw [descr]
  cases fill <;> simp [card_insert_of_not_mem hnot,hc]

private theorem mem_update {r : ℕ} : x ∈ update r A ↔ x ∈ A ∨ r ≤ (neighbours x ∩ A).card :=
  mem_succ (t := 0)

theorem update_extend (r : ℕ) (fill : Bool) (A : Finset (Q d)) :
    update (r + fill.toNat) (extend fill A) = extend fill (update r A) := by
  ext v
  obtain ⟨b,x,rfl⟩ := decompose v
  rw [mem_update, in_extend (A := update r A), mem_update]
  by_cases h : join b x ∈ extend fill A
  · have := in_extend.mp h
    tauto
  · rw [vacant_count fill b x h, Nat.add_le_add_iff_right, in_extend, or_assoc]

theorem all_rounds (r : ℕ) (fill : Bool) (A : Finset (Q d)) (t : ℕ) :
    state (r + fill.toNat) (extend fill A) t = extend fill (state r A t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [state, ih, state, update_extend]

theorem same_time {r : ℕ} (fill : Bool) (p : Percolates r A) :
    Percolates (r + fill.toNat) (extend fill A) ∧
      time (r + fill.toNat) (extend fill A) = time r A := by
  have eq : ∀ n, state (r + fill.toNat) (extend fill A) n = univ ↔ state r A n = univ :=
    fun n => by rw [all_rounds, full]
  have e := (eq _).mpr (time_full_round p)
  have q : Percolates (r + fill.toNat) (extend fill A) := ⟨_,e⟩
  exact ⟨q,le_antisymm (time_le e) (time_le ((eq _).mp (time_full_round q)))⟩

private theorem raise_one (r d : ℕ) (fill : Bool) :
    M r d ≤ M (r + fill.toNat) (d+1) := by
  obtain ⟨A,hA,e⟩ := M_attained r d
  obtain ⟨p,et⟩ := same_time fill hA
  rw [e,←et]
  exact time_le_M p

end Layer

/-- The two identical layers progress synchronously. -/
theorem duplicate (r d : ℕ) : M r d ≤ M r (d+1) := Layer.raise_one r d false

/-- Each added coordinate supplies a permanently occupied external neighbour. -/
theorem raise_threshold (r d k : ℕ) : M r d ≤ M (r+k) (d+k) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (Layer.raise_one (r+k) (d+k) true)

end Hartarsky
