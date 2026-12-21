import Hartarsky.Metric

namespace Hartarsky
open Finset

variable {d r s t : ℕ} {A : Finset (Q d)} {x : Q d}

@[simp] theorem state_zero : state r A 0 = A := rfl

theorem mem_succ : x ∈ state r A (t+1) ↔
    x ∈ state r A t ∨ r ≤ (neighbours x ∩ state r A t).card := by
  simp only [state, update, mem_filter, mem_univ, true_and]

theorem state_step (r : ℕ) (A : Finset (Q d)) (t : ℕ) :
    state r A t ⊆ state r A (t+1) :=
  fun _ h => mem_succ.mpr (.inl h)

theorem state_mono (h : s ≤ t) : state r A s ⊆ state r A t := by
  induction t, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ u _ ih => exact ih.trans (state_step r A u)

theorem stationary (h : state r A (s+1) = state r A s) (hst : s ≤ t) :
    state r A t = state r A s := by
  induction t, hst using Nat.le_induction with
  | base => rfl
  | succ u _ ih =>
    rw [state, ih]
    exact h

theorem full_persists (h : state r A s = univ) (hst : s ≤ t) : state r A t = univ :=
  eq_univ_iff_forall.mpr fun x => state_mono hst (by rw [h]; exact mem_univ x)

theorem percolates_full (r d : ℕ) : Percolates r (univ : Finset (Q d)) :=
  ⟨0, rfl⟩

open scoped Classical

theorem time_full_round (h : Percolates r A) : state r A (time r A) = univ := by
  unfold time
  rw [dif_pos h]
  exact Nat.find_spec h

theorem time_le (h : state r A t = univ) : time r A ≤ t := by
  have p : Percolates r A := ⟨t,h⟩
  unfold time
  rw [dif_pos p]
  exact Nat.find_min' p h

theorem full_iff (p : Percolates r A) : state r A t = univ ↔ time r A ≤ t :=
  ⟨time_le, full_persists (time_full_round p)⟩

@[simp] theorem time_full (r d : ℕ) : time r (univ : Finset (Q d)) = 0 :=
  Nat.eq_zero_of_le_zero (time_le rfl)

@[simp] theorem mem_seeds : A ∈ seeds r d ↔ Percolates r A := by
  simp [seeds]

theorem seeds_nonempty (r d : ℕ) : (seeds r d).Nonempty :=
  ⟨_, mem_seeds.mpr (percolates_full r d)⟩

theorem time_le_M (p : Percolates r A) : time r A ≤ M r d :=
  Finset.le_sup (f := time r) (mem_seeds.mpr p)

theorem M_attained (r d : ℕ) :
    ∃ A : Finset (Q d), Percolates r A ∧ M r d = time r A := by
  obtain ⟨A,hA,e⟩ := Finset.exists_mem_eq_sup _ (seeds_nonempty r d) (time r)
  exact ⟨A,mem_seeds.mp hA,e⟩

theorem excluded_fallback (hp : ¬Percolates r A) :
    A ∉ seeds r d ∧ time r A = 0 :=
  ⟨mt mem_seeds.mp hp, dif_neg hp⟩

/-- An abstract graph with threshold three. Its vertices need no ordering. -/
def Tri {V : Type} (E : V → V → Prop) (S : V → Prop) (v : V) : Prop :=
  ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ E v a ∧ E v b ∧ E v c ∧ S a ∧ S b ∧ S c

def reach {V : Type} (E : V → V → Prop) (seed : V → Prop) : ℕ → V → Prop
  | 0 => seed
  | t+1 => fun v => reach E seed t v ∨ Tri E (reach E seed t) v

/-- Missing just x costs exactly one round even at threshold zero. -/
theorem time_erase (x : Q d) (hd : r ≤ d) :
    Percolates r (univ.erase x) ∧ time r (univ.erase x) = 1 := by
  have full : state r (univ.erase x) 1 = univ := by
    apply eq_univ_iff_forall.mpr
    intro y
    rw [mem_succ, state_zero]
    by_cases h : y = x
    · subst y
      have sub : neighbours x ⊆ univ.erase x := by
        intro z hz
        have hz' : z ≠ x := by
          rintro rfl
          exact self_not_neighbour _ hz
        simp [hz']
      right
      rw [inter_eq_left.mpr sub, degree]
      exact hd
    · left
      simp [h]
  have p : Percolates r (univ.erase x) := ⟨1,full⟩
  refine ⟨p, le_antisymm (time_le full) ?_⟩
  have ne : time r (univ.erase x) ≠ 0 := by
    intro e
    have h := time_full_round p
    rw [e, state_zero] at h
    have hx : x ∈ univ.erase x := by rw [h]; exact mem_univ x
    simp at hx
  omega

theorem fresh (p : Percolates r A) (ht : t < time r A) :
    ∃ x, x ∈ state r A (t+1) ∧ x ∉ state r A t := by
  by_contra! h
  have sub : state r A (t+1) ⊆ state r A t := fun x hx => h x hx
  have eq := stationary (Subset.antisymm sub (state_step r A t)) ht.le
  exact (not_le_of_gt ht) (time_le (eq.symm.trans (time_full_round p)))

/-- Finiteness turns pointwise eventual activity into a common finishing round. -/
theorem percolates_of_eventual (h : ∀ y, ∃ n, y ∈ state r A n) : Percolates r A := by
  choose f hf using h
  refine ⟨univ.sup f, eq_univ_iff_forall.mpr fun y => ?_⟩
  exact state_mono (Finset.le_sup (f := f) (mem_univ y)) (hf y)

variable {V : Type}

theorem reach_iff_state (E : V → V → Prop) (seed : V → Prop) (e : V ≃ Q d)
    (he : ∀ x y, E x y ↔ hamming (e x) (e y) = 1) (n : ℕ) (v : V) :
    reach E seed n v ↔ e v ∈ state 3 (univ.filter (fun x => seed (e.symm x))) n := by
  induction n generalizing v with
  | zero => simp [reach]
  | succ n ih =>
    rw [reach, mem_succ]
    dsimp only
    rw [ih]
    apply or_congr_right
    change Tri E (reach E seed n) v ↔ 2 < _
    rw [two_lt_card_iff]
    constructor
    · rintro ⟨a,b,c,ab,ac,bc,va,vb,vc,sa,sb,sc⟩
      exact ⟨e a, e b, e c,
        mem_inter.mpr ⟨mem_neighbours.mpr ((he _ _).mp va), (ih a).mp sa⟩,
        mem_inter.mpr ⟨mem_neighbours.mpr ((he _ _).mp vb), (ih b).mp sb⟩,
        mem_inter.mpr ⟨mem_neighbours.mpr ((he _ _).mp vc), (ih c).mp sc⟩,
        e.injective.ne ab, e.injective.ne ac, e.injective.ne bc⟩
    · rintro ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩
      obtain ⟨a,rfl⟩ := e.surjective a
      obtain ⟨b,rfl⟩ := e.surjective b
      obtain ⟨c,rfl⟩ := e.surjective c
      rw [mem_inter,mem_neighbours] at ha hb hc
      exact ⟨a,b,c,fun h => ab (congrArg e h),fun h => ac (congrArg e h),
        fun h => bc (congrArg e h), (he _ _).mpr ha.1, (he _ _).mpr hb.1, (he _ _).mpr hc.1,
        (ih _).mpr ha.2, (ih _).mpr hb.2, (ih _).mpr hc.2⟩

theorem slow_transfer (E : V → V → Prop) (seed : V → Prop) (e : V ≃ Q d)
    (he : ∀ x y, E x y ↔ hamming (e x) (e y) = 1)
    (late : ∃ v, ¬ reach E seed t v) (all : ∀ v, ∃ n, reach E seed n v) : t < M 3 d := by
  let A := univ.filter fun x => seed (e.symm x)
  have h : ∀ n v, reach E seed n v ↔ e v ∈ state 3 A n :=
    reach_iff_state E seed e he
  have p : Percolates 3 A := by
    apply percolates_of_eventual
    intro x
    obtain ⟨v,rfl⟩ := e.surjective x
    obtain ⟨n,hn⟩ := all v
    exact ⟨n,(h n v).mp hn⟩
  apply lt_of_lt_of_le _ (time_le_M p)
  obtain ⟨v,hv⟩ := late
  exact lt_of_not_ge fun hle => hv ((h t v).mpr (by rw [(full_iff p).mpr hle]; exact mem_univ _))

end Hartarsky
