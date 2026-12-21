import Hartarsky.Dynamics
import Mathlib.Data.Fintype.EquivFin

/-!
# Cross-check using subsets and distinct bit flips

The definitions through `greatest` use an arbitrary set of seeds, an injection
of the required number of distinct coordinates and a direct condition on
all earlier rounds. We prove equivalence before importing either bound.
-/

namespace Hartarsky.Paper

abbrev V (d : ℕ) := Fin d → Bool

def toggle {d : ℕ} (x : V d) (j : Fin d) : V d :=
  fun i => if i = j then !(x i) else x i

def active {d : ℕ} (r : ℕ) (S : Set (V d)) : ℕ → V d → Prop
  | 0 => fun x => x ∈ S
  | t + 1 => fun x =>
    active r S t x ∨
      ∃ f : Fin r → Fin d, Function.Injective f ∧ ∀ i, active r S t (toggle x (f i))

def first {d : ℕ} (r : ℕ) (S : Set (V d)) (t : ℕ) : Prop :=
  (∀ x, active r S t x) ∧ (∀ s, s < t → ∃ x, ¬ active r S s x)

def greatest (r d t : ℕ) : Prop :=
  (∃ S : Set (V d), first r S t) ∧ (∀ S : Set (V d), ∀ s, first r S s → s ≤ t)

variable {d r : ℕ}

private theorem flip_count (x : V d) (A : Finset (V d)) :
    (Hartarsky.neighbours x ∩ A).card =
      (Finset.univ.filter fun i : Fin d => toggle x i ∈ A).card := by
  symm
  apply Finset.card_bij (fun i _ => toggle x i)
  · intro i hi
    exact Finset.mem_inter.mpr ⟨Hartarsky.mem_neighbours.mpr (Hartarsky.flip_adj x i),
      (Finset.mem_filter.mp hi).2⟩
  · intro i _ j _ h
    exact Hartarsky.flip_injective x h
  · intro y hy
    obtain ⟨adj, inside⟩ := Finset.mem_inter.mp hy
    obtain ⟨i,h⟩ := Hartarsky.hamming_one.mp (Hartarsky.mem_neighbours.mp adj)
    have e : toggle x i = y := Hartarsky.eq_flip_iff.mpr h
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.symm ▸ inside⟩, e⟩

private theorem enough (u : Finset (Fin d)) :
    r ≤ u.card ↔ ∃ f : Fin r → Fin d, Function.Injective f ∧ ∀ i, f i ∈ u := by
  constructor
  · intro h
    obtain ⟨s, sub, size⟩ := Finset.exists_subset_card_eq h
    let e := (Finset.equivFinOfCardEq size).symm
    exact ⟨fun i => (e i).val, fun _ _ eq => e.injective (Subtype.ext eq),
      fun i => sub (e i).property⟩
  · rintro ⟨f, inj, mem⟩
    have h := Finset.card_le_card_of_injOn (s := Finset.univ) (t := u) f
      (fun i _ => mem i) inj.injOn
    simpa using h

open scoped Classical in
noncomputable def asFinite (S : Set (V d)) : Finset (V d) :=
  Finset.univ.filter fun x => x ∈ S

theorem active_iff (r : ℕ) (S : Set (V d)) (t : ℕ) (x : V d) :
    active r S t x ↔ x ∈ Hartarsky.state r (asFinite S) t := by
  induction t generalizing x with
  | zero => simp [active, asFinite]
  | succ t ih =>
    rw [active, Hartarsky.mem_succ, flip_count, enough]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ih]

theorem first_iff (r : ℕ) (S : Set (V d)) (t : ℕ) :
    first r S t ↔ Hartarsky.Percolates r (asFinite S) ∧ Hartarsky.time r (asFinite S) = t := by
  have full (s : ℕ) : (∀ x, active r S s x) ↔
      Hartarsky.state r (asFinite S) s = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    exact forall_congr' fun x => active_iff r S s x
  constructor
  · rintro ⟨ready, early⟩
    have p : Hartarsky.Percolates r (asFinite S) := ⟨t, (full t).mp ready⟩
    refine ⟨p, le_antisymm (Hartarsky.time_le ((full t).mp ready)) ?_⟩
    by_contra! short
    obtain ⟨x, old⟩ := early _ short
    exact old ((full _).mpr (Hartarsky.time_full_round p) x)
  · rintro ⟨p, rfl⟩
    refine ⟨(full _).mpr (Hartarsky.time_full_round p), ?_⟩
    intro s early
    by_contra! ready
    exact (not_le_of_gt early) (Hartarsky.time_le ((full _).mp ready))

theorem greatest_iff (r d t : ℕ) : greatest r d t ↔ Hartarsky.M r d = t := by
  have h : greatest r d (Hartarsky.M r d) := by
    constructor
    · obtain ⟨A,p,e⟩ := Hartarsky.M_attained r d
      refine ⟨(↑A : Set (V d)), (first_iff _ _ _).2 ?_⟩
      have same : asFinite (↑A : Set (V d)) = A := by ext; simp [asFinite]
      rw [same]
      exact ⟨p,e.symm⟩
    · intro B s h
      obtain ⟨p,rfl⟩ := (first_iff _ _ _).mp h
      exact Hartarsky.time_le_M p
  constructor
  · rintro ⟨⟨B, hb⟩, all⟩
    obtain ⟨⟨A,ha⟩, cap⟩ := h
    exact le_antisymm (all _ _ ha) (cap _ _ hb)
  · rintro rfl
    exact h

/-- Degenerate thresholds check that the quantified seed family is
neither empty nor enlarged by the fallback time. -/
theorem too_high {r d : ℕ} (h : d < r) : greatest r d 0 := by
  have frozen (S : Set (V d)) (t : ℕ) (x : V d) : active r S t x ↔ x ∈ S := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [active]
      constructor
      · rintro (old | ⟨f, inj, _⟩)
        · exact ih.mp old
        · have hr := Fintype.card_le_of_injective f inj
          simp only [Fintype.card_fin] at hr
          exact (not_le_of_gt h hr).elim
      · exact fun hx => Or.inl (ih.mpr hx)
  constructor
  · exact ⟨Set.univ, fun _ => Set.mem_univ _, fun s hs => (Nat.not_lt_zero s hs).elim⟩
  · rintro S t ⟨all, early⟩
    by_contra! pos
    obtain ⟨x, hx⟩ := early 0 pos
    exact hx ((frozen S t x).mp (all x))

theorem nontrivial_iff (r d : ℕ) : 0 < Hartarsky.M r d ↔ r ≤ d := by
  constructor
  · intro h
    by_contra! high
    exact Nat.ne_of_gt h ((greatest_iff _ _ _).mp (too_high high))
  · intro h
    obtain ⟨p, one⟩ := Hartarsky.time_erase (fun _ : Fin d => false) h
    have ht := Hartarsky.time_le_M p
    omega

end Hartarsky.Paper
