import Hartarsky.Main

/-!
# A second characterization by local activation times

Assign a natural number to each vertex. Zero marks a seed. For a vertex
with a positive time t, at least r neighbours have earlier times. When
t > 1, fewer than r neighbours have time at most t-2. These two local
conditions force activation at the first possible round.
-/

namespace ActivationTimes
open Finset
open scoped Classical

abbrev Vertex (d : Nat) := Fin d → Bool
variable {d r : Nat}

def Adj (x y : Vertex d) : Prop := ∃! j, x j ≠ y j

noncomputable def previous (f : Vertex d → Nat) (x : Vertex d) (lag : Nat) :=
  univ.filter fun y => Adj x y ∧ f y + lag < f x

def Valid (r : Nat) (f : Vertex d → Nat) : Prop :=
  ∀ x, 0 < f x →
    r ≤ (previous f x 0).card ∧ (1 < f x → (previous f x 1).card < r)

def Peak (r d T : Nat) : Prop :=
  (∀ f : Vertex d → Nat, Valid r f → ∀ x, f x ≤ T) ∧
  (∃ f : Vertex d → Nat, Valid r f ∧ ∃ x, f x = T)

theorem adjacent (x y : Vertex d) :
    Adj x y ↔ y ∈ Hartarsky.neighbours x := by
  rw [Hartarsky.mem_neighbours, Hartarsky.hamming_one]
  constructor
  · rintro ⟨j,h,u⟩
    exact ⟨j,h,fun k hk => by by_contra bad; exact hk (u k bad)⟩
  · rintro ⟨j,h,u⟩
    exact ⟨j,h,fun k hk => by by_contra bad; exact hk (u k bad)⟩

/-- The time labels of any finishing process give a valid assignment. -/
theorem sound {A : Finset (Vertex d)} (p : Hartarsky.Percolates r A) :
    Valid r (Hartarsky.Arrival.birth p) := by
  let f := Hartarsky.Arrival.birth p
  change Valid r f
  have e (x : Vertex d) (t : Nat) : f x ≤ t ↔ x ∈ Hartarsky.state r A t :=
    Hartarsky.Arrival.birth_le p x t
  intro x pos
  constructor
  · have b := Hartarsky.mem_succ.mp ((e x (f x - 1 + 1)).mp (by omega))
    have c := b.resolve_left (fun h => by have := (e _ _).mpr h; omega)
    refine c.trans (card_le_card ?_)
    intro y hy
    obtain ⟨adj, old⟩ := mem_inter.mp hy
    have early := (e _ _).mpr old
    exact mem_filter.mpr ⟨mem_univ _, (adjacent _ _).mpr adj, by omega⟩
  · intro late
    by_contra! enough
    have sub : previous f x 1 ⊆ Hartarsky.neighbours x ∩ Hartarsky.state r A (f x - 2) := by
      intro y hy
      obtain ⟨_,adj,early⟩ := mem_filter.mp hy
      exact mem_inter.mpr ⟨(adjacent _ _).mp adj, (e _ _).mp (by omega)⟩
    have tooSoon := (e x (f x - 2 + 1)).mpr
      (Hartarsky.mem_succ.mpr (Or.inr (enough.trans (card_le_card sub))))
    omega

/-- Conversely, an arbitrary valid assignment is realized at every round
    by seeding precisely its zeros. No percolation assumption is used. -/
theorem realize {f : Vertex d → Nat} (v : Valid r f) :
    ∃ A : Finset (Vertex d), Hartarsky.Percolates r A ∧
      ∀ t x, x ∈ Hartarsky.state r A t ↔ f x ≤ t := by
  let A := univ.filter (fun x => f x = 0)
  have rounds (t : Nat) (x : Vertex d) : x ∈ Hartarsky.state r A t ↔ f x ≤ t := by
    induction t generalizing x with
    | zero => simp [A]
    | succ t ih =>
      rw [Hartarsky.mem_succ, ih]
      constructor
      · rintro (h | h)
        · omega
        · by_contra! late
          have small := (v x (by omega)).2 (by omega)
          apply (not_le_of_gt small)
          refine h.trans (card_le_card ?_)
          intro y hy
          obtain ⟨adj,old⟩ := mem_inter.mp hy
          have early := (ih y).mp old
          exact mem_filter.mpr ⟨mem_univ _, (adjacent _ _).mpr adj, by omega⟩
      · intro h
        by_cases old : f x ≤ t
        · exact Or.inl old
        right
        refine (v x (by omega)).1.trans (card_le_card ?_)
        intro y hy
        obtain ⟨_,adj,early⟩ := mem_filter.mp hy
        exact mem_inter.mpr ⟨(adjacent _ _).mp adj, (ih y).mpr (by omega)⟩
  refine ⟨A, Hartarsky.percolates_of_eventual ?_, rounds⟩
  exact fun y => ⟨f y, (rounds _ _).mpr le_rfl⟩

theorem maximum (r d : Nat) : Peak r d (Hartarsky.M r d) := by
  constructor
  · intro f v x
    obtain ⟨A,p,h⟩ := realize v
    apply le_trans _ (Hartarsky.time_le_M p)
    exact (h _ _).mp (by rw [Hartarsky.time_full_round p]; exact mem_univ _)
  · obtain ⟨A,p,e⟩ := Hartarsky.M_attained r d
    let f := Hartarsky.Arrival.birth p
    refine ⟨f, sound p, ?_⟩
    have nonempty : (univ : Finset (Vertex d)).Nonempty :=
      ⟨fun _ => false, mem_univ _⟩
    obtain ⟨x,_,hx⟩ := Finset.exists_mem_eq_sup _ nonempty f
    refine ⟨x, ?_⟩
    rw [e]
    apply le_antisymm
    · exact (Hartarsky.Arrival.birth_le p x _).mpr
        (by rw [Hartarsky.time_full_round p]; exact mem_univ _)
    · apply Hartarsky.time_le
      apply eq_univ_iff_forall.mpr
      intro y
      apply (Hartarsky.Arrival.birth_le p y _).mp
      rw [← hx]
      exact Finset.le_sup (f := f) (mem_univ _)

theorem unique_maximum (r d T : Nat) : Peak r d T ↔ T = Hartarsky.M r d := by
  constructor
  · rintro ⟨ub,f,hf,x,rfl⟩
    obtain ⟨cap,g,hg,y,hy⟩ := maximum r d
    exact le_antisymm (cap _ hf _) (hy ▸ ub _ hg y)
  · rintro rfl
    exact maximum r d

theorem exact_signature : ∀ (r : Nat), 3 ≤ r →
    ∃ c C : Real, 0 < c ∧ 0 < C ∧
      ∃ N : Nat, 1 ≤ N ∧ ∀ d : Nat, N ≤ d →
        c * ((2 : Real) ^ d / (d : Real)) ≤ (Hartarsky.M r d : Real) ∧
        (Hartarsky.M r d : Real) ≤ C * ((2 : Real) ^ d / (d : Real)) :=
  @Hartarsky.conjecture14

/-- An extremal statement wholly in terms of local times on Boolean vectors. -/
theorem explicit_peak (r d : Nat) (hr : 3 ≤ r) (hd : r + 46 ≤ d) :
    ∃ T : Nat, Peak r d T ∧
      (1 / (2 : Real) ^ (r+38)) * ((2 : Real)^d / (d : Real)) ≤ (T : Real) ∧
      (T : Real) ≤ (2 * (r : Real) + 1) * ((2 : Real)^d / (d : Real)) := by
  refine ⟨_, maximum r d, ?_, ?_⟩
  · have hp : 0 < (d : Real) := Nat.cast_pos.mpr (by omega)
    have hq : 0 < (2 : Real) ^ (r + 38) := by positivity
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hq, div_le_iff₀ hp]
    have h : (2 : Real)^d ≤ (2 : Real)^(r+38) * (d : Real) * (Hartarsky.M r d : Real) := by
      exact_mod_cast Hartarsky.lower r d hr hd
    exact h.trans_eq (by ring)
  · have hp : 0 < (d : Real) := Nat.cast_pos.mpr (by omega)
    rw [← mul_div_assoc, le_div_iff₀ hp]
    have h : (d : Real) * (Hartarsky.M r d : Real) ≤ (2 * (r : Real) + 1) * (2 : Real)^d := by
      exact_mod_cast Hartarsky.upper r d (by omega)
    exact (mul_comm _ _).trans_le h

end ActivationTimes
