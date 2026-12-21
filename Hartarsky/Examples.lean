import Hartarsky

/- Sanity checks after importing the library. These statements also
test that the updates are simultaneous and completion time is minimal. -/
namespace Consumer
open Hartarsky Finset

theorem conjecture14 (r : ℕ) (hr : 3 ≤ r) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
        c * ((2 : ℝ) ^ d / (d : ℝ)) ≤ (M r d : ℝ) ∧
        (M r d : ℝ) ≤ C * ((2 : ℝ) ^ d / (d : ℝ)) :=
  Hartarsky.conjecture14 r hr

theorem threshold_zero (d : ℕ) : M 0 d = 1 := by
  obtain ⟨A, _, e⟩ := M_attained 0 d
  obtain ⟨p, t⟩ := time_erase (r := 0) (fun _ : Fin d => false) (Nat.zero_le _)
  apply le_antisymm
  · rw [e]
    exact time_le (eq_univ_iff_forall.mpr fun _ => mem_succ.mpr (.inr (Nat.zero_le _)))
  · exact t ▸ time_le_M p

private theorem keeps_hole {d : ℕ} {A : Finset (Q d)} {x y : Q d}
    (hx : x ∉ A) (hy : y ∉ A) (adj : hamming x y = 1) :
    x ∉ update d A := by
  intro h
  obtain old | enough := (mem_filter.mp h).2
  · exact hx old
  · have eq : neighbours x ∩ A = neighbours x := by
      apply eq_of_subset_of_card_le inter_subset_left
      rwa [degree]
    have hy' : y ∈ neighbours x ∩ A := eq.symm ▸ mem_neighbours.mpr adj
    exact hy (mem_inter.mp hy').2

theorem threshold_degree (d : ℕ) : M d d = 1 := by
  obtain ⟨A,p,e⟩ := M_attained d d
  obtain ⟨p', t⟩ := time_erase (r := d) (fun _ : Fin d => false) le_rfl
  apply le_antisymm
  · rw [e]
    apply time_le
    refine eq_univ_iff_forall.mpr fun x => ?_
    rw [mem_succ, state_zero]
    by_cases hx : x ∈ A
    · exact Or.inl hx
    right
    have sub : neighbours x ⊆ A := by
      intro y hy
      by_contra hy'
      have adj := mem_neighbours.mp hy
      have holes (s : ℕ) : x ∉ state d A s ∧ y ∉ state d A s := by
        induction s with
        | zero => exact ⟨hx,hy'⟩
        | succ s ih =>
          exact ⟨keeps_hole ih.1 ih.2 adj,
            keeps_hole ih.2 ih.1 ((hamming_comm y x).trans adj)⟩
      obtain ⟨s,all⟩ := p
      exact (holes s).1 (by rw [all]; exact mem_univ x)
    rw [inter_eq_left.mpr sub, degree]
  · exact t ▸ time_le_M p'

/-- A path of three vacant sites leaves the central site vacant after
one synchronous update. All three sites are active by round two. -/
def testSeed : Finset (Q 4) :=
  univ \ {![false,false,false,false], ![true,false,false,false], ![true,true,false,false]}

set_option maxHeartbeats 3000000 in
theorem two_rounds : state 3 testSeed 1 ≠ univ ∧ state 3 testSeed 2 = univ := by
  decide +kernel

theorem takes_two : time 3 testSeed = 2 := by
  obtain ⟨early,done⟩ := two_rounds
  have h := time_le done
  have low : ¬time 3 testSeed ≤ 1 := fun h => early ((full_iff ⟨2,done⟩).mpr h)
  omega

end Consumer
