import Hartarsky.Dynamics
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Direct incidence bound

One representative at each strictly positive arrival time. Its d edges
are counted in two directions, separating incidences within one round
from incidences whose later endpoint had to wait for a second round.
-/
namespace Hartarsky
open Finset
open scoped Classical

namespace Arrival
variable {r d : ℕ} {A : Finset (Q d)}

private theorem eventually (p : Percolates r A) (x : Q d) :
    ∃ t, x ∈ state r A t :=
  ⟨time r A, by rw [time_full_round p]; exact mem_univ _⟩

noncomputable def birth (p : Percolates r A) (x : Q d) : ℕ :=
  Nat.find (eventually p x)

theorem birth_le (p : Percolates r A) (x : Q d) (t : ℕ) :
    birth p x ≤ t ↔ x ∈ state r A t := by
  constructor
  · intro h
    exact state_mono h (Nat.find_spec (eventually p x))
  · exact Nat.find_min' (eventually p x)

theorem representatives (p : Percolates r A) :
    ∃ v : Fin (time r A) → Q d, Function.Injective v ∧ ∀ i, birth p (v i) = i.val + 1 := by
  have any : ∀ i : Fin (time r A), ∃ x, birth p x = i.val + 1 := by
    intro i
    obtain ⟨x,hx,hn⟩ := fresh p i.isLt
    have a := (birth_le p x _).mpr hx
    have b := mt (birth_le p x i.val).mp hn
    exact ⟨x, by omega⟩
  choose v hv using any
  refine ⟨v,?_,hv⟩
  intro i j he
  have b := congrArg (birth p) he
  rw [hv,hv] at b
  exact Fin.ext (by omega)

noncomputable def early (p : Percolates r A) (x : Q d) : Finset (Q d) :=
  (neighbours x).filter (fun y => birth p y + 2 ≤ birth p x)

/-- Two rounds before x arrives strictly fewer than r neighbours are active.
For arrivals 0 or 1 the incidence set is empty. -/
theorem early_bound (p : Percolates r A) (x : Q d) :
    (early p x).card ≤ r - 1 := by
  by_cases hx : birth p x < 2
  · have empty : early p x = ∅ := by
      refine filter_eq_empty_iff.mpr ?_
      intro y _
      omega
    simp [empty]
  · have sub : early p x ⊆ neighbours x ∩ state r A (birth p x - 2) := by
      intro y hy
      obtain ⟨a,b⟩ := mem_filter.mp hy
      exact mem_inter.mpr ⟨a,(birth_le p y _).mp (by omega)⟩
    have lt : (early p x).card < r := by
      by_contra! hr
      have hz : x ∈ state r A (birth p x - 2 + 1) :=
        mem_succ.mpr (.inr (hr.trans (card_le_card sub)))
      have := (birth_le p x _).mpr hz
      omega
    omega

variable {T : ℕ}

/-- After discarding early neighbours of each representative, a fixed x
can be adjacent to at most three nearby representatives and at most r−1
that are early for x. -/
theorem column_bound (p : Percolates r A) (v : Fin T → Q d) (hv : Function.Injective v)
    (ht : ∀ i, birth p (v i) = i.val + 1) (x : Q d) :
    (univ.filter (fun i => x ∈ neighbours (v i) ∧ birth p (v i) ≤ birth p x + 1)).card ≤
      (r - 1) + 3 := by
  let F := univ.filter (fun i => v i ∈ early p x)
  let N := univ.filter (fun i : Fin T => birth p x ≤ i.val + 2 ∧ i.val ≤ birth p x)
  have hf : F.card ≤ r - 1 := by
    refine le_trans ?_ (early_bound p x)
    exact card_le_card_of_injOn v (fun _ h => (mem_filter.mp h).2) hv.injOn
  have hn : N.card ≤ 3 := by
    refine le_trans ?_ (card_range 3).le
    apply card_le_card_of_injOn (fun i : Fin T => i.val + 2 - birth p x)
    · intro i hi
      have := (mem_filter.mp hi).2
      apply mem_range.mpr
      omega
    · intro i hi j hj h
      dsimp only at h
      have a := (mem_filter.mp hi).2
      have b := (mem_filter.mp hj).2
      exact Fin.ext (by omega)
  refine le_trans (card_le_card ?_) ((card_union_le F N).trans (Nat.add_le_add hf hn))
  intro i hi
  obtain ⟨adj, t⟩ := (mem_filter.mp hi).2
  rw [ht] at t
  apply mem_union.mpr
  by_cases e : i.val + 1 + 2 ≤ birth p x
  · left
    refine mem_filter.mpr ⟨mem_univ i, mem_filter.mpr ⟨?_, ?_⟩⟩
    · rw [mem_neighbours, hamming_comm]
      exact mem_neighbours.mp adj
    · rwa [ht]
  · right
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩

/-- The first term is charged to the later representative and the second
to the neighbour. We never need to divide by the dimension. -/
theorem count (p : Percolates r A) :
    d * time r A ≤ time r A * (r - 1) + 2^d * (r - 1 + 3) := by
  obtain ⟨v,hv,ht⟩ := representatives p
  let R := fun i x => x ∈ neighbours (v i) ∧ birth p (v i) ≤ birth p x + 1
  have row : ∀ i, d ≤ (r - 1) + (univ.filter (R i)).card := by
    intro i
    have sub : neighbours (v i) ⊆ early p (v i) ∪ univ.filter (R i) := by
      intro x hx
      apply mem_union.mpr
      by_cases h : birth p x + 2 ≤ birth p (v i)
      · left
        exact mem_filter.mpr ⟨hx,h⟩
      · right
        exact mem_filter.mpr ⟨mem_univ _,hx,by omega⟩
    exact (degree (v i)).symm.le.trans ((card_le_card sub).trans
      ((card_union_le _ _).trans (Nat.add_le_add (early_bound p _) le_rfl)))
  have col : ∑ i, (univ.filter (R i)).card ≤ 2^d * (r - 1 + 3) := by
    simp only [Finset.card_filter]
    rw [sum_comm]
    calc
      _ ≤ ∑ _x : Q d, (r - 1 + 3) := by
        apply sum_le_sum
        intro x _
        rw [← Finset.card_filter (fun i => R i x)]
        exact column_bound p v hv ht x
      _ = _ := by simp [card_cube]
  have all := Finset.sum_le_sum (s := (univ : Finset (Fin (time r A)))) (fun i _ => row i)
  rw [Finset.sum_add_distrib] at all
  simp at all
  rw [Nat.mul_comm d]
  exact all.trans (Nat.add_le_add_left col _)

theorem time_bound (hr : 1 ≤ r) (p : Percolates r A) :
    d * time r A ≤ (2*r+1) * 2^d := by
  obtain ⟨v,hv,_⟩ := representatives p
  have cap : time r A ≤ 2^d := by
    simpa only [Fintype.card_fin, card_cube] using Fintype.card_le_of_injective v hv
  calc
    _ ≤ _ := count p
    _ ≤ 2^d * (r-1) + 2^d * (r-1+3) := Nat.add_le_add_right (Nat.mul_le_mul_right _ cap) _
    _ = _ := by
      rw [← Nat.mul_add, Nat.mul_comm (2^d)]
      congr 1
      omega

end Arrival

/-- A uniform upper bound, including zero-dimensional cubes. -/
theorem upper (r d : ℕ) (hr : 1 ≤ r) : d * M r d ≤ (2*r+1) * 2^d := by
  obtain ⟨A,p,e⟩ := M_attained r d
  rw [e]
  exact Arrival.time_bound hr p

end Hartarsky
