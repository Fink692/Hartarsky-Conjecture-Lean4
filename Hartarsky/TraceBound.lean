import Hartarsky.Upper
import Hartarsky.SnakeMetric

/-!
# A sharper bound from a path of successive activations

Follow one last vertex backwards, always choosing a neighbour that
became active in the immediately preceding round. Representatives one
step apart have disjoint neighbourhoods. Representatives two steps
apart share at most two neighbours. Deleting just those repeated
incidences leaves at most one near-time incidence in each column.
-/

namespace Hartarsky
open Finset
open scoped Classical

variable {d r : ℕ} {A : Finset (Q d)}

/-- A coordinate on which the centres disagree determines a set of two
possible common neighbours. This includes the case of distance above two. -/
theorem common_neighbours_bound {x y : Q d} (ne : x ≠ y) :
    (neighbours x ∩ neighbours y).card ≤ 2 := by
  obtain ⟨k,hk⟩ : ∃ k, x k ≠ y k := by
    by_contra! h
    exact ne (funext h)
  have flip_at : ∀ u z : Q d, z ∈ neighbours u → u k ≠ z k → z = flip u k := by
    intro u z hz diff
    obtain ⟨i,hi⟩ := hamming_one.mp (mem_neighbours.mp hz)
    have ki : k = i := by
      by_contra hn
      exact diff (hi.2 k hn)
    rw [ki]
    exact (eq_flip_iff.mpr hi).symm
  have sub : neighbours x ∩ neighbours y ⊆ {flip x k, flip y k} := by
    intro z hz
    obtain ⟨hx,hy⟩ := mem_inter.mp hz
    by_cases h : x k = z k
    · have h' : y k ≠ z k := fun e => hk (h.trans e.symm)
      exact mem_insert.mpr (.inr (mem_singleton.mpr (flip_at y z hy h')))
    · exact mem_insert.mpr (.inl (flip_at x z hx h))
  exact (card_le_card sub).trans (by
    by_cases h : flip x k = flip y k
    · simp [h]
    · exact (card_pair h).le)

namespace Arrival

/-- Since there were fewer than r active neighbours two rounds ago,
some neighbour of a new vertex must have joined in the last round. -/
private theorem predecessor (p : Percolates r A) (hr : 1 ≤ r)
    {t : ℕ} {x : Q d} (hx : birth p x = t + 2) :
    ∃ y, birth p y = t + 1 ∧ hamming y x = 1 := by
  have yes : x ∈ state r A (t+1+1) := (birth_le p x _).mp hx.le
  have no : x ∉ state r A (t+1) := fun h => by
    have := (birth_le p x _).mpr h
    omega
  have many := (mem_succ.mp yes).resolve_left no
  by_contra! absent
  have sub : neighbours x ∩ state r A (t+1) ⊆ early p x := by
    intro y hy
    obtain ⟨adj,mem⟩ := mem_inter.mp hy
    have le := (birth_le p y _).mpr mem
    have ne : birth p y ≠ t + 1 := by
      intro h
      apply absent y h
      rw [hamming_comm]
      exact mem_neighbours.mp adj
    exact mem_filter.mpr ⟨adj, by omega⟩
  have := many.trans ((card_le_card sub).trans (early_bound p x))
  omega

/-- A path realizing every positive activation time up to a prescribed endpoint. -/
private theorem path_to (p : Percolates r A) (hr : 1 ≤ r) (t : ℕ) (x : Q d)
    (hx : birth p x = t + 1) :
    ∃ f : ℕ → Q d, f t = x ∧ (∀ i, i ≤ t → birth p (f i) = i + 1) ∧
      ∀ i, i < t → hamming (f i) (f (i+1)) = 1 := by
  induction t generalizing x with
  | zero =>
    refine ⟨fun _ => x, rfl, ?_, ?_⟩
    · intro i hi
      rw [Nat.eq_zero_of_le_zero hi]
      exact hx
    · intro i hi
      omega
  | succ t ih =>
    obtain ⟨y,hy,adj⟩ := predecessor p hr hx
    obtain ⟨f,fy,times,steps⟩ := ih y hy
    refine ⟨fun i => if i ≤ t then f i else x, by simp, ?_, ?_⟩
    · intro i hi
      by_cases h : i ≤ t
      · simpa only [if_pos h] using times i h
      · simp only [if_neg h, hx]
        omega
    · intro i hi
      by_cases h : i < t
      · have next : i+1 ≤ t := h
        simp only [if_pos (Nat.le_of_lt h), if_pos next]
        exact steps i h
      · have it : i = t := by omega
        subst i
        simpa [fy] using adj

/-- Choose one representative per positive round so that consecutive
representatives are adjacent, even if many sites joined in one round. -/
theorem trace (p : Percolates r A) (hr : 1 ≤ r) :
    ∃ v : Fin (time r A) → Q d,
      (∀ i, birth p (v i) = i.val + 1) ∧
      ∀ i j, i.val + 1 = j.val → hamming (v i) (v j) = 1 := by
  obtain ⟨w,_,hw⟩ := representatives p
  by_cases h : time r A = 0
  · refine ⟨w,hw,?_⟩
    intro i
    have := i.isLt
    omega
  let last : Fin (time r A) := ⟨time r A - 1,by omega⟩
  obtain ⟨f,_,times,steps⟩ := path_to p hr _ _ (hw last)
  refine ⟨fun i => f i.val, ?_, ?_⟩
  · intro i
    apply times
    dsimp [last]
    omega
  · intro i j next
    change hamming (f i.val) (f j.val) = 1
    rw [← next]
    apply steps
    dsimp [last]
    omega

variable {T : ℕ}

/-- Omit the common neighbours of a representative and the one two steps earlier. -/
private def repeated (v : Fin T → Q d) (i : Fin T) : Finset (Q d) :=
  (neighbours (v i)).filter fun x =>
    ∃ j : Fin T, j.val + 2 = i.val ∧ x ∈ neighbours (v j)

private theorem repeated_bound (v : Fin T → Q d) (hv : Function.Injective v) (i : Fin T) :
    (repeated v i).card ≤ 2 := by
  by_cases present : ∃ j : Fin T, j.val + 2 = i.val
  · obtain ⟨j,hj⟩ := present
    have diff : v i ≠ v j := fun e => by
      have eq := congrArg Fin.val (hv e)
      omega
    refine le_trans (card_le_card ?_) (common_neighbours_bound diff)
    intro x hx
    obtain ⟨adj,k,hk,other⟩ := mem_filter.mp hx
    have kj : k = j := Fin.ext (by omega)
    exact mem_inter.mpr ⟨adj, kj ▸ other⟩
  · have empty : repeated v i = ∅ := by
      apply filter_eq_empty_iff.mpr
      rintro x _ ⟨j,hj,_⟩
      exact present ⟨j,hj⟩
    simp [empty]

private def kept (p : Percolates r A) (v : Fin T → Q d) (i : Fin T) (x : Q d) : Prop :=
  x ∈ neighbours (v i) ∧ birth p (v i) ≤ birth p x + 1 ∧ x ∉ repeated v i

/-- If x survives in two columns of the transposed incidence array,
the corresponding representatives are more than two rounds apart. -/
private theorem kept_gap (p : Percolates r A) (v : Fin T → Q d) (hv : Function.Injective v)
    (step : ∀ i j : Fin T, i.val + 1 = j.val → hamming (v i) (v j) = 1)
    {i j : Fin T} {x : Q d} (hi : kept p v i x) (hj : kept p v j x) (lt : i.val < j.val) :
    i.val + 2 < j.val := by
  have apart : i.val + 1 ≠ j.val := by
    intro succ
    have ne : v i ≠ v j := fun e => by
      have eq := congrArg Fin.val (hv e)
      omega
    have rev : hamming x (v j) = 1 := by
      rw [hamming_comm]
      exact mem_neighbours.mp hj.1
    have two := two_neighbours (mem_neighbours.mp hi.1) rev ne
    rw [step i j succ] at two
    omega
  have skip : i.val + 2 ≠ j.val := by
    intro gap
    exact hj.2.2 (mem_filter.mpr ⟨hj.1, i, gap, hi.1⟩)
  omega

/-- After the local deletions there are at most r−1 much earlier
representatives at a fixed neighbour, and at most one close in time. -/
private theorem kept_column (p : Percolates r A) (hr : 1 ≤ r)
    (v : Fin T → Q d) (hv : Function.Injective v)
    (ht : ∀ i, birth p (v i) = i.val + 1)
    (step : ∀ i j : Fin T, i.val + 1 = j.val → hamming (v i) (v j) = 1) (x : Q d) :
    (univ.filter (fun i => kept p v i x)).card ≤ r := by
  let F := univ.filter fun i => v i ∈ early p x
  let N := univ.filter fun i => kept p v i x ∧ birth p x ≤ birth p (v i) + 1
  have far : F.card ≤ r - 1 := by
    refine le_trans ?_ (early_bound p x)
    exact card_le_card_of_injOn v (fun _ h => (mem_filter.mp h).2) hv.injOn
  have near : N.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨a,b⟩ := (mem_filter.mp hi).2
    obtain ⟨c,e⟩ := (mem_filter.mp hj).2
    have ai := a.2.1
    have cj := c.2.1
    rw [ht] at ai b cj e
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with h|h|h
    · have := kept_gap p v hv step a c h
      omega
    · exact h
    · have := kept_gap p v hv step c a h
      omega
  have sub : (univ.filter fun i => kept p v i x) ⊆ F ∪ N := by
    intro i hi
    have a := (mem_filter.mp hi).2
    apply mem_union.mpr
    by_cases h : birth p (v i) + 2 ≤ birth p x
    · left
      refine mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨?_, h⟩⟩
      rw [mem_neighbours, hamming_comm]
      exact mem_neighbours.mp a.1
    · right
      exact mem_filter.mpr ⟨mem_univ _, a, by omega⟩
  exact (card_le_card sub).trans ((card_union_le F N).trans (by omega))

/-- Count all incidences using at most r−1 early and two repeated
neighbours per row, then at most r surviving representatives per column. -/
theorem trace_count (p : Percolates r A) (hr : 1 ≤ r) :
    d * time r A ≤ (r + 1) * time r A + r * 2^d := by
  obtain ⟨v,ht,step⟩ := trace p hr
  have hv : Function.Injective v := by
    intro i j eq
    have b := congrArg (birth p) eq
    rw [ht, ht] at b
    exact Fin.ext (by omega)
  have row : ∀ i, d ≤ r + 1 + (univ.filter (kept p v i)).card := by
    intro i
    have sub : neighbours (v i) ⊆
        (early p (v i) ∪ repeated v i) ∪ univ.filter (kept p v i) := by
      intro x hx
      apply mem_union.mpr
      by_cases h : birth p x + 2 ≤ birth p (v i)
      · exact .inl (mem_union.mpr (.inl (mem_filter.mpr ⟨hx,h⟩)))
      by_cases e : x ∈ repeated v i
      · exact .inl (mem_union.mpr (.inr e))
      · exact .inr (mem_filter.mpr ⟨mem_univ _,hx,by omega,e⟩)
    have removed : (early p (v i) ∪ repeated v i).card ≤ r + 1 := by
      refine (card_union_le _ _).trans ?_
      have a := early_bound p (v i)
      have b := repeated_bound v hv i
      omega
    exact (degree (v i)).symm.le.trans ((card_le_card sub).trans
      ((card_union_le _ _).trans (Nat.add_le_add removed le_rfl)))
  have col : ∑ i, (univ.filter (kept p v i)).card ≤ 2^d * r := by
    simp only [Finset.card_filter]
    rw [sum_comm]
    calc
      _ ≤ ∑ _x : Q d, r := by
        apply sum_le_sum
        intro x _
        rw [← Finset.card_filter (fun i => kept p v i x)]
        exact kept_column p hr v hv ht step x
      _ = _ := by simp [card_cube]
  have total := Finset.sum_le_sum (s := (univ : Finset (Fin (time r A)))) (fun i _ => row i)
  rw [Finset.sum_add_distrib] at total
  simp at total
  rw [Nat.mul_comm d, Nat.mul_comm (r + 1), Nat.mul_comm r (2^d)]
  exact total.trans (Nat.add_le_add_left col _)

end Arrival

/-- A finite-dimensional estimate with no division or asymptotic convention.
It improves the uniform incidence constant whenever d is sufficiently large. -/
theorem upper_trace (r d : ℕ) (hr : 1 ≤ r) :
    (d - (r + 1)) * M r d ≤ r * 2^d := by
  obtain ⟨A,p,attains⟩ := M_attained r d
  have count := Arrival.trace_count p hr
  rw [attains, Nat.sub_mul]
  omega

/-- For every positive precision parameter k, the normalized upper
constant is at most r + 1/k from the explicit cutoff (kr+1)(r+1).
The integer statement remains valid for k = 0. -/
theorem upper_asymptotic (r d k : ℕ) (hr : 1 ≤ r)
    (hd : (k * r + 1) * (r + 1) ≤ d) :
    k * (d * M r d) ≤ (k * r + 1) * 2^d := by
  have bound := upper_trace r d hr
  rw [Nat.sub_mul] at bound
  have lower := Nat.mul_le_mul_right (M r d) hd
  rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul] at lower
  have budget : k * r * ((r + 1) * M r d) ≤ r * 2^d := by omega
  rw [Nat.mul_comm k r, Nat.mul_assoc] at budget
  have cap : k * ((r + 1) * M r d) ≤ 2^d := Nat.le_of_mul_le_mul_left budget hr
  have total : d * M r d ≤ (r + 1) * M r d + r * 2^d := by omega
  refine (Nat.mul_le_mul_left k total).trans ?_
  rw [Nat.mul_add, ← Nat.mul_assoc k r, Nat.add_mul (k*r) 1 (2^d), Nat.one_mul]
  omega

end Hartarsky
