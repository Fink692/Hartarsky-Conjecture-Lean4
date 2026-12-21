import Hartarsky.SlowBase
import Hartarsky.Metric

/-!
The common-neighbour checks for the path and the two support vertices
at each path site. All counts are in the tail cube, before prefixing.
-/

namespace Hartarsky.Slow

open Finset

variable {n L : ℕ} (P : Fin (L + 1) → Q n)

abbrev Index (L : ℕ) := Fin (L + 1)

/-- Translate the endpoint to zero and keep one occupied flag bit. -/
def body (i : Index L) : Bool ⊕ Fin n → Bool
  | .inl b => !b
  | .inr j => xor (P i j) (P (Fin.last L) j)

def path (i : Index L) : Tail n :=
  (encode n).symm (Sum.elim (fun _ => false) (body P i))

def fork (i : Index L) (b : Bool) : Tail n :=
  insert (port n i.val b) (path P i)

def head (i : Index L) (b : Bool) (a : Fin 3 × Bool) : Bool :=
  decide (a = (⟨i.val % 3, by omega⟩, b))

lemma bits_path (i : Index L) :
    bits (path P i) = Sum.elim (fun _ => false) (body P i) :=
  (encode n).apply_symm_apply _

lemma bits_fork (i : Index L) (b : Bool) :
    bits (fork P i b) = Sum.elim (head i b) (body P i) := by
  have h := bits_path P i
  funext a
  have ha := congrFun h a
  cases a <;> simp [bits, fork, port, head] at ha ⊢ <;> simp [ha]

lemma body_dist (i j : Index L) :
    hamming (body P i) (body P j) = hamming (P i) (P j) := by
  rw [hamming_sum]
  simp only [body, hamming_self, zero_add]
  unfold hamming
  congr 1
  ext k
  cases P i k <;> cases P j k <;> cases P (Fin.last L) k <;> simp_all

lemma path_dist (i j : Index L) :
    hamming (bits (path P i)) (bits (path P j)) = hamming (P i) (P j) := by
  rw [bits_path, bits_path, hamming_sum]
  exact (congrArg (· + hamming (body P i) (body P j))
    (hamming_self (fun _ : Fin 3 × Bool => false))).trans
      ((Nat.zero_add _).trans (body_dist P i j))

lemma fork_dist (i j : Index L) (b c : Bool) :
    hamming (bits (fork P i b)) (bits (fork P j c)) =
    hamming (head i b) (head j c) + hamming (P i) (P j) := by
  rw [bits_fork, bits_fork, hamming_sum, ← body_dist P i j]
  rfl

lemma head_dist (i j : Index L) (b c : Bool) (h : i.val % 3 ≠ j.val % 3) :
    hamming (head i b) (head j c) = 2 := by
  let x : Fin 3 × Bool := (⟨i.val % 3, by omega⟩, b)
  let y : Fin 3 × Bool := (⟨j.val % 3, by omega⟩, c)
  have ne : x ≠ y := fun e => h (congrArg (fun z => z.1.val) e)
  unfold hamming
  refine Eq.trans ?_ (card_pair ne)
  congr 1
  ext k
  change k ∈ (univ.filter fun z => decide (z = x) ≠ decide (z = y)) ↔ _
  by_cases hx : k = x
  · simp [hx, ne]
  by_cases hy : k = y
  · simp [hy, ne.symm]
  · simp [hx, hy]

@[simp] lemma no_port (i : Index L) (j : ℕ) (b : Bool) :
    port n j b ∉ path P i := by
  rw [← bits_true, bits_path]
  simp [port]

@[simp] lemma flag_path (i : Index L) : flag n ∈ path P i := by
  rw [← bits_true, bits_path]
  rfl

@[simp] lemma no_mate (i : Index L) :
    (Sum.inr (.inl true) : Coord n) ∉ path P i := by
  rw [← bits_true, bits_path]
  simp [body]

lemma endpoint : path P (Fin.last L) = {flag n} := by
  ext a
  rw [← bits_true, bits_path]
  rcases a with a | (b | j)
  · simp [flag]
  · cases b <;> simp [body, flag]
  · simp [body,flag]

lemma fork_next (i : Index L) (b : Bool) : Next (path P i) (fork P i b) :=
  next_insert (no_port _ _ _ _)

/-- The path sites available by round t and all of the auxiliary sites. -/
def Trail (t : ℕ) (X : Tail n) : Prop := ∃ i : Index L, i.val ≤ t ∧ X = path P i

def Support (X : Tail n) : Prop := ∃ i : Index L, ∃ b, X = fork P i b

def Core (t : ℕ) (X : Tail n) : Prop := Trail P t X ∨ Support P X

variable {P} {t : ℕ} {X Y Z : Tail n} {i j : Index L} {b c : Bool}

lemma Core.mono (h : Core P t X) : Core P (t+1) X := by
  rcases h with ⟨i,hi,e⟩ | h
  · exact .inl ⟨i,by omega,e⟩
  · exact .inr h

lemma Core.has_flag (h : Core P t X) : flag n ∈ X := by
  rcases h with ⟨i,_,rfl⟩ | ⟨i,b,rfl⟩
  · exact flag_path P i
  · exact mem_insert_of_mem (flag_path P i)

lemma Core.ne_empty (h : Core P t X) : X ≠ ∅ :=
  nonempty_iff_ne_empty.mp ⟨_, h.has_flag⟩

lemma Core.not_block (h : Core P t X) (m : Pairing n) : ¬ m.Block X := by
  intro hb
  have hm := m.closed hb h.has_flag
  rw [m.flags] at hm
  rcases h with ⟨i,_,rfl⟩ | ⟨i,b,rfl⟩ <;> simp [fork, port] at hm

lemma Next.two (h : Next X Y) (k : Next X Z) :
    hamming (bits Y) (bits Z) ≤ 2 := by
  have tri := hamming_triangle (bits Y) (bits X) (bits Z)
  exact tri.trans (by rw [show hamming (bits Y) (bits X) = 1 from h.symm,
    show hamming (bits X) (bits Z) = 1 from k])

variable (hs : IsThreeSnake n L P)
include hs

lemma path_next (h : i.val + 1 = j.val) : Next (path P i) (path P j) := by
  unfold Next
  rw [path_dist]
  exact hs.step i j h

lemma path_weight (hi : i.val + 3 ≤ L) : 4 ≤ (path P i).card := by
  have h := hs.spread i (Fin.last L)
  rw [← path_dist, endpoint] at h
  have e : (univ.filter fun k => bits (path P i) k ≠ bits ({flag n} : Tail n) k)
      = (path P i).erase (flag n) := by
    ext k
    by_cases hk : k = flag n
    · subst k; simp [bits]
    · simp [bits,hk]
  unfold hamming Nat.dist at h
  rw [e, card_erase_of_mem (flag_path P i), Fin.val_last] at h
  omega

/-- Two helpers sharing a neighbour come from the very same index.
Different residues use up both allowed flips just on the helper bits. -/
lemma forks_near (u : Next X (fork P i b)) (v : Next X (fork P j c)) : i = j := by
  have h := u.two v
  rw [fork_dist] at h
  by_cases he : i.val % 3 = j.val % 3
  · have q := hs.spread i j
    unfold Nat.dist at q
    exact Fin.ext (by omega)
  · rw [head_dist i j b c he] at h
    exact hs.injective (hamming_eq_zero.mp (by omega))

lemma paths_near (u : Next X (path P i)) (v : Next X (path P j))
    (d : path P i ≠ path P j) : i.val + 2 = j.val ∨ j.val + 2 = i.val := by
  have h := u.two v
  rw [path_dist] at h
  have q := hs.spread i j
  unfold Nat.dist at q
  have e : i.val ≠ j.val := fun he => d (congrArg (path P) (Fin.ext he))
  have a : i.val + 1 ≠ j.val := fun he => u.no_triangle v (path_next hs he)
  have z : j.val + 1 ≠ i.val := fun he => v.no_triangle u (path_next hs he)
  omega

/-- Before the endpoint is close, no site of the road core is one flip
away from a matched pair. Each helper has two unpaired occupied bits. -/
lemma Core.no_near_block (h : Core P t X) (ht : t + 3 ≤ L)
    (m : Pairing n) (hy : m.Block Y) : ¬ Next X Y := by
  intro e
  rcases h with ⟨i,hi,rfl⟩ | ⟨i,b,rfl⟩
  · have := path_weight hs (i := i) (by omega)
    have := e.card
    have := m.size hy
    omega
  · have hp : port n i.val b ∈ fork P i b := mem_insert_self _ _
    have hf : flag n ∈ fork P i b := mem_insert_of_mem (flag_path P i)
    have missingFlag : m.mate (flag n) ∉ fork P i b := by simp [m.flags, fork, port]
    have missing : m.mate (port n i.val b) ∉ fork P i b := by
      rw [m.ports, fork, mem_insert]
      exact not_or.mpr ⟨by simp [port],no_port _ _ _ _⟩
    have nf : flag n ∉ Y := by
      intro fy
      have hm := m.closed hy fy
      have emptyPort : port n i.val b ∉ Y := by
        rw [m.unique hy fy, m.flags]
        simp [port, flag]
      exact missingFlag (mem_of_mem_erase (by rw [e.erase_eq hp emptyPort]; exact hm))
    have same := e.erase_eq hf nf
    have py : port n i.val b ∈ Y := by
      rw [← same]
      exact mem_erase.mpr ⟨by simp [port,flag],hp⟩
    exact missing (mem_of_mem_erase (by rw [same]; exact m.closed hy py))

omit hs in
lemma fork_port_unique {a d : Bool} (hp : port n i.val a ∈ fork P i d) : a = d := by
  have e := (mem_insert.mp hp).resolve_right (no_port P _ _ _)
  simpa [port] using e

omit hs in
lemma fork_ne (P : Fin (L+1) → Q n) (i : Index L) : fork P i false ≠ fork P i true := by
  intro e
  have h : port n i.val false ∈ fork P i true := by
    rw [← e]
    exact mem_insert_self _ _
  exact Bool.false_ne_true (fork_port_unique h)

omit hs in
lemma not_three {α : Type} {x y z : α} (a b : α) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hx : x = a ∨ x = b) (hy : y = a ∨ y = b) (hz : z = a ∨ z = b) : False := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    contradiction

/-- A triple is necessarily mixed. There are only two helpers at a
fixed index, and three indices cannot all be pairwise two apart. -/
lemma mixed_neighbours {A B C : Tail n}
    (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C)
    (xa : Next X A) (xb : Next X B) (xc : Next X C)
    (ha : Core P t A) (hb : Core P t B) (hc : Core P t C) :
    (∃ i : Index L, i.val ≤ t ∧ Next X (path P i)) ∧
    (∃ i : Index L, ∃ b, Next X (fork P i b)) := by
  constructor
  · by_contra none
    have force {W : Tail n} (xw : Next X W) (s : Core P t W) : Support P W := by
      apply s.resolve_left
      rintro ⟨j,hj,rfl⟩
      exact none ⟨j,hj,xw⟩
    obtain ⟨i,a,rfl⟩ := force xa ha
    obtain ⟨j,b,rfl⟩ := force xb hb
    obtain ⟨k,c,rfl⟩ := force xc hc
    have ije := forks_near hs xa xb
    have ike := forks_near hs xa xc
    subst j k
    exact not_three (fork P i false) (fork P i true) ab ac bc
      (by cases a <;> simp) (by cases b <;> simp) (by cases c <;> simp)
  · by_contra none
    have force {W : Tail n} (xw : Next X W) (s : Core P t W) : Trail P t W := by
      apply s.resolve_right
      rintro ⟨j,d,rfl⟩
      exact none ⟨j,d,xw⟩
    obtain ⟨i,_,rfl⟩ := force xa ha
    obtain ⟨j,_,rfl⟩ := force xb hb
    obtain ⟨k,_,rfl⟩ := force xc hc
    have := paths_near hs xa xb ab
    have := paths_near hs xa xc ac
    have := paths_near hs xb xc bc
    omega

/-- Three active road neighbours can add only the next path vertex.
A neighbouring helper retaining its port leaves only two choices for
all the neighbours. If it drops the port, the candidate is a path site. -/
lemma core_step {A B C : Tail n}
    (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C)
    (xa : Next X A) (xb : Next X B) (xc : Next X C)
    (ha : Core P t A) (hb : Core P t B) (hc : Core P t C) :
    Core P (t + 1) X := by
  obtain ⟨⟨i,hi,xp⟩,⟨j,b,xf⟩⟩ := mixed_neighbours hs ab ac bc xa xb xc ha hb hc
  by_cases seen : port n j.val b ∈ X
  · have choices {W : Tail n} (xw : Next X W) (s : Core P t W) :
        W = X.erase (port n j.val b) ∨ W = fork P j b := by
      by_cases present : port n j.val b ∈ W
      · right
        rcases s with ⟨k,_,rfl⟩ | ⟨k,c,rfl⟩
        · exact (no_port _ _ _ _ present).elim
        · have kje := forks_near hs xw xf
          subst k
          rw [fork_port_unique present]
      · exact Or.inl (xw.erase_eq seen present).symm
    exact (not_three _ _ ab ac bc (choices xa ha) (choices xb hb) (choices xc hc)).elim
  · have e := xf.symm.erase_eq (mem_insert_self _ _) seen
    rw [fork,erase_insert (no_port _ _ _ _)] at e
    subst X
    unfold Next at xp
    rw [path_dist] at xp
    have h := hs.spread j i
    unfold Nat.dist at h
    exact .inl ⟨j,by omega,rfl⟩

end Hartarsky.Slow
