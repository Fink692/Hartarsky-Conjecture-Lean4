import Hartarsky.Snake
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-!
The slow-process gadget uses three prefix bits and a tail of n+8 bits.
A tail is represented by its finite set of occupied coordinates.  The
matching pairs the two flags, the two ports in each residue class,
and the data coordinates in arbitrary disjoint pairs.
-/

namespace Hartarsky.Slow

open Finset

abbrev Coord (n : ℕ) := (Fin 3 × Bool) ⊕ Bool ⊕ Fin n
abbrev Tail (n : ℕ) := Finset (Coord n)

variable {n : ℕ}

/-- The flag coordinate. Its mate is the other flag. -/
def flag (n : ℕ) : Coord n := .inr (.inl false)

/-- The two private helper bits of a snake vertex, indexed by residue. -/
def port (n i : ℕ) (b : Bool) : Coord n := .inl (⟨i % 3, by omega⟩, b)

def bits (X : Tail n) (i : Coord n) : Bool := decide (i ∈ X)

@[simp] lemma bits_true {X : Tail n} {i : Coord n} : bits X i = true ↔ i ∈ X := by
  simp [bits]

def encode (n : ℕ) : Tail n ≃ (Coord n → Bool) where
  toFun := bits
  invFun x := univ.filter fun i => x i = true
  left_inv X := by ext; simp
  right_inv x := by funext i; simp [bits]

def Next (X Y : Tail n) : Prop := hamming (bits X) (bits Y) = 1

lemma next_iff {X Y : Tail n} : Next X Y ↔
    (∃ i, i ∉ X ∧ Y = insert i X) ∨ (∃ i, i ∉ Y ∧ X = insert i Y) := by
  unfold Next hamming
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    have hd (j : Coord n) : bits X j ≠ bits Y j ↔ j = i := by
      have h := congrArg (fun S : Tail n => j ∈ S) hi
      simpa using (Iff.of_eq h)
    have same (j : Coord n) (hj : j ≠ i) : j ∈ X ↔ j ∈ Y := by
      have e : bits X j = bits Y j := not_ne_iff.mp (mt (hd j).mp hj)
      rw [← bits_true, ← bits_true, e]
    have d := (hd i).mpr rfl
    by_cases hx : i ∈ X
    · have hy : i ∉ Y := by intro hy; exact d (by simp [bits, hx, hy])
      refine Or.inr ⟨i, hy, ?_⟩
      ext j
      by_cases h : j = i
      · subst j; simp [hx]
      · simpa [h] using same j h
    · have hy : i ∈ Y := by
        by_contra hy
        exact d (by simp [bits, hx, hy])
      refine Or.inl ⟨i, hx, ?_⟩
      ext j
      by_cases h : j = i
      · subst j; simp [hy]
      · simpa [h] using (same j h).symm
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) <;> refine ⟨i, ?_⟩ <;> ext j <;>
      by_cases h : j = i
    all_goals first | subst j; simp [bits, hi] | simp [bits, h]

lemma next_insert {i : Coord n} {X : Tail n} (hi : i ∉ X) : Next X (insert i X) :=
  next_iff.mpr (.inl ⟨i, hi, rfl⟩)

lemma Next.symm {X Y : Tail n} (h : Next X Y) : Next Y X :=
  next_iff.mpr (next_iff.mp h).symm

lemma Next.card {X Y : Tail n} (h : Next X Y) :
    X.card + 1 = Y.card ∨ Y.card + 1 = X.card := by
  rcases next_iff.mp h with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;>
    simp [card_insert_of_not_mem hi]

lemma Next.erase_eq {X Y : Tail n} (h : Next X Y) {i : Coord n}
    (hx : i ∈ X) (hy : i ∉ Y) : X.erase i = Y := by
  rcases next_iff.mp h with ⟨j, _, rfl⟩ | ⟨j, hj, rfl⟩
  · exact (hy (mem_insert_of_mem hx)).elim
  · have e := (mem_insert.mp hx).resolve_right hy
    subst j
    exact erase_insert hj

lemma Next.erase {X : Tail n} {i : Coord n} (hi : i ∈ X) : Next X (X.erase i) :=
  next_iff.mpr (.inr ⟨i, by simp, (insert_erase hi).symm⟩)

lemma Next.ne {X Y : Tail n} (h : Next X Y) : X ≠ Y := by
  intro e
  subst Y
  have := h.card
  omega

lemma Next.no_triangle {X Y Z : Tail n} (h : Next X Y) (k : Next X Z) : ¬ Next Y Z := by
  intro e
  have := h.card
  have := k.card
  have := e.card
  omega

/-- A decomposition of the tail coordinates into disjoint unordered pairs. -/
structure Pairing (n : ℕ) where
  mate : Coord n → Coord n
  twice : ∀ i, mate (mate i) = i
  ne : ∀ i, i ≠ mate i
  flags : mate (flag n) = .inr (.inl true)
  ports : ∀ i b, mate (port n i b) = port n i (!b)

noncomputable def pairing (hn : Even n) : Pairing n := by
  let f : Fin n ≃ Fin (n / 2) × Bool := Fintype.equivOfCardEq (by
    rw [Nat.even_iff] at hn
    simp
    omega)
  let swap (x : Fin n) := f.symm ((f x).1, !(f x).2)
  have sw (i : Fin n) : swap (swap i) = i := by simp [swap]
  have sn (i : Fin n) : i ≠ swap i := by
    intro he
    have eq := congrArg (fun x => (f x).2) he
    simp [swap] at eq
  let mate : Coord n → Coord n
    | .inl (i, b) => .inl (i, !b)
    | .inr (.inl b) => .inr (.inl (!b))
    | .inr (.inr i) => .inr (.inr (swap i))
  refine ⟨mate, ?_, ?_, rfl, fun _ _ => rfl⟩
  · rintro (⟨i,b⟩ | (_ | i)) <;> simp [mate, sw]
  · rintro (⟨i,b⟩ | (_ | i)) <;> simp [mate, sn]

namespace Pairing

variable (m : Pairing n)

def Block (X : Tail n) : Prop := ∃ i, X = {i, m.mate i}

lemma own (i : Coord n) : m.Block {i, m.mate i} := ⟨i,rfl⟩

lemma size {X : Tail n} (h : m.Block X) : X.card = 2 := by
  obtain ⟨i,rfl⟩ := h
  exact card_pair (m.ne i)

lemma unique {X : Tail n} (h : m.Block X) {i : Coord n} (hi : i ∈ X) :
    X = {i, m.mate i} := by
  obtain ⟨j,rfl⟩ := h
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl
  · rfl
  · rw [m.twice, pair_comm]

lemma closed {X : Tail n} (h : m.Block X) {i : Coord n} (hi : i ∈ X) :
    m.mate i ∈ X := by
  rw [m.unique h hi]
  simp

lemma pair_singleton (i : Coord n) : Next {i} {i, m.mate i} := by
  rw [pair_comm]
  exact next_insert (by simpa using (m.ne i).symm)

lemma common {X Y Z : Tail n} (hy : m.Block Y) (hz : m.Block Z)
    (xy : Next X Y) (xz : Next X Z) : Y = Z := by
  suffices ∃ i, i ∈ Y ∧ i ∈ Z by
    obtain ⟨i,iy,iz⟩ := this
    exact (m.unique hy iy).trans (m.unique hz iz).symm
  have cy := m.size hy
  have cz := m.size hz
  rcases next_iff.mp xy with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;>
    rcases next_iff.mp xz with ⟨j, hj, e⟩ | ⟨j, hj, e⟩
  · subst Z
    have cp : 0 < X.card := by rw [card_insert_of_not_mem hi] at cy; omega
    obtain ⟨k,hk⟩ := card_pos.mp cp
    exact ⟨k, mem_insert_of_mem hk, mem_insert_of_mem hk⟩
  · rw [card_insert_of_not_mem hi, e, card_insert_of_not_mem hj] at cy
    omega
  · rw [e, card_insert_of_not_mem hj, card_insert_of_not_mem hi] at cz
    omega
  · obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < Y.card by omega)
    have sub (k : Coord n) (hk : k ∈ Y) (kj : k ≠ j) : k ∈ Z := by
      have hu : k ∈ insert j Z := by rw [← e]; exact mem_insert_of_mem hk
      exact (mem_insert.mp hu).resolve_left kj
    by_cases aj : a = j
    · exact ⟨b,hb,sub b hb (by subst j; exact ab.symm)⟩
    · exact ⟨a,ha,sub a ha aj⟩

end Pairing

end Hartarsky.Slow
