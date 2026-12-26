import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.Find
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Choose
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Hartarsky, Conjecture 14. Lean and Mathlib 4.19.0. -/

-- Source: Cue.lean
section
/-!
# Separating the faces of a sequence of buffered transitions

A face fixes some coordinates and permits either bit at the rest.
Two faces are separated by every coordinate on which both are fixed
with opposite values. A common copying map protects the middle of a
transition, and a short repeated phase label protects the joins.
-/

namespace Cue

open Finset Classical

abbrev Face (I : Type) := I → Option Bool

variable {I : Type} [Fintype I]

noncomputable def forced (a b : Face I) : Finset I :=
  univ.filter fun i => ∃ u : Bool, a i = some u ∧ b i = some (!u)

private lemma mem_forced {a b : Face I} {i : I} :
    i ∈ forced a b ↔ ∃ u : Bool, a i = some u ∧ b i = some (!u) := by simp [forced]

/-- A buffered change. The permutation swaps each modified data coordinate
with its own initially empty scratch coordinate. The scratch can be in-band. -/
structure Step (I : Type) where
  src : I → Bool
  dst : I → Bool
  saved : I → Bool
  area : I → Bool
  patch : I → Bool
  slot : I → I
  inj : Function.Injective slot
  zero : ∀ i, area i = true → src i = false ∧ dst i = false
  stable : ∀ i, patch i = false → src i = dst i
  keep : ∀ i, area i = false → patch i = false → slot i = i
  copy : ∀ i, patch i = true → area (slot i) = true ∧ saved (slot i) = src i

def word (x : Step I) (p : ℕ) (i : I) : Bool :=
  if 3 ≤ p ∧ p ≤ 6 ∧ x.area i = true then x.saved i
  else if p ≤ 4 then x.src i else x.dst i

/-- An outer face covering all changes incident on phase p, ignoring
the additional separation from the phase and class labels. -/
def envelope (x : Step I) (p : ℕ) : Face I := fun i =>
  if 4 ≤ p ∧ p ≤ 5 then
    if x.area i then some (x.saved i) else if x.patch i then none else some (x.src i)
  else if 2 ≤ p ∧ p ≤ 7 ∧ x.area i = true then none
  else if p ≤ 3 then some (x.src i) else some (x.dst i)

omit [Fintype I] in
theorem incident_face (x : Step I) (p q : ℕ) (left : p ≤ q + 1) (right : q ≤ p + 1)
    (i : I) (v : Bool) (fixed : envelope x p i = some v) : word x q i = v := by
  have st := x.stable i
  unfold envelope at fixed
  unfold word
  split_ifs at fixed ⊢ <;> first
    | omega
    | contradiction
    | exact Option.some.inj fixed
    | simp_all <;> omega

def differs (x y : I → Bool) : Finset I := univ.filter fun i => x i ≠ y i

private lemma disagreement {x y : I → Bool} {i : I} :
    i ∈ differs x y ↔ x i ≠ y i := by simp [differs]

private lemma witness {a b : Face I} {i : I} {x y : Bool}
    (ha : a i = some x) (hb : b i = some y) (ne : x ≠ y) : i ∈ forced a b := by
  apply mem_forced.mpr
  refine ⟨x, ha, ?_⟩
  rw [hb]
  cases x <;> cases y <;> simp_all

omit [Fintype I] in
private lemma away {x y : Step I} (eq : x.area = y.area) {i : I}
    (ne : x.src i ≠ y.src i) : x.area i = false := by
  cases e : x.area i
  · rfl
  · exact (ne ((x.zero i e).1.trans (y.zero i (eq ▸ e)).1.symm)).elim

omit [Fintype I] in
private lemma saved_value (x : Step I) {p : ℕ} (mid : 4 ≤ p ∧ p ≤ 5) {i : I}
    (out : x.area i = false) : envelope x p (x.slot i) = some (x.src i) := by
  cases e : x.patch i
  · simp [x.keep i out e, envelope, mid, out, e]
  · obtain ⟨inArea, val⟩ := x.copy i e
    simp [envelope, mid, inArea, val]

/-- Saving the old support is sufficient even when many data bits change
simultaneously. All original disagreements survive on the central faces. -/
theorem saved_distance (x y : Step I) (area : x.area = y.area) (slot : x.slot = y.slot)
    (p : ℕ) (mid : 4 ≤ p ∧ p ≤ 5) :
    (differs x.src y.src).card ≤ (forced (envelope x p) (envelope y p)).card := by
  apply card_le_card_of_injOn x.slot _ x.inj.injOn
  intro i hi
  have ne := disagreement.mp hi
  have out := away area ne
  apply witness (saved_value x mid out) _ ne
  rw [slot]
  exact saved_value y mid (area ▸ out)

/-- At equal digit and XOR the scratch transports agree. Distinct
noninitial digits can instead be separated by an unchanged guard. -/
def Compatible (x y : Step I) (s : ℕ) : Prop :=
  (x.area = y.area ∧ x.slot = y.slot) ∨
    ∃ g : Finset I, s ≤ g.card ∧ ∀ i ∈ g,
      x.area i = false ∧ y.area i = false ∧
      x.patch i = false ∧ y.patch i = false ∧ x.src i ≠ y.src i

omit [Fintype I] in
private lemma held (x : Step I) (p : ℕ) {i : I}
    (out : x.area i = false) (stable : x.patch i = false) :
    envelope x p i = some (x.src i) := by
  simp [envelope, out, stable, x.stable i stable]

/-- Shared-phase case of the conversion. The result bounds even the larger
faces covering both incident edges. Phases 0,1,8,9 need no compatibility. -/
theorem bridge_separation (x y : Step I) (p s : ℕ)
    (src : s ≤ (differs x.src y.src).card)
    (dst : s ≤ (differs x.dst y.dst).card)
    (compat : 2 ≤ p → p ≤ 7 → Compatible x y s) :
    s ≤ (forced (envelope x p) (envelope y p)).card := by
  by_cases lo : p < 2
  · apply src.trans
    apply card_le_card
    intro i hi
    have h (t : Step I) : envelope t p i = some (t.src i) := by
      simp [envelope, show ¬4 ≤ p by omega, show ¬2 ≤ p by omega, show p ≤ 3 by omega]
    exact witness (h x) (h y) (disagreement.mp hi)
  by_cases high : 7 < p
  · apply dst.trans
    apply card_le_card
    intro i hi
    have h (t : Step I) : envelope t p i = some (t.dst i) := by
      simp [envelope, show ¬p ≤ 5 by omega, show ¬p ≤ 7 by omega, show ¬p ≤ 3 by omega]
    exact witness (h x) (h y) (disagreement.mp hi)
  rcases compat (by omega) (by omega) with ⟨ha, hslot⟩ | ⟨g, hg, keep⟩
  · by_cases mid : 4 ≤ p ∧ p ≤ 5
    · exact src.trans (saved_distance x y ha hslot p mid)
    by_cases early : p ≤ 3
    · apply src.trans
      apply card_le_card
      intro i hi
      have ne := disagreement.mp hi
      have out := away ha ne
      have out' : y.area i = false := ha ▸ out
      apply witness _ _ ne <;> simp [envelope, mid, out, out', early]
    · apply dst.trans
      apply card_le_card
      intro i hi
      have ne := disagreement.mp hi
      have out : x.area i = false := by
        cases e : x.area i
        · rfl
        · exact (ne ((x.zero i e).2.trans (y.zero i (ha ▸ e)).2.symm)).elim
      have out' : y.area i = false := ha ▸ out
      apply witness _ _ ne <;> simp [envelope, mid, out, out', early]
  · apply hg.trans
    apply card_le_card
    intro i hi
    obtain ⟨hx, hy, px, py, ne⟩ := keep i hi
    exact witness (held x p hx px) (held y p hy py) ne

/-! Put the raw, class and phase coordinates together. -/

abbrev Phase := Fin 10

def mix {Z : Type} (a b : Z → Bool) : Face Z :=
  fun i => if a i = b i then some (a i) else none

private lemma mix_val {Z : Type} {a b : Z → Bool} {i : Z} {v : Bool} :
    mix a b i = some v ↔ a i = v ∧ b i = v := by
  simp only [mix]
  split_ifs <;> simp_all
  exact fun ha hb => (by assumption : ¬a i = b i) (ha.trans hb.symm)

private lemma project {Z : Type} [Fintype Z] {x y : Face I}
    {a b : Face Z} (f : I → Z) (inj : Function.Injective f)
    (left : ∀ i v, x i = some v → a (f i) = some v)
    (right : ∀ i v, y i = some v → b (f i) = some v) :
    (forced x y).card ≤ (forced a b).card := by
  apply card_le_card_of_injOn f _ inj.injOn
  intro i hi
  obtain ⟨v, hx, hy⟩ := mem_forced.mp hi
  exact mem_forced.mpr ⟨v, left i _ hx, right i _ hy⟩

variable {T C P : Type}

abbrev Index (T : Type) := T × Phase

def label (step : T → Step I) (tag : T → C → Bool) (phase : Phase → P → Bool)
    (v : Index T) : I ⊕ C ⊕ P → Bool
  | .inl i => word (step v.1) v.2.val i
  | .inr (.inl j) => if v.2.val = 0 then false else tag v.1 j
  | .inr (.inr k) => phase v.2 k

/-- Order the endpoints either way. A single site is also admitted. -/
def Near (step : T → Step I) (v w : Index T) : Prop :=
  (v.1 = w.1 ∧ v.2.val ≤ w.2.val + 1 ∧ w.2.val ≤ v.2.val + 1) ∨
  (v.2.val = 9 ∧ w.2.val = 0 ∧ (step v.1).dst = (step w.1).src) ∨
  (v.2.val = 0 ∧ w.2.val = 9 ∧ (step v.1).src = (step w.1).dst)

omit [Fintype I] in
private lemma near_swap {step : T → Step I} {v w : Index T}
    (h : Near step v w) : Near step w v := by
  rcases h with ⟨e,a,b⟩|⟨a,b,e⟩|⟨a,b,e⟩
  · exact .inl ⟨e.symm,b,a⟩
  · exact .inr (.inr ⟨b,a,e.symm⟩)
  · exact .inr (.inl ⟨b,a,e.symm⟩)

omit [Fintype I] in
private lemma incident_raw {step : T → Step I} (tag : T → C → Bool)
    (phase : Phase → P → Bool) {v w : Index T} (h : Near step v w) (i : I) (z : Bool)
    (hz : envelope (step v.1) v.2.val i = some z) :
    mix (label step tag phase v) (label step tag phase w) (.inl i) = some z := by
  apply mix_val.mpr
  constructor
  · exact incident_face _ _ _ (Nat.le_succ _) (Nat.le_succ _) _ _ hz
  · rcases h with ⟨e,a,b⟩|⟨a,b,e⟩|⟨a,b,e⟩
    · rw [e] at hz
      exact incident_face _ _ _ a b _ _ hz
    · simpa [label, word, b, ← e] using
        (show (step v.1).dst i = z by simpa [envelope, a] using hz)
    · simpa [label, word, b, ← e] using
        (show (step v.1).src i = z by simpa [envelope, a] using hz)

omit [Fintype I] in
private lemma incident_class {step : T → Step I} (tag : T → C → Bool)
    (phase : Phase → P → Bool) {v w : Index T} (h : Near step v w)
    (lo : 2 ≤ v.2.val) (hi : v.2.val ≤ 7) (j : C) (z : Bool) (hz : some (tag v.1 j) = some z) :
    mix (label step tag phase v) (label step tag phase w) (.inr (.inl j)) = some z := by
  rcases h with ⟨e,a,b⟩|⟨a,_,_⟩|⟨a,_,_⟩
  · have nz : v.2.val ≠ 0 := by omega
    have nz' : w.2.val ≠ 0 := by omega
    simp [mix, label, nz, nz', ← e, Option.some.inj hz]
  · omega
  · omega

variable [Fintype C] [Fintype P]

/-- Input obligations of the conversion, independent of the data ordering. -/
structure Schedule (step : T → Step I) (tag : T → C → Bool) (s : ℕ) : Prop where
  sources : ∀ t u, t ≠ u → s ≤ (differs (step t).src (step u).src).card
  destinations : ∀ t u, t ≠ u → s ≤ (differs (step t).dst (step u).dst).card
  classes : ∀ t u, t ≠ u → Compatible (step t) (step u) s ∨
    s ≤ (forced (fun j => some (tag t j)) (fun j => some (tag u j))).card

private lemma common_phase {step : T → Step I} {tag : T → C → Bool}
    (phase : Phase → P → Bool) {s : ℕ} (valid : Schedule step tag s)
    {a b c d : Index T} (hab : Near step a b) (hcd : Near step c d)
    (ne : a ≠ c) (eq : a.2 = c.2) :
    s ≤ (forced (mix (label step tag phase a) (label step tag phase b))
      (mix (label step tag phase c) (label step tag phase d))).card := by
  have ht : a.1 ≠ c.1 := fun h => ne (Prod.ext h eq)
  by_contra! small
  have ok : 2 ≤ a.2.val → a.2.val ≤ 7 → Compatible (step a.1) (step c.1) s := by
    intro lo hi
    rcases valid.classes _ _ ht with good|tags
    · exact good
    have incl := project ((fun j => Sum.inr (Sum.inl j)) : C → I ⊕ C ⊕ P)
      (by intro i j h; simpa using h)
      (incident_class tag phase hab lo hi)
      (incident_class tag phase hcd (eq ▸ lo) (eq ▸ hi))
    exact (not_lt.mpr (tags.trans incl) small).elim
  have incl := project (Sum.inl : I → I ⊕ C ⊕ P) Sum.inl_injective
    (incident_raw tag phase hab) (incident_raw tag phase hcd)
  rw [← eq] at incl
  exact not_lt.mpr ((bridge_separation _ _ _ _ (valid.sources _ _ ht)
    (valid.destinations _ _ ht) ok).trans incl) small

private lemma mix_swap {Z : Type} (a b : Z → Bool) : mix a b = mix b a := by
  funext i
  by_cases h : a i = b i
  · simp [mix, h]
  · simp [mix, h, Ne.symm h]

def Adj (p q : Phase) : Prop :=
  (p.val ≤ q.val + 1 ∧ q.val ≤ p.val + 1) ∨
  (p.val = 9 ∧ q.val = 0) ∨ (p.val = 0 ∧ q.val = 9)

omit [Fintype I] in
private lemma adjacent {step : T → Step I} {a b : Index T}
    (h : Near step a b) : Adj a.2 b.2 := by
  rcases h with ⟨_,x,y⟩|⟨x,y,_⟩|⟨x,y,_⟩
  · exact .inl ⟨x,y⟩
  · exact .inr (.inl ⟨x,y⟩)
  · exact .inr (.inr ⟨x,y⟩)

def GoodPhases (phase : Phase → P → Bool) (s : ℕ) : Prop :=
  ∀ a b c d, Adj a b → Adj c d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    s ≤ (forced (mix (phase a) (phase b)) (mix (phase c) (phase d))).card

/-- Any separated phase pattern lifts a schedule to a separated label sequence.
The two input pairs are allowed to cross transition boundaries independently. -/
theorem lift_schedule {step : T → Step I} {tag : T → C → Bool}
    {phase : Phase → P → Bool} {s : ℕ} (valid : Schedule step tag s) (good : GoodPhases phase s)
    {a b c d : Index T} (hab : Near step a b) (hcd : Near step c d)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    s ≤ (forced (mix (label step tag phase a) (label step tag phase b))
      (mix (label step tag phase c) (label step tag phase d))).card := by
  by_cases x : a.2 = c.2
  · exact common_phase _ valid hab hcd ac x
  by_cases y : a.2 = d.2
  · rw [mix_swap (label step tag phase c)]
    exact common_phase _ valid hab (near_swap hcd) ad y
  by_cases z : b.2 = c.2
  · rw [mix_swap (label step tag phase a)]
    exact common_phase _ valid (near_swap hab) hcd bc z
  by_cases t : b.2 = d.2
  · rw [mix_swap (label step tag phase a), mix_swap (label step tag phase c)]
    exact common_phase _ valid (near_swap hab) (near_swap hcd) bd t
  apply (good _ _ _ _ (adjacent hab) (adjacent hcd) x y z t).trans
  exact project ((fun j => Sum.inr (Sum.inr j)) : P → I ⊕ C ⊕ P)
    (by intro i j h; simpa using h) (fun _ _ h => h) (fun _ _ h => h)

def base (p : Phase) (j : Fin 4) : Bool :=
  let n : Nat := match p.val with
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 2
  | 4 => 6
  | 5 => 7
  | 6 => 5
  | 7 => 4
  | 8 => 12
  | _ => 8
  n.testBit j.val

private instance (a b : Phase) : Decidable (Adj a b) := by
  unfold Adj
  infer_instance

set_option maxHeartbeats 3000000 in
private lemma phase_bit : ∀ a b c d : Phase, Adj a b → Adj c d →
    a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    ∃ i, base a i = base b i ∧ base c i = base d i ∧ base a i ≠ base c i := by
  decide +kernel

/-- The actual cyclic phase labels, repeated s times with independent mixtures. -/
theorem ten_phases (s : ℕ) :
    GoodPhases (fun p (i : Fin 4 × Fin s) => base p i.1) s := by
  intro a b c d ab cd ac ad bc bd
  obtain ⟨i,h,k,ne⟩ := phase_bit a b c d ab cd ac ad bc bd
  have len : (univ : Finset (Fin s)).card = s := by simp
  apply len.ge.trans
  apply card_le_card_of_injOn (fun j : Fin s => (i,j)) _ (by
    intro x _ y _ he
    simpa using he)
  intro j _
  exact witness (mix_val.mpr ⟨rfl,h.symm⟩) (mix_val.mpr ⟨rfl,k.symm⟩) ne

end Cue
end

-- Source: Hartarsky/Spec.lean
section
/-!
# The synchronous r-neighbour process on the Boolean cube

The specification uses all initial subsets. It contains no geometric
construction, dimension lower bound or additional seed condition.
-/

namespace Hartarsky

abbrev Q (d : ℕ) := Fin d → Bool

def hamming {ι : Type} [Fintype ι] (x y : ι → Bool) : ℕ :=
  (Finset.univ.filter fun i => x i ≠ y i).card

variable {d : ℕ}

def neighbours (x : Q d) : Finset (Q d) :=
  Finset.univ.filter fun y => hamming x y = 1

def update (r : ℕ) (A : Finset (Q d)) : Finset (Q d) :=
  Finset.univ.filter fun x => x ∈ A ∨ r ≤ ((neighbours x) ∩ A).card

def state (r : ℕ) (A : Finset (Q d)) : ℕ → Finset (Q d)
  | 0 => A
  | t+1 => update r (state r A t)

def Percolates (r : ℕ) (A : Finset (Q d)) : Prop :=
  ∃ t, state r A t = Finset.univ

open scoped Classical

/-- Non-percolating seeds are excluded from the maximum below. -/
noncomputable def time (r : ℕ) (A : Finset (Q d)) : ℕ :=
  if h : Percolates r A then Nat.find h else 0

noncomputable def seeds (r d : ℕ) : Finset (Finset (Q d)) :=
  Finset.univ.filter (Percolates r)

noncomputable def M (r d : ℕ) : ℕ :=
  (seeds r d).sup (time r)

end Hartarsky
end

-- Source: Hartarsky/Blocks.lean
section
/-!
The roles of the sparse word and the order are independent. The whole
support of a four-bit digit can be reserved in twelve scratch positions.
-/

namespace Hartarsky

abbrev Digit := Fin 4 → Bool
abbrev Input (b : ℕ) := Fin b → Digit
def blank : Digit := fun _ => false

variable {b m : ℕ}

def Rich (good : Fin b → Digit → Prop) : Prop :=
  ∀ i, ∃ u v, u ≠ blank ∧ v ≠ blank ∧ u ≠ v ∧ good i u ∧ good i v

def Jump (good : Fin b → Digit → Prop) (x y : Input b) (i : Fin b) : Prop :=
  (∀ j, j ≠ i → x j = y j) ∧
  (∀ j : Fin b, j.val + 1 < i.val → x j = blank) ∧
  (∀ j : Fin b, j.val + 1 = i.val → good j (x j))

structure BlockCode (b m : ℕ) where
  encode : Input b → Q m
  patch : Fin b → Finset (Fin m)
  guard : Fin b → Finset (Fin m)
  good : Fin b → Digit → Prop
  rich : Rich good
  distance : ∀ x y, x ≠ y → 3 ≤ hamming (encode x) (encode y)
  size : ∀ i, (patch i).card ≤ 12
  stable : ∀ (i : Fin b) (x y : Input b), (∀ j, j ≠ i → x j = y j) →
    ∀ p, p ∉ patch i → encode x p = encode y p
  outside : ∀ i j : Fin b, i.val < j.val → ∀ p ∈ guard i, p ∉ patch j
  zero : ∀ (i : Fin b) (x : Input b), (∀ j : Fin b, j.val ≤ i.val → x j = blank) →
    ∀ p ∈ guard i, encode x p = false
  heavy : ∀ (i : Fin b) (x : Input b), (∀ j : Fin b, j.val < i.val → x j = blank) →
    good i (x i) → 3 ≤ ((guard i).filter fun p => encode x p = true).card

end Hartarsky
end

-- Source: Hartarsky/Metric.lean
section
namespace Hartarsky
open Finset

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem hamming_eq_sum (x y : ι → Bool) :
    hamming x y = ∑ i, if x i ≠ y i then 1 else 0 := by
  exact Finset.card_filter _ _

@[simp] theorem hamming_self (x : ι → Bool) : hamming x x = 0 := by
  simp [hamming]

@[simp] theorem hamming_eq_zero {x y : ι → Bool} : hamming x y = 0 ↔ x = y := by
  rw [hamming, card_eq_zero, filter_eq_empty_iff]
  simp [funext_iff]

theorem hamming_comm (x y : ι → Bool) : hamming x y = hamming y x := by
  simp only [hamming, ne_comm]

theorem hamming_reindex (e : ι ≃ κ) (x y : κ → Bool) :
    hamming (fun i => x (e i)) (fun i => y (e i)) = hamming x y := by
  rw [hamming_eq_sum, hamming_eq_sum]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

theorem hamming_sum (x y : ι ⊕ κ → Bool) :
    hamming x y = hamming (fun i : ι => x (.inl i)) (fun i => y (.inl i)) +
      hamming (fun i : κ => x (.inr i)) (fun i => y (.inr i)) := by
  simp only [hamming_eq_sum, Fintype.sum_sum_type]

theorem hamming_triangle (x y z : ι → Bool) :
    hamming x z ≤ hamming x y + hamming y z := by
  classical
  unfold hamming
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro i hi
  simp only [mem_filter, mem_univ, true_and, mem_union] at hi ⊢
  exact or_iff_not_imp_left.mpr fun e => (not_not.mp e) ▸ hi

theorem hamming_one {x y : ι → Bool} : hamming x y = 1 ↔
    ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j := by
  rw [hamming, card_eq_one]
  constructor
  · rintro ⟨i,h⟩
    have eq : ∀ j, x j ≠ y j ↔ j = i := by
      intro j
      simpa using (Finset.ext_iff.mp h j)
    exact ⟨i, (eq i).mpr rfl, fun j hj => Classical.byContradiction fun ne => hj ((eq j).mp ne)⟩
  · rintro ⟨i,hi,h⟩
    refine ⟨i, ?_⟩
    ext j
    by_cases hj : j = i
    · simp [hj, hi]
    · simp [hj, h j hj]

@[simp] theorem mem_neighbours {d : ℕ} {x y : Q d} :
    y ∈ neighbours x ↔ hamming x y = 1 := by
  simp [neighbours]

@[simp] theorem self_not_neighbour {d : ℕ} (x : Q d) : x ∉ neighbours x := by
  simp

theorem card_cube (d : ℕ) : Fintype.card (Q d) = 2^d := by
  simp [Q, Fintype.card_fun]

/-- Flipping each distinct coordinate gives exactly one distinct neighbour. -/
def flip {d : ℕ} (x : Q d) (i : Fin d) : Q d := fun j =>
  if j = i then !(x j) else x j

theorem eq_flip_iff {d : ℕ} {x y : Q d} {i : Fin d} :
    flip x i = y ↔ x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j := by
  constructor
  · rintro rfl
    exact ⟨by simp [flip], fun j hj => by simp [flip, hj]⟩
  · rintro ⟨hne, heq⟩
    funext j
    by_cases hj : j = i
    · subst j
      simp only [flip, if_pos rfl]
      cases hx : x i <;> cases hy : y i <;> simp_all
    · simp [flip, hj, heq j hj]

theorem flip_adj {d : ℕ} (x : Q d) (i : Fin d) :
    hamming x (flip x i) = 1 :=
  hamming_one.mpr ⟨i, eq_flip_iff.mp rfl⟩

theorem flip_injective {d : ℕ} (x : Q d) : Function.Injective (flip x) := by
  intro i j h
  by_contra ne
  exact (eq_flip_iff.mp h).1 ((eq_flip_iff.mp (rfl : flip x j = _)).2 i ne)

theorem degree {d : ℕ} (x : Q d) : (neighbours x).card = d := by
  refine Eq.trans ?_ (show (univ : Finset (Fin d)).card = d by simp)
  symm
  refine card_bij (fun i _ => flip x i) (fun i _ => mem_neighbours.mpr (flip_adj x i))
    (fun _ _ _ _ h => flip_injective x h) ?_
  intro y hy
  obtain ⟨i,h⟩ := hamming_one.mp (mem_neighbours.mp hy)
  exact ⟨i,mem_univ _,eq_flip_iff.mpr h⟩

end Hartarsky
end

-- Source: Hartarsky/Snake.lean
section
namespace Hartarsky

/-- Length is counted in edges. The separate unit-step condition also
bounds distances from above at small index separations. -/
structure IsThreeSnake (n L : ℕ) (P : Fin (L+1) → Q n) : Prop where
  step : ∀ i j : Fin (L+1), i.val + 1 = j.val → hamming (P i) (P j) = 1
  spread : ∀ i j : Fin (L+1), min 3 (Nat.dist i.val j.val) ≤ hamming (P i) (P j)

def Between {ι : Type} (x y z : ι → Bool) : Prop :=
  ∀ i, x i = y i → z i = x i

/-- The entire mixing faces of disjoint singletons or edges are separated. -/
def Separated {ι : Type} [Fintype ι] {k : ℕ} (f : Fin k → ι → Bool) : Prop :=
  ∀ i j p q : Fin k, i.val ≤ j.val → j.val ≤ i.val + 1 →
    p.val ≤ q.val → q.val ≤ p.val + 1 → j.val < p.val →
    ∀ x y, Between (f i) (f j) x → Between (f p) (f q) y → 3 ≤ hamming x y

theorem IsThreeSnake.injective {n L : ℕ} {P : Fin (L+1) → Q n}
    (h : IsThreeSnake n L P) : Function.Injective P := by
  intro i j he
  have bound := h.spread i j
  rw [he] at bound
  simp [hamming, Nat.dist] at bound
  exact Fin.ext (by omega)

end Hartarsky
end

-- Source: Hartarsky/BasisLabels.lean
section
/-!
# Shortened parity checks by inclusion order

A coordinate label is a nonempty subset of the check positions. We add
coordinates at the front, always choosing a smallest missing label. Any
one-element deletion then has an existing coordinate, as does the removed
singleton. This produces the required triangular triples without fixing a
binary numeral convention.
-/

namespace Hartarsky.Sparse

open Finset

/-- The first m-h labels split as a disjoint union of two later labels. -/
structure Table (h m : ℕ) where
  label : Fin m → Finset (Fin h)
  inj : Function.Injective label
  live : ∀ i, (label i).Nonempty
  unit : ∀ a, ∃ i, label i = {a}
  split : ∀ i : Fin m, i.val + h < m →
    ∃ (p q : Fin m) (a : Fin h), i < p ∧ i < q ∧ a ∈ label i ∧
      label p = {a} ∧ label q = (label i).erase a

variable {h m : ℕ}

private def initial (h : ℕ) : Table h h where
  label a := {a}
  inj := by intro i j eq; simpa using eq
  live a := singleton_nonempty _
  unit a := ⟨a,rfl⟩
  split i hi := by omega

/-- If space remains for one more raw position, a new splittable label exists. -/
private lemma extendible (t : Table h m) (room : m + 1 < 2 ^ h) :
    ∃ (s : Finset (Fin h)) (p q : Fin m) (a : Fin h),
      (∀ i, s ≠ t.label i) ∧ a ∈ s ∧ t.label p = {a} ∧ t.label q = s.erase a := by
  let avail := (univ : Finset (Fin h)).powerset
  let used := insert ∅ (univ.image t.label)
  have sz : used.card ≤ m + 1 := by
    apply (card_insert_le _ _).trans
    exact Nat.add_le_add_right (card_image_le.trans (by simp)) _
  have large : used.card < avail.card := by simpa [avail] using sz.trans_lt room
  have someLeft : (avail \ used).Nonempty := by
    by_contra no
    have sub : avail ⊆ used := by
      intro s hs
      by_contra hu
      exact no ⟨s, mem_sdiff.mpr ⟨hs, hu⟩⟩
    exact not_lt.mpr (card_le_card sub) large
  obtain ⟨s, hs, small⟩ := exists_min_image _ Finset.card someLeft
  have fresh := (mem_sdiff.mp hs).2
  have nonempty : s.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    exact fun eq => fresh (mem_insert.mpr (.inl eq))
  have newLabel : ∀ i, s ≠ t.label i := fun i eq =>
    fresh (mem_insert.mpr (.inr (mem_image.mpr ⟨i,mem_univ _,eq.symm⟩)))
  obtain ⟨a, ha⟩ := nonempty
  obtain ⟨p, hp⟩ := t.unit a
  have known : s.erase a ∈ used := by
    by_contra miss
    have member : s.erase a ∈ avail \ used :=
      mem_sdiff.mpr ⟨mem_powerset.mpr (subset_univ _), miss⟩
    exact not_lt.mpr (small _ member) (card_erase_lt_of_mem ha)
  rcases mem_insert.mp known with empty | old
  · exact (newLabel p ((insert_erase ha).symm.trans (by rw [empty, hp]; rfl))).elim
  obtain ⟨q, _, hq⟩ := mem_image.mp old
  exact ⟨s,p,q,a,newLabel,ha,hp,hq⟩

private lemma extend (t : Table h m) (room : m + 1 < 2 ^ h) :
    Nonempty (Table h (m+1)) := by
  obtain ⟨s,p,q,a,fresh,ha,hp,hq⟩ := extendible t room
  let L : Fin (m+1) → Finset (Fin h) := Fin.cons s t.label
  have z : L 0 = s := Fin.cons_zero _ _
  have step (i : Fin m) : L i.succ = t.label i := Fin.cons_succ _ _ _
  refine ⟨⟨L, ?_, ?_, ?_, ?_⟩⟩
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact fun _ => rfl
    · intro e; rw [z, step] at e; exact (fresh _ e).elim
    · intro e; rw [step, z] at e; exact (fresh _ e.symm).elim
    · intro e; rw [step, step] at e; exact congrArg Fin.succ (t.inj e)
  · intro i
    cases i using Fin.cases with
    | zero => exact ⟨a,z.symm ▸ ha⟩
    | succ i => rw [step]; exact t.live _
  · intro u
    obtain ⟨i,hi⟩ := t.unit u
    exact ⟨i.succ,(step i).trans hi⟩
  · intro i hi
    cases i using Fin.cases with
    | zero =>
      exact ⟨p.succ, q.succ, a, Nat.succ_pos _, Nat.succ_pos _, by rwa [z],
        (step p).trans hp, by rwa [step, z]⟩
    | succ i =>
      change i.val.succ + h < m + 1 at hi
      obtain ⟨u,v,w,hu,hv,hw,h₁,h₂⟩ := t.split i (by omega)
      exact ⟨u.succ,v.succ,w,Fin.succ_lt_succ_iff.mpr hu,
        Fin.succ_lt_succ_iff.mpr hv, by rwa [step],
        (step u).trans h₁, by rwa [step, step]⟩

/-- Any h through m coordinates can be used without rounding to a full cube. -/
lemma table_exists (low : h ≤ m) (room : m < 2 ^ h) : Nonempty (Table h m) := by
  induction m, low using Nat.le_induction with
  | base => exact ⟨initial h⟩
  | succ n _ ih =>
    obtain ⟨t⟩ := ih (by omega)
    exact extend t room

private lemma enough (hm : 7 ≤ m) : m < 2 ^ (m - 4) := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [show n + 1 - 4 = (n - 4).succ by omega, Nat.pow_succ]
    omega

/-- The h check positions and at most three skipped pivots lose only a
factor of sixteen times the raw width in the number of represented inputs. -/
lemma parameters (hm : 7 ≤ m) :
    ∃ h b : ℕ, 4 * b + h ≤ m ∧ m < 2 ^ h ∧ 1 ≤ b ∧
      2 ^ m ≤ 16 * (m + 1) * 16 ^ b := by
  have existsH : ∃ n : ℕ, m < 2 ^ n := ⟨m - 4,enough hm⟩
  let h := Nat.find existsH
  have room : m < 2 ^ h := Nat.find_spec existsH
  have low : h ≤ m - 4 := Nat.find_min' existsH (enough hm)
  have upper : 2 ^ h ≤ 2 * (m+1) := by
    have hn : h ≠ 0 := by
      intro e
      rw [e, Nat.pow_zero] at room
      omega
    have small : ¬ m < 2 ^ (h-1) := Nat.find_min existsH (by change h - 1 < h; omega)
    calc
      2 ^ h = 2 ^ (h-1).succ := congrArg (2 ^ ·) (by omega)
      _ = 2 ^ (h-1) * 2 := Nat.pow_succ _ _
      _ ≤ _ := by omega
  let b := (m-h) / 4
  have rem : m ≤ (3+h) + 4*b := by unfold b; omega
  refine ⟨h,b,by unfold b; omega, room, by unfold b; omega, ?_⟩
  calc
    2 ^ m ≤ 2 ^ ((3+h) + 4*b) := Nat.pow_le_pow_right (by decide) rem
    _ = (2^3 * 2^h) * (2^4)^b := by rw [Nat.pow_add, Nat.pow_add, Nat.pow_mul]
    _ ≤ 16 * (m+1) * 16^b := Nat.mul_le_mul_right _ (by omega)

end Hartarsky.Sparse
end

-- Source: Hartarsky/Traversal.lean
section
/-!
# An open, guarded traversal of the input digits

The whole support of a digit is buffered at once. Its sixteen symbols can
therefore be ordered freely, with arbitrary distinct first and last symbols.
Recursing on all lower digits uses the two guard symbols at alternating joins.
No return edge is needed.
-/

namespace Hartarsky
namespace Traversal

private theorem digit_order (a z : Digit) (az : a ≠ z) :
    ∃ p : ℕ → Digit, p 0 = a ∧ p 15 = z ∧
      ∀ i j : ℕ, i < 16 → j < 16 → p i = p j → i = j := by
  classical
  have card : Fintype.card Digit = 16 := by simp [Digit, Fintype.card_fun]
  let e := (Fintype.equivFinOfCardEq card).symm
  let f := e.trans (Equiv.swap (e 0) a)
  have h : f 0 = a := Equiv.swap_apply_left _ _
  have ha : a ≠ f 15 := h ▸ f.injective.ne (by decide : (0 : Fin 16) ≠ 15)
  let g := f.trans (Equiv.swap (f 15) z)
  have g0 : g 0 = a := by
    rw [show g 0 = Equiv.swap (f 15) z (f 0) from rfl, h]
    exact Equiv.swap_apply_of_ne_of_ne ha az
  have g15 : g 15 = z := Equiv.swap_apply_left _ _
  refine ⟨fun i => if hi : i < 16 then g ⟨i, hi⟩ else blank, g0, g15, ?_⟩
  intro i j hi hj he
  simp only [dif_pos hi, dif_pos hj] at he
  exact congrArg Fin.val (g.injective he)

/-- Either exterior end uses the blank lower word. Internal joins use a
nonzero guard and the next join uses a different one. -/
private def port (u v : Digit) (i : ℕ) : Digit :=
  if i % 16 = 0 then blank else if i % 2 = 0 then u else v

private theorem port_ne {u v : Digit} (hv : v ≠ blank)
    (huv : u ≠ v) (i : ℕ) : port u v i ≠ port u v (i+1) := by
  unfold port
  split_ifs <;> first
    | omega
    | exact hv
    | exact huv
    | exact hv.symm
    | exact huv.symm

private theorem port_good {u v : Digit} {good : Digit → Prop}
    (hu : good u) (hv : good v) {i : ℕ} (h : i+1 < 16) :
    good (port u v (i+1)) := by
  have hn : (i+1) % 16 ≠ 0 := by omega
  rw [port, if_neg hn]
  split <;> assumption

private def appendDigit {b : ℕ} (x : Input b) (a : Digit) : Input (b+1) :=
  Fin.snoc x a

@[simp] private theorem lower_digit {b : ℕ} (x : Input b) (a : Digit) (i : Fin b) :
    appendDigit x a i.castSucc = x i := by
  simp [appendDigit]

@[simp] private theorem upper_digit {b : ℕ} (x : Input b) (a : Digit) :
    appendDigit x a (Fin.last b) = a := by
  simp [appendDigit]

private def tip (b : ℕ) (a : Digit) : Input (b+1) :=
  appendDigit (fun _ => blank) a

private theorem tip_blank (b : ℕ) : tip b blank = fun _ => blank := by
  funext i
  cases i using Fin.lastCases <;> simp [tip]

private def restrict {b : ℕ} (good : Fin (b+1) → Digit → Prop) (i : Fin b) :=
  good i.castSucc

private theorem lower_jump {b : ℕ} {good : Fin (b+1) → Digit → Prop}
    {x y : Input b} {i : Fin b} (h : Jump (restrict good) x y i) (a : Digit) :
    Jump good (appendDigit x a) (appendDigit y a) i.castSucc := by
  obtain ⟨same, zero, guard⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro j
    cases j using Fin.lastCases with
    | last => simp
    | cast j =>
      intro hn
      rw [lower_digit, lower_digit]
      exact same j (fun e => hn (congrArg Fin.castSucc e))
  · intro j
    cases j using Fin.lastCases with
    | last => simp only [Fin.val_last, Fin.coe_castSucc]; omega
    | cast j =>
      rw [lower_digit]
      exact zero j
  · intro j
    cases j using Fin.lastCases with
    | last => simp only [Fin.val_last, Fin.coe_castSucc]; omega
    | cast j =>
      rw [lower_digit]
      exact guard j

private theorem upper_jump {b : ℕ} {good : Fin (b+2) → Digit → Prop}
    {d : Digit} (h : restrict good (Fin.last b) d) (a z : Digit) :
    Jump good (appendDigit (tip b d) a) (appendDigit (tip b d) z) (Fin.last (b+1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    cases j using Fin.lastCases <;> simp
  · intro j
    cases j using Fin.lastCases with
    | last => simp
    | cast j =>
      rw [lower_digit]
      cases j using Fin.lastCases <;> simp [tip]
  · intro j hj
    have e : j = (Fin.last b).castSucc := by
      apply Fin.ext
      simp only [Fin.coe_castSucc, Fin.val_last] at hj ⊢
      omega
    rw [e, lower_digit, tip, upper_digit]
    exact h

/-- An order on [0,N). Values outside this range are never used. -/
private structure Walk {b : ℕ} (good : Fin (b+1) → Digit → Prop) (N : ℕ)
    (a z : Digit) (f : ℕ → Input (b+1)) : Prop where
  first : f 0 = tip b a
  final : f (N-1) = tip b z
  unique : ∀ i j : ℕ, i < N → j < N → f i = f j → i = j
  next : ∀ i : ℕ, i+1 < N → ∃ d, Jump good (f i) (f (i+1)) d

private theorem singleton (good : Fin 1 → Digit → Prop) {a z : Digit} (haz : a ≠ z) :
    ∃ f, Walk good 16 a z f := by
  obtain ⟨p, hp, hz, hinj⟩ := digit_order a z haz
  refine ⟨fun i => tip 0 (p i), ?_, ?_, ?_, ?_⟩
  · exact congrArg (tip 0) hp
  · exact congrArg (tip 0) hz
  · intro i j hi hj e
    apply hinj i j hi hj
    simpa [tip] using congrFun e (Fin.last 0)
  · intro i _
    refine ⟨0, ?_, ?_, ?_⟩
    · intro j hn
      exact (hn (by omega)).elim
    · intro j h
      omega
    · intro j h
      omega

/-- Join sixteen disjoint rows of equal length. The expression at rank
`N*j+k` makes the two cases for a successor explicit. -/
private theorem join_rows {b N : ℕ} {good : Fin (b+2) → Digit → Prop}
    {u v : Digit} (hu : restrict good (Fin.last b) u)
    (hv : restrict good (Fin.last b) v) (pos : 0 < N)
    (rows : ℕ → ℕ → Input (b+1))
    (hr : ∀ j, Walk (restrict good) N (port u v j) (port u v (j+1)) (rows j))
    {a z : Digit} (haz : a ≠ z) : ∃ f, Walk good (16*N) a z f := by
  obtain ⟨p, hp, hz, hinj⟩ := digit_order a z haz
  let f (i : ℕ) := appendDigit (rows (i / N) (i % N)) (p (i / N))
  have entry (j k : ℕ) (hk : k < N) :
      f (N*j+k) = appendDigit (rows j k) (p j) := by
    simp only [f, Nat.mul_add_div pos, Nat.div_eq_of_lt hk, Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · have e := entry 0 0 pos
    rw [Nat.mul_zero, (hr 0).first, hp] at e
    change f 0 = tip (b+1) a
    rw [e, show port u v 0 = blank by rfl, tip_blank]
    rfl
  · rw [show 16*N-1 = N*15+(N-1) by omega, entry 15 (N-1) (by omega),
      (hr 15).final, hz, show port u v (15+1) = blank by rfl, tip_blank]
    rfl
  · intro i j hi hj e
    have qi := (Nat.div_lt_iff_lt_mul pos).2 hi
    have qj := (Nat.div_lt_iff_lt_mul pos).2 hj
    have he : i / N = j / N := by
      apply hinj _ _ qi qj
      simpa only [f, upper_digit] using congrFun e (Fin.last (b+1))
    have le : rows (j/N) (i%N) = rows (j/N) (j%N) := by
      funext k
      simpa only [f, lower_digit, he] using congrFun e k.castSucc
    have hk := (hr (j/N)).unique _ _ (Nat.mod_lt i pos) (Nat.mod_lt j pos) le
    calc
      i = N*(i/N)+i%N := (Nat.div_add_mod i N).symm
      _ = N*(j/N)+j%N := by rw [he, hk]
      _ = j := Nat.div_add_mod j N
  · intro i hi
    have hq := Nat.div_add_mod i N
    have hk := Nat.mod_lt i pos
    by_cases small : i%N+1 < N
    · obtain ⟨d, hd⟩ := (hr (i/N)).next _ small
      rw [show i+1 = N*(i/N)+(i%N+1) by omega, entry _ _ small]
      exact ⟨d.castSucc, lower_jump hd _⟩
    · have hlast : i%N = N-1 := by omega
      have hnext : i+1 = N*(i/N+1)+0 := by rw [Nat.mul_succ]; omega
      have hj : i/N+1 < 16 := by
        rw [hnext, Nat.add_zero, Nat.mul_comm N] at hi
        exact (Nat.mul_lt_mul_right pos).mp hi
      rw [hnext, entry _ _ pos, (hr (i/N+1)).first]
      change ∃ d, Jump good (appendDigit (rows (i/N) (i%N)) (p (i/N))) _ d
      rw [hlast, (hr (i/N)).final]
      exact ⟨Fin.last (b+1), upper_jump (port_good hu hv hj) _ _⟩

private theorem build (b : ℕ) (good : Fin (b+1) → Digit → Prop) (rich : Rich good)
    {a z : Digit} (haz : a ≠ z) : ∃ f, Walk good (16^(b+1)) a z f := by
  induction b generalizing a z with
  | zero => exact singleton good haz
  | succ b ih =>
    have lower : Rich (restrict good) := fun i => rich i.castSucc
    obtain ⟨u, v, _, hv, huv, gu, gv⟩ := lower (Fin.last b)
    have child (j : ℕ) := ih (restrict good) lower (port_ne hv huv j)
    choose rows hr using child
    rw [pow_succ' 16 (b+1)]
    exact join_rows gu gv (Nat.pow_pos (by decide)) rows hr haz

end Traversal

open Traversal in
/-- The open order visits every word once, from any prescribed highest
digit to a distinct one, with blank lower digits at both ends. Each step
changes exactly one digit and leaves the required guard on its predecessor. -/
theorem traversal_between {b : ℕ} (good : Fin (b+1) → Digit → Prop)
    (rich : Rich good) {a z : Digit} (haz : a ≠ z) :
    ∃ f : Fin (16^(b+1)) → Input (b+1), Function.Bijective f ∧
      (∀ i : Fin (16^(b+1)), i.val = 0 →
        f i = Fin.snoc (fun _ : Fin b => blank) a) ∧
      (∀ i : Fin (16^(b+1)), i.val + 1 = 16^(b+1) →
        f i = Fin.snoc (fun _ : Fin b => blank) z) ∧
      ∀ i j : Fin (16^(b+1)), i.val + 1 = j.val →
        ∃ d, f i d ≠ f j d ∧ Jump good (f i) (f j) d := by
  obtain ⟨row, walk⟩ := build b good rich haz
  let f (i : Fin (16^(b+1))) := row i.val
  have inj : Function.Injective f :=
    fun i j e => Fin.ext (walk.unique i.val j.val i.isLt j.isLt e)
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · refine (Fintype.bijective_iff_injective_and_card f).2 ⟨inj, ?_⟩
    simp [Input, Digit, Fintype.card_fun]
  · intro i hi
    exact (congrArg row hi).trans walk.first
  · intro i hi
    have he : i.val = 16^(b+1)-1 := by omega
    exact (congrArg row he).trans walk.final
  · intro i j hij
    obtain ⟨d, hd⟩ := walk.next i.val (hij ▸ j.isLt)
    rw [hij] at hd
    refine ⟨d, ?_, hd⟩
    intro same
    have he : f i = f j := by
      funext k
      by_cases hk : k = d
      · exact hk.symm ▸ same
      · exact hd.1 k hk
    have e := congrArg Fin.val (inj he)
    omega

/-- An enumeration suitable for open schedules. -/
theorem traversal {b : ℕ} (hb : 1 ≤ b) (good : Fin b → Digit → Prop) (rich : Rich good) :
    ∃ f : Fin (16^b) → Input b, Function.Injective f ∧
      ∀ i j : Fin (16^b), i.val + 1 = j.val → ∃ d, Jump good (f i) (f j) d := by
  cases b with
  | zero => omega
  | succ b =>
    obtain ⟨a, z, _, _, haz, _, _⟩ := rich (Fin.last b)
    obtain ⟨f, bij, _, _, step⟩ := traversal_between good rich haz
    refine ⟨f, bij.1, ?_⟩
    intro i j h
    obtain ⟨d, _, hd⟩ := step i j h
    exact ⟨d, hd⟩

end Hartarsky
end

-- Source: Hartarsky/Dynamics.lean
section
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
end

-- Source: Hartarsky/Storage.lean
section
/-!
# A common copying permutation for an entire digit

Four sparse rows have union of size at most twelve. We save this
whole union, including positions that happen to stay unchanged.
Thus the copy map depends only on the digit. The extra scratch
space is offset by requiring a single triplicated tag bit.
-/
namespace Hartarsky
namespace Storage
open Finset

abbrev Wire (m : ℕ) := Fin m ⊕ Fin 12

variable {b m : ℕ}

/-- Order the patch by raw coordinate and pair it with the first slots. -/
def slot (s : Finset (Fin m)) (hs : s.card ≤ 12) : Wire m → Wire m
  | .inl i => if h : i ∈ s then
      .inr (Fin.castLE hs ((s.orderIsoOfFin rfl).symm ⟨i,h⟩)) else .inl i
  | .inr j => if h : j.val < s.card then
      .inl ((s.orderIsoOfFin rfl) ⟨j.val,h⟩).val else .inr j

theorem restore (s : Finset (Fin m)) (hs : s.card ≤ 12) :
    Function.Involutive (slot s hs) := by
  rintro (i|j)
  · by_cases h : i ∈ s
    · let a := (s.orderIsoOfFin rfl).symm ⟨i,h⟩
      rw [slot, dif_pos h, slot, dif_pos (show (Fin.castLE hs a).val < s.card from a.isLt)]
      change Sum.inl ((s.orderIsoOfFin rfl) a).val = _
      simp [a]
    · simp [slot,h]
  · by_cases h : j.val < s.card
    · let a := s.orderIsoOfFin rfl ⟨j.val,h⟩
      rw [slot, dif_pos h, slot, dif_pos a.property]
      change Sum.inr (Fin.castLE hs ((s.orderIsoOfFin rfl).symm a)) = _
      simp [a]
    · simp [slot,h]

def data (w : Q m) : Wire m → Bool := Sum.elim w (fun _ => false)

def scratch : Wire m → Bool := Sum.elim (fun _ => false) (fun _ => true)

def changing (s : Finset (Fin m)) : Wire m → Bool :=
  Sum.elim (fun i => decide (i ∈ s)) (fun _ => false)

def step (B : BlockCode b m) (x y : Input b) (i : Fin b) (jump : Jump B.good x y i) :
    Cue.Step (Wire m) where
  src := data (B.encode x)
  dst := data (B.encode y)
  saved z := data (B.encode x) (slot (B.patch i) (B.size i) z)
  area := scratch
  patch := changing (B.patch i)
  slot := slot (B.patch i) (B.size i)
  inj := (restore _ _).injective
  zero := by
    rintro (p|p) h
    · contradiction
    · exact ⟨rfl,rfl⟩
  stable := by
    rintro (p|p) h
    · exact B.stable i x y jump.1 p (by simpa [changing] using h)
    · rfl
  keep := by
    rintro (p|p) ha hp
    · have out : p ∉ B.patch i := by simpa [changing] using hp
      simp [slot,out]
    · contradiction
  copy := by
    rintro (p|p) h
    · have inside : p ∈ B.patch i := by simpa [changing] using h
      refine ⟨by simp [slot,inside,scratch], ?_⟩
      exact congrArg (data (B.encode x)) (restore _ _ _)
    · contradiction

theorem data_distance (x y : Q m) :
    (Cue.differs (data x) (data y)).card = hamming x y := by
  change hamming (data x) (data y) = _
  rw [hamming_sum]
  simp [data]

end Storage
end Hartarsky
end

-- Source: Hartarsky/ExpansionPath.lean
section
/-!
# Geodesics and coordinates for the three-bit expansion

Order exactly the coordinates where two labels disagree. A point at time
t has changed precisely the first t of them. The distance between two such
points counts an interval of ranks. Coordinates outside the disagreement
set are unchanged throughout the run.
-/

namespace Hartarsky.Expansion

open Finset

variable {ι : Type} [Fintype ι]

/-- Equal coordinates get the sentinel value d. The smaller ranks enumerate
the differing coordinates, with no collisions or omissions. -/
private theorem ranks (x y : ι → Bool) :
    ∃ r : ι → ℕ,
      (∀ i, r i < hamming x y ↔ x i ≠ y i) ∧
      (∀ i j, r i < hamming x y → r i = r j → i = j) ∧
      (∀ t, t < hamming x y → ∃ i, r i = t) := by
  let e : {i // x i ≠ y i} ≃ Fin (hamming x y) :=
    Fintype.equivFinOfCardEq (Fintype.card_subtype _)
  let r (i : ι) := if hi : x i ≠ y i then (e ⟨i, hi⟩).val else hamming x y
  have hr (i : ι) : r i < hamming x y ↔ x i ≠ y i := by
    by_cases hi : x i ≠ y i
    · simp only [r, dif_pos hi, iff_true_intro hi, iff_true]
      exact (e ⟨i, hi⟩).isLt
    · simp only [r, dif_neg hi, lt_self_iff_false, iff_false_intro hi, iff_self]
  refine ⟨r, hr, ?_, ?_⟩
  · intro i j hi eq
    have hxi := (hr i).mp hi
    have hxj := (hr j).mp (eq ▸ hi)
    simp only [r, dif_pos hxi, dif_pos hxj] at eq
    exact congrArg Subtype.val (e.injective (Fin.ext eq))
  · intro t ht
    let a := e.symm ⟨t, ht⟩
    refine ⟨a.val, ?_⟩
    simp only [r, dif_pos a.property, Subtype.coe_eta, a, Equiv.apply_symm_apply]

/-- A shortest path in the mixing face. The parameter beyond the last
vertex is immaterial. -/
theorem geodesic (x y : ι → Bool) :
    ∃ G : ℕ → ι → Bool, G 0 = x ∧ G (hamming x y) = y ∧
      (∀ t, Between x y (G t)) ∧
      ∀ s t : ℕ, s ≤ t → t ≤ hamming x y → hamming (G s) (G t) = t - s := by
  obtain ⟨r, hr, hinj, hsur⟩ := ranks x y
  let G (t : ℕ) (i : ι) := if r i < t then y i else x i
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · funext i
    simp [G]
  · funext i
    by_cases hi : x i ≠ y i
    · exact if_pos ((hr i).mpr hi)
    · simp [G, not_ne_iff.mp hi]
  · intro t i hi
    simp [G, hi]
  · intro s t hst ht
    have mem (i : ι) : i ∈ univ.filter (fun j => G s j ≠ G t j) ↔ r i ∈ Ico s t := by
      rw [mem_filter, mem_Ico, and_iff_right (mem_univ _)]
      by_cases hs : r i < s
      · simp [G, hs, hs.trans_le hst, not_le.mpr hs]
      · by_cases h : r i < t
        · have hd := (hr i).mp (h.trans_le ht)
          simp only [G, if_neg hs, if_pos h]
          exact iff_of_true hd ⟨Nat.le_of_not_lt hs, h⟩
        · simp [G, hs, h]
    unfold hamming
    rw [← Nat.card_Ico]
    refine card_bij (fun i _ => r i) (fun i hi => (mem i).mp hi) ?_ ?_
    · intro i hi j _ he
      exact hinj i j ((mem_Ico.mp ((mem i).mp hi)).2.trans_le ht) he
    · intro m hm
      obtain ⟨i, hi⟩ := hsur m ((mem_Ico.mp hm).2.trans_le ht)
      exact ⟨i, (mem i).mpr (hi.symm ▸ hm), hi⟩

end Hartarsky.Expansion
end

-- Source: Hartarsky/SlowBase.lean
section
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
end

-- Source: Hartarsky/SnakeMetric.lean
section
/-!
# Equivalence with an injective unit path and separation at gap three

This also covers short paths, for which a proof by extending to three
steps could run past an endpoint.
-/
namespace Hartarsky
open Finset

variable {d L : ℕ} {P : Fin (L+1) → Q d}

/-- Two different neighbours of the same vertex differ at exactly two sites. -/
theorem two_neighbours {x y z : Q d} (xy : hamming x y = 1)
    (yz : hamming y z = 1) (ne : x ≠ z) : hamming x z = 2 := by
  rw [hamming_comm] at xy
  obtain ⟨i,hi⟩ := hamming_one.mp xy
  obtain ⟨j,hj⟩ := hamming_one.mp yz
  have ij : i ≠ j := by
    rintro rfl
    exact ne ((eq_flip_iff.mpr hi).symm.trans (eq_flip_iff.mpr hj))
  apply le_antisymm
  · have t := hamming_triangle x y z
    rw [hamming_comm x y, xy, yz] at t
    exact t
  · refine le_trans (card_pair ij).symm.le (card_le_card ?_)
    intro k hk
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_insert.mp hk with e|e
    · subst k
      rw [← hj.2 i ij]
      exact Ne.symm hi.1
    · have kj := mem_singleton.mp e
      subst k
      rw [← hi.2 j ij.symm]
      exact hj.1

theorem unit_path_two (inj : Function.Injective P)
    (step : ∀ i j : Fin (L+1), i.val + 1 = j.val → hamming (P i) (P j) = 1)
    (i j : Fin (L+1)) (h : i.val + 2 = j.val) :
    hamming (P i) (P j) = 2 := by
  let k : Fin (L+1) := ⟨i.val+1,by omega⟩
  exact two_neighbours (step i k rfl) (step k j h) (inj.ne (by omega))

theorem IsThreeSnake.distance_two (p : IsThreeSnake d L P)
    (i j : Fin (L+1)) (h : Nat.dist i.val j.val = 2) : hamming (P i) (P j) = 2 := by
  unfold Nat.dist at h
  rcases le_total i.val j.val with le|le
  · exact unit_path_two p.injective p.step i j (by omega)
  · rw [hamming_comm]
    exact unit_path_two p.injective p.step j i (by omega)

/-- Hartarsky's open path convention, indices 0 through L inclusive. -/
theorem snake_iff :
    IsThreeSnake d L P ↔
    Function.Injective P ∧
    (∀ i j : Fin (L+1), i.val+1 = j.val → hamming (P i) (P j) = 1) ∧
    (∀ i j : Fin (L+1), i.val+3 ≤ j.val → 3 ≤ hamming (P i) (P j)) := by
  constructor
  · intro h
    refine ⟨h.injective,h.step,fun i j hi => ?_⟩
    have b := h.spread i j
    unfold Nat.dist at b
    omega
  · rintro ⟨inj, step, far⟩
    have ordered (i j : Fin (L+1)) (le : i.val ≤ j.val) :
        min 3 (Nat.dist i.val j.val) ≤ hamming (P i) (P j) := by
      rw [Nat.dist_eq_sub_of_le le]
      by_cases close : i.val+1 = j.val
      · rw [step i j close]
        omega
      by_cases two : i.val+2 = j.val
      · rw [unit_path_two inj step i j two]
        omega
      by_cases large : i.val+3 ≤ j.val
      · exact (min_le_left _ _).trans (far i j large)
      omega
    refine ⟨step,fun i j => ?_⟩
    rcases le_total i.val j.val with le|le
    · exact ordered i j le
    · rw [hamming_comm,Nat.dist_comm]
      exact ordered j i le

end Hartarsky
end

-- Source: Hartarsky/BasisRows.lean
section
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
end

-- Source: Hartarsky/Dimension.lean
section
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
end

-- Source: Hartarsky/Semantics.lean
section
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
end

-- Source: Hartarsky/Upper.lean
section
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
end

-- Source: Hartarsky/Schedule.lean
section
/-!
# Valid schedules from guarded jumps

The class tag separates digit zero from the others. Distinct noninitial
digits are separated by the guard preceding the smaller digit. Equal
digits always induce the same copying permutation.
-/

namespace Hartarsky
open Finset Storage

namespace Schedule
variable {b m : ℕ} {B : BlockCode b m} {i j : Fin b} {x y u v : Input b}

def tag (d : Fin b) (_ : Fin 3) : Bool := decide (d.val = 0)

theorem guard_separates (a : Jump B.good x y i) (c : Jump B.good u v j)
    (pos : 0 < i.val) (lt : i.val < j.val) :
    Cue.Compatible (step B x y i a) (step B u v j c) 3 := by
  let g : Fin b := ⟨i.val - 1, by omega⟩
  have gi : g.val + 1 = i.val := by simp [g]; omega
  have gh : ∀ k : Fin b, k.val < g.val → x k = blank :=
    fun k hk => a.2.1 k (by omega)
  have gz : ∀ k : Fin b, k.val ≤ g.val → u k = blank :=
    fun k hk => c.2.1 k (by omega)
  let S := (B.guard g).filter fun p => B.encode x p = true
  have hS : 3 ≤ S.card := B.heavy g x gh (a.2.2 g gi)
  right
  refine ⟨S.image (Sum.inl : Fin m → Wire m), ?_, ?_⟩
  · rw [card_image_of_injective _ Sum.inl_injective]
    exact hS
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨mem,hx⟩ := mem_filter.mp hp
    have hu := B.zero g u gz p mem
    have off : p ∉ B.patch i := B.outside g i (by omega) p mem
    have off' : p ∉ B.patch j := B.outside g j (by omega) p mem
    simp [step, changing, scratch, data, off, off', hx, hu]

private lemma reverse {I : Type} (x y : Cue.Step I) (s : ℕ)
    (h : Cue.Compatible x y s) : Cue.Compatible y x s := by
  rcases h with ⟨a,c⟩ | ⟨g,n,hg⟩
  · exact .inl ⟨a.symm,c.symm⟩
  · right
    refine ⟨g,n,fun p hp => ?_⟩
    obtain ⟨r,t,h,k,ne⟩ := hg p hp
    exact ⟨t,r,k,h,Ne.symm ne⟩

theorem class_condition (a : Jump B.good x y i) (c : Jump B.good u v j) :
    Cue.Compatible (step B x y i a) (step B u v j c) 3 ∨
    3 ≤ (Cue.forced (fun t => some (tag i t)) (fun t => some (tag j t))).card := by
  by_cases e : i.val = 0 ↔ j.val = 0
  · left
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact guard_separates a c (by omega) h
    · obtain rfl := Fin.ext h
      exact .inl ⟨rfl, rfl⟩
    · exact reverse _ _ _ (guard_separates c a (by omega) h)
  · right
    have ne : ∀ t, tag j t = !(tag i t) := by
      intro t
      unfold tag
      by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp_all
    have full : Cue.forced (fun t => some (tag i t)) (fun t => some (tag j t)) = univ := by
      apply eq_univ_iff_forall.mpr
      intro t
      exact mem_filter.mpr ⟨mem_univ _, _, rfl, congrArg some (ne t)⟩
    simp [full]

variable {n : ℕ}

/-- Consecutive transitions share their endpoint, in addition to satisfying
all the pairwise obligations of the cue construction. -/
theorem assemble (B : BlockCode b m) (f : Fin (n+1) → Input b) (hf : Function.Injective f)
    (hj : ∀ i j : Fin (n+1), i.val + 1 = j.val → ∃ k, Jump B.good (f i) (f j) k) :
    ∃ (st : Fin n → Cue.Step (Wire m)) (tags : Fin n → Fin 3 → Bool),
      Cue.Schedule st tags 3 ∧
      ∀ i j : Fin n, i.val+1 = j.val → (st i).dst = (st j).src := by
  have each (i : Fin n) := hj i.castSucc i.succ rfl
  choose digit jump using each
  let st := fun i : Fin n => step B (f i.castSucc) (f i.succ) (digit i) (jump i)
  refine ⟨st,fun i => tag (digit i),⟨?_,?_,?_⟩,?_⟩
  · intro t u ne
    unfold st
    simp only [step, data_distance]
    exact B.distance _ _ (hf.ne (by simpa using ne))
  · intro t u ne
    unfold st
    simp only [step, data_distance]
    exact B.distance _ _ (hf.ne (by simpa using ne))
  · intro t u _
    exact class_condition (B := B) (jump t) (jump u)
  · intro i j h
    have e : i.succ = j.castSucc := Fin.ext h
    simp only [st,step,e]

def index (w : Fin (n*10)) : Cue.Index (Fin n) := (w.divNat,w.modNat)

theorem index_injective : Function.Injective (index (n := n)) := by
  intro i j e
  have d := congrArg (fun z : Cue.Index (Fin n) => z.1.val) e
  have r := congrArg (fun z : Cue.Index (Fin n) => z.2.val) e
  simp only [index, Fin.divNat, Fin.modNat] at d r
  exact Fin.ext (by omega)

theorem incident {I : Type} (st : Fin n → Cue.Step I)
    (join : ∀ i j : Fin n, i.val+1 = j.val → (st i).dst = (st j).src)
    (i j : Fin (n*10)) (lo : i.val ≤ j.val) (hi : j.val ≤ i.val+1) :
    Cue.Near st (index i) (index j) := by
  by_cases h : i.val / 10 = j.val / 10
  · left
    exact ⟨Fin.ext h, by simp only [index,Fin.modNat]; omega,
      by simp only [index,Fin.modNat]; omega⟩
  · right
    left
    refine ⟨?_,?_,join _ _ ?_⟩ <;> simp only [index, Fin.divNat, Fin.modNat] <;> omega

private lemma fixed_value {ι : Type} {x y z : ι → Bool} (h : Between x y z)
    (i : ι) (u : Bool) (hu : Cue.mix x y i = some u) : z i = u := by
  simp only [Cue.mix] at hu
  split at hu
  · rename_i eq
    exact (h i eq).trans (Option.some.inj hu)
  · contradiction

theorem mixture_distance {ι : Type} [Fintype ι] {a b c d x y : ι → Bool}
    (hx : Between a b x) (hy : Between c d y) :
    (Cue.forced (Cue.mix a b) (Cue.mix c d)).card ≤ hamming x y := by
  apply card_le_card
  intro i hi
  obtain ⟨u,ha,hb⟩ := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_univ _,by
    rw [fixed_value hx i u ha, fixed_value hy i _ hb]
    simp⟩

abbrev Wires (m : ℕ) := Wire m ⊕ Fin 3 ⊕ (Fin 4 × Fin 3)

/-- An explicitly ordered sequence of all ten labels of each transition. -/
theorem labels (B : BlockCode b m) (f : Fin (n+1) → Input b) (hf : Function.Injective f)
    (hj : ∀ i j : Fin (n+1), i.val+1 = j.val → ∃ k, Jump B.good (f i) (f j) k) :
    ∃ a : Fin (n*10) → Wires m → Bool, Separated a := by
  obtain ⟨st,tags,valid,join⟩ := assemble B f hf hj
  let phase := fun p (v : Fin 4 × Fin 3) => Cue.base p v.1
  refine ⟨fun i => Cue.label st tags phase (index i), ?_⟩
  intro i j p q ij h pq h' jp x y hx hy
  have disj (a b : Fin (n*10)) (lt : a.val < b.val) : index a ≠ index b :=
    index_injective.ne (fun e => Nat.ne_of_lt lt (congrArg Fin.val e))
  exact le_trans
    (Cue.lift_schedule valid (Cue.ten_phases 3)
      (incident st join i j ij h) (incident st join p q pq h')
      (disj i p (by omega)) (disj i q (by omega)) (disj j p jp) (disj j q (by omega)))
    (mixture_distance hx hy)

theorem width (m : ℕ) : Fintype.card (Wires m) + 3 = m+30 := by
  simp [Wires,Wire]

end Schedule
end Hartarsky
end

-- Source: Hartarsky/ExpansionRun.lean
section
/-!
# Concatenation on ordered natural times

A two-part prefix changes data along one geodesic and then changes the
three extra bits along a second geodesic. Its length is allowed to depend
on the actual data endpoints. The time at their common endpoint is used
only once, as is the endpoint shared with the rest of the snake.
-/

namespace Hartarsky.Expansion

variable {ι : Type} [Fintype ι]

abbrev Node (ι : Type) := (ι → Bool) × Q 3

def gap (x y : Node ι) : ℕ := hamming x.1 y.1 + hamming x.2 y.2

def tag (b : Bool) : Q 3 := fun _ => b

theorem tag_gap (b : Bool) : hamming (tag b) (tag (!b)) = 3 := by
  cases b <;> simp [hamming, tag]

/-- The invariants needed only on the finite prefix through time L. -/
structure Good (L : ℕ) (P : ℕ → Node ι) : Prop where
  step : ∀ i, i < L → gap (P i) (P (i+1)) = 1
  spread : ∀ i j, i ≤ j → j ≤ L → min 3 (j-i) ≤ gap (P i) (P j)

/-- Use the second path at the common endpoint. -/
def join {α : Type} (d : ℕ) (P Q : ℕ → α) (t : ℕ) : α :=
  if t < d then P t else Q (t-d)

theorem join_left {α : Type} {d : ℕ} {P Q : ℕ → α} (he : P d = Q 0)
    {t : ℕ} (ht : t ≤ d) : join d P Q t = P t := by
  rcases ht.eq_or_lt with rfl | lt
  · simp [join, he]
  · exact if_pos lt

theorem join_right {α : Type} {d : ℕ} {P Q : ℕ → α} {t : ℕ} (ht : d ≤ t) :
    join d P Q t = Q (t-d) :=
  if_neg (Nat.not_lt.mpr ht)

/-- Prepend a geodesic. Only spread across the joint needs to be checked. -/
theorem prepend {d L : ℕ} {P Q : ℕ → Node ι} (he : P d = Q 0)
    (geo : ∀ i j : ℕ, i ≤ j → j ≤ d → gap (P i) (P j) = j-i)
    (tail : Good L Q)
    (cross : ∀ i j, i ≤ d → j ≤ L → min 3 (d-i+j) ≤ gap (P i) (Q j)) :
    Good (d+L) (join d P Q) := by
  constructor
  · intro i hi
    by_cases hd : i < d
    · rw [join_left he hd.le, join_left he hd, geo i (i+1) (by omega) hd]
      omega
    · rw [join_right (by omega : d ≤ i), join_right (by omega : d ≤ i+1),
        show i+1-d = i-d+1 by omega]
      exact tail.step _ (by omega)
  · intro i j hij hj
    by_cases h : j ≤ d
    · rw [join_left he (hij.trans h), join_left he h, geo i j hij h]
      exact min_le_right _ _
    by_cases h' : d ≤ i
    · rw [join_right h', join_right (h'.trans hij), show j-i = (j-d)-(i-d) by omega]
      exact tail.spread _ _ (by omega) (by omega)
    · rw [join_left he (by omega : i ≤ d), join_right (by omega : d ≤ j),
        show j-i = d-i+(j-d) by omega]
      exact cross _ _ (by omega) (by omega)

/-- Metadata retained for crossing the next joint. -/
structure Run (x y : ι → Bool) (b : Bool) (P : ℕ → Node ι) : Prop where
  first : P 0 = (x, tag b)
  last : P (hamming x y + 3) = (y, tag (!b))
  geo : ∀ s t, s ≤ t → t ≤ hamming x y + 3 → gap (P s) (P t) = t-s
  data : ∀ t, t ≤ hamming x y → Between x y (P t).1 ∧ (P t).2 = tag b
  aux : ∀ t, hamming x y ≤ t → t ≤ hamming x y + 3 →
    (P t).1 = y ∧ hamming (P t).2 (tag (!b)) = hamming x y + 3 - t

/-- The sum metric makes the entire two-part prefix geodesic. -/
theorem run_exists (x y : ι → Bool) (b : Bool) : ∃ P, Run x y b P := by
  obtain ⟨D, d0, de, face, dg⟩ := geodesic x y
  obtain ⟨A, a0, ae, _, ag⟩ := geodesic (tag b) (tag (!b))
  rw [tag_gap] at ae ag
  let d := hamming x y
  let P (t : ℕ) : Node ι := (D (min t d), A (t-d))
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · simp [P, d0, a0]
  · simp [P, d, de, ae]
  · intro s t hst ht
    change hamming (D (min s d)) (D (min t d)) + hamming (A (s-d)) (A (t-d)) = t-s
    rw [dg _ _ (by omega) (min_le_right _ _), ag _ _ (by omega) (by omega)]
    omega
  · intro t ht
    exact ⟨face _, by simp [P, d, Nat.sub_eq_zero_of_le ht, a0]⟩
  · intro t lo hi
    refine ⟨by simp [P, d, min_eq_right lo, de], ?_⟩
    change hamming (A (t-d)) (tag (!b)) = d + 3 - t
    rw [← ae, ag _ _ (by omega) le_rfl]
    omega

end Hartarsky.Expansion
end

-- Source: Hartarsky/SlowGraph.lean
section
/-!
The graph is a product of the eight prefix layers and the tail cube.
Here we prove that the explicit prefix adjacency table recovers the
ordinary Boolean hypercube, including both directions of adjacency.
-/

namespace Hartarsky.Slow

inductive Zone
  | road
  | hole
  | gate (b : Bool)
  | post (b : Bool)
  | roof (b : Bool)
  deriving DecidableEq

open Zone

def code : Zone → Q 3
  | road => fun _ => false
  | hole => fun i => decide (i = 2)
  | gate b => fun i => if i = 0 then b else if i = 1 then !b else false
  | post b => fun i => if i = 0 then b else if i = 1 then !b else true
  | roof b => fun i => if i = 2 then b else true

def decode (x : Q 3) : Zone :=
  match x 0, x 1, x 2 with
  | false,false,false => road
  | false,false,true => hole
  | false,true,false => gate false
  | false,true,true => post false
  | true,false,false => gate true
  | true,false,true => post true
  | true,true,b => roof b

def layer : Zone ≃ Q 3 where
  toFun := code
  invFun := decode
  left_inv := by rintro (_ | _ | (_ | _) | (_ | _) | (_ | _)) <;> rfl
  right_inv x := by
    funext i
    unfold decode
    have small : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
      rcases small with rfl | rfl | rfl <;> first | exact h0.symm | exact h1.symm | exact h2.symm

def Across : Zone → Zone → Prop
  | road, hole | hole, road | road, gate _ | gate _, road => True
  | hole, post _ | post _, hole => True
  | gate a, post b | post a, gate b => a = b
  | gate _, roof b | roof b, gate _ => b = false
  | post _, roof b | roof b, post _ => b = true
  | roof a, roof b => a ≠ b
  | _,_ => False

lemma across_iff (a b : Zone) : Across a b ↔ hamming (code a) (code b) = 1 := by
  rcases a with _ | _ | (_ | _) | (_ | _) | (_ | _) <;>
    rcases b with _ | _ | (_ | _) | (_ | _) | (_ | _) <;>
      simp only [Across] <;> decide

abbrev Vertex (n : ℕ) := Zone × Tail n

def Edge {n : ℕ} (x y : Vertex n) : Prop :=
  (Across x.1 y.1 ∧ x.2 = y.2) ∨ (x.1 = y.1 ∧ Next x.2 y.2)

noncomputable def shuffle (n : ℕ) : Fin (n+11) ≃ Fin 3 ⊕ Coord n :=
  Fintype.equivOfCardEq (by simp [Coord]; omega)

def packed (n : ℕ) : Vertex n ≃ (Fin 3 ⊕ Coord n → Bool) :=
  (Equiv.prodCongr layer (encode n)).trans
    (Equiv.sumArrowEquivProdArrow (Fin 3) (Coord n) Bool).symm

noncomputable def standard (n : ℕ) : Vertex n ≃ Q (n+11) :=
  (packed n).trans (Equiv.arrowCongr (shuffle n).symm (Equiv.refl Bool))

lemma edge_iff {n : ℕ} (x y : Vertex n) :
    Edge x y ↔ hamming (standard n x) (standard n y) = 1 := by
  change Edge x y ↔ hamming (fun i => packed n x (shuffle n i))
    (fun i => packed n y (shuffle n i)) = 1
  rw [hamming_reindex, hamming_sum]
  change Edge x y ↔ hamming (code x.1) (code y.1) + hamming (bits x.2) (bits y.2) = 1
  have hc : code x.1 = code y.1 ↔ x.1 = y.1 := layer.injective.eq_iff
  have ht : bits x.2 = bits y.2 ↔ x.2 = y.2 := (encode n).injective.eq_iff
  rw [Nat.add_eq_one_iff, hamming_eq_zero, hamming_eq_zero, hc, ht, ← across_iff]
  exact or_comm

end Hartarsky.Slow
end

-- Source: Hartarsky/SlowTrail.lean
section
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
end

-- Source: Hartarsky/Basis.lean
section
/-!
# A guarded family of binary words

All four rows of one digit share one reserved patch. Earlier guard positions
lie outside every later patch. We obtain the two rich symbols by inverting
the finite map from a single input digit to its four pivot bits.
-/

namespace Hartarsky

open Finset

namespace Sparse.Rows

variable {b m : ℕ} (R : Rows b m)

/-- All twelve possible writes are reserved, independently of the symbol. -/
def patch (i : Fin b) : Finset (Fin m) :=
  univ.biUnion fun u => R.support (i,u)

/-- The four pivot bits of a digit. -/
def guard (i : Fin b) : Finset (Fin m) :=
  univ.image fun u => pivot R.fit (i,u)

lemma size (i : Fin b) : (R.patch i).card ≤ 12 := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _ : Fin 4, 3 := sum_le_sum (fun u _ => R.thin (i,u))
    _ ≤ 12 := by simp

lemma stable (i : Fin b) (x y : Input b) (same : ∀ j, j ≠ i → x j = y j)
    (p : Fin m) (out : p ∉ R.patch i) : R.encode x p = R.encode y p := by
  apply congrArg bit
  apply sum_congr rfl
  intro r _
  by_cases e : r.1 = i
  · have away : p ∉ R.support r := by
      intro member
      exact out (mem_biUnion.mpr ⟨r.2,mem_univ _,by rw [← e]; exact member⟩)
    simp [addend, away]
  · simp [addend, same r.1 e]

lemma outside (i j : Fin b) (lt : i.val < j.val) (p : Fin m)
    (hp : p ∈ R.guard i) : p ∉ R.patch j := by
  obtain ⟨u,_,rfl⟩ := mem_image.mp hp
  intro member
  obtain ⟨v,_,hv⟩ := mem_biUnion.mp member
  exact not_le.mpr (pos_lt lt u v) (R.later (j,v) _ hv)

lemma on_guard (i : Fin b) (x y : Input b)
    (same : ∀ j : Fin b, j.val ≤ i.val → x j = y j)
    (p : Fin m) (hp : p ∈ R.guard i) : R.encode x p = R.encode y p := by
  apply congrArg bit
  apply sum_congr rfl
  intro r _
  rcases le_or_gt r.1.val i.val with le|gt
  · simp [addend, same _ le]
  · have away : p ∉ R.support r := fun mem =>
      R.outside i r.1 gt p hp (mem_biUnion.mpr ⟨r.2,mem_univ _,mem⟩)
    simp [addend, away]

lemma blank_word (p : Fin m) : R.encode (fun _ => blank) p = false := by
  have z : R.raw (fun _ => blank) p = 0 := by
    apply sum_eq_zero
    intro r _
    simp [addend, blank, value]
  rw [encode, z]
  decide

lemma zero (i : Fin b) (x : Input b)
    (prior : ∀ j : Fin b, j.val ≤ i.val → x j = blank)
    (p : Fin m) (hp : p ∈ R.guard i) : R.encode x p = false :=
  (R.on_guard i x (fun _ => blank) prior p hp).trans (R.blank_word p)

/-- Turn on just digit i. -/
def single (i : Fin b) (d : Digit) : Input b :=
  fun j => if j = i then d else blank

def diagonal (i : Fin b) (d : Digit) : Digit :=
  fun u => R.encode (single i d) (pivot R.fit (i,u))

lemma diagonal_blank (i : Fin b) : R.diagonal i blank = blank := by
  have e : single i blank = fun _ => blank := by funext j; simp [single]
  funext u
  unfold diagonal
  rw [e]
  exact R.blank_word (pivot R.fit (i,u))

lemma diagonal_inj (i : Fin b) : Function.Injective (R.diagonal i) := by
  intro d e same
  by_contra ne
  have changed : single i d ≠ single i e := by
    intro eq
    apply ne
    simpa [single] using congrFun eq i
  obtain ⟨⟨j,u⟩,diff,move⟩ := R.movement changed
  have ji : j = i := by
    by_contra other
    exact diff (by simp [single,other])
  subst j
  exact move (congrFun same u)

/-- The first three pivot bits are set. The fourth one is available to
distinguish two symbols. -/
def good (i : Fin b) (d : Digit) : Prop :=
  ∀ u : Fin 3, R.diagonal i d u.castSucc = true

lemma rich : Rich R.good := by
  intro i
  have onto := Finite.surjective_of_injective (R.diagonal_inj i)
  obtain ⟨u,hu⟩ := onto (fun _ => true)
  obtain ⟨v,hv⟩ := onto (fun a => decide (a.val < 3))
  refine ⟨u,v,?_,?_,?_,?_,?_⟩
  · intro eq
    rw [eq, R.diagonal_blank] at hu
    exact (by decide : (false : Bool) ≠ true) (congrFun hu 0)
  · intro eq
    rw [eq, R.diagonal_blank] at hv
    exact (by decide : (false : Bool) ≠ true) (congrFun hv 0)
  · intro eq
    rw [eq, hv] at hu
    exact (by decide : (false : Bool) ≠ true) (congrFun hu 3)
  · intro a
    exact congrFun hu a.castSucc
  · intro a
    rw [hv]
    exact decide_eq_true a.isLt

lemma heavy (i : Fin b) (x : Input b)
    (prior : ∀ j : Fin b, j.val < i.val → x j = blank)
    (ready : R.good i (x i)) :
    3 ≤ ((R.guard i).filter fun p => R.encode x p = true).card := by
  have same (j : Fin b) (le : j.val ≤ i.val) : x j = single i (x i) j := by
    by_cases e : j = i
    · simp [single,e]
    · rw [prior j (lt_of_le_of_ne le (fun h => e (Fin.ext h)))]
      simp [single,e]
  have three : (univ : Finset (Fin 3)).card = 3 := by simp
  apply three.ge.trans
  apply card_le_card_of_injOn (fun a : Fin 3 => pivot R.fit (i,a.castSucc)) _
    (by
      intro u _ v _ e
      have pair := pivot_inj R.fit e
      have eq : u.castSucc = v.castSucc := congrArg Prod.snd pair
      have valEq := congrArg Fin.val eq
      exact Fin.ext valEq)
  intro u _
  have mem : pivot R.fit (i,u.castSucc) ∈ R.guard i :=
    mem_image.mpr ⟨u.castSucc,mem_univ _,rfl⟩
  exact mem_filter.mpr ⟨mem,
    (R.on_guard i x (single i (x i)) same _ mem).trans (ready u)⟩

def code : BlockCode b m where
  encode := R.encode
  guard := R.guard
  patch := R.patch
  good := R.good
  rich := R.rich
  distance := R.distance
  size := R.size
  stable := R.stable
  outside := R.outside
  zero := R.zero
  heavy := R.heavy

end Sparse.Rows

/-- Explicit parameters for the sparse-word construction. -/
theorem basis_for (m : ℕ) (hm : 7 ≤ m) :
    ∃ b : ℕ, 1 ≤ b ∧ 2^m ≤ 16 * (m+1) * 16^b ∧ Nonempty (BlockCode b m) := by
  obtain ⟨h,b,fit,room,positive,count⟩ := Sparse.parameters hm
  obtain ⟨t⟩ := Sparse.table_exists (by omega : h ≤ m) room
  obtain ⟨R⟩ := Sparse.rows_exist t fit
  exact ⟨b,positive,count,⟨R.code⟩⟩

/-- Guarded distance-three words in every sufficiently large raw dimension. -/
theorem basis : ∃ A m₀ : ℕ, 1 ≤ A ∧ 1 ≤ m₀ ∧ ∀ m, m₀ ≤ m →
    ∃ b, 1 ≤ b ∧ 2^m ≤ A * (m+1) * 16^b ∧ Nonempty (BlockCode b m) :=
  ⟨16,7,by decide,by decide,basis_for⟩

end Hartarsky
end

-- Source: Hartarsky/TraceBound.lean
section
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
end

-- Source: Hartarsky/Expansion.lean
section
/-!
# From separated faces to a spread-three open path

Induct backwards over a nonempty sequence of labels. Prepend a data
geodesic and then a three-bit geodesic, alternating the tag on the data
runs. There is also a three-bit run at the final label. Each time in
the remaining path has a witness face. A witness starting at its first
label carries the exact initial distance and the opposite tag. Every
other witness is disjoint from the edge being prepended.
-/

namespace Hartarsky

namespace Expansion

variable {ι : Type} [Fintype ι] {n : ℕ}

/-- A point on the initial data run comes with its exact elapsed data
distance. Every point thereafter can use a face starting strictly later. -/
structure Track (f : Fin (n+1) → ι → Bool) (b : Bool) (L : ℕ)
    (P : ℕ → Node ι) : Prop extends Good L P where
  first : P 0 = (f 0, tag b)
  face : ∀ t, t ≤ L → ∃ i j : Fin (n+1),
    i.val ≤ j.val ∧ j.val ≤ i.val + 1 ∧ Between (f i) (f j) (P t).1 ∧
      (i.val = 0 → (P t).2 = tag b ∧ hamming (f 0) (P t).1 = t)

def shift (f : Fin (n+2) → ι → Bool) (i : Fin (n+1)) := f i.succ

theorem shift_sep {f : Fin (n+2) → ι → Bool} (sep : Separated f) : Separated (shift f) := by
  intro i j p q ij ji pq qp jp
  exact sep i.succ j.succ p.succ q.succ
    (Nat.succ_le_succ ij) (Nat.succ_le_succ ji) (Nat.succ_le_succ pq)
    (Nat.succ_le_succ qp) (Nat.succ_lt_succ jp)

variable {f : Fin (n+2) → ι → Bool} {b : Bool} {L : ℕ} {P R : ℕ → Node ι}

/-- Only the first data run of the tail can share a witness label with
the new run. In this case use the three-bit gap or an exact distance
through the common endpoint. -/
theorem crossing (sep : Separated f) (run : Run (f 0) (shift f 0) b P)
    (tail : Track (shift f) (!b) L R) (s t : ℕ)
    (hs : s ≤ hamming (f 0) (shift f 0) + 3) (ht : t ≤ L) :
    min 3 (hamming (f 0) (shift f 0) + 3 - s + t) ≤ gap (P s) (R t) := by
  obtain ⟨i, j, lo, hi, face, head⟩ := tail.face t ht
  by_cases h : i.val = 0
  · obtain ⟨tag_eq, dist_eq⟩ := head h
    by_cases sd : s ≤ hamming (f 0) (shift f 0)
    · rw [gap, (run.data s sd).2, tag_eq, tag_gap]
      omega
    · obtain ⟨data_eq, aux_eq⟩ := run.aux s (by omega) hs
      rw [gap, data_eq, tag_eq, dist_eq, aux_eq]
      omega
  · have in_face : Between (f 0) (shift f 0) (P s).1 := by
      by_cases sd : s ≤ hamming (f 0) (shift f 0)
      · exact (run.data s sd).1
      · rw [(run.aux s (by omega) hs).1]
        exact fun _ e => e.symm
    have far := sep 0 (Fin.succ (0 : Fin (n+1))) i.succ j.succ
      (by simp) (by simp) (Nat.succ_le_succ lo) (Nat.succ_le_succ hi)
      (Nat.succ_lt_succ (Nat.pos_of_ne_zero h))
      (P s).1 (R t).1 in_face face
    unfold gap
    omega

/-- Prepending the two-part run preserves the strengthened invariant.
Points in the auxiliary part use the singleton at the second label. -/
theorem prepend_track (sep : Separated f) (run : Run (f 0) (shift f 0) b P)
    (tail : Track (shift f) (!b) L R) :
    Track f b (hamming (f 0) (shift f 0) + 3 + L)
      (join (hamming (f 0) (shift f 0) + 3) P R) := by
  have he := run.last.trans tail.first.symm
  refine ⟨prepend he run.geo tail.toGood (crossing sep run tail), ?_, ?_⟩
  · rw [join_left he (Nat.zero_le _), run.first]
  · intro t ht
    by_cases h : t ≤ hamming (f 0) (shift f 0) + 3
    · rw [join_left he h]
      by_cases hd : t ≤ hamming (f 0) (shift f 0)
      · obtain ⟨hf, hb⟩ := run.data _ hd
        refine ⟨0, Fin.succ (0 : Fin (n+1)), by simp, by simp, hf, fun _ => ⟨hb, ?_⟩⟩
        have eq := run.geo 0 t (Nat.zero_le _) h
        rw [run.first, gap] at eq
        simpa [hb] using eq
      · obtain ⟨hy, _⟩ := run.aux _ (by omega) h
        refine ⟨Fin.succ (0 : Fin (n+1)), Fin.succ (0 : Fin (n+1)),
          le_rfl, Nat.le_succ _, ?_, by simp⟩
        rw [hy]
        exact fun _ _ => rfl
    · rw [join_right (le_of_not_ge h)]
      obtain ⟨i, j, lo, hi, hf, _⟩ := tail.face (t-(hamming (f 0) (shift f 0) + 3))
        (by omega)
      exact ⟨i.succ, j.succ, Nat.succ_le_succ lo, Nat.succ_le_succ hi, hf, by simp⟩

/-- Singletons supply the zero-edge base case. Every label transition
contributes at least three data changes and three auxiliary changes. -/
theorem track_exists (f : Fin (n+1) → ι → Bool) (b : Bool) (sep : Separated f) :
    ∃ L, 6*n ≤ L ∧ ∃ P, Track f b L P := by
  induction n generalizing b with
  | zero =>
    refine ⟨0, le_rfl, (fun _ => (f 0, tag b)), ?_⟩
    refine ⟨⟨fun i hi => False.elim (by omega), ?_⟩, rfl, ?_⟩
    · intro i j hij hj
      omega
    · intro t ht
      refine ⟨0, 0, le_rfl, Nat.le_succ _, fun _ _ => rfl, fun _ => ⟨rfl, ?_⟩⟩
      simp [Nat.eq_zero_of_le_zero ht]
  | succ n ih =>
    obtain ⟨L, hL, R, tail⟩ := ih (shift f) (!b) (shift_sep sep)
    obtain ⟨P, run⟩ := run_exists (f 0) (shift f 0) b
    have far : 3 ≤ hamming (f 0) (shift f 0) :=
      sep 0 0 (Fin.succ (0 : Fin (n+1))) (Fin.succ (0 : Fin (n+1)))
        le_rfl (Nat.le_succ _) le_rfl (Nat.le_succ _) (by simp)
        _ _ (fun _ _ => rfl) (fun _ _ => rfl)
    exact ⟨_, by omega, _, prepend_track sep run tail⟩

/-- The coordinate permutation is simultaneous for every point. -/
def pack (e : Fin (Fintype.card ι + 3) ≃ ι ⊕ Fin 3) (x : Node ι) :
    Q (Fintype.card ι + 3) := fun i => Sum.elim x.1 x.2 (e i)

theorem pack_gap (e : Fin (Fintype.card ι + 3) ≃ ι ⊕ Fin 3) (x y : Node ι) :
    hamming (pack e x) (pack e y) = gap x y := by
  unfold pack
  rw [hamming_reindex e (Sum.elim x.1 x.2) (Sum.elim y.1 y.2), hamming_sum]
  rfl

theorem Good.toCube (g : Good L P) : ∃ S, IsThreeSnake (Fintype.card ι + 3) L S := by
  let e : Fin (Fintype.card ι + 3) ≃ ι ⊕ Fin 3 :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨fun i => pack e (P i.val), ?_, ?_⟩
  · intro i j hij
    rw [pack_gap, ← hij]
    exact g.step i.val (by omega)
  · intro i j
    rcases le_total i.val j.val with h|h
    · rw [pack_gap, Nat.dist_eq_sub_of_le h]
      exact g.spread _ _ h (by omega)
    · rw [hamming_comm, pack_gap, Nat.dist_comm, Nat.dist_eq_sub_of_le h]
      exact g.spread _ _ h (by omega)

end Expansion

/-- Every edge of a separated open label sequence can be expanded to
at least six unit steps using three additional coordinates in total. -/
theorem expand_six {ι : Type} [Fintype ι] {n : ℕ}
    (f : Fin (n+1) → ι → Bool) (sep : Separated f) :
    ∃ L, 6*n ≤ L ∧ ∃ P, IsThreeSnake (Fintype.card ι + 3) L P := by
  obtain ⟨L, hL, P, path⟩ := Expansion.track_exists f false sep
  exact ⟨L, hL, path.toGood.toCube⟩

/-- Expansion interface, with length measured in edges. -/
theorem expand {ι : Type} [Fintype ι] {k : ℕ} (f : Fin k → ι → Bool)
    (hk : 2 ≤ k) (sep : Separated f) :
    ∃ L, k ≤ L + 1 ∧ ∃ P, IsThreeSnake (Fintype.card ι + 3) L P := by
  cases k with
  | zero => omega
  | succ n =>
    obtain ⟨L, hL, snake⟩ := expand_six f sep
    exact ⟨L, by omega, snake⟩

end Hartarsky
end

-- Source: Hartarsky/SlowDelay.lean
section
/-!
For the first L−2 rounds the state is exactly the seeds and the path
segment with index at most t.  We prove the exclusion and inclusion
directions separately.
-/

namespace Hartarsky.Slow

open Finset Zone

variable {n L : ℕ} (P : Fin (L + 1) → Q n) (m : Pairing n)

/-- Prefix 000 holds the road, 001 is initially vacant, 010 and 100
hold matched pairs, 011 and 101 hold the empty tail, and 110 and 111
are completely occupied. -/
def Stage (t : ℕ) (v : Vertex n) : Prop :=
  match v.1 with
  | road => Core P t v.2
  | hole => False
  | gate _ => m.Block v.2
  | post _ => v.2 = ∅
  | roof _ => True

def seed (v : Vertex n) : Prop := Stage P m 0 v

variable {P m} {t : ℕ} {X : Tail n} {v : Vertex n} {b : Bool}

lemma Stage.mono (h : Stage P m t v) : Stage P m (t+1) v := by
  rcases v with ⟨z,Y⟩
  cases z
  · exact Core.mono h
  all_goals exact h

/-- Exclude one specified neighbour. At most one other choice cannot
supply three distinct active neighbours. -/
lemma scarce {V : Type} {E : V → V → Prop} {S : V → Prop} {x : V}
    (y : V) (R : V → Prop)
    (alt : ∀ z, E x z → S z → z ≠ y → R z)
    (uniq : ∀ z w, R z → R w → z = w) : ¬ Tri E S x := by
  rintro ⟨a,d,c,ad,ac,dc,ea,ed,ec,sa,sd,sc⟩
  by_cases ay : a = y
  · subst a
    exact dc (uniq d c (alt d ed sd ad.symm) (alt c ec sc ac.symm))
  by_cases dy : d = y
  · subst d
    exact ac (uniq a c (alt a ea sa ay) (alt c ec sc dc.symm))
  · exact ad (uniq a d (alt a ea sa ay) (alt d ed sd dy))

lemma next_empty {X : Tail n} (h : Next X ∅) : X.card = 1 := by
  have := h.card
  rw [card_empty] at this
  omega

lemma hole_options (e : Edge (hole,X) v) (s : Stage P m t v) :
    (v = (road,X) ∧ Core P t X) ∨ (∃ a, v = (post a,X) ∧ X = ∅) := by
  rcases v with ⟨z,Y⟩
  rcases e with ⟨ha,rfl⟩ | ⟨rfl,_⟩
  · cases z <;> simp [Across] at ha
    · exact .inl ⟨rfl,s⟩
    · exact .inr ⟨_,rfl,s⟩
  · exact False.elim s

lemma hole_quiet : ¬ Tri Edge (Stage P m t) (hole,X) := by
  rintro ⟨a,d,c,ad,ac,dc,ea,ed,ec,sa,sd,sc⟩
  by_cases emp : X = ∅
  · have options {w : Vertex n} (e : Edge (hole,X) w) (s : Stage P m t w) :
        w = (post false,X) ∨ w = (post true,X) := by
      rcases hole_options e s with ⟨_,h⟩ | ⟨b,rfl,_⟩
      · exact (h.ne_empty emp).elim
      · cases b <;> simp
    exact not_three _ _ ad ac dc (options ea sa) (options ed sd) (options ec sc)
  · have only {w : Vertex n} (e : Edge (hole,X) w) (s : Stage P m t w) :
        w = (road,X) := by
      rcases hole_options e s with ⟨h,_⟩ | ⟨_,_,h⟩
      · exact h
      · exact (emp h).elim
    exact ad ((only ea sa).trans (only ed sd).symm)

def PostAlt (m : Pairing n) (b : Bool) (X : Tail n) (w : Vertex n) : Prop :=
  (m.Block X ∧ w = (gate b,X)) ∨ (Next X ∅ ∧ w = (post b,∅))

lemma post_options (e : Edge (post b,X) v) (s : Stage P m t v) (d : v ≠ (roof true,X)) :
    PostAlt m b X v := by
  rcases v with ⟨z,Y⟩
  rcases e with ⟨ha,rfl⟩ | ⟨rfl,ex⟩
  · cases z <;> simp [Across] at ha
    · exact False.elim s
    · subst b
      exact .inl ⟨s,rfl⟩
    · exact (d (by rw [ha])).elim
  · change Y = ∅ at s
    subst Y
    exact .inr ⟨ex,rfl⟩

lemma post_quiet : ¬ Tri Edge (Stage P m t) (post b,X) := by
  refine scarce (roof true,X) (PostAlt m b X) (fun _ => post_options) ?_
  intro z w hz hw
  rcases hz with ⟨hz,rfl⟩ | ⟨hz,rfl⟩ <;> rcases hw with ⟨hw,rfl⟩ | ⟨hw,rfl⟩
  · rfl
  · have := m.size hz
    have := next_empty hw
    omega
  · have := m.size hw
    have := next_empty hz
    omega
  · rfl

def GateAlt (P : Fin (L+1) → Q n) (m : Pairing n) (t : ℕ) (b : Bool)
    (X : Tail n) (w : Vertex n) : Prop :=
  (Core P t X ∧ w = (road,X)) ∨
  (X = ∅ ∧ w = (post b,X)) ∨
  (∃ Y, m.Block Y ∧ Next X Y ∧ w = (gate b,Y))

lemma gate_options (e : Edge (gate b,X) v) (s : Stage P m t v) (d : v ≠ (roof false,X)) :
    GateAlt P m t b X v := by
  rcases v with ⟨z,Y⟩
  rcases e with ⟨ha,rfl⟩ | ⟨rfl,ex⟩
  · cases z <;> simp [Across] at ha
    · exact .inl ⟨s,rfl⟩
    · subst b
      exact .inr (.inl ⟨s,rfl⟩)
    · exact (d (by rw [ha])).elim
  · exact .inr (.inr ⟨Y,s,ex,rfl⟩)

lemma Pairing.nonempty_base {Y : Tail n} (hy : m.Block Y) (xy : Next X Y) : X ≠ ∅ := by
  rintro rfl
  have := m.size hy
  have := next_empty xy.symm
  omega

variable (hs : IsThreeSnake n L P)
include hs

lemma gate_quiet (ht : t + 3 ≤ L) : ¬ Tri Edge (Stage P m t) (gate b,X) := by
  refine scarce (roof false,X) (GateAlt P m t b X) (fun _ => gate_options) ?_
  intro z w hz hw
  rcases hz with ⟨hz,rfl⟩ | ⟨hz,rfl⟩ | ⟨Y,hy,xy,rfl⟩ <;>
    rcases hw with ⟨hw,rfl⟩ | ⟨hw,rfl⟩ | ⟨Z,hz',xz,rfl⟩
  · rfl
  · exact (hz.ne_empty hw).elim
  · exact (Core.no_near_block hs hz ht m hz' xz).elim
  · exact (hw.ne_empty hz).elim
  · rfl
  · exact (Pairing.nonempty_base hz' xz hz).elim
  · exact (Core.no_near_block hs hw ht m hy xy).elim
  · exact (Pairing.nonempty_base hy xy hw).elim
  · rw [m.common hy hz' xy xz]

omit hs in
lemma road_options (e : Edge (road,X) v) (s : Stage P m t v) :
    (∃ b, v = (gate b,X) ∧ m.Block X) ∨
    (∃ Y, v = (road,Y) ∧ Next X Y ∧ Core P t Y) := by
  rcases v with ⟨z,Y⟩
  rcases e with ⟨ha,rfl⟩ | ⟨rfl,ex⟩
  · cases z <;> simp [Across] at ha
    · exact False.elim s
    · exact .inl ⟨_,rfl,s⟩
  · exact .inr ⟨Y,rfl,ex,s⟩

lemma road_step (ht : t + 3 ≤ L) (tri : Tri Edge (Stage P m t) (road,X)) :
    Core P (t+1) X := by
  obtain ⟨a,d,c,ad,ac,dc,ea,ed,ec,sa,sd,sc⟩ := tri
  by_cases block : m.Block X
  · have choices {w : Vertex n} (e : Edge (road,X) w) (s : Stage P m t w) :
        w = (gate false,X) ∨ w = (gate true,X) := by
      rcases road_options e s with ⟨b,rfl,_⟩ | ⟨_,_,xy,h⟩
      · cases b <;> simp
      · exact (Core.no_near_block hs h ht m block xy.symm).elim
    exact (not_three _ _ ad ac dc (choices ea sa) (choices ed sd) (choices ec sc)).elim
  · have same {w : Vertex n} (e : Edge (road,X) w) (s : Stage P m t w) :
        ∃ Y, w = (road,Y) ∧ Next X Y ∧ Core P t Y := by
      apply (road_options e s).resolve_left
      rintro ⟨_,_,h⟩
      exact block h
    obtain ⟨A,rfl,xa,ha⟩ := same ea sa
    obtain ⟨B,rfl,xb,hb⟩ := same ed sd
    obtain ⟨C,rfl,xc,hc⟩ := same ec sc
    exact core_step hs (fun h => ad (by rw [h])) (fun h => ac (by rw [h]))
      (fun h => dc (by rw [h])) xa xb xc ha hb hc

lemma stage_step (ht : t + 3 ≤ L) (tri : Tri Edge (Stage P m t) v) :
    Stage P m (t+1) v := by
  rcases v with ⟨z,Y⟩
  cases z
  · exact road_step hs ht tri
  · exact (hole_quiet tri).elim
  · exact (gate_quiet hs ht tri).elim
  · exact (post_quiet tri).elim
  · trivial

lemma delayed (ht : t + 2 ≤ L) (h : reach Edge (seed P m) t v) : Stage P m t v := by
  induction t generalizing v with
  | zero => exact h
  | succ t ih =>
    have prev : ∀ w, reach Edge (seed P m) t w → Stage P m t w :=
      fun _ h' => ih (by omega) h'
    rcases h with old | ⟨a,d,c,ad,ac,dc,ea,ed,ec,sa,sd,sc⟩
    · exact (prev _ old).mono
    · exact stage_step hs (by omega)
        ⟨a,d,c,ad,ac,dc,ea,ed,ec,prev _ sa,prev _ sd,prev _ sc⟩

omit hs in
lemma persist {V : Type} {E : V → V → Prop} {S : V → Prop} {w : V}
    {s t : ℕ} (h : s ≤ t) (active : reach E S s w) : reach E S t w := by
  induction t, h using Nat.le_induction with
  | base => exact active
  | succ u _ ih => exact Or.inl ih

omit hs in
lemma initially (s : seed P m v) (t : ℕ) : reach Edge (seed P m) t v :=
  persist (Nat.zero_le t) s

omit hs in
lemma fork_initial (P : Fin (L+1) → Q n) (m : Pairing n) (i : Index L) (b : Bool) :
    seed P m (road,fork P i b) := Or.inr ⟨i,b,rfl⟩

omit hs in
lemma fork_not_path (P : Fin (L+1) → Q n) (i j : Index L) (b : Bool) :
    fork P i b ≠ path P j := by
  intro h
  have u : port n i.val b ∈ fork P i b := mem_insert_self _ _
  rw [h] at u
  exact no_port _ _ _ _ u

omit hs in
lemma horizontal {z : Zone} {Y : Tail n} (e : Next X Y) :
    Edge (z,X) (z,Y) := .inr ⟨rfl,e⟩

omit hs in
lemma vertical {z w : Zone} (e : Across z w) : Edge (z,X) (w,X) := .inl ⟨e,rfl⟩

omit hs in
lemma distinct_tails {z : Zone} {Y : Tail n} (h : X ≠ Y) :
    (z,X) ≠ (z,Y) := fun e => h (congrArg Prod.snd e)

/-- The two support sites and the previous path site suffice in every
round, including rounds past the interval in the delay lemma. -/
lemma path_active (m : Pairing n) (i : Index L) :
    reach Edge (seed P m) i.val (road,path P i) := by
  induction i using Fin.induction with
  | zero => exact Or.inl ⟨0,by simp,rfl⟩
  | succ i ih =>
    refine Or.inr ⟨(road,fork P i.succ false), (road,fork P i.succ true),
      (road,path P i.castSucc), distinct_tails (fork_ne P _),
      distinct_tails (fork_not_path _ _ _ _), distinct_tails (fork_not_path _ _ _ _),
      horizontal (fork_next _ _ _), horizontal (fork_next _ _ _),
      horizontal (path_next hs rfl).symm,
      initially (fork_initial _ _ _ _) _, initially (fork_initial _ _ _ _) _, ih⟩

lemma activated (h : Stage P m t v) : reach Edge (seed P m) t v := by
  by_cases init : seed P m v
  · exact initially init t
  rcases v with ⟨z,Y⟩
  cases z
  · rcases h with ⟨i,hi,rfl⟩ | s
    · exact persist hi (path_active hs m i)
    · exact (init (Or.inr s)).elim
  all_goals exact (init h).elim

theorem exact_stage (ht : t + 2 ≤ L) (v : Vertex n) :
    reach Edge (seed P m) t v ↔ Stage P m t v :=
  ⟨delayed hs ht, activated hs⟩

theorem late (hL : 4 ≤ L) (m : Pairing n) :
    ∃ v, ¬ reach Edge (seed P m) (L-2) v :=
  ⟨(hole,∅), fun h => delayed hs (by omega) h⟩

end Hartarsky.Slow
end

-- Source: Hartarsky/LongSnake.lean
section
namespace Hartarsky

private theorem length_of_labels {ι : Type} [Fintype ι] {k : ℕ}
    (a : Fin k → ι → Bool) (h : Separated a) (hk : 0 < k) :
    ∃ L, 6 * (k-1) ≤ L ∧ ∃ P, IsThreeSnake (Fintype.card ι + 3) L P := by
  cases k with
  | zero => omega
  | succ n => exact expand_six a h

private theorem encode_walk {b m k : ℕ} (B : BlockCode b m)
    (f : Fin k → Input b) (hf : Function.Injective f)
    (jump : ∀ i j : Fin k, i.val+1 = j.val → ∃ u, Jump B.good (f i) (f j) u)
    (hk : 16 ≤ k) :
    ∃ L, 32*k ≤ L ∧ ∃ P, IsThreeSnake (m+30) L P := by
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨a,h⟩ := Schedule.labels B f hf jump
    obtain ⟨L,hL,s⟩ := length_of_labels a h (by omega)
    rw [Schedule.width] at s
    exact ⟨L,by omega,s⟩

/-- The finite, unconditional spread-three bound, in every dimension from 37. -/
theorem long_snake_for (n : ℕ) (hn : 37 ≤ n) :
    ∃ L, 4 ≤ L ∧ 2^n ≤ 2^29 * n * L ∧ ∃ P, IsThreeSnake n L P := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+30 := ⟨n-30,by omega⟩
  obtain ⟨b,hb,hsize,⟨B⟩⟩ := basis_for m (by omega)
  obtain ⟨f,hf,jumps⟩ := traversal hb B.good B.rich
  have hk : 16 ≤ 16^b := by
    simpa only [pow_one] using Nat.pow_le_pow_right (n := 16) (by decide) hb
  obtain ⟨L,hl,s⟩ := encode_walk B f hf jumps hk
  refine ⟨L,by omega,?_,s⟩
  calc
    2^(m+30) = 2^m * 2^30 := pow_add _ _ _
    _ ≤ 16 * (m+1) * 16^b * 2^30 := Nat.mul_le_mul_right _ hsize
    _ = 2^29 * (m+1) * (32 * 16^b) := by ring
    _ ≤ 2^29 * (m+30) * L := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hl

theorem long_snake : ∃ K n₀ : ℕ, 1 ≤ K ∧ 1 ≤ n₀ ∧
    ∀ n, n₀ ≤ n → ∃ L, 4 ≤ L ∧ 2^n ≤ K * n * L ∧ ∃ P, IsThreeSnake n L P :=
  ⟨2^29,37,by decide,by decide,long_snake_for⟩

end Hartarsky
end

-- Source: Hartarsky/SlowFill.lean
section
/-!
Eventual filling is independent of any claim about the exact state after
round L−2. We first open both gate layers using the final path site and
the matched pairs. The other layers then fill by ordinary one-bit moves.
-/

namespace Hartarsky.Slow

open Finset Zone

variable {n L : ℕ} {P : Fin (L+1) → Q n} {m : Pairing n}
  {u v w x : Vertex n} {b : Bool} {X : Tail n}

abbrev Live (P : Fin (L+1) → Q n) (m : Pairing n) (x : Vertex n) : Prop :=
  ∃ t, reach Edge (seed P m) t x

lemma from_seed (h : seed P m x) : Live P m x := ⟨0,h⟩

lemma fire (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (xu : Edge x u) (xv : Edge x v) (xw : Edge x w)
    (su : Live P m u) (sv : Live P m v) (sw : Live P m w) : Live P m x := by
  obtain ⟨i,si⟩ := su
  obtain ⟨j,sj⟩ := sv
  obtain ⟨k,sk⟩ := sw
  let t := max i (max j k)
  exact ⟨t+1,Or.inr ⟨u,v,w,uv,uw,vw,xu,xv,xw,persist (by unfold t; omega) si,
    persist (by unfold t; omega) sj,persist (by unfold t; omega) sk⟩⟩

lemma single_empty (i : Coord n) : Next ∅ {i} := next_insert (by simp)

lemma full_roof : Live P m (roof b,X) := from_seed trivial

lemma empty_post : Live P m (post b,∅) := from_seed rfl

lemma paired_gate (i : Coord n) : Live P m (gate b,{i,m.mate i}) :=
  from_seed (m.own i)

variable (hs : IsThreeSnake n L P)
include hs

lemma flag_road (m : Pairing n) : Live P m (road,{flag n}) := by
  rw [← endpoint P]
  exact ⟨_,path_active hs m (Fin.last L)⟩

lemma flag_gate (m : Pairing n) (b : Bool) : Live P m (gate b,{flag n}) := by
  refine fire (u := (road,{flag n})) (v := (roof false,{flag n}))
    (w := (gate b,{flag n,m.mate (flag n)})) (by simp) (by simp) (by simp)
    (vertical trivial) (vertical rfl) (horizontal (m.pair_singleton _))
    (flag_road hs m) full_roof (paired_gate _)

lemma empty_gate (m : Pairing n) (b : Bool) : Live P m (gate b,∅) := by
  refine fire (u := (post b,∅)) (v := (roof false,∅)) (w := (gate b,{flag n}))
    (by simp) (by simp) (by simp)
    (vertical rfl) (vertical rfl) (horizontal (single_empty _))
    empty_post full_roof (flag_gate hs m b)

lemma single_gate (m : Pairing n) (b : Bool) (i : Coord n) : Live P m (gate b,{i}) := by
  refine fire (u := (gate b,∅)) (v := (roof false,{i})) (w := (gate b,{i,m.mate i}))
    (by simp) (distinct_tails (nonempty_iff_ne_empty.mp (insert_nonempty _ _)).symm) (by simp)
    (horizontal (single_empty _).symm) (vertical rfl) (horizontal (m.pair_singleton _))
    (empty_gate hs m b) full_roof (paired_gate _)

lemma full_gate (m : Pairing n) (b : Bool) (X : Tail n) : Live P m (gate b,X) := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases hp : 1 < X.card
    · obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp hp
      have d : X.erase i ≠ X.erase j := fun e => ne (X.erase_injOn hi hj e)
      refine fire (u := (gate b,X.erase i)) (v := (gate b,X.erase j)) (w := (roof false,X))
        (distinct_tails d) (by simp) (by simp) (horizontal (Next.erase hi))
        (horizontal (Next.erase hj)) (vertical rfl)
        (ih _ (erase_ssubset hi)) (ih _ (erase_ssubset hj)) full_roof
    · by_cases e : X = ∅
      · subst X
        exact empty_gate hs m b
      have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
      obtain ⟨i,rfl⟩ := card_eq_one.mp (show X.card = 1 by omega)
      exact single_gate hs m b i

omit hs in
lemma spread_layer {z a d : Zone}
    (az : a ≠ z) (dz : d ≠ z) (ad : a ≠ d) (za : Across z a) (zd : Across z d)
    (fa : ∀ Y, Live P m (a,Y)) (fd : ∀ Y, Live P m (d,Y))
    (start : Live P m (z,∅)) (X : Tail n) : Live P m (z,X) := by
  induction X using Finset.induction_on with
  | empty => exact start
  | insert i Y hi ih =>
    exact fire (u := (a,insert i Y)) (v := (d,insert i Y)) (w := (z,Y))
      (by simp [ad]) (by simp [az]) (by simp [dz]) (vertical za) (vertical zd)
      (horizontal (next_insert hi).symm) (fa _) (fd _) ih

lemma empty_road (m : Pairing n) : Live P m (road,∅) := by
  exact fire (u := (gate false,∅)) (v := (gate true,∅)) (w := (road,{flag n}))
    (by simp) (by simp) (by simp)
    (vertical trivial) (vertical trivial) (horizontal (single_empty _))
    (empty_gate hs m _) (empty_gate hs m _) (flag_road hs m)

lemma full_road (m : Pairing n) (X : Tail n) : Live P m (road,X) :=
  spread_layer (z := road) (a := gate false) (d := gate true)
    (by simp) (by simp) (by simp) trivial trivial
    (full_gate hs m _) (full_gate hs m _) (empty_road hs m) X

lemma full_post (m : Pairing n) (b : Bool) (X : Tail n) : Live P m (post b,X) :=
  spread_layer (z := post b) (a := gate b) (d := roof true)
    (by simp) (by simp) (by simp) rfl rfl
    (full_gate hs m _) (fun _ => full_roof) empty_post X

lemma full_hole (m : Pairing n) (X : Tail n) : Live P m (hole,X) :=
  fire (u := (road,X)) (v := (post false,X)) (w := (post true,X))
    (by simp) (by simp) (by simp) (vertical trivial) (vertical trivial) (vertical trivial)
    (full_road hs m _) (full_post hs m _ _) (full_post hs m _ _)

theorem eventual (m : Pairing n) (x : Vertex n) : ∃ t, reach Edge (seed P m) t x := by
  rcases x with ⟨z,X⟩
  cases z
  · exact full_road hs m X
  · exact full_hole hs m X
  · exact full_gate hs m _ X
  · exact full_post hs m _ X
  · exact full_roof

end Hartarsky.Slow
end

-- Source: Hartarsky/SlowProcess.lean
section
/-!
Reduction from a 3-snake to slow threshold-three bootstrap percolation.
The paired tail construction gives the required bound with room to spare:
the empty prefix 001 has no active site even one round past the exact
description of the state. No assumption on the later order is needed.
-/

namespace Hartarsky

open Slow

theorem slow_process_bound {n L : ℕ} (hn : Even n) (hL : 2 ≤ L)
    (P : Fin (L+1) → Q n) (hs : IsThreeSnake n L P) : L ≤ M 3 (n+11) := by
  let m := pairing hn
  have prev : ∀ v, reach Edge (seed P m) (L-2) v → Stage P m (L-2) v :=
    fun _ => delayed hs (by omega)
  have late' : ∃ v, ¬ reach Edge (seed P m) (L-2+1) v := by
    refine ⟨(Zone.hole,∅), ?_⟩
    rintro (old | ⟨a,b,c,ab,ac,bc,ea,eb,ec,sa,sb,sc⟩)
    · exact prev _ old
    · exact hole_quiet (P := P) (m := m) (X := ∅) (t := L-2)
        ⟨a,b,c,ab,ac,bc,ea,eb,ec,prev _ sa,prev _ sb,prev _ sc⟩
  have bound := slow_transfer Edge (seed P m) (standard n) edge_iff late' (eventual hs m)
  omega

/-- A paired-tail variant of the slow-process reduction. -/
theorem slow_process {n L : ℕ} (hn : Even n) (hL : 4 ≤ L)
    (P : Fin (L+1) → Q n) (hs : IsThreeSnake n L P) : L ≤ M 3 (n+11) + 2 :=
  (slow_process_bound hn (by omega) P hs).trans (Nat.le_add_right _ _)

end Hartarsky
end

-- Source: Hartarsky/Lower.lean
section
namespace Hartarsky

/-- Discard at most one dimension for parity. Grow that dimension back
by duplication before filling outside the threshold-three subcube. -/
theorem lower (r d : ℕ) (hr : 3 ≤ r) (hd : r+46 ≤ d) :
    2^d ≤ 2^(r+38) * d * M r d := by
  let q := d - (r-3)
  let n := 2 * ((q-11) / 2)
  have hq : 49 ≤ q := by unfold q; omega
  have hn : 37 ≤ n := by unfold n; omega
  have even : Even n := ⟨(q-11)/2, two_mul _⟩
  have parity : q = n+11 ∨ q = n+12 := by unfold n; omega
  have eq : d = q+(r-3) := by unfold q; omega
  obtain ⟨L,hL,hsize,P,hP⟩ := long_snake_for n hn
  have step₁ : M 3 (n+11) ≤ M 3 q := by
    rcases parity with e | e
    · rw [e]
    · rw [e]
      exact duplicate 3 (n+11)
  have step₂ : M 3 q ≤ M r d := by
    have h := raise_threshold 3 q (r-3)
    rw [show 3+(r-3) = r by omega, ← eq] at h
    exact h
  have length : L ≤ M r d :=
    (slow_process_bound even (by omega) P hP).trans (step₁.trans step₂)
  calc
    2^d ≤ 2^(r+9+n) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 2^(r+9) * 2^n := pow_add _ _ _
    _ ≤ 2^(r+9) * (2^29 * n * L) := Nat.mul_le_mul_left _ hsize
    _ = 2^(r+38) * n * L := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← pow_add]
    _ ≤ 2^(r+38) * d * M r d := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) length

end Hartarsky
end

-- Source: Hartarsky/Main.lean
section
/-!
# Hartarsky, Conjecture 14

The lower construction uses 30 extra snake coordinates, eleven for
the delayed process, at most one for parity and r−3 for the threshold.
The bounds are uniform in d for each fixed r.
-/
namespace Hartarsky

/-- Maximal completion time for the synchronous r-neighbour process
on the d-dimensional hypercube, for every fixed r at least three. -/
theorem conjecture14 (r : ℕ) (hr : 3 ≤ r) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
        c * ((2 : ℝ) ^ d / (d : ℝ)) ≤ (M r d : ℝ) ∧
        (M r d : ℝ) ≤ C * ((2 : ℝ) ^ d / (d : ℝ)) := by
  refine ⟨1 / (2 : ℝ)^(r+38), 2 * (r : ℝ) + 1, by positivity, by positivity,
    r+46, by omega, ?_⟩
  intro d hd
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk : 0 < (2 : ℝ)^(r+38) := by positivity
  constructor
  · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hk, div_le_iff₀ hd',
      mul_assoc, mul_comm (M r d : ℝ)]
    exact_mod_cast lower r d hr hd
  · rw [← mul_div_assoc, le_div_iff₀ hd', mul_comm (M r d : ℝ)]
    exact_mod_cast upper r d (by omega)

end Hartarsky
end

-- Source: Hartarsky.lean
section

end

-- Source: Hartarsky/Clocks.lean
section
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
end

-- Source: Hartarsky/Examples.lean
section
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
end

-- Source: Hartarsky/Audit.lean
section
/-!
# Public statement and dependency inspection

The type below uses the original binder order, with the maximum
fully qualified. Its entire proof is one application of the result.
-/
namespace HartarskyAudit

theorem target (r : ℕ) (hr : 3 ≤ r) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
        c * ((2 : ℝ) ^ d / (d : ℝ)) ≤ (Hartarsky.M r d : ℝ) ∧
        (Hartarsky.M r d : ℝ) ≤ C * ((2 : ℝ) ^ d / (d : ℝ)) :=
  Hartarsky.conjecture14 r hr

end HartarskyAudit

namespace Hartarsky.Paper

/-- There is a true longest finishing time with both asymptotic bounds.
Only seeds, bit flips, the first completed round and ordinary arithmetic
appear in the assertion after unfolding the definitions in Semantics. -/
theorem via_flips (r : ℕ) (hr : 3 ≤ r) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∃ N : ℕ, 1 ≤ N ∧ ∀ d : ℕ, N ≤ d →
        ∃ t : ℕ, greatest r d t ∧
        c * ((2 : ℝ) ^ d / (d : ℝ)) ≤ (t : ℝ) ∧
        (t : ℝ) ≤ C * ((2 : ℝ) ^ d / (d : ℝ)) := by
  obtain ⟨c,C,hc,hC,N,hN,bound⟩ := HartarskyAudit.target r hr
  exact ⟨c,C,hc,hC,N,hN,fun d hd => ⟨_, (greatest_iff r d _).mpr rfl, bound d hd⟩⟩

end Hartarsky.Paper

#check @Hartarsky.conjecture14
#print Hartarsky.conjecture14
#print HartarskyAudit.target

#print Hartarsky.Q
#print Hartarsky.hamming
#print Hartarsky.neighbours
#print Hartarsky.update
#print Hartarsky.state
#print Hartarsky.Percolates
#print Hartarsky.time
#print Hartarsky.seeds
#print Hartarsky.M
#print Hartarsky.IsThreeSnake
#print Hartarsky.Tri
#print Hartarsky.reach
#print Hartarsky.Paper.toggle
#print Hartarsky.Paper.active
#print Hartarsky.Paper.first
#print Hartarsky.Paper.greatest
#check @Hartarsky.Paper.greatest_iff
#check @Hartarsky.Paper.nontrivial_iff
#check @Hartarsky.Paper.via_flips

#check @Hartarsky.card_cube
#check @Hartarsky.degree
#check @Hartarsky.time_full
#check @Hartarsky.time_erase
#check @Hartarsky.time_le_M
#check @Hartarsky.M_attained
#check @Hartarsky.excluded_fallback
#check @Hartarsky.snake_iff
#check @Hartarsky.long_snake_for
#check @Hartarsky.slow_process_bound
#check @Hartarsky.Layer.same_time
#check @Hartarsky.upper
#check @Hartarsky.common_neighbours_bound
#check @Hartarsky.Arrival.trace
#check @Hartarsky.Arrival.trace_count
#check @Hartarsky.upper_trace
#check @Hartarsky.upper_asymptotic
#check @Hartarsky.lower

#print ActivationTimes.Valid
#print ActivationTimes.Peak
#check @ActivationTimes.unique_maximum
#check @ActivationTimes.explicit_peak
#check @Consumer.two_rounds

#print axioms Consumer.conjecture14
#print axioms Consumer.threshold_zero
#print axioms Consumer.threshold_degree
#print axioms Consumer.two_rounds
#print axioms Consumer.takes_two
#print axioms ActivationTimes.exact_signature
#print axioms ActivationTimes.unique_maximum
#print axioms ActivationTimes.explicit_peak
#print axioms Cue.incident_face
#print axioms Cue.saved_distance
#print axioms Cue.ten_phases
#print axioms Cue.lift_schedule
#print axioms Cue.bridge_separation
#print axioms Hartarsky.card_cube
#print axioms Hartarsky.degree
#print axioms Hartarsky.time_full
#print axioms Hartarsky.time_erase
#print axioms Hartarsky.time_le_M
#print axioms Hartarsky.M_attained
#print axioms Hartarsky.excluded_fallback
#print axioms Hartarsky.snake_iff
#print axioms Hartarsky.IsThreeSnake.distance_two
#print axioms Hartarsky.basis_for
#print axioms Hartarsky.traversal
#print axioms Hartarsky.Schedule.assemble
#print axioms Hartarsky.Schedule.labels
#print axioms Hartarsky.expand_six
#print axioms Hartarsky.long_snake
#print axioms Hartarsky.long_snake_for
#print axioms Hartarsky.Slow.exact_stage
#print axioms Hartarsky.Slow.eventual
#print axioms Hartarsky.slow_process
#print axioms Hartarsky.slow_process_bound
#print axioms Hartarsky.slow_transfer
#print axioms Hartarsky.Layer.same_time
#print axioms Hartarsky.raise_threshold
#print axioms Hartarsky.upper
#print axioms Hartarsky.common_neighbours_bound
#print axioms Hartarsky.Arrival.trace
#print axioms Hartarsky.Arrival.trace_count
#print axioms Hartarsky.upper_trace
#print axioms Hartarsky.upper_asymptotic
#print axioms Hartarsky.lower
#print axioms Hartarsky.conjecture14
#print axioms HartarskyAudit.target
#print axioms Hartarsky.Paper.active_iff
#print axioms Hartarsky.Paper.first_iff
#print axioms Hartarsky.Paper.greatest_iff
#print axioms Hartarsky.Paper.nontrivial_iff
#print axioms Hartarsky.Paper.via_flips

set_option pp.all true in
#check @Hartarsky.conjecture14
end
