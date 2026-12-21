import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.SDiff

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
