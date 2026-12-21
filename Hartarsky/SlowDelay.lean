import Hartarsky.Dynamics
import Hartarsky.SlowTrail
import Hartarsky.SlowGraph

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
