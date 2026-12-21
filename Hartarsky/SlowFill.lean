import Hartarsky.SlowDelay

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
