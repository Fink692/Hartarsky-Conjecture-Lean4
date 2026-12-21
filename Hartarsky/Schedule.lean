import Hartarsky.Storage
import Hartarsky.Snake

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
