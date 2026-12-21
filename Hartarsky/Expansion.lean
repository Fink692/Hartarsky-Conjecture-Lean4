import Hartarsky.ExpansionRun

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
