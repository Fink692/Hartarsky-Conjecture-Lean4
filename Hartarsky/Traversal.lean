import Hartarsky.Blocks
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Choose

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
