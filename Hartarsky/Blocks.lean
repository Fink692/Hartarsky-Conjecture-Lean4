import Hartarsky.Spec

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
