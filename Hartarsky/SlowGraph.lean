import Hartarsky.SlowBase
import Hartarsky.Metric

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
