module

public import Schinzel.IntermediateFrame
public import Schinzel.IntermediateIndex
public import Schinzel.RankInductionGrid

@[expose] public section

/-!
# Sizes in the bounded-index replacement

One power of the shortest-relation threshold bounds the enlarged
basis, its coordinates in the intermediate lattice, and the product
of the two congruence moduli. Its exponent uses only the ambient
dimension and the exponent from the intermediate lattice.
-/

namespace Schinzel.RankInduction
open Matrix Intermediate
open scoped Matrix

variable {n s r T A M p D : ℕ}

def cost (n A : ℕ) : ℕ := 2 + (1+A+(1+(1+A)*n)) + (2+2*n)

lemma cost_large (n A : ℕ) : 2 ≤ cost n A := by unfold cost; omega

lemma pow_cost (n A : ℕ) : M ≤ M^(cost n A) :=
  Nat.le_self_pow (by have := cost_large n A; omega) M

lemma replacement_size {R C : ℕ} (hr : r ≤ n)
    (hm : 2 ≤ M) (hn : n ≤ M) (hf : n.factorial ≤ M) (ht : T ≤ M)
    (hc : C ≤ M) (hR : R ≤ M^A) :
    let E := r.factorial * (C*R)^r
    r*R*E ≤ M^(cost n A) ∧ n*T*(r*R*E) ≤ M^(cost n A) := by
  let E := r.factorial * (C*R)^r
  let B := 1+(1+A)*n
  have hp : 0 < M := by omega
  have hE : E ≤ M^B := calc
    _ ≤ M * (M*M^A)^r := Nat.mul_le_mul ((Nat.factorial_le hr).trans hf)
      (Nat.pow_le_pow_left (Nat.mul_le_mul hc hR) _)
    _ ≤ M * (M*M^A)^n := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.mul_pos hp (Nat.pow_pos hp)) hr)
    _ = M^B := by simp only [B,pow_add,pow_mul,pow_one]
  have hU : r*R*E ≤ M^(1+A+B) := by
    rw [pow_add,pow_add,pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul (hr.trans hn) hR) hE
  constructor
  · exact hU.trans (Nat.pow_le_pow_right hp (by unfold B cost; omega))
  calc
    _ ≤ M*M*M^(1+A+B) := Nat.mul_le_mul (Nat.mul_le_mul hn ht) hU
    _ = M^(2+(1+A+B)) := by rw [pow_add M 2,sq]
    _ ≤ _ := Nat.pow_le_pow_right hp (by unfold B cost; omega)

lemma joint_modulus_size {e C : ℕ} (hs : s ≤ n)
    (hm : 2 ≤ M) (hf : n.factorial ≤ M) (ht : T ≤ M) (hc : C ≤ M)
    (he : e ≤ M) : e * (s.factorial * (C*T)^s) ≤ M^(cost n A) := by
  have hp : 0 < M := by omega
  calc
    _ ≤ M * (M * (M*M)^s) := Nat.mul_le_mul he (Nat.mul_le_mul ((Nat.factorial_le hs).trans hf)
      (Nat.pow_le_pow_left (Nat.mul_le_mul hc ht) _))
    _ ≤ M * (M * (M*M)^n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.mul_pos hp hp) hs))
    _ = M^(2+2*n) := by rw [pow_add,pow_mul,sq,mul_assoc]
    _ ≤ _ := Nat.pow_le_pow_right hp (by unfold cost; omega)

lemma row_budget (hp : 1 ≤ p) (hs : s ≤ M) (hM : 2 ≤ M) :
    s*M^(cost n A)*M ≤ (M^(cost n A))^(p+1) := by
  have hD : 0 < M^(cost n A) := Nat.pow_pos (by omega)
  calc
    _ ≤ M*M*M^(cost n A) := by
      rw [mul_right_comm]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hs)
    _ ≤ M^(cost n A)*M^(cost n A) :=
      Nat.mul_le_mul_right _ (by rw [← sq]; exact Nat.pow_le_pow_right (by omega) (cost_large n A))
    _ ≤ _ := by rw [← sq]; exact Nat.pow_le_pow_right hD (by omega)

def direction_cost (n A p : ℕ) : ℕ := cost n A * (2+(p+1)*(n+3))

lemma direction_size {U : Rect n r} {d : Vec r} (hr : r ≤ M)
    (hu : entryBound (M^(cost n A)) U)
    (hd : radius d ≤ (M^(cost n A))^((p+1)*(n+3))) :
    radius (primitivePart (U *ᵥ d)) ≤ M^(direction_cost n A p) := by
  refine (radius_primitivePart_le _).trans ((hu.radius_mulVec d).trans ?_)
  rw [direction_cost,pow_mul,pow_add _ 2,sq]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (hr.trans (pow_cost n A))) hd

end Schinzel.RankInduction
