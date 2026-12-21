module

public import Schinzel.ToricSeparation

@[expose] public section

/-!
# Polynomial cost of geometric descent

The bound absorbs the scalar Smith cover and the cutoff for horizontal
coprimality. Only the ambient dimension and the geometric exponent enter.
-/

namespace Schinzel.Toric

def coverExp (n : ℕ) := n.factorial + n + 1

def separationFactor (n : ℕ) := 32 * (n+1) * (n+1) * 3^n

def descentExp (n A : ℕ) := separationFactor n + (coverExp n * 2 + 1) + coverExp n * A

variable {s n D m : ℕ}

private theorem scalar_width (hs : s ≤ n) (hd : 2 ≤ D)
    (hm : m ≤ s.factorial*D^s) : m*D ≤ D^(coverExp n) := by
  rw [coverExp,pow_succ,pow_add]
  have hp : 0 < D := by omega
  have hh : s.factorial ≤ D^n.factorial := (Nat.factorial_le hs).trans (Nat.lt_pow_self hd).le
  exact Nat.mul_le_mul_right _ (hm.trans (Nat.mul_le_mul hh (Nat.pow_le_pow_right hp hs)))

private theorem separation_bound (hs : s ≤ n) (hd : 2 ≤ D) {C : ℕ} (hc : 0 < C) :
    separationCutoff s C D ≤ separationFactor n * (C^2*D) := by
  have hp : 0 < D := by omega
  let Y := 2*C*(n+1)*3^n*((n+1)*(2*(2*D)))
  have hy : 0 < Y := by unfold Y; positivity
  have hx : 2*C*s*3^(s-1)*(s*(2*(D+1))) ≤ Y := by
    unfold Y
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
      (Nat.pow_le_pow_right (by decide) (by omega)))
      (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega)))
  calc
    _ ≤ 2*(C*(2*Y)) := by
      unfold separationCutoff
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by unfold Y separationFactor; ring

theorem descent_bounds (hs : s ≤ n) (hd : 2 ≤ D)
    (hm : m ≤ s.factorial*D^s) (hm' : 0 < m) (A : ℕ) :
    D ≤ D^descentExp n A ∧ (m*D)^A ≤ D^descentExp n A ∧
    separationCutoff s (m*D) D ≤ D^descentExp n A := by
  have hp : 0 < D := by omega
  have hw := scalar_width hs hd hm
  refine ⟨Nat.le_self_pow (by unfold descentExp; omega) _, ?_, ?_⟩
  · refine (Nat.pow_le_pow_left hw _).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hp (by unfold descentExp; omega)
  refine (separation_bound hs hd (by positivity : 0 < m*D)).trans ?_
  have hlarge := (Nat.lt_pow_self hd (n := separationFactor n)).le
  calc
    _ ≤ D^(separationFactor n) * ((D^coverExp n)^2*D) :=
      Nat.mul_le_mul hlarge (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hw _))
    _ = D^(separationFactor n + (coverExp n * 2 + 1)) := by
      rw [pow_add,pow_succ D (coverExp n * 2),pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right hp (by unfold descentExp; omega)

end Schinzel.Toric
