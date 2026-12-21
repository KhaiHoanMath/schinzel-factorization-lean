module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Parameters for the logarithmic height bound

Interpolation uses a coefficient range R = m^m and vanishing order
T = 8m. Bounding the degree parameter D by R² reduces the required
inequality to a comparison of exponents. The same R suffices for the
growth of Mahler measure throughout the prime interval.
-/

namespace Schinzel

/-- The interpolation and extrapolation inequalities, with explicit
parameters uniform for degrees d up to m^m. -/
theorem log_parameters {d m : ℕ} (hm : 2^20 ≤ m) (_hd : 0 < d) (hd' : d ≤ m^m) :
    let R := m^m
    let x := 1024 * m^2
    let D := d*x
    let T := 8*m
    2 ≤ R ∧ 0 < x ∧ (16 * (R : ℝ) * (D : ℝ)^(T+1) * R)^(2*T) < (R : ℝ)^x ∧
      ∀ p : ℕ, m ≤ p → 2 * R * D * R < p^T := by
  intro R x D T
  have hm0 : 0 < m := by omega
  have hR : 16 ≤ R := (show 16 ≤ m by omega).trans (Nat.le_self_pow hm0.ne' m)
  have hx : x ≤ R := by
    calc
      1024 * m^2 ≤ m * m^2 := Nat.mul_le_mul_right _ (by omega)
      _ = m^3 := by ring
      _ ≤ m^m := pow_le_pow_right₀ hm0 (by omega)
  have hD : D ≤ R^2 := by rw [sq]; exact Nat.mul_le_mul hd' hx
  have hR2 : 2 ≤ R := by omega
  refine ⟨hR2, Nat.mul_pos (by decide) (Nat.pow_pos hm0), ?_, ?_⟩
  · have hsize : 16 * R * D^(T+1) * R ≤ R^(2 + 2*(T+1) + 1) := by
      calc
        _ ≤ R * R * (R^2)^(T+1) * R :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ hR)
            (Nat.pow_le_pow_left hD _))
        _ = _ := by
          rw [pow_succ R (2 + 2 * (T + 1)), pow_add R 2 (2 * (T + 1)),
            pow_mul R 2 (T + 1), sq R]
    have hexp : (2 + 2*(T+1) + 1) * (2*T) < x := by
      have he : (2 + 2*(T+1) + 1) * (2*T) = 256 * m^2 + 80 * m := by unfold T; ring
      have hsq := Nat.le_self_pow (by decide : 2 ≠ 0) m
      unfold x
      omega
    have h : (16 * R * D^(T+1) * R)^(2*T) < R^x := by
      refine (Nat.pow_le_pow_left hsize _).trans_lt ?_
      rw [← pow_mul]
      exact pow_lt_pow_right₀ hR2 hexp
    exact_mod_cast h
  · intro p hp
    calc
      2 * R * D * R ≤ R * R * R^2 * R :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ hR2) hD)
      _ = R^5 := by ring
      _ < R^8 := pow_lt_pow_right₀ hR2 (by decide)
      _ = m^T := by unfold R T; rw [← pow_mul, Nat.mul_comm m]
      _ ≤ p^T := Nat.pow_le_pow_left hp _

/-- The factor log₂ m in the prime range is absorbed by m^m. -/
theorem log_mahler_budget {m p : ℕ} (hm : 2^20 ≤ m)
    (hp : p ≤ 2^20 * m^2 * Nat.log 2 m) {M : ℝ} (hM : 1 ≤ M)
    (h : M^(2^30 * m^3) ≤ 2) :
    M^(p*(1024*m^2)) ≤ ((m^m : ℕ) : ℝ) := by
  have he : p * (1024 * m^2) ≤ (2^30 * m^3) * (Nat.log 2 m * m) := by
    refine (Nat.mul_le_mul_right _ hp).trans_eq ?_
    ring
  refine (pow_le_pow_right₀ hM he).trans ?_
  rw [pow_mul M]
  refine (pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans hM) _) h _).trans ?_
  have hlog := Nat.pow_log_le_self 2 (show m ≠ 0 by omega)
  rw [pow_mul]
  exact_mod_cast Nat.pow_le_pow_left hlog m

end Schinzel
