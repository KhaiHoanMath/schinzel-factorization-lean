module

public import Schinzel.LiftSection
public import Schinzel.PlaneRange
public import Mathlib.Data.Nat.Find

@[expose] public section

/-!
# A common power scale for all cyclic covers

The bound on a shortest normal is the main parameter M. Fixing the
exponent A required by the irreducibility criterion determines k,
and we take Q to be the largest integer with Q^k ≤ M. The constants
below allow every intermediate rank up to n.
-/

namespace Schinzel.SectionLift

open Real Filter Matrix

set_option exponentiation.threshold 1100

variable {s n A k M Q T : ℕ}

/-- Cost of avoiding the box of radius Q^A after simultaneous approximation. -/
def cost (n A : ℕ) : ℕ := 2 + (A+1)*n + (1003*n)*2 + 1003 + A

theorem cost_pos (n A : ℕ) : 0 < cost n A := by unfold cost; omega

private theorem interval_size (hq : 3 ≤ Q) (hL : 1 ≤ T) : Q*T+Q+2 ≤ Q^2*T := by
  have h : Q ≤ Q*T := Nat.le_mul_of_pos_right Q hL
  have h' : 3*(Q*T) ≤ Q^2*T := by
    rw [sq, mul_assoc Q]
    exact Nat.mul_le_mul_right _ hq
  omega

theorem approximation_cost (hs : s ≤ n) (hq : 3 ≤ Q) (A : ℕ) :
    (Q*(2*Q^A+1)^s+Q+2)*((Q^1003)^s)^2*Q^1003 ≤ Q^cost n A := by
  have hp : 0 < Q := by omega
  have h : 2*Q^A+1 ≤ Q^(A+1) := by
    have hx : 0 < Q^A := by positivity
    rw [pow_succ]
    exact (show 2*Q^A+1 ≤ Q^A*3 by omega).trans (Nat.mul_le_mul_left _ hq)
  calc
    _ ≤ Q^2*(2*Q^A+1)^s*((Q^1003)^s)^2*Q^1003 := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (interval_size hq (show 0 < _ by positivity)))
    _ ≤ Q^2*(Q^(A+1))^s*((Q^1003)^s)^2*Q^1003 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)))
    _ = Q^(2 + (A+1)*s + (1003*s)*2 + 1003) := by
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add,mul_assoc 1003 s]
    _ ≤ Q^cost n A := by
      apply Nat.pow_le_pow_right hp
      have := Nat.mul_le_mul_left (A+1) hs
      unfold cost
      omega

/-- Select a single power scale that controls both the matrix and
the size of the original direction. -/
theorem choose_order (hk : 0 < k) (hT : T^k ≤ M) {Q₀ : ℕ} (h₀ : 2 ≤ Q₀)
    (hM : Q₀^k ≤ M) : ∃ Q : ℕ, Q₀ ≤ Q ∧ T ≤ Q ∧ Q^k ≤ M ∧ M ≤ Q^(2*k) := by
  let P := fun i : ℕ => i^k ≤ M
  let Q := Nat.findGreatest P M
  have hq : Q₀ ≤ Q := Nat.le_findGreatest (P := P)
    ((Nat.le_self_pow hk.ne' _).trans hM) hM
  have hq' : 2 ≤ Q := h₀.trans hq
  refine ⟨Q,hq,Nat.le_findGreatest (P := P) ((Nat.le_self_pow hk.ne' _).trans hT) hT,
    Nat.findGreatest_spec (P := P) ((Nat.le_self_pow hk.ne' _).trans hM) hM,?_⟩
  rw [pow_mul]
  have hb : Q+1 ≤ Q^2 := by
    rw [sq]
    exact (show Q+1 ≤ 2*Q by omega).trans (Nat.mul_le_mul_right _ hq')
  by_contra! h
  have he := (Nat.pow_le_pow_left hb k).trans h.le
  exact Nat.not_succ_le_self Q (Nat.le_findGreatest (P := P)
    ((Nat.le_self_pow hk.ne' _).trans he) he)

/-- A common upper bound Q suffices for the log volume of all the
projected degrees whenever 2mB ≤ Q^(H+1). -/
theorem volume_cutoff (H : ℕ) :
    ∃ q : ℕ, ∀ Q : ℕ, q ≤ Q → 16*log 4 ≤ log Q ∧ ((H+1:ℕ):ℝ)*log Q ≤ Q := by
  have h : (0:ℝ) < 1 / ((H+1:ℕ):ℝ) := by positivity
  have he := tendsto_natCast_atTop_atTop.eventually (isLittleO_log_id_atTop.def h)
  apply eventually_atTop.1
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (16*log 4)), he] with Q hq hQ
  refine ⟨hq,?_⟩
  change ‖log (Q:ℝ)‖ ≤ 1 / ((H+1:ℕ):ℝ) * ‖(Q:ℝ)‖ at hQ
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),one_div,inv_mul_eq_div] at hQ
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).mp ((le_abs_self _).trans hQ)

end Schinzel.SectionLift
