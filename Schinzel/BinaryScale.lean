module

public import Schinzel.PlaneRange
public import Schinzel.IndexedOrderLog

@[expose] public section

/-!
# Widths for a binary specialization

For a direction of radius N take the order cutoff belonging to N² with
exponent 1/10. This bounds the volume before either of the two projected
degrees has been chosen. The parameter M is Q^1001. Its one extra power
of Q absorbs both the fixed width constant and the rounding of L.
-/

namespace Schinzel
open Real Filter

set_option exponentiation.threshold 5100

/-- Rounding the transverse width down from B/D gives enough room for
the coefficient width CB/M as soon as 2C ≤ Q and M = DQ. -/
private theorem binary_round_width {C Q B D : ℕ} (hc : 2*C ≤ Q) (hd : 0 < D)
    (hb : D ≤ B) :
    ∃ L : ℕ, C*B ≤ L*(D*Q) ∧ 0 < L ∧ L*D ≤ B := by
  have hl : 0 < B/D := Nat.div_pos hb hd
  refine ⟨B/D, ?_, hl, Nat.div_mul_le_self _ _⟩
  have hm : B ≤ D*(2*(B/D)) :=
    (Nat.lt_mul_div_succ B hd).le.trans (Nat.mul_le_mul_left _ (by omega))
  calc
    C*B ≤ C*(D*(2*(B/D))) := Nat.mul_le_mul_left C hm
    _ = (B/D)*(D*(2*C)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)

private theorem binary_order_power {N : ℕ} (hn : 0 < N) :
    (planeOrder (1/10) ((N:ℝ)^2))^5000 ≤ N := by
  have hN : 0 < (N:ℝ) := by positivity
  have he : (planeOrder (1/10) ((N:ℝ)^2) : ℝ) ≤ ((N:ℝ)^2)^((1/10:ℝ)/1000) :=
    Nat.floor_le (by positivity)
  have hb := pow_le_pow_left₀ (by positivity) he 5000
  rw [← Real.rpow_natCast_mul hN.le, ← Real.rpow_mul_natCast hN.le,
    show ((2:ℕ):ℝ) * (1/10/1000) * (5000:ℕ) = (1:ℝ) by norm_num, rpow_one] at hb
  exact_mod_cast hb

private theorem binary_width_cube {Q N : ℕ} (hq : 240 ≤ Q) (hn : Q^5000 ≤ N) :
    16 * (Q^1000 * Q)^3 ≤ N := by
  have h₀ : 0 < Q := by omega
  calc
    _ ≤ Q * (Q^1000 * Q)^3 := Nat.mul_le_mul_right _ (by omega)
    _ = Q^(1001*3+1) := by rw [← pow_succ Q 1000, ← pow_mul, mul_comm, pow_succ Q (1001*3)]
    _ ≤ Q^5000 := Nat.pow_le_pow_right h₀ (by decide)
    _ ≤ N := hn

private theorem binary_widths {C N M B m : ℕ} (hc : C ≤ M) (hM : 2 ≤ M)
    (hsize : 16*M^3 ≤ N) (hl : N ≤ 4*M*B) (hm : m ≤ C*M) :
    M ≤ B ∧ m ≤ N := by
  have hs : M^2 ≤ M^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have he : 4*M*M ≤ 16*M^3 := by
    rw [mul_assoc, ← sq]
    exact Nat.mul_le_mul (by decide) hs
  refine ⟨Nat.le_of_mul_le_mul_left (he.trans (hsize.trans hl)) (by omega), ?_⟩
  exact (hm.trans (Nat.mul_le_mul_right _ hc)).trans
    ((by rw [← sq]; omega : M*M ≤ 16*M^3).trans hsize)

/-- Uniform choice of the scales before the projected degrees are known.
The direction may determine B and m after this choice. -/
theorem binary_scale {C : ℕ} (hC : 1 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∃ M Q : ℕ,
      2 ≤ M ∧ 16*M^3 ≤ N ∧ log N ≤ 10000 * log Q ∧
      ∀ B m : ℕ, N ≤ 4*M*B → B ≤ N → 0 < m → m ≤ C*M →
        ∃ L : ℕ, C*B ≤ L*M ∧ PlaneRange m B L Q := by
  have hσ : (0:ℝ) < 1/10 := by norm_num
  have hs : Tendsto (fun N : ℕ => (N:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  have ht := (planeOrder_tendsto hσ).comp hs
  have ht' : Tendsto (fun N : ℕ => (planeOrder (1/10) ((N:ℝ)^2):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ht
  filter_upwards [eventually_gt_atTop 0, ht.eventually (eventually_ge_atTop 240),
    ht.eventually (eventually_ge_atTop (2*C)), hs.eventually (planeOrder_log_small hσ),
    (Real.tendsto_log_atTop.comp ht').eventually (eventually_ge_atTop (16*log 4))]
    with N hn hq hc hv hh
  let Q := planeOrder (1/10) ((N:ℝ)^2)
  let M := Q^1000 * Q
  change 240 ≤ Q at hq
  change 2*C ≤ Q at hc
  have hq₀ : 0 < Q := by omega
  have hq₂ : 2 ≤ (Q:ℝ) := by exact_mod_cast (show 2 ≤ Q by omega)
  have hd : 0 < Q^1000 := by positivity
  have hm₁ : Q ≤ M := Nat.le_mul_of_pos_left _ hd
  have hm₂ : 2 ≤ M := (Nat.mul_le_mul_left 2 hC).trans (hc.trans hm₁)
  have hsize : 16*M^3 ≤ N := binary_width_cube hq (binary_order_power hn)
  refine ⟨M,Q,hm₂,hsize,?_,?_⟩
  · have h := planeOrder_log (by positivity : 0 < (N:ℝ)^2)
      (σ := 1/10) hq₂
    rw [log_pow,Nat.cast_ofNat] at h
    change 1/10/1000 * (2 * log N) ≤ 2*log Q at h
    linarith only [h]
  · intro B m hl hu hm hm'
    obtain ⟨hb,hmN⟩ := binary_widths (by omega : C ≤ M) hm₂ hsize hl hm'
    obtain ⟨L,hw,hp,hg⟩ := binary_round_width hc hd
      ((Nat.le_mul_of_pos_right _ hq₀).trans hb)
    refine ⟨L, hw, hp, hg, hq, hh, ?_⟩
    have hb₀ : 0 < B := by omega
    have hmn : (m:ℝ) ≤ N := by exact_mod_cast hmN
    have hbn : (B:ℝ) ≤ N := by exact_mod_cast hu
    change log (2*(N:ℝ)^2) ≤ (Q:ℝ) at hv
    refine (log_le_log (by positivity) ?_).trans hv
    rw [mul_assoc, sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hmn hbn (by positivity) (by positivity))
      (by norm_num)

end Schinzel
