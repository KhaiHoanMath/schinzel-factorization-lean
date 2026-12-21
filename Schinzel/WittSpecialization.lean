/-
The statements of the upstream inputs are adapted from lsernau/abc-lean,
revision 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, src/New/WittVanishing/
{Main,Range}.lean and src/Lib/Height/Absolute.lean. Copyright 2026 Anthropic,
PBC. Released under Apache 2.0, see third_party/abc-lean/.
-/
module

public import Schinzel.WittArithmeticData
public import Schinzel.WittRadical
import Mathlib.RingTheory.Ideal.Int

/-!
# Specializing the affine Witt-vanishing theorem

The upstream theorem and its range lemma share the same predicate
`InVanishingRange`. We quantify over this predicate, so none of its
internal filtration or interpolation data enter the argument. All local
normalizations and both numerical inequalities are verified here.
-/

@[expose] public section

namespace Schinzel.Witt.LineAtlas

open ArithmeticPlaces IsDedekindDomain NumberField MvPolynomial Real Module WittVanishing

variable {K : Type} [Field K] [NumberField K]

/-! ## Conversion between the two normalizations of local absolute values -/

private theorem finite_norm (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    (NumberField.Place.finite v).abs x ^ (NumberField.Place.finite v).localDegree =
      FinitePlace.mk v x := by
  let w := NumberField.Place.finite v
  let : Fact v.p.Prime := ⟨v.prime_p⟩
  let : v.asIdeal.LiesOver (Ideal.span {(v.p : ℤ)}) := by
    rw [HeightOneSpectrum.p, Ideal.ringChar_quot]
    exact Int.liesOver_span_absNorm v.asIdeal
  have hstep : w.localDegree * w.valueGroupStep = log (Ideal.absNorm v.asIdeal) := by
    rw [← Ideal.pow_inertiaDeg v.p v.asIdeal, Nat.cast_pow, log_pow]
    have h : (0 : ℝ) < v.asIdeal.ramificationIdx (𝓞 ℚ) := by
      exact_mod_cast v.asIdeal.ramificationIdx_pos _
    simp only [w, NumberField.Place.localDegree, NumberField.Place.valueGroupStep, Nat.cast_mul]
    field_simp
  obtain rfl | hx := eq_or_ne x 0
  · simp [(NumberField.Place.localDegree_pos _).ne']
  let b : NNReal := ⟨exp w.valueGroupStep, (exp_pos _).le⟩
  have hb : b ≠ 0 := ne_of_gt (NNReal.coe_pos.mp (exp_pos _))
  have hval := (v.valuation K).ne_zero_iff.mpr hx
  have he : w.abs x = (b : ℝ) ^ WithZero.log (v.valuation K x) := by
    rw [← NNReal.coe_zpow]
    exact congrArg NNReal.toReal (WithZeroMulInt.toNNReal_neg_apply hb hval)
  change w.abs x ^ w.localDegree = _
  refine log_injOn_pos (pow_pos (w.abs.pos_iff.mpr hx) _) (FinitePlace.pos_iff.mpr hx) ?_
  rw [he, log_pow, log_zpow, show (b : ℝ) = exp w.valueGroupStep from rfl, log_exp,
    mul_left_comm, hstep, FinitePlace.mk_apply, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ hval, NNReal.coe_zpow, NNReal.coe_natCast, log_zpow]

private theorem norm_eq_abs_pow_local (w : NumberField.Place K) (x : K) :
    w.norm x = w.abs x ^ w.localDegree := by
  cases w with
  | infinite v => rfl
  | finite v => exact (finite_norm v x).symm

private theorem near_top_zero {z : K} {v : NumberField.Place K}
    (h : v.norm z ≤ 1) : (OrderWithModulus.top K).IsNear 0 z v := by
  rw [norm_eq_abs_pow_local] at h
  have hv := (pow_le_one_iff_of_nonneg (v.abs.nonneg _) v.localDegree_pos.ne').mp h
  cases v with
  | infinite w => simpa only [OrderWithModulus.IsNear, exp_zero] using! hv
  | finite w =>
    refine ⟨0, zero_mem _, ?_⟩
    simpa [OrderWithModulus.modulusSize, OrderWithModulus.top,
      NumberField.Place.divisorSize] using hv

/-! ## The numerical range -/

/-- The type of `WittVanishing.InVanishingRange` at the fixed field `K`. -/
abbrev RangePredicate (K : Type) [Field K] [NumberField K] :=
  OrderWithModulus K → ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → Prop

/-- The statement of `WittVanishing.inVanishingRange_top` with the
number field and its instance of `HasSmallInterpolants` fixed. -/
def RangeTop (InVanishingRange : RangePredicate K) : Prop :=
  ∀ {a s n Y : ℕ} {Λ H : ℝ}, 0 < n → 256 * n ≤ Y → a ∈ Set.Ioc s Y →
    0 ≤ Λ → Y ^ (2 ^ 35 * ((s + 3) ^ 2 * a * n)) *
      (1 + log (finrank ℚ K)) ^ (2 ^ 21 * n) ≤ H →
    Y ^ (2 ^ 13 * ((s + 3) ^ 2 * a * n)) * (Λ + logDegreeRootDiscr K) ≤ H →
    InVanishingRange (.top K) a s n Y Λ H

theorem range_two {InVanishingRange : RangePredicate K}
    (range_top : RangeTop InVanishingRange) {R : ℕ} {H : ℝ} (hR : 4 ≤ R)
    (hH : (R : ℝ)^(32^18 : ℕ) * ((1+log (degree K))^(32^18 : ℕ) + logRootDiscr K) ≤ H) :
    InVanishingRange (.top K) 32 2 2 (R^32) 0 H := by
  have hY : 256 * 2 ≤ R^32 :=
    (show 256 * 2 ≤ (4 : ℕ)^32 by decide).trans (Nat.pow_le_pow_left hR _)
  refine range_top (by decide) hY ⟨by decide, by omega⟩ le_rfl ?_ ?_ <;> rw [Nat.cast_pow, ← pow_mul]
  · have hr : (1 : ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
    have hd : 1 ≤ 1 + log (degree K) := le_add_of_nonneg_right (log_nonneg one_le_degree)
    apply le_trans _ hH
    exact mul_le_mul (pow_le_pow_right₀ hr (by decide))
      ((pow_le_pow_right₀ hd (by decide)).trans (le_add_of_nonneg_right logRootDiscr_nonneg))
      (pow_nonneg (zero_le_one.trans hd) _) (by positivity)
  · let k : ℕ := 32 * (2^13 * ((2+3)^2*32*2))
    let D := (1+log (degree K))^(32^18 : ℕ) + logRootDiscr K
    have hr : (1 : ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
    have hd : 1 ≤ 1 + log (degree K) := le_add_of_nonneg_right (log_nonneg one_le_degree)
    have hδ := logRootDiscr_nonneg (K := K)
    have hL : 1 + log (degree K) ≤ (1+log (degree K))^(32^18 : ℕ) := le_self_pow₀ hd (by decide)
    have hD : 0 ≤ D := (add_nonneg (pow_nonneg (zero_le_one.trans hd) _) hδ)
    have hφ : logDegreeRootDiscr K = 8 * (1 + log (degree K)) + logRootDiscr K := by
      simp only [logDegreeRootDiscr, log_rootDiscr, logRootDiscr, degree, Nat.cast_natAbs,
        Int.cast_abs]
    have hφ' : logDegreeRootDiscr K ≤ (R:ℝ)^2 * D := by
      have h8 : (8 : ℝ) ≤ (R:ℝ)^2 := by
        have h4 : (4 : ℝ) ≤ R := by exact_mod_cast hR
        exact (show (8:ℝ) ≤ 4^2 by norm_num).trans (pow_le_pow_left₀ (by norm_num) h4 _)
      apply le_trans _ (mul_le_mul_of_nonneg_right h8 hD)
      rw [hφ]
      unfold D
      rw [mul_add 8 _ (logRootDiscr K)]
      exact add_le_add (mul_le_mul_of_nonneg_left hL (by norm_num : (0:ℝ) ≤ 8))
        (le_mul_of_one_le_left hδ (by norm_num : (1:ℝ) ≤ 8))
    rw [zero_add]
    calc
      _ ≤ (R:ℝ)^k * ((R:ℝ)^2 * D) := mul_le_mul_of_nonneg_left hφ' (by positivity)
      _ = (R:ℝ)^(k+2) * D := by rw [pow_add, mul_assoc]
      _ ≤ (R:ℝ)^(32^18 : ℕ) * D := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hr (by decide)) hD
      _ ≤ H := hH

/-! ## The affine-height theorem -/

/-- The type of `WittVanishing.Atlas.affineAbsLogHeight_lt`, at the
fixed number field and for the same range predicate as in `RangeTop`. -/
def AffineTheorem (InVanishingRange : RangePredicate K) : Prop :=
  ∀ {ι δ κ : Type} [Fintype ι] [Fintype δ] {𝒜 : Atlas (𝓞 K) ι δ}
    {R : OrderWithModulus K} {x : ι ⊕ δ → K} {a s n Y : ℕ} {Λ H : ℝ}
    [Fintype κ] {N : ℕ},
    InVanishingRange R a (s + 1) n Y Λ H →
    𝒜.SizeLE Y (R.logHouseBall Λ) → 𝒜.width + 2 * Fintype.card κ + 3 ≤ a →
    𝒜.HasLargeMultipliers R H (H / Y ^ 2) x → ∀ {μ : κ → MvPolynomial (ι ⊕ δ) (𝓞 K)},
    (∀ c, μ c ∈ Size.smallPolysOver Y (R.logHouseBall Λ) _) →
    (∀ 𝒯 : 𝒜.VanishingChain n (s + 1) (Y ^ 2), N < 𝒯.p →
      ∀ V ∈ 𝒯.T s, ∀ c, V.v ((𝒯.value (μ c)).coeff 0) ≤ 1) →
    affineAbsLogHeight (fun c ↦ aeval x (μ c)) < H / Y ^ 2

/-- The two singleton-height identities and the two general statements
from the upstream source are explicit inputs. The depth, number of rounds,
width, range, local degrees and multiplier conditions are checked below. -/
theorem affine_of_upstream (InVanishingRange : RangePredicate K)
    (range_top : RangeTop InVanishingRange)
    (affine_lt : AffineTheorem InVanishingRange)
    (relative : ∀ x : K, absLogHeight₁ x = Height.logHeight₁ x / finrank ℚ K)
    (singleton : ∀ x : K, absLogHeight₁ x = affineAbsLogHeight (fun _ : Fin 1 ↦ x)) :
    AffineVanishing K := by
  intro ι δ _ _ A z μ R H hR hH room size μmem hpt heights weights scales multipliers N integral
  have range := range_two range_top hR hH
  have hH₀ : 0 ≤ H := by
    have hD := log_nonneg (one_le_degree (K := K))
    have hδ := logRootDiscr_nonneg (K := K)
    exact le_trans (by positivity) hH
  have large : A.HasLargeMultipliers (.top K) H (H / ((R^32 : ℕ) : ℝ)^2) z := by
    refine ⟨hpt, ?_, ?_, ?_, ?_⟩
    · intro l
      rw [relative]
      exact heights l
    · intro j i
      rw [weights, abs_zero]
      exact hH₀
    · intro j
      rw [scales, abs_zero]
      exact hH₀
    · intro j
      obtain ⟨f, valid, nonzero, gain⟩ := multipliers j
      refine ⟨f, ?_, nonzero, ?_⟩
      · intro w i
        rw [weights]
        exact near_top_zero (valid w i)
      · rw [scales, zero_add, placeAverage, Nat.cast_pow]
        simp_rw [norm_eq_abs_pow_local, log_pow] at gain
        exact gain
  have bound := affine_lt (s := 1) (μ := fun _ : Fin 1 ↦ μ)
    (N := N) range (size _) room large (fun _ ↦ μmem _)
    (fun T hp V hv _ ↦ integral T hp V hv)
  rw [← singleton, relative, Nat.cast_pow] at bound
  exact bound

/-- The asymmetric estimate in the notation of the paper, conditional
on the declarations at the upstream boundary. -/
theorem asymmetric_of_upstream (InVanishingRange : RangePredicate K)
    (range_top : RangeTop InVanishingRange)
    (affine_lt : AffineTheorem InVanishingRange)
    (relative : ∀ x : K, absLogHeight₁ x = Height.logHeight₁ x / finrank ℚ K)
    (singleton : ∀ x : K, absLogHeight₁ x = affineAbsLogHeight (fun _ : Fin 1 ↦ x))
    {x : K} (hx : x ≠ 0) (hy : x-1 ≠ 0) {R : ℕ} (hr : 4 ≤ R) :
    height (x-1) - numeratorRadical (x-1) ≤ (40+18*(6*(16+denominatorConstant))) *
      (height x/R + (R : ℝ)^3*divisorRadical x +
        (R : ℝ)^(32^18 : ℕ)*((1+log (degree K))^(32^18 : ℕ)+logRootDiscr K)) :=
  asymmetric_height_prime_sums
    (affine_of_upstream InVanishingRange range_top affine_lt relative singleton) hx hy hr

end Schinzel.Witt.LineAtlas
