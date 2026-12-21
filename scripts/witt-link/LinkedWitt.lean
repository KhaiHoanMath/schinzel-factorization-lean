import UpstreamWitt
import Schinzel.WittAsymptotic

/-!
# The four-chart height estimate from the checked Witt theorem

The three declarations from the ABC proof have been checked in the same
kernel environment as the local atlas. In particular the predicate in
both applications is the actual range from the ABC proof.
-/

namespace Schinzel.Witt.LineAtlas

open ArithmeticPlaces NumberField Real WittVanishing

variable (K : Type) [Field K] [NumberField K]

/-- The top order admits interpolants over every number field. -/
theorem rangeTop : RangeTop (K := K) InVanishingRange := by
  intro a s n Y Λ H
  exact @inVanishingRange_top K _ _ a s n Y Λ H (@instHasSmallInterpolants K _ _)

/-- The affine-height criterion for any atlas in the pinned Witt theorem. -/
theorem affineTheorem : AffineTheorem (K := K) InVanishingRange :=
  @Atlas.affineAbsLogHeight_lt K _ _

/-- The four-chart vanishing statement over an arbitrary number field. -/
theorem affineVanishing : AffineVanishing K :=
  affine_of_range_and_vanishing InVanishingRange (rangeTop K) (affineTheorem K)

variable {K} {ι : Type*}

/-- The asymmetric height estimate, with all vanishing hypotheses discharged. -/
theorem asymmetric_height_unconditional
    {x : K} (hx : x ≠ 0) (hy : x-1 ≠ 0) {R : ℕ} (hr : 4 ≤ R) :
    height (x-1) - numeratorRadical (x-1) ≤ (40+18*(6*(16+denominatorConstant))) *
      (height x/R + (R : ℝ)^3*divisorRadical x +
        (R : ℝ)^(32^18 : ℕ)*((1+log (degree K))^(32^18 : ℕ)+logRootDiscr K)) :=
  asymmetric_height_prime_sums (affineVanishing K) hx hy hr

/-- The uniform loss at the critical values. Only geometric bounds remain. -/
theorem critical_loss_unconditional {α : Type*} (s : Finset α) (t : Finset ι)
    (F : α → Type) [∀ r, Field (F r)] [∀ r, NumberField (F r)]
    (x : ∀ r, ι → F r) (a : ι → ℤ)
    (hx : ∀ r ∈ s, ∀ i ∈ t, x r i ≠ 0)
    {V M L : ℝ} (hL : 2 ≤ L) (hV : 0 ≤ V) (hv : ∀ i ∈ t, (a i).natAbs ≤ V)
    (hd : ∀ r ∈ s, 1 + log (degree (F r)) ≤ 2*L) (hm : s.card ≤ M)
    (hb : ∑ r ∈ s, ((∑ i ∈ t, height (x r i)) + logRootDiscr (F r)) ≤ M*L) :
    let y (r : α) := ∏ i ∈ t, x r i ^ a i
    (∑ r ∈ s, (height (y r - 1) - numeratorRadical (y r - 1))) ≤
      (40+18*(6*(16+denominatorConstant))) *
        (V*M/L^5 + 4*M*(2*L)^(7*(32^18 : ℕ)+1)) :=
  critical_loss_bound s t F x a (fun _ ↦ InVanishingRange)
    (fun r _ ↦ rangeTop (F r)) (fun r _ ↦ affineTheorem (F r)) hx hL hV hv hd hm hb

open Filter Asymptotics

/-- The sum in (mv:loss). The number of omitted relations is bounded by
`B`, while `A` is a common constant in the estimates for the degree, the
number of points and the sum of their heights and root discriminants.
The lower cutoff on `V` is exactly `B₀ = 10(C_*+10)` in Section 3. -/
theorem critical_values_isLittleO {β σ α : Type*} {l : Filter β}
    {A B : ℝ} (hA : 1 ≤ A) (N d : β → ℝ) (I : β → Finset σ)
    (V M : β → σ → ℝ) (s : β → σ → Finset α) (t : Finset ι)
    (F : β → σ → α → Type) [∀ b i r, Field (F b i r)] [∀ b i r, NumberField (F b i r)]
    (x : ∀ b i r, ι → F b i r) (a : β → σ → ι → ℤ)
    (hN : Tendsto N l atTop)
    (h : ∀ᶠ b in l, ((I b).card : ℝ) ≤ B ∧ N b/(A*log (N b)^3) ≤ d b ∧
      ∀ i ∈ I b, log (N b)^(10*((32^18:ℕ)+10)) ≤ V b i ∧ M b i ≤ A*N b/V b i ∧
        (∀ r ∈ s b i, ∀ j ∈ t, x b i r j ≠ 0) ∧
        (∀ j ∈ t, (a b i j).natAbs ≤ V b i) ∧
        (∀ r ∈ s b i, 1 + log (degree (F b i r)) ≤ 2*log (N b)) ∧
        ((s b i).card : ℝ) ≤ M b i ∧
        (∑ r ∈ s b i, ((∑ j ∈ t, height (x b i r j)) + logRootDiscr (F b i r)))
          ≤ M b i * log (N b)) :
    let e := fun b ↦ ∑ i ∈ I b, (N b/V b i*log (N b) +
      criticalExcessSum (s b i) t (F b i) (x b i) (a b i))
    e =o[l] d ∧ e =o[l] (fun b ↦ d b * log (log (N b))) := by
  let E := fun b i ↦ criticalExcessSum (s b i) t (F b i) (x b i) (a b i)
  have hc : 0 ≤ 40 + 18 * (6 * (16 + denominatorConstant)) := by
    linarith only [one_le_denominatorConstant]
  refine total_critical_loss_isLittleO (q := 7*(32^18:ℕ)+1) (B := B)
    (by decide) hA hc N d I V M E hN ?_
  filter_upwards [h, (Real.tendsto_log_atTop.comp hN).eventually (eventually_ge_atTop 2)]
    with b hb hl
  change 2 ≤ log (N b) at hl
  obtain ⟨hI, hd, hi⟩ := hb
  refine ⟨hI, hd, fun i hi' ↦ ?_⟩
  obtain ⟨hv, hM, hx, ha, hdeg, hm, hs⟩ := hi i hi'
  have hp : 1 ≤ log (N b) := by linarith only [hl]
  have hv' : 0 ≤ V b i := (pow_nonneg (zero_le_one.trans hp) _).trans hv
  exact ⟨(pow_le_pow_right₀ hp (by decide : 7*(32^18:ℕ)+1+5 ≤ 10*(32^18+10))).trans hv,
    hM, criticalExcessSum_nonneg _ _ _ _ _ hx,
    critical_loss_unconditional _ _ _ _ _ hx hl hv' ha hdeg hm hs⟩

#print axioms rangeTop
#print axioms affineTheorem
#print axioms affineVanishing
#print axioms asymmetric_height_unconditional
#print axioms critical_loss_unconditional
#print axioms critical_values_isLittleO

end Schinzel.Witt.LineAtlas
