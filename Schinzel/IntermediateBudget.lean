module

public import Schinzel.IntermediateCharts
public import Schinzel.RamHeightCentreBudget

@[expose] public section

/-!
# Absorbing the critical-value budget at a logarithmic cutoff

The term containing the length of the omitted row cancels the
reciprocal length in the area bound. All the remaining powers of
the logarithm are covered by the cutoff, with three powers left for
the degree comparison. We keep the exponent symbolic throughout.
-/

namespace Schinzel.FiniteContact
open Real Arch Critical.Chart Witt.LineAtlas

variable {N M L Q A Z W : ℝ} {n k : ℕ}

private lemma area_scale (hq : 2 ≤ Q) (hl : Q^(k+k+4) ≤ L)
    (hm : 0 ≤ M) (he : L*M = N) :
    M * Q^4 ≤ N ∧ M * ((2*Q)^k * Q^3) ≤ N := by
  have hq₁ : 1 ≤ Q := by linarith
  have h₂ : (2*Q)^k ≤ Q^(k+k) := by
    rw [pow_add,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hq _) (by positivity)
  have h₃ : (2*Q)^k * Q^3 ≤ L := by
    refine le_trans ?_ hl
    rw [pow_add Q (k+k)]
    exact mul_le_mul h₂ (pow_le_pow_right₀ hq₁ (by decide)) (by positivity) (by positivity)
  rw [← he,mul_comm L]
  exact ⟨mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hq₁ (by omega)).trans hl) hm,
    mul_le_mul_of_nonneg_left h₃ hm⟩

lemma scale_budget (hq : 2 ≤ Q) (hl : Q^(k+k+4) ≤ L)
    (hm : 0 ≤ M) (he : L*M = N) (hz : 0 ≤ Z) (hw : 0 ≤ W) :
    (A*M*Q + 2*(Z*(L*(W*M)/Q^5 + 4*(W*M)*(2*Q)^k))) * Q^3 ≤
      (|A| + 2*(Z*(W + 4*W)))*N := by
  obtain ⟨h₁,h₂⟩ := area_scale hq hl hm he
  have hq₁ : 1 ≤ Q := by linarith
  have hp : 0 ≤ Q := by linarith
  have hn : 0 ≤ N := (show 0 ≤ M*Q^4 by positivity).trans h₁
  have hf : L*(W*M)/Q^5 * Q^3 ≤ W*N := by
    rw [mul_left_comm,he,div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < Q^5)).mpr
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq₁ (by decide)) (by positivity)
  have ht := mul_le_mul (le_abs_self A) h₁ (by positivity) (abs_nonneg _)
  have hg := add_le_add hf (mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 4*W by positivity))
  convert add_le_add ht (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hg hz) (show (0:ℝ) ≤ 2 by norm_num)) using 1 <;> ring

def costPower : ℕ := 7*(32^18 : ℕ)+1
def costCutoff : ℕ := costPower+costPower+4

noncomputable def costFactor : ℝ := 40+18*(6*(16+Witt.denominatorConstant))

lemma costFactor_pos : 0 < costFactor := by
  unfold costFactor
  linarith [Witt.one_le_denominatorConstant]

variable {F : Laurent ℚ (n+1)} {a b v : Vec (n+1)} {R : ℝ}

noncomputable def centreFactor (F : Laurent ℚ (n+1)) (R : ℝ) : ℝ :=
  let W := wittConstant (n+1) F.coeff.support F.coeff R
  |centreConstant F.coeff.support F.coeff R| + 2*(costFactor*(W + 4*W))

theorem centreFactor_pos (F : Laurent ℚ (n+1)) (hR : 1 ≤ R) : 0 < centreFactor F R := by
  have hw := wittConstant_pos (n+1) F.coeff.support F.coeff hR
  have hz := costFactor_pos
  unfold centreFactor
  dsimp
  positivity

variable {K α : Type*} [Field K] [NumberField K] [Fintype α]
    {E : α → Type} [∀ i, Field (E i)] [∀ i, NumberField (E i)] {t u : ∀ i, E i}

theorem OmissionChart.total_budget (g : OmissionChart F a b v R)
    (hR : 1 ≤ R) (hl : cutoff (radius a) costCutoff ≤ radius v)
    (e : ∀ r, E r →+* K) (ha : Set.InjOn (line a) F.coeff.support)
    (hinj : Function.Injective (fun r => (e r (t r),e r (u r))))
    (hg : ∀ r, IntermediateField.adjoin ℚ {t r,u r} = ⊤)
    (h : ∀ r, Critical.Centre F.coeff.support (line a) (line b)
      (fun i => algebraMap ℚ (E r) (F.coeff i)) (t r) (u r))
    {j : α → ℕ} (hj : ∀ r, j r ≤ F.coeff.support.card)
    (P : ∀ r, RangePredicate (E r))
    (hP : ∀ r, RangeTop (P r)) (hW : ∀ r, AffineTheorem (P r)) :
    (∑ r, centreBudget F.coeff.support (line a) (line b)
      (fun i => algebraMap ℚ (E r) (F.coeff i)) (t r) (u r) (j r)) * (log (radius a))^3 ≤
      centreFactor F R * radius a := by
  have hq : 0 < log (radius a) := lt_of_lt_of_le (by norm_num) g.hlog
  have hv : (log (radius a))^costCutoff ≤ (radius v:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hl)
  have hv' : 0 < (radius v:ℝ) := (pow_pos hq _).trans_le hv
  have hb := g.D.centre_budget (d := F.coeff) e ha
    (fun _ hi => Finsupp.mem_support_iff.mp hi) hinj hg h g.hH g.hn g.hp g.hq g.hb g.hc
    g.hpv g.hqv g.hB g.hC hR g.hM g.hlog g.hpos g.hst g.hBC g.hfreq g.hm hj P hP hW
  refine (mul_le_mul_of_nonneg_right hb (pow_nonneg hq.le 3)).trans ?_
  exact scale_budget (k := costPower) g.hlog hv
    (div_nonneg g.hpos.le hv'.le) (mul_div_cancel₀ _ hv'.ne') costFactor_pos.le
    (wittConstant_pos (n+1) F.coeff.support F.coeff hR).le

end Schinzel.FiniteContact
