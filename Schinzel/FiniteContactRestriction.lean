module

public import Schinzel.FiniteContactDescent

@[expose] public section

/-!
# Restriction of a nonarchimedean absolute value

The prime is the centre on the ring of integers. A uniformizer then
determines the exponent relating the given value to the canonical
finite place, including when the ambient field is algebraically closed.
-/

noncomputable section
namespace Schinzel.FiniteContact
open Real Finset NumberField IsDedekindDomain Polynomial
open Schinzel.Witt

variable {K L : Type} [Field K] [NumberField K] [Field L]
  {v : AbsoluteValue L ℝ} (hv : IsNonarchimedean v) (φ : K →+* L)

omit [NumberField K] in
include hv in
theorem integral_image (x : 𝓞 K) : v (φ x) ≤ 1 := by
  obtain ⟨f,hm,hf⟩ := x.property
  rw [eval₂_eq_sum_range,sum_range_succ,hm.coeff_natDegree,map_one,one_mul,
    add_eq_zero_iff_eq_neg] at hf
  apply_fun φ at hf
  simp only [map_sum,map_mul,map_pow,map_neg,algebraMap_int_eq,Int.coe_castRingHom,map_intCast] at hf
  by_contra! h
  let g := fun i => (f.coeff i:L) * φ x ^ i
  have hg : (∑ i ∈ range f.natDegree, g i) = -(φ x ^ f.natDegree) := hf
  have hp : 0 < v (φ x) ^ f.natDegree := pow_pos (zero_lt_one.trans h) _
  have he : v (∑ i ∈ range f.natDegree, g i) < v (φ x) ^ f.natDegree := by
    rcases (range f.natDegree).eq_empty_or_nonempty with h'|h'
    · rwa [h',sum_empty,map_zero]
    obtain ⟨i,hi,hb⟩ := hv.finset_image_add_of_nonempty g h'
    apply hb.trans_lt
    unfold g
    rw [map_mul,map_pow]
    exact (mul_le_of_le_one_left (pow_nonneg (v.nonneg _) _) (FiniteJet.integral_int hv _)).trans_lt
      (pow_lt_pow_right₀ h (mem_range.mp hi))
  rw [hg,v.map_neg,map_pow] at he
  exact (lt_irrefl _) he

include hv in
private theorem centre_prime (hp : ∃ p : ℕ, p.Prime ∧ v (p:L) < 1) :
    ∃ w : FinitePlace K, ∀ x : 𝓞 K, v (φ x) < 1 ↔ x ∈ w.maximalIdeal.asIdeal := by
  let P : Ideal (𝓞 K) := {
    carrier := {x | v (φ x) < 1}
    zero_mem' := by simp
    add_mem' := by
      intro x y hx hy
      change v (φ ((x:K)+(y:K))) < 1
      rw [map_add]
      exact (hv _ _).trans_lt (max_lt hx hy)
    smul_mem' := by
      intro a x hx
      change v (φ ((a:K)*(x:K))) < 1
      rw [map_mul,map_mul]
      exact (mul_le_of_le_one_left (v.nonneg _) (integral_image hv φ a)).trans_lt hx }
  have hprime : P.IsPrime := by
    constructor
    · intro he
      have h : (1:𝓞 K) ∈ P := he.symm ▸ Submodule.mem_top
      change v (φ ((1:𝓞 K):K)) < 1 at h
      simp at h
    · intro x y h
      change v (φ ((x:K)*(y:K))) < 1 at h
      rw [map_mul,map_mul] at h
      by_contra! hn
      exact h.not_ge (one_le_mul_of_one_le_of_one_le (le_of_not_gt hn.1) (le_of_not_gt hn.2))
  have hne : P ≠ ⊥ := by
    obtain ⟨p,hp,hv'⟩ := hp
    intro he
    have h : (p:𝓞 K) ∈ P := by
      change v (φ ((p:𝓞 K):K)) < 1
      simpa using hv'
    rw [he,Submodule.mem_bot] at h
    exact Nat.cast_ne_zero.mpr hp.ne_zero h
  let w : HeightOneSpectrum (𝓞 K) := ⟨P,hprime,hne⟩
  refine ⟨FinitePlace.mk w,?_⟩
  rw [FinitePlace.maximalIdeal_mk]
  intro x
  exact Iff.rfl


include hv in
private theorem unit_at_centre (w : FinitePlace K)
    (hw : ∀ x : 𝓞 K, v (φ x) < 1 ↔ x ∈ w.maximalIdeal.asIdeal)
    (z : K) (hz : w.maximalIdeal.valuation K z = 1) : v (φ z) = 1 := by
  have hunit (x : 𝓞 K) (hx : x ∈ w.maximalIdeal.asIdeal.primeCompl) :
      v (φ x) = 1 :=
    (integral_image hv φ x).eq_or_lt.resolve_right (fun h => hx ((hw _).mp h))
  obtain ⟨n,d,he⟩ := w.maximalIdeal.exists_primeCompl_mul_eq_of_integer z hz.le
  change z * (d.val:K) = (n:K) at he
  have hn : n ∈ w.maximalIdeal.asIdeal.primeCompl := by
    rw [← w.maximalIdeal.intValuation_eq_one_iff_mem_primeCompl]
    have he' := congrArg (w.maximalIdeal.valuation K) he
    rw [map_mul,hz,one_mul] at he'
    exact (w.maximalIdeal.valuation_of_algebraMap (K:=K) n).symm.trans
      (he'.symm.trans ((w.maximalIdeal.valuation_of_algebraMap (K:=K) d).trans
        ((w.maximalIdeal.intValuation_eq_one_iff_mem_primeCompl d).mpr d.prop)))
  rw [← mul_one (v (φ z)),← hunit d d.prop,← map_mul,← map_mul,he,hunit n hn,hunit d d.prop]


include hv in
theorem exists_scaled (hp : ∃ p : ℕ, p.Prime ∧ v (p:L) < 1) :
    ∃ (w : FinitePlace K) (d : ℝ), Scaled φ w.val v d := by
  obtain ⟨w,hw⟩ := centre_prime hv φ hp
  obtain ⟨u,hu⟩ := w.maximalIdeal.valuation_exists_uniformizer' K
  have hu0 : (u:K) ≠ 0 := by
    intro he
    change w.maximalIdeal.valuation K (u:K) = _ at hu
    rw [he,map_zero] at hu
    exact WithZero.exp_ne_zero hu.symm
  have hu1 : v (φ u) < 1 := by
    rw [hw,← w.maximalIdeal.intValuation_lt_one_iff_mem,← w.maximalIdeal.valuation_of_algebraMap (K:=K),hu]
    simp
  have hu' := v.pos ((map_ne_zero_iff φ φ.injective).mpr hu0)
  let d := -log (v (φ u)) / primeStep w
  have hd : 0 < d := div_pos (neg_pos.mpr (log_neg hu' hu1)) (primeStep_pos w)
  refine ⟨w,d,hd,?_⟩
  intro z
  by_cases hz : z = 0
  · simp [hz,Real.zero_rpow hd.ne']
  have hz' := v.pos ((map_ne_zero_iff φ φ.injective).mpr hz)
  have hwa : w.maximalIdeal.valuation K z ≠ 0 :=
    (w.maximalIdeal.valuation K).ne_zero_iff.mpr hz
  let k := primeOrder w z
  have he : w.maximalIdeal.valuation K (z / (u:K)^k) = 1 := by
    rw [map_div₀,map_zpow₀,hu,← WithZero.exp_zsmul]
    rw [show k • (-1:ℤ) = (w.maximalIdeal.valuation K z).log by unfold k primeOrder; simp,
      WithZero.exp_log hwa,div_self hwa]
  have hb := unit_at_centre hv φ w hw _ he
  rw [map_div₀,map_zpow₀,map_div₀,map_zpow₀,div_eq_one_iff_eq (zpow_ne_zero _ hu'.ne')] at hb
  apply log_injOn_pos (show v (φ z) ∈ Set.Ioi (0:ℝ) from hz')
    (show w.val z ^ d ∈ Set.Ioi (0:ℝ) from Real.rpow_pos_of_pos (w.val.pos hz) d)
  rw [hb,Real.log_zpow,Real.log_rpow (w.val.pos hz),← FinitePlace.coe_apply,
    ← neg_neg (log (w z)),primeOrder_log w hz]
  unfold d k
  field_simp [(primeStep_pos w).ne']

end Schinzel.FiniteContact
