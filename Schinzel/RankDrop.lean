module

public import Schinzel.FullRank
public import Schinzel.Pad
public import Schinzel.Specialization

@[expose] public section

/-!
# Removing an unused variable in §7.6

If the support is contained in a level set of a nonzero integral weight,
translate one exponent to the origin. The resulting support is in the
kernel of the weight. A generator of its image in ℤ lifts to a direct
complement of that kernel, giving a unimodular change of coordinates.
-/

noncomputable section
namespace Schinzel
open AddMonoidAlgebra
open scoped Matrix

variable {K : Type*} [Field K] {n : ℕ}

open Submodule.IsPrincipal in
/-- The image of a nonzero weight is a nonzero ideal of ℤ. A lift of a
generator supplies the first basis vector. -/
private theorem split_weight (f : Vec (n+1) →ₗ[ℤ] ℤ) (hf : f ≠ 0) :
    ∃ e : (ℤ × LinearMap.ker f) ≃ₗ[ℤ] Vec (n+1),
      ∀ w : LinearMap.ker f, e (0, w) = w.val := by
  obtain ⟨a, ha⟩ := LinearMap.mem_range.mp (generator_mem f.range)
  have hm (v : Vec (n+1)) : ∃ c : ℤ, f v = c * f a := by
    rw [ha]
    exact (mem_iff_eq_smul_generator _).mp (LinearMap.mem_range_self _ _)
  have hne : f a ≠ 0 := by
    intro hz
    apply hf
    apply LinearMap.ext
    intro v
    obtain ⟨c, hc⟩ := hm v
    exact hc.trans (by rw [hz, mul_zero]; rfl)
  let g := (LinearMap.toSpanSingleton ℤ _ a).coprod (LinearMap.ker f).subtype
  have hg (c : ℤ) (w : LinearMap.ker f) : g (c,w) = c • a + w.val := rfl
  have hfg (c : ℤ) (w : LinearMap.ker f) : f (g (c,w)) = c * f a := by
    rw [hg, map_add, map_smul, LinearMap.mem_ker.mp w.property, add_zero, smul_eq_mul]
  have hi : Function.Injective g := by
    rintro ⟨c, w⟩ ⟨d, z⟩ he
    have h := congrArg f he
    rw [hfg, hfg] at h
    have : c = d := mul_right_cancel₀ hne h
    subst d
    rw [hg, hg] at he
    exact Prod.ext rfl (Subtype.ext (add_left_cancel he))
  have hs : Function.Surjective g := by
    intro v
    obtain ⟨c, hc⟩ := hm v
    have hk : v - c • a ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker, map_sub, map_smul, hc, smul_eq_mul, sub_self]
    refine ⟨(c, ⟨_, hk⟩), ?_⟩
    rw [hg]
    exact add_sub_cancel ..
  refine ⟨LinearEquiv.ofBijective g ⟨hi, hs⟩, fun w ↦ ?_⟩
  change g (0,w) = _
  rw [hg, zero_smul, zero_add]

/-- Complete an integral basis of the kernel to a unimodular matrix of rows. -/
theorem weight_basis {ℓ : Vec (n+1) →+ ℤ} (hℓ : ℓ ≠ 0) :
    ∃ U : Mat (n+1), IsUnit U.det ∧
      ∀ v : Vec (n+1), ℓ v = 0 → ∃ w : Vec n, pad n w ᵥ* U = v := by
  let f := ℓ.toIntLinearMap
  have hf : f ≠ 0 := by
    intro he
    apply hℓ
    apply AddMonoidHom.ext
    intro v
    exact DFunLike.congr_fun he v
  obtain ⟨e, he⟩ := split_weight f hf
  have hr : Module.finrank ℤ (Vec n) = Module.finrank ℤ (LinearMap.ker f) := by
    have h := e.finrank_eq
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_pi, Fintype.card_fin] at h
    rw [Module.finrank_pi, Fintype.card_fin]
    omega
  let b := LinearEquiv.ofFinrankEq _ _ hr
  let c : (ℤ × Vec n) ≃ₗ[ℤ] Vec (n+1) := Fin.consLinearEquiv ℤ (fun _ ↦ ℤ)
  let j := c.symm.trans (((LinearEquiv.refl ℤ ℤ).prodCongr b).trans e)
  refine ⟨(LinearMap.toMatrix' j.toLinearMap)ᵀ, ?_, ?_⟩
  · rw [Matrix.det_transpose, LinearMap.det_toMatrix']
    exact j.isUnit_det'
  · intro v hv
    let w : LinearMap.ker f := ⟨v, LinearMap.mem_ker.mpr hv⟩
    refine ⟨b.symm w, ?_⟩
    rw [Matrix.vecMul_transpose, LinearMap.toMatrix'_mulVec]
    change j (c (0, b.symm w)) = v
    simp only [j, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, b.apply_symm_apply, he]
    rfl

/-- The support lies in an affine lattice of rank at most one. -/
def OnLine (F : Laurent K n) : Prop :=
  ∃ o d : Vec n, ∀ x ∈ F.coeff.support, ∃ m : ℤ, x = o + m • d

/-- One step of the reduction to full affine rank. The omitted coordinate
is the first one in the new basis. -/
theorem rank_drop_line {F : Laurent K (n+1)} (hF : F ≠ 0) (hr : ¬ FullRank F) :
    ∃ U : Mat (n+1), IsUnit U.det ∧
      ∃ Q : Laurent K n, Associated F (pull U (extend Q)) ∧ (OnLine F → OnLine Q) := by
  unfold FullRank at hr
  push Not at hr
  obtain ⟨ℓ, hℓ, hw⟩ := hr
  obtain ⟨U, hU, hker⟩ := weight_basis hℓ
  have hs : F.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun h ↦ hF (by ext v; rw [h]; rfl)
  obtain ⟨v, hv⟩ := hs
  let P := F * single (-v) 1
  let g := U.vecMulLinear.toAddMonoidHom ∘ pad n
  have hi : Function.Injective g := (exponent_injective hU.ne_zero).comp (pad_injective n)
  have hrange : (P.coeff.support : Set (Vec (n+1))) ⊆ Set.range g := by
    intro w h
    have hw' := Finsupp.mem_support_iff.mp h
    change (F * single (-v) 1).coeff w ≠ 0 at hw'
    rw [coeff_mul_single_apply, neg_neg, mul_one] at hw'
    have he := hw (w + v) (Finsupp.mem_support_iff.mpr hw') v hv
    rw [map_add] at he
    exact hker w (add_right_cancel (he.trans (zero_add _).symm))
  let Q := comapDomain g hi P
  have he : pull U (extend Q) = P := by
    have hh : mapDomain g Q = P := mapDomain_comapDomain hrange hi
    refine Eq.trans ?_ hh
    ext w
    exact congrFun (congrArg DFunLike.coe
      (Finsupp.mapDomain_comp (v := Q.coeff) (f := pad n)
        (g := U.vecMulLinear.toAddMonoidHom)).symm) w
  refine ⟨U, hU, Q, he.symm ▸ ?_, ?_⟩
  case refine_2 =>
    rintro ⟨o, d, hline⟩
    let tail : Vec (n+1) →+ Vec n :=
      { toFun := fun x i => x i.succ
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    let t := tail.comp (U⁻¹.vecMulLinear.toAddMonoidHom)
    have ht (x : Vec n) : t (g x) = x := by
      change tail ((pad n x ᵥ* U) ᵥ* U⁻¹) = x
      rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv U hU, Matrix.vecMul_one]
      exact funext fun i => pad_succ x i
    refine ⟨t o - t v, t d, fun x hx => ?_⟩
    have hx' := Finsupp.mem_support_iff.mp hx
    change (F * single (-v) 1).coeff (g x) ≠ 0 at hx'
    rw [coeff_mul_single_apply, neg_neg, mul_one] at hx'
    obtain ⟨m, hm⟩ := hline _ (Finsupp.mem_support_iff.mpr hx')
    have h := congrArg t hm
    rw [map_add, ht, map_add, map_zsmul] at h
    exact ⟨m, by rw [← add_sub_cancel_right x (t v), h]; abel⟩
  apply Associated.symm
  apply associated_mul_unit_left
  apply isUnit_iff_dvd_one.mpr
  refine ⟨single v 1, ?_⟩
  rw [single_mul_single, neg_add_cancel, one_mul]
  rfl

theorem rank_drop {F : Laurent K (n+1)} (hF : F ≠ 0) (hr : ¬ FullRank F) :
    ∃ U : Mat (n+1), IsUnit U.det ∧
      ∃ Q : Laurent K n, Associated F (pull U (extend Q)) := by
  obtain ⟨U, hU, Q, ha, -⟩ := rank_drop_line hF hr
  exact ⟨U, hU, Q, ha⟩

/-- A torsion relation in the lower-dimensional ring would remain one
after extending the variables. -/
theorem nonTorsion_of_extend {Q : Laurent K n} (hQ : NonTorsion (extend Q)) :
    NonTorsion Q := by
  intro v hv hd
  apply hQ (pad n v) (fun he ↦ hv (pad_injective n (he.trans (map_zero _).symm)))
  simpa only [map_sub, extend_single, map_one] using map_dvd extend hd

/-- The zero-dimensional torus has no irreducible Laurent equations. -/
theorem not_irreducible_zero_dim (F : Laurent K 0) : ¬ Irreducible F := by
  intro hf
  have he : F = single 0 (F.coeff 0) := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro v
    rw [show v = 0 from Subsingleton.elim ..]
    simp
  have h0 : F.coeff 0 ≠ 0 := by
    intro hz
    rw [hz, single_zero] at he
    exact hf.ne_zero he
  apply hf.not_isUnit
  apply isUnit_iff_dvd_one.mpr
  refine ⟨single 0 (F.coeff 0)⁻¹, ?_⟩
  conv_rhs => lhs; rw [he]
  rw [single_mul_single, zero_add, mul_inv_cancel₀ h0]
  rfl

end Schinzel
