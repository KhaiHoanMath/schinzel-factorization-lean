module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

/-!
# Extending derivations to fractions

The graph x ↦ (x,Dx) is a ring homomorphism to the dual numbers.
After embedding the coefficients into the fraction field every
nonzero denominator maps to a unit. Localization and projection to
the infinitesimal coordinate therefore give the extension.
-/

noncomputable section
namespace Schinzel.Toric

variable {R : Type*} [CommRing R] [IsDomain R]

theorem extend_derivation_fraction (D : R → R) (ha : ∀ x y, D (x+y) = D x + D y)
    (hm : ∀ x y, D (x*y) = D x*y + x*D y) :
    ∃ δ : FractionRing R → FractionRing R, (∀ x y, δ (x+y) = δ x + δ y) ∧
      (∀ x y, δ (x*y) = δ x*y + x*δ y) ∧
      ∀ x, δ (algebraMap R (FractionRing R) x) = algebraMap _ _ (D x) := by
  let F := FractionRing R
  let e := algebraMap R F
  have h0 : D 0 = 0 := add_left_cancel (show D 0 + D 0 = D 0 + 0 by
    rw [← ha,zero_add,add_zero])
  have h1 : D 1 = 0 := add_left_cancel (show D 1 + D 1 = D 1 + 0 by
    simpa only [one_mul,mul_one,add_zero] using (hm 1 1).symm)
  let φ : R →+* TrivSqZeroExt F F := {
    toFun := fun x => (e x,e (D x))
    map_zero' := TrivSqZeroExt.ext (map_zero e) (show e (D 0) = 0 by rw [h0,map_zero])
    map_one' := TrivSqZeroExt.ext (map_one e) (show e (D 1) = 0 by rw [h1,map_zero])
    map_add' := fun x y => TrivSqZeroExt.ext (map_add e x y) (by
      change e (D (x+y)) = e (D x) + e (D y)
      rw [ha,map_add])
    map_mul' := fun x y => TrivSqZeroExt.ext (map_mul e x y) (by
      change e (D (x*y)) = e x * e (D y) + e (D x) * e y
      rw [hm,map_add,map_mul,map_mul,add_comm])
  }
  have hu (x : nonZeroDivisors R) : IsUnit (φ x) := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst,isUnit_iff_ne_zero]
    exact (map_ne_zero_iff e (IsFractionRing.injective _ _)).mpr
      (nonZeroDivisors.ne_zero x.property)
  let ψ : F →+* TrivSqZeroExt F F := IsLocalization.lift hu
  have hψ (x : R) : ψ (e x) = φ x := IsLocalization.lift_eq hu x
  have he : (TrivSqZeroExt.fstHom F F F).toRingHom.comp ψ = RingHom.id F := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors R)
    apply RingHom.ext
    intro x
    change (ψ (e x)).fst = e x
    rw [hψ]
    rfl
  have hf (x : F) : (ψ x).fst = x := DFunLike.congr_fun he x
  refine ⟨fun x => (ψ x).snd,fun x y => ?_,fun x y => ?_,fun x => ?_⟩
  all_goals dsimp only
  · rw [map_add,TrivSqZeroExt.snd_add]
  · rw [map_mul,TrivSqZeroExt.snd_mul,hf,hf,add_comm]
    rfl
  · change (ψ (e x)).snd = e (D x)
    rw [hψ]
    rfl

end Schinzel.Toric
