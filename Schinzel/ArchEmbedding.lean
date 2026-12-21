module

public import Schinzel.ArchSum
public import Schinzel.RamSimpleBudget
public import Schinzel.CoverRootHeightBase

@[expose] public section

/-!
# Specialization at the embeddings of a number field

For a power basis, different complex embeddings give distinct images
of the generator. The normalized horizontal derivative is precisely
the image of the Euler derivative divided by the radius.
-/

namespace Schinzel.Arch
open NumberField LaurentPolynomial Real Finset

variable {m : ℕ} {a : Vec m} {F : Laurent ℚ m} {L : Type*} [Field L] [NumberField L]
variable {x : Lˣ} {C H D : ℝ} {A : (L →+* ℂ) → ℝ} {V : Finset (Mark (Vec m))}

noncomputable def coefficients (F : Laurent ℚ m) (i : Vec m) : ℂ :=
  algebraMap ℚ ℂ (F.coeff i)

noncomputable def eulerValue (F : Laurent ℚ m) (a : Vec m) (x : Lˣ) : L :=
  eval₂ (algebraMap ℚ L) x (spec a (euler (line a) F))

theorem images_injective (pb : PowerBasis ℚ L) (hx : (x:L) = pb.gen) :
    Function.Injective (fun σ : L →+* ℂ => σ (x:L)) := by
  intro σ τ he
  have he' : σ.toRatAlgHom pb.gen = τ.toRatAlgHom pb.gen := by
    rw [← hx]
    exact he
  exact congrArg AlgHom.toRingHom (pb.algHom_ext he')

theorem normalized_eval (F : Laurent ℚ m) (a : Vec m) (x : Lˣ) (σ : L →+* ℂ) :
    normalized F.coeff.support (line a) (coefficients F) (radius a) (σ x) =
      σ (eulerValue F a x) / (radius a:ℂ) := by
  have hσ (r : ℚ) : σ (algebraMap ℚ L r) = algebraMap ℚ ℂ r :=
    σ.toRatAlgHom.commutes r
  simp only [eulerValue,FiniteContact.eval_euler,map_sum,map_mul,map_zpow₀,map_intCast,hσ,
    normalized,terms,freq,coefficients,Complex.ofReal_natCast,← mul_div_assoc,← sum_div]

theorem root_eval (hz : eval₂ (algebraMap ℚ L) x (spec a F) = 0) (σ : L →+* ℂ) :
    ∑ i ∈ F.coeff.support, terms (line a) (coefficients F) (σ x) i = 0 := by
  rw [eval₂_spec_sum] at hz
  have hσ (r : ℚ) : σ (algebraMap ℚ L r) = algebraMap ℚ ℂ r := σ.toRatAlgHom.commutes r
  simpa only [terms,coefficients,map_sum,map_mul,map_zpow₀,hσ,map_zero] using congrArg σ hz

theorem loss_eq (hN : 1 ≤ (radius a:ℝ)) (he : eulerValue F a x ≠ 0) (σ : L →+* ℂ) :
    loss F.coeff.support (line a) (coefficients F) (radius a) (σ x) =
      max 0 (log (radius a) - log (InfinitePlace.mk σ (eulerValue F a x))) := by
  have hne : σ (eulerValue F a x) ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr he
  rw [loss,normalized_eval,norm_div,Complex.norm_natCast,
    log_div (norm_ne_zero_iff.mpr hne) (by linarith),neg_sub]
  rfl

/-- The archimedean sum with the multiplicity of each infinite place.
All terms on the right are explicit. -/
theorem infinite_place_bound (pb : PowerBasis ℚ L) (hx : (x:L) = pb.gen)
    (hd : Direction F.coeff.support (line a) (coefficients F) (radius a) C H)
    (hD : 0 ≤ D) (he : eulerValue F a x ≠ 0)
    (hr : ∀ σ : L →+* ℂ, RootData F.coeff.support (line a) (coefficients F) (radius a)
      C H (A σ) (σ x) V) :
    ∑ w : InfinitePlace L, (w.mult:ℝ) * max 0
      (log (radius a) - log (w (eulerValue F a x))) ≤
      (∑ σ : L →+* ℂ, allowance F.coeff.support.card (A σ) D) +
      coarseCost V F.coeff.support.card C D * (30*F.coeff.support.card*H) +
      F.coeff.support.card * ∑ R ∈ V, R.cost F.coeff.support (line a) (coefficients F) H := by
  rw [infinitePlace_sum (fun w : InfinitePlace L =>
    max 0 (log (radius a) - log (w (eulerValue F a x))))]
  simp_rw [← loss_eq hd.scale he]
  exact two_scales hd hD (images_injective pb hx).injOn (fun σ _ => hr σ)

end Schinzel.Arch
