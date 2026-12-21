module

public import Schinzel.FiniteContactTotal
public import Mathlib.FieldTheory.Normal.Closure

@[expose] public section

/-!
# The field discriminant and the remaining critical values

The finite contribution is bounded here for the actual Euler
derivative of any regular root. The first term has coefficient one.
The second is the explicit root budget. Only the last term, a sum
over distinct critical points, remains to be estimated by the heights
and excesses of the auxiliary points.
-/

noncomputable section
namespace Schinzel.FiniteContact
open Finset NumberField Module Real LaurentPolynomial
open scoped Classical

abbrev Emb (K : Type) [Field K] [NumberField K] := K →ₐ[ℚ] AlgebraicClosure ℚ

abbrev Splitting (K : Type) [Field K] [NumberField K] :=
  ↥(IntermediateField.normalClosure ℚ K (AlgebraicClosure ℚ))

instance splittingNumberField (K : Type) [Field K] [NumberField K] :
    NumberField (Splitting K) := NumberField.mk

variable {K : Type} [Field K] [NumberField K]

def conjugate (σ : Emb K) : K →+* Splitting K :=
  (σ.codRestrict (IntermediateField.normalClosure ℚ K (AlgebraicClosure ℚ)).toSubalgebra
    (fun z => σ.fieldRange_le_normalClosure ⟨z,rfl⟩)).toRingHom

theorem conjugates_injective (pb : PowerBasis ℚ K) {x : K} (hx : x = pb.gen) :
    Function.Injective (fun σ : Emb K => conjugate σ x) := by
  intro σ τ he
  apply pb.algHom_ext
  rw [← hx]
  exact congrArg (fun z : Splitting K => z.val) he

variable {m : ℕ} {a e : Vec m} {F : Laurent ℚ m} {x : Kˣ}
  {D B : ℝ} {β : Type} {b : β → Vec m}

abbrev FieldCosts (F : Laurent ℚ m) (a : Vec m) (b : β → Vec m) (x : Kˣ) :=
  Costs F.coeff.support (line a) (fun i => line (b i)) (coefficients (Splitting K) F)
    (fun σ : Emb K => conjugate σ x)

def FieldCosts.amount (P : FieldCosts F a b x) : ℝ :=
  P.total / (finrank ℚ (Splitting K):ℝ)

def derivativeAt (F : Laurent ℚ m) (a : Vec m) (x : Kˣ) : K :=
  eval₂ (algebraMap ℚ K) x (spec a (euler (line a) F))

theorem away_from_simple [Nonempty β] (pb : PowerBasis ℚ K)
    (hx : (x:K) = pb.gen) (hreg : RamHeight.Regular F a x D)
    (hF : F ≠ 0) (hr : FullRank F) (ha : coordGcd a = 1)
    (hsep : Set.InjOn (line a) F.coeff.support)
    (hc : ∀ i ∈ F.coeff.support, ∃ z : ℤ, F.coeff i = z)
    (hspan : (line e : Vec m → ℤ) ∈ Submodule.span ℤ (Set.range (fun i => (line (b i) : Vec m → ℤ))))
    (hne : line e ≠ 0) (he : ∀ i ∈ F.coeff.support, log⁺ ‖line e i‖ ≤ B)
    (S : Finset (FinitePlace K)) (hn : ∀ w ∈ S, NoSimple w (derivativeAt F a x)) :
    ∃ P : FieldCosts F a b x, (∑ w ∈ S, loss w.val (derivativeAt F a x)) ≤
      3 * F.coeff.support.card * ((finrank ℚ K:ℝ) *
        (fixedCost F D + F.coeff.support.card * B)) + F.coeff.support.card * P.amount := by
  let C := coefficients (Splitting K) F
  let c := coefficients K F
  have hcoeff (σ : Emb K) (i : Vec m) : conjugate σ (c i) = C i := by
    simp [c,C,coefficients]
  have hnz (i : Vec m) (hi : i ∈ F.coeff.support) : C i ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap ℚ (Splitting K)).injective).mpr (Finsupp.mem_support_iff.mp hi)
  have hint (w : FinitePlace (Splitting K)) (i : Vec m) (hi : i ∈ F.coeff.support) :
      w (C i) ≤ 1 := by
    obtain ⟨z,hz⟩ := hc i hi
    unfold C coefficients
    rw [hz,map_intCast]
    exact FiniteJet.integral_int (v := w.val) w.add_le _
  have hres : response F.coeff.support (line a) c (x:K) = derivativeAt F a x :=
    response_value F a x
  have hd : slope F.coeff.support (line e) (values (line a) c (x:K)) ≠ 0 :=
    (euler_value F a e x).trans_ne (hreg.rigid.euler_ne_zero hF hr hne)
  obtain ⟨P,hp⟩ := assemble (s := F.coeff.support) (a := line a)
    (b := fun i => (line (b i) : Vec m → ℤ)) conjugate (AlgHom.card ℚ K (AlgebraicClosure ℚ))
    hcoeff (conjugates_injective pb hx) rfl (hr.projectedGcd_bound ha).1 hsep hnz hint
    hspan x.ne_zero hreg.minimal (hres.trans_ne hreg.simple) hd S
    (fun w hw => by rw [hres];exact hn w hw)
  rw [hres] at hp
  refine ⟨P,?_⟩
  have hL : (0:ℝ) < finrank ℚ (Splitting K) := by exact_mod_cast finrank_pos
  apply le_of_mul_le_mul_left _ hL
  rw [mul_add,mul_left_comm,FieldCosts.amount,mul_left_comm _ (F.coeff.support.card:ℝ),
    mul_div_cancel₀ _ hL.ne']
  exact hp.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sum_rootCost_regular S hreg hr ha he) hL.le)
    (by positivity)) _)

end Schinzel.FiniteContact
