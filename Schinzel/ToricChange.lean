module

public import Schinzel.ToricChangeReturn
public import Mathlib.RingTheory.Polynomial.IntegralNormalization

@[expose] public section

/-!
# Irreducibility in graph coordinates

The inverse coordinate change extends to the fraction field, where it
undoes the original substitution on every character. A second change
scales the roots in the remaining variable by any nonzero Laurent
polynomial. Neither change needs a hypothesis on the leading term.
-/

noncomputable section
namespace Schinzel.Toric
open Polynomial AddMonoidAlgebra

variable {K : Type*} [Field K]

private theorem monomial_zpow {F : Type*} [Field F] (i : Laurent K 2 →+* F)
    (v : Vec 2) (j : ℤ) :
    i (single v 1) ^ j = i (single (j • v) 1) := by
  let f := i.toMonoidHom.comp (AddMonoidAlgebra.of K (Vec 2))
  change f (Multiplicative.ofAdd v) ^ j = f (Multiplicative.ofAdd (j • v))
  rw [← map_zpow]
  rfl

private theorem decompose {F : Type*} [Field F] (i : Laurent K 2 →+* F)
    (v : Vec 2) (r : K) :
    i (single 0 r) * (i (single ![1,0] 1) ^ v 0 * i (single ![0,1] 1) ^ v 1) =
      i (single v r) := by
  have he : v 0 • (![1,0] : Vec 2) + v 1 • (![0,1] : Vec 2) = v := by
    funext j
    fin_cases j <;> simp
  rw [monomial_zpow, monomial_zpow, ← map_mul, ← map_mul, single_mul_single,
    single_mul_single,he,zero_add,one_mul,mul_one]

theorem reverse_graphField (K : Type*) [Field K] (B : ℕ) :
    ∃ ψ : GraphField K →+* FractionRing (Laurent K 2),
      ψ.comp (graphField K B) = algebraMap _ _ := by
  let i := algebraMap (Laurent K 2) (FractionRing (Laurent K 2))
  let g := i.comp (graphReturn K B)
  have hg : Function.Injective g := (IsFractionRing.injective _ _).comp (graphReturn_injective K B)
  let ψ : GraphField K →+* FractionRing (Laurent K 2) := IsFractionRing.lift hg
  have hψ (x : Polynomial (K[X])) :
      ψ (algebraMap _ (GraphField K) x) = i (graphReturn K B x) :=
    IsFractionRing.lift_algebraMap hg _
  refine ⟨ψ,RingHom.ext fun x => ?_⟩
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,hx,hy,map_add]
  | single v r =>
    rw [RingHom.comp_apply,graphField_single,map_mul ψ,map_mul ψ,map_zpow₀,map_zpow₀,
      hψ,hψ,hψ,graphReturn_const,graphReturn_y,graphReturn_z]
    exact decompose i v r

theorem graphField_injective (K : Type*) [Field K] (B : ℕ) :
    Function.Injective (graphField K B) := by
  obtain ⟨ψ,hψ⟩ := reverse_graphField K B
  have h : Function.Injective (ψ.comp (graphField K B)) := by
    rw [hψ]
    exact IsFractionRing.injective _ _
  exact fun _ _ e => h (congrArg ψ e)

private theorem irreducible_of_field_map {L E : Type*} [Field L] [Field E]
    {p : L[X]} (φ : L →+* E) (h : Irreducible (p.map φ)) : Irreducible p := by
  refine ⟨fun hu => h.not_isUnit (hu.map (Polynomial.mapRingHom φ)), ?_⟩
  rintro a b rfl
  simpa only [Polynomial.isUnit_map] using h.isUnit_or_isUnit (Polynomial.map_mul φ)

theorem irreducible_graphField (B : ℕ) {q : Polynomial (Laurent K 2)}
    (hi : Irreducible (q.map (algebraMap _ (FractionRing (Laurent K 2))))) :
    Irreducible (q.map (graphField K B)) := by
  obtain ⟨ψ,hψ⟩ := reverse_graphField K B
  apply irreducible_of_field_map ψ
  rw [Polynomial.map_map,hψ]
  exact hi

private def graphScaling {L : Type*} [Field L] {a : L} (ha : a ≠ 0) : L[X] ≃* L[X] where
  toFun p := p.scaleRoots a
  invFun q := q.scaleRoots a⁻¹
  left_inv p := by dsimp; rw [← scaleRoots_mul, mul_inv_cancel₀ ha, scaleRoots_one]
  right_inv q := by dsimp; rw [← scaleRoots_mul, inv_mul_cancel₀ ha, scaleRoots_one]
  map_mul' p q := mul_scaleRoots_of_noZeroDivisors p q _

private theorem irreducible_scaling {R L : Type*} [CommRing R] [Field L]
    (f : R →+* L) (hf : Function.Injective f) {m : R} (hm : f m ≠ 0) {q : R[X]} (hi : Irreducible (q.map f)) :
    Irreducible ((q.scaleRoots m).map f) := by
  have hq : q ≠ 0 := fun e => hi.ne_zero (by rw [e, Polynomial.map_zero])
  have hl := (map_ne_zero_iff _ hf).mpr (leadingCoeff_ne_zero.mpr hq)
  rw [map_scaleRoots q m f hl]
  exact (MulEquiv.irreducible_iff (graphScaling hm)).mpr hi

theorem irreducible_graphField_scaleRoots (B : ℕ) {q : Polynomial (Laurent K 2)}
    (hi : Irreducible (q.map (algebraMap _ (FractionRing (Laurent K 2)))))
    {m : Laurent K 2} (hm : m ≠ 0) :
    Irreducible ((q.scaleRoots m).map (graphField K B)) := by
  have hm' := (map_ne_zero_iff _ (graphField_injective K B)).mpr hm
  exact irreducible_scaling _ (graphField_injective K B) hm' (irreducible_graphField B hi)

end Schinzel.Toric
