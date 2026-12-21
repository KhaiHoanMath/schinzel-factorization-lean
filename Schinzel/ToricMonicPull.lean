module

public import Schinzel.ToricMonic
public import Schinzel.SupportDescent
public import Mathlib.Algebra.Polynomial.Eval.Irreducible

@[expose] public section

/-!
# The pullback property and finite changes of the line parameter

Power substitutions suffice for the pullback property. Any nonsingular
integral substitution becomes a scalar power upon composition with
a second monomial map. On the specialized line a positive multiple
of its direction corresponds to an injection of rational function fields.
-/

noncomputable section
namespace Schinzel.Toric

open Polynomial Matrix

variable {K : Type*} [Field K] {s k : ℕ}
    {p : Polynomial (Laurent K s)} {V : Mat s} {c w : Vec s}

def PowerStable (p : Polynomial (Laurent K s)) : Prop :=
  ∀ e : ℕ, 0 < e → Irreducible (p.map (powerField K s e))

theorem PowerStable.pull (h : PowerStable p) (hm : p.Monic) (hV : V.det ≠ 0) :
    PowerStable (p.map (Schinzel.pull V)) := by
  intro e he
  let _ := laurent_ufd K s
  let _ : NormalizedGCDMonoid (Laurent K s) := Classical.choice inferInstance
  let U := V * scale s e
  have hU : U.det ≠ 0 := by rw [show U = _ from rfl,det_mul]; exact mul_ne_zero hV (scale_det s he.ne')
  obtain ⟨m,W,hm',_,heq,_⟩ := common_power_cover U hU
  have hmap : (Schinzel.pull (scale s e)).comp (Schinzel.pull V) =
      (Schinzel.pull U : Laurent K s →+* _) := by
    apply RingHom.ext
    intro x
    exact (pull_mul V (scale s e) x).symm
  rw [powerField,← Polynomial.map_map, Polynomial.map_map (Schinzel.pull V) (Schinzel.pull (scale s e)), hmap]
  apply (hm.map _).isPrimitive.irreducible_iff_irreducible_map_fraction_map.mp
  apply (hm.map _).irreducible_of_irreducible_map
    ((algebraMap _ (FractionRing (Laurent K s))).comp (Schinzel.pull W)) _
  rw [Polynomial.map_map]
  have hd : ((algebraMap _ (FractionRing (Laurent K s))).comp (Schinzel.pull W)).comp
      (Schinzel.pull U) = powerField K s m := by
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply,powerField,← pull_mul,heq,scale]
  rw [hd]
  exact h _ (Nat.pos_of_ne_zero hm')

theorem PowerStable.generic (h : PowerStable p) :
    Irreducible (p.map (algebraMap _ (FractionRing (Laurent K s)))) := by
  have he : powerField K s 1 = algebraMap _ (FractionRing (Laurent K s)) := by
    apply RingHom.ext
    intro x
    simp [powerField,scale]
  rw [← he]
  exact h 1 (by decide)

private theorem line_reparam (hk : 0 < k) :
    ∃ φ : FractionRing K[X] →+* FractionRing K[X],
      ∀ x : Laurent K 1, φ (innerFraction x) = innerFraction (pull (scale 1 k) x) := by
  let g : K[X] →+* FractionRing K[X] :=
    innerFraction.comp ((pull (scale 1 k)).comp coverCoefficient)
  have hg : Function.Injective g :=
    innerFraction_injective.comp ((pull_injective (scale_det 1 hk.ne')).comp
      coverCoefficient_injective)
  let φ : FractionRing K[X] →+* FractionRing K[X] := IsFractionRing.lift hg
  let i := (RankOne.collapse (K := K)).symm.toRingHom
  have he : φ.comp (innerFraction.comp i) =
      innerFraction.comp ((pull (scale 1 k)).comp i) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (X : K[X]))
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply,LaurentPolynomial.algebraMap_eq_toLaurent]
    change φ (innerFraction (coverCoefficient x)) = g x
    rw [innerFraction_coverCoefficient]
    exact IsFractionRing.lift_algebraMap hg _
  refine ⟨φ,fun x => ?_⟩
  obtain ⟨x,rfl⟩ := RankOne.collapse.symm.surjective x
  exact DFunLike.congr_fun he x

theorem irreducible_of_line_multiple (hm : p.Monic) (hk : 0 < k) (he : V *ᵥ w = (k:ℤ) • c)
    (hi : Irreducible ((p.map (pull V)).map (lineField w))) :
    Irreducible (p.map (lineField c)) := by
  obtain ⟨φ,hφ⟩ := line_reparam (K := K) hk
  have hM : V * lineMatrix w = lineMatrix c * scale 1 k := by
    ext i j
    fin_cases j
    have h := congrFun he i
    rw [scale,Matrix.mul_smul,Matrix.mul_one]
    simpa [lineMatrix,Matrix.mul_apply,mulVec,dotProduct] using h
  have hmap : φ.comp (lineField c) = (lineField w).comp (pull V) := by
    apply RingHom.ext
    intro x
    simp only [lineField,RingHom.comp_apply,hφ]
    change innerFraction (chartPull (scale 1 k) (chartPull (lineMatrix c) x)) =
      innerFraction (chartPull (lineMatrix w) (chartPull V x))
    rw [← chartPull_mul, ← chartPull_mul,hM]
  apply (hm.map _).irreducible_of_irreducible_map φ _
  rwa [Polynomial.map_map,hmap,← Polynomial.map_map]

end Schinzel.Toric
