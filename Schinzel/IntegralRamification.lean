module

public import Schinzel.CommonRamification
public import Schinzel.FiniteContactConclusion
public import Schinzel.ToricSurface
public import Schinzel.ArchOmission

@[expose] public section

/-!
# Reduction to integral equations and the monic geometric statement

A single scalar clears the denominators. No change in the
specialization direction is needed, since every zero of the
original polynomial remains a zero after multiplication. We
therefore need the two local estimates only for integral equations.
-/

namespace Schinzel

open LaurentPolynomial AddMonoidAlgebra
open scoped nonZeroDivisors

variable {n A : ℕ} {F G : Laurent ℚ n}

/-- The formulation with all nontorsion roots is inherited by divisors. -/
theorem RationalRamification.of_dvd (h : RationalRamification G) (hd : F ∣ G) :
    RationalRamification F := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,h.mono ?_⟩
  intro a ha hg L _ _ pb x hx ht he
  apply ha hg L pb x hx ht
  obtain ⟨Q,rfl⟩ := hd
  rw [map_mul,map_mul,he,zero_mul]

theorem integral_associate (F : Laurent ℚ n) :
    ∃ G : Laurent ℚ n, Associated F G ∧ G.coeff.support = F.coeff.support ∧
      ∀ i ∈ G.coeff.support, ∃ z : ℤ, G.coeff i = z := by
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples ℤ⁰ F.coeff.support F.coeff
  let q := algebraMap ℤ ℚ b.val
  have hq : q ≠ 0 := by
    simpa only [q,eq_intCast,Int.cast_ne_zero] using nonZeroDivisors.ne_zero b.property
  have hs : (q • F).coeff.support = F.coeff.support := by
    rw [coeff_smul,Finsupp.support_smul_eq hq]
  refine ⟨q • F,?_,hs,?_⟩
  · rw [Algebra.smul_def,mul_comm]
    exact associated_mul_unit_right _ _
      ((isUnit_iff_ne_zero.mpr hq).map (algebraMap ℚ (Laurent ℚ n)))
  · rw [hs]
    intro i hi
    obtain ⟨z,hz⟩ := hb i hi
    refine ⟨z,?_⟩
    rw [coeff_smul,Finsupp.smul_apply,smul_eq_mul]
    rw [Algebra.smul_def] at hz
    simpa only [q,eq_intCast] using hz.symm
/-- Only contact estimates for integral equations in ranks at least two. -/
def IntegralCriticalBounds (n : ℕ) : Prop :=
  ∀ r : ℕ, 2 ≤ r+1 → r+1 ≤ n → ∀ R : Laurent ℚ (r+1), Irreducible R → FullRank R →
    (∀ i ∈ R.coeff.support, ∃ z : ℤ, R.coeff i = z) →
    Arch.OmissionCost R ∧ ∀ D : ℝ, 0 < D → FiniteContact.UniformCosts R D

theorem IntegralCriticalBounds.ramification (h : IntegralCriticalBounds n)
    {r : ℕ} (h₂ : 2 ≤ r) (hn : r ≤ n)
    (R : Laurent ℚ r) (hi : Irreducible R) (hr : FullRank R) :
    RationalRamification R := by
  cases r with
  | zero => omega
  | succ r =>
    obtain ⟨Q,hq,hs,hc⟩ := integral_associate R
    have hi' := hq.irreducible hi
    have hr' : FullRank Q := by rwa [FullRank,hs]
    obtain ⟨ha,hf⟩ := h r h₂ hn Q hi' hr' hc
    obtain ⟨D,hD,hreg⟩ := RamHeight.regular_all.{0} h₂ hi' hr'
    refine RationalRamification.of_dvd (G := Q) ?_ hq.dvd
    exact FiniteContact.rationalRamification_of_costs hi'.ne_zero hr' hc
      (hreg.mono fun _ he K _ _ => he K)
      (ha.archimedeanLoss h₂ hi'.ne_zero hr' hD.le) (hf D hD)
variable {K : Type*} [Field K] [NumberField K]

/-- The single-column geometric criterion and the two critical estimates suffice. -/
theorem theoremA_of_integral_costs_monic (ha : IntegralCriticalBounds n)
    (hb : MonicLineBertini (AlgebraicClosure K) n A) : TheoremA K n :=
  theoremA_of_ramification_bertini (fun _ => ha.ramification) hb.descend

/-- Alternatively one can separate the geometric argument into a
restriction to two variables and a surface intersection calculation. -/
theorem theoremA_of_integral_costs_surfaces (ha : IntegralCriticalBounds n)
    (hr : Toric.SurfaceRestriction (AlgebraicClosure K) n A)
    (hs : Toric.SurfaceIntersections (AlgebraicClosure K)) : TheoremA K n := by
  obtain ⟨_,h⟩ := Toric.toric_bound_of_surfaces (K := K) hr hs
  exact theoremA_of_ramification_bertini (fun _ => ha.ramification) h

end Schinzel
