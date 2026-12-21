module

public import Schinzel.CurveDimension
public import Schinzel.CurvePoint
public import Schinzel.MinimalPrimes
public import Schinzel.PrimitiveZeros
public import Schinzel.PowerCommon

@[expose] public section

/-!
# The common-zero theorem in three variables

The intersection is a finite union of curves and points. On each
component the shortest relation gives a linear upper bound for the
degree of the parameter of a primitive power line. The height argument
gives a quadratic lower bound. Their incompatibility removes any
restriction on the size of the direction.
-/

namespace Schinzel
open scoped Polynomial
universe u

variable {K : Type u} [Field K] [NumberField K] {F G : Laurent K 3}

theorem three_no_common (hi : Irreducible F) (hg : ¬ F ∣ G) :
    ∃ N : ℕ, ∀ a : Vec 3, NoShortRelation N a → coordGcd a = 1 →
      ∀ p : K[X], Irreducible p → p.coeff 0 ≠ 0 → RankOne.NonTorsion p →
        p.toLaurent ∣ spec a F → ¬ p.toLaurent ∣ spec a G := by
  obtain ⟨S, hS, hmin⟩ := finite_curve_primes F G
  obtain ⟨C, _, hcurve⟩ := curve_dimension.{u} hi hg
  have hall : Outside (fun a : Vec 3 => ∀ P ∈ S, coordGcd a = 1 →
      ∀ (p : K[X]) [Fact (Irreducible p)] (hp : p.coeff 0 ≠ 0), RankOne.NonTorsion p →
      P ≤ RingHom.ker (lineEvalPoly a p hp) →
      ∀ (D : ℕ) (v : Vec 3), v ≠ 0 → inBox D v → line a v = 0 → p.natDegree ≤ C * D) := by
    apply Outside.all
    intro P hP
    obtain ⟨hpr, hf, hg'⟩ := hS P hP
    exact outside_curve_degree P (hcurve _ _ (Ideal.Quotient.eq_zero_iff_mem.mpr hf)
      (Ideal.Quotient.eq_zero_iff_mem.mpr hg'))
  obtain ⟨A, hA⟩ := (eventually_generic_iff _).mp hall
  obtain ⟨B, hB⟩ := power_common hi hg 2
  refine ⟨A + B + 2*C + 1, ?_⟩
  intro a ha hprim p hp h0 ht hf hg'
  let _ : Fact (Irreducible p) := ⟨hp⟩
  obtain ⟨D, hd, hshort, v, hv, hbox, he⟩ := shortest_relation (by decide) ha
  have hlo := hB D (by omega) a hshort p hp h0 ht hf hg'
  let φ := lineEvalPoly a p h0
  obtain ⟨P, hP, hle⟩ := hmin (RingHom.ker φ) (RingHom.ker_isPrime φ)
    (lineEvalPoly_eq_zero_of_dvd h0 hf) (lineEvalPoly_eq_zero_of_dvd h0 hg')
  have hhi := hA a (fun u hu h => ha u hu fun i => (h i).trans (by omega))
    P hP hprim p h0 ht hle (D + 1) v hv hbox he
  nlinarith

/-- Bombieri–Zannier common zeros on arbitrary power lines in the
three-dimensional torus over a number field. -/
theorem commonZeros_three (K : Type*) [Field K] [NumberField K] : CommonZeros K 3 :=
  commonZeros_of_primitive (by decide) fun _ _ hf hg h =>
    three_no_common hf (fun hd => h (hf.associated_of_dvd hg hd))

end Schinzel
