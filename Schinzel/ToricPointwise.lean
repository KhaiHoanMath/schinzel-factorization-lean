module

public import Schinzel.RamHeightDivisor
public import Schinzel.ToricLocalPoints
public import Schinzel.ToricModelBranch
public import Schinzel.ToricLocalSheets
public import Schinzel.IntermediateAbhyankar

@[expose] public section

/-!
# Local regularity at the two ends and at transverse intersections

The resultant of the central factors is a divisor of the central
discriminant. Away from zero, only its zeros on the graph require
inspection. At a transverse intersection with the reduced branch
locus, regularity of the lifted factors discards the entire primary
component. What remains is supported on the contact locus.
-/

namespace Schinzel.Toric
open Polynomial Hensel

/-- The two ends of the graph on the compactified parameter line. -/
def EndRegularity (K : Type*) [Field K] : Prop :=
  ∀ (q : Polynomial (Laurent K 2)) (P : Polynomial (Polynomial (K[X]))) (B : ℕ),
    0 < B → q.Monic → 2 ≤ q.natDegree → Ordered (branch q) →
    spec (slope B) (branch q) ≠ 0 → OrdinaryModel q P →
    ∀ F G : GraphFactor K, LiftedPair (P.map (graphSubstitution B)) F G →
      PointRegular F 0 ∧ ∃ c : ℕ, ∀ r j, AtInfinity ((layer F r).coeff j) c

/-- Lifting a central factor introduces no pole at a simple zero of
a local equation of the reduced branch locus restricted to the graph. -/
def CrossingRegularity (K : Type*) [Field K] : Prop :=
  ∀ (q : Polynomial (Laurent K 2)) (P : Polynomial (Polynomial (K[X]))) (B : ℕ),
    0 < B → q.Monic → 2 ≤ q.natDegree → Ordered (branch q) →
    spec (slope B) (branch q) ≠ 0 → OrdinaryModel q P →
    ∀ A : Laurent K 2, A ∣ branch q → (∃ k : ℕ, branch q ∣ A^k) →
    ∀ x : (AlgebraicClosure K)ˣ,
      LaurentPolynomial.eval₂ (algebraMap K _) x (spec (slope B) A) = 0 →
      LaurentPolynomial.eval₂ (algebraMap K _) x
        (spec (slope B) (euler (line (slope B)) A)) ≠ 0 →
    ∀ F G : GraphFactor K, LiftedPair (P.map (graphSubstitution B)) F G → PointRegular F x

variable {K : Type*} [Field K] [CharZero K]

theorem graphRegularity_of_points (hend : EndRegularity K) (hcr : CrossingRegularity K) :
    GraphRegularity K := by
  intro q P B hB hm hd ho hn hmodel A ha hk F G h _ _
  obtain ⟨hz,hi⟩ := hend q P B hB hm hd ho hn hmodel F G h
  refine ⟨hi,?_⟩
  have hl : lineField (slope B) q.leadingCoeff ≠ 0 := by rw [hm.leadingCoeff,map_one]; exact one_ne_zero
  obtain ⟨β,hβ,he⟩ := h.exists_divisor (by
    obtain ⟨m,hu,he⟩ := hmodel.2
    rw [central_graph,he,map_scaleRoots _ _ _ hl]
    exact scaled_separable (central_separable hm hd hn) (hu.map _).ne_zero)
  have hdiv := hmodel.central_dvd (B := B) (h.divisor_dvd he)
  obtain ⟨k,hk⟩ := hk
  refine regularOff_of_points hβ he hdiv hk hz ?_
  intro x hx hnz
  apply hcr q P B hB hm hd ho hn hmodel A ha ⟨k,hk⟩ x _ hnz F G h
  rw [aeval_def,← LaurentPolynomial.eval₂_toLaurent] at hx
  have hv := eval₂_zero_of_dvd (hdiv.trans (_root_.map_dvd (spec (slope B)) hk)) hx
  rw [map_pow,map_pow] at hv
  exact eq_zero_of_pow_eq_zero hv

theorem contact_of_local_regularity (haj : AbhyankarJung K)
    (hend : EndRegularity K) (hcr : CrossingRegularity K) : SurfaceContact K :=
  LocalSheets.contact ⟨cornerRoots_of_abhyankar haj,graphRegularity_of_points hend hcr⟩

end Schinzel.Toric
