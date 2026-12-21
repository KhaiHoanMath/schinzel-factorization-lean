module

public import Schinzel.ToricMoving
public import Schinzel.RamHeightLocal
public import Schinzel.ToricPointwise

@[expose] public section

/-!
# Local branches at a transverse intersection

In the coordinates in which the branch divisor is stationary,
assume a splitting into integral sheets. Only the variable along
the graph changes. Descend the lifted coefficients to see that no
pole occurs at the chosen point.
-/

noncomputable section
namespace Schinzel.Toric
open Polynomial Hensel

universe u
variable {K : Type u} [Field K] {E : Type*} [Field E]
  {F G : GraphFactor K} {P : Polynomial (Polynomial (K[X]))}
  {x : AlgebraicClosure K} {R : Subring E}
  {ψ : PowerSeries (FractionRing K[X]) →+* PowerSeries E}

def movingPoly (P : Polynomial (Polynomial (K[X])))
    (ψ : PowerSeries (FractionRing K[X]) →+* PowerSeries E) : (PowerSeries E)[X] :=
  (graphPoly P (RingHom.id _)).map ψ

theorem MovingChart.of_factors (hc : MovingChart x R ψ) (h : LiftedPair P F G)
    (hs : ∀ f : (PowerSeries E)[X], f.Monic → f ∣ movingPoly P ψ →
      ∀ i j, PowerSeries.coeff i (f.coeff j) ∈ R) : PointRegular F x := by
  obtain ⟨f,hf,hd,_,he⟩ := h.graph_dvd (RingHom.id _)
  refine pointRegular_of_embedding (atBase ψ) R hc.specialize ?_
  intro r j
  change atBase ψ (RingHom.id _ ((layer F r).coeff j)) ∈ R
  rw [← he]
  apply hc.integral
  intro i
  have hi := hs (f.map ψ) (hf.map _) (Polynomial.map_dvd ψ hd) i j
  rwa [coeff_map] at hi

theorem MovingChart.of_split (hc : MovingChart x R ψ) (h : LiftedPair P F G)
    (hs : (movingPoly P ψ).Splits)
    (hr : ∀ z, (movingPoly P ψ).IsRoot z → ∀ i, PowerSeries.coeff i z ∈ R) :
    PointRegular F x := by
  obtain ⟨g,hg,rfl⟩ := monic_preimage h.monic₂ h.lower₂
  obtain ⟨f,hf,rfl⟩ := monic_preimage h.monic₁ h.lower₁
  have hm : (graphPoly P (RingHom.id _)) = f*g := by
    ext i r
    have he := h.eq r i
    rw [← _root_.map_mul,coeff_layer] at he
    rw [graphPoly,coeff_map,RingHom.comp_apply,coeToPowerSeries.ringHom_apply,
      coeff_coe,coe_mapRingHom,coeff_map,RingHom.comp_apply,RingHom.id_apply,he]
  have hn : movingPoly P ψ ≠ 0 := by
    unfold movingPoly
    rw [hm]
    exact ((hf.mul hg).map _).ne_zero
  exact hc.of_factors h fun _ hm' hd' =>
    split_integral_coeff R hm' (hs.of_dvd hn hd') (fun z hz => hr z (hz.dvd hd'))

theorem MovingChart.of_irreducible (hc : MovingChart x R ψ) (h : LiftedPair P F G)
    (hr : ∀ f : (PowerSeries E)[X], f.Monic → Irreducible f → f ∣ movingPoly P ψ →
      ∀ r j, PowerSeries.coeff r (f.coeff j) ∈ R) :
    PointRegular F x :=
  hc.of_factors h (integral_factors_coeff R hr)

/-- Splitting after a local change of the longitudinal coordinate.
The splitting involves only the given cover and the intersection,
independently of the choice of a lifted factorization. -/
def CrossingSplitting (K : Type u) [Field K] : Prop :=
  ∀ (q : Polynomial (Laurent K 2)) (P : Polynomial (Polynomial (K[X]))) (B : ℕ),
    0 < B → q.Monic → 2 ≤ q.natDegree → Ordered (branch q) →
    spec (slope B) (branch q) ≠ 0 → OrdinaryModel q P →
    ∀ A : Laurent K 2, A ∣ branch q → (∃ k : ℕ, branch q ∣ A^k) →
    ∀ x : (AlgebraicClosure K)ˣ,
      LaurentPolynomial.eval₂ (algebraMap K _) x (spec (slope B) A) = 0 →
      LaurentPolynomial.eval₂ (algebraMap K _) x
        (spec (slope B) (euler (line (slope B)) A)) ≠ 0 →
    ∃ (E : Type u) (_ : Field E) (R : Subring E)
      (ψ : PowerSeries (FractionRing K[X]) →+* PowerSeries E),
        MovingChart (x : AlgebraicClosure K) R ψ ∧
        (movingPoly (P.map (graphSubstitution B)) ψ).Splits ∧
        ∀ z, (movingPoly (P.map (graphSubstitution B)) ψ).IsRoot z →
          ∀ i, PowerSeries.coeff i z ∈ R

theorem CrossingSplitting.regularity (h : CrossingSplitting K) : CrossingRegularity K := by
  intro q P B hB hm hd ho hn hmodel A ha hk x hx he F G hl
  obtain ⟨E,hE,R,ψ,hc,hs,hr⟩ := h q P B hB hm hd ho hn hmodel A ha hk x hx he
  exact hc.of_split hl hs hr

end Schinzel.Toric
