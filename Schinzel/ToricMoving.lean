module

public import Schinzel.ToricPointRegular
public import Schinzel.RamHeightLift

@[expose] public section

/-!
# Following a moving branch locus

At a transverse intersection the convenient local coordinate is a
parameter for the branch divisor. In this coordinate the old variable
y can depend on t. Integrality must therefore descend one coefficient
at a time. At each step the reduced denominator of the constant term
is a unit throughout the chart. Subtract its expansion, then divide
by t and repeat.
-/

noncomputable section
namespace Schinzel.Toric
open Polynomial Hensel IsFractionRing

variable {K E : Type*} [Field K] [Field E] {x : AlgebraicClosure K}
  {R : Subring E} {ψ : PowerSeries (FractionRing K[X]) →+* PowerSeries E}

def atBase (ψ : PowerSeries (FractionRing K[X]) →+* PowerSeries E) :
    FractionRing K[X] →+* E :=
  PowerSeries.constantCoeff.comp (ψ.comp PowerSeries.C)

structure MovingChart (x : AlgebraicClosure K) (R : Subring E)
    (ψ : PowerSeries (FractionRing K[X]) →+* PowerSeries E) : Prop where
  parameter : ψ PowerSeries.X = PowerSeries.X
  polynomial : ∀ p : K[X], ∃ q : PowerSeries R,
    PowerSeries.map R.subtype q = ψ (PowerSeries.C (algebraMap K[X] _ p)) ∧
      (aeval x p ≠ 0 ↔ IsUnit q)

theorem MovingChart.specialize (h : MovingChart x R ψ) (p : K[X]) :
    ∃ h : atBase ψ (algebraMap K[X] _ p) ∈ R, aeval x p ≠ 0 ↔
      IsUnit (⟨atBase ψ (algebraMap K[X] _ p),h⟩ : R) := by
  obtain ⟨q,hq,he⟩ := h.polynomial p
  have hz : atBase ψ (algebraMap K[X] _ p) = (PowerSeries.constantCoeff q).val := by
    rw [atBase,RingHom.comp_apply,RingHom.comp_apply,← hq,
      ← PowerSeries.coeff_zero_eq_constantCoeff,PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff]
    rfl
  refine ⟨hz.symm ▸ (PowerSeries.constantCoeff q).property,?_⟩
  rw [he,PowerSeries.isUnit_iff_constantCoeff]
  exact iff_of_eq (congrArg IsUnit (Subtype.ext hz.symm))

private theorem MovingChart.constant (h : MovingChart x R ψ)
    {z : FractionRing K[X]} (hz : atBase ψ z ∈ R) :
    ψ (PowerSeries.C z) ∈ (PowerSeries.map R.subtype).range := by
  obtain ⟨u,hu,_⟩ := h.polynomial (num K[X] z)
  obtain ⟨v,hv,he⟩ := h.polynomial (den K[X] z)
  obtain ⟨a,ha⟩ := isUnit_iff_exists_inv.mp
    (he.mp (regular_denominator (atBase ψ) R h.specialize hz))
  refine ⟨a*u,?_⟩
  rw [map_mul,hu,← denominator_identity,map_mul,map_mul,← hv,← mul_assoc,← map_mul,
    mul_comm a,ha,map_one,one_mul]

theorem MovingChart.integral (h : MovingChart x R ψ)
    (f : PowerSeries (FractionRing K[X])) (hf : ∀ r, PowerSeries.coeff r (ψ f) ∈ R)
    (n : ℕ) : atBase ψ (PowerSeries.coeff n f) ∈ R := by
  have he : PowerSeries.X ∣ f - PowerSeries.C (PowerSeries.constantCoeff f) := by
    rw [PowerSeries.X_dvd_iff,map_sub,PowerSeries.constantCoeff_C,sub_self]
  obtain ⟨g,hg⟩ := he
  have he' := congrArg ψ hg
  rw [map_sub,map_mul,h.parameter] at he'
  have hc := congrArg PowerSeries.constantCoeff he'
  rw [map_sub,map_mul,PowerSeries.constantCoeff_X,zero_mul,sub_eq_zero] at hc
  have hz : atBase ψ (PowerSeries.constantCoeff f) ∈ R := by
    rw [atBase,RingHom.comp_apply,RingHom.comp_apply,← hc,← PowerSeries.coeff_zero_eq_constantCoeff]
    exact hf 0
  cases n with
  | zero => rwa [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    have hec := congrArg (PowerSeries.coeff (n+1)) hg
    rw [map_sub,PowerSeries.coeff_C,ite_eq_right (Nat.succ_ne_zero _),sub_zero,
      PowerSeries.coeff_succ_X_mul] at hec
    rw [hec]
    refine h.integral g ?_ n
    obtain ⟨v,hv⟩ := h.constant hz
    intro r
    rw [← PowerSeries.coeff_succ_X_mul,← he',map_sub,← hv,PowerSeries.coeff_map]
    exact sub_mem (hf _) (PowerSeries.coeff (r+1) v).property
termination_by n

end Schinzel.Toric
