module

public import Schinzel.ToricPointwise
public import Schinzel.ToricInfinity
public import Schinzel.ToricPointRegular
public import Schinzel.RamHeightLocal

@[expose] public section

/-!
# Transport of local splittings at the ends of the graph

At either end, the coefficients of each individual sheet are regular
after one fixed rescaling of the integral generator. The same bound
then holds for the elementary symmetric polynomials of any subset,
with the exponent multiplied by the size of the subset. Descent to
the original function field only uses the centre of each place.
-/

namespace Schinzel.Toric
open Polynomial Hensel

universe u

variable {K : Type u} [Field K]

/-- A splitting in a field extension with a subring at the origin. -/
def SplitAtZero (P : Polynomial (Polynomial (K[X]))) : Prop :=
  ∃ (E : Type u) (_ : Field E) (φ : FractionRing K[X] →+* E) (R : Subring E),
    (∀ p : K[X], ∃ h : φ (algebraMap K[X] _ p) ∈ R,
      aeval (0 : AlgebraicClosure K) p ≠ 0 ↔ IsUnit (⟨_,h⟩ : R)) ∧
    (graphPoly P φ).Splits ∧
    ∀ x, (graphPoly P φ).IsRoot x → ∀ i, PowerSeries.coeff i x ∈ R

/-- A splitting at infinity, allowing one pole bound for all roots. -/
def SplitAtInfinity (P : Polynomial (Polynomial (K[X]))) : Prop :=
  ∃ (E : Type u) (_ : Field E) (φ : FractionRing K[X] →+* E) (R : Subring E),
    InfinityPlace φ R ∧ (graphPoly P φ).Splits ∧
    ∃ c : ℕ, ∀ x, (graphPoly P φ).IsRoot x → ∀ i,
      reciprocal φ ^ c * PowerSeries.coeff i x ∈ R

def EndSplitting (K : Type u) [Field K] : Prop :=
  ∀ (q : Polynomial (Laurent K 2)) (P : Polynomial (Polynomial (K[X]))) (B : ℕ),
    0 < B → q.Monic → 2 ≤ q.natDegree → Ordered (branch q) →
    spec (slope B) (branch q) ≠ 0 → OrdinaryModel q P →
      SplitAtZero (P.map (graphSubstitution B)) ∧ SplitAtInfinity (P.map (graphSubstitution B))

variable {P : Polynomial (Polynomial (K[X]))} {F G : GraphFactor K}

theorem SplitAtZero.regular (h : SplitAtZero P) (hl : LiftedPair P F G) :
    PointRegular F 0 := by
  obtain ⟨E,i,φ,R,hp,hs,hr⟩ := h
  exact pointRegular_of_embedding φ R hp (hl.integral φ R hs hr)

theorem reciprocal_ne_zero {E : Type*} [Field E] (φ : FractionRing K[X] →+* E) :
    reciprocal φ ≠ 0 := by
  apply inv_ne_zero
  rw [map_ne_zero_iff _ φ.injective,
    map_ne_zero_iff _ (IsFractionRing.injective _ _)]
  exact X_ne_zero

theorem SplitAtInfinity.bounded (h : SplitAtInfinity P) (hl : LiftedPair P F G) :
    ∃ c : ℕ, ∀ r j, AtInfinity ((layer F r).coeff j) c := by
  obtain ⟨E,i,φ,R,hp,hs,c,hr⟩ := h
  obtain ⟨d,hd⟩ := hl.scaled_integral φ R _ (R.pow_mem hp.mem c)
    (pow_ne_zero _ (reciprocal_ne_zero φ)) hs hr
  refine ⟨c*d,fun r j => atInfinity_of_embedding hp ?_⟩
  rw [pow_mul]
  exact hd r j

theorem EndSplitting.regularity (h : EndSplitting K) : EndRegularity K := by
  intro q P B hB hm hd ho hn hmodel F G hl
  obtain ⟨h₀,hinf⟩ := h q P B hB hm hd ho hn hmodel
  exact ⟨h₀.regular hl,hinf.bounded hl⟩

end Schinzel.Toric
