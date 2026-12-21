module

public import Schinzel.GeometricOrbit
public import Schinzel.ScalarLaurent

@[expose] public section

/-!
# Separating a geometric component over a field of definition

The product over the Galois orbit is squarefree. Once a single factor
is defined over an intermediate field, division by that factor descends
to the same field. Its quotient does not contain the factor again.
-/

noncomputable section
namespace Schinzel
open AddMonoidAlgebra

variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {J : Laurent K n}

/-- An irreducible equation in characteristic zero remains squarefree
over an algebraic closure. -/
theorem squarefree_geometric (hj : Irreducible J) : Squarefree (geometric J) := by
  let _ := laurent_ufd (AlgebraicClosure K) n
  obtain ⟨s,_,ha,hi,hd,_⟩ := geometric_orbit hj
  apply ha.squarefree_iff.mpr
  refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ (fun G hG => (hi G hG).1.squarefree)
  intro G hG H hH hne
  apply (hi G hG).1.isRelPrime_iff_not_dvd.mpr
  intro h
  exact hd G hG H hH hne ((hi G hG).1.associated_of_dvd (hi H hH).1 h)

/-- A simple component can be separated over any intermediate field
over which its equation is defined. -/
theorem geometric_complement {L : IntermediateField K (AlgebraicClosure K)}
    {g : Laurent L n} (hj : Irreducible J)
    (hi : Irreducible (mapRingHom (Vec n) (algebraMap L (AlgebraicClosure K)) g))
    (hd : mapRingHom (Vec n) (algebraMap L (AlgebraicClosure K)) g ∣ geometric J) :
    ∃ R : Laurent L n, mapRingHom (Vec n) (algebraMap K L) J = g * R ∧ ¬g ∣ R := by
  let φ := algebraMap L (AlgebraicClosure K)
  have he : mapRingHom (Vec n) φ (mapRingHom (Vec n) (algebraMap K L) J) =
      geometric J := by
    ext v
    rw [coeff_mapRingHom, coeff_mapRingHom, geometric_coeff,
      IsScalarTower.algebraMap_apply K L (AlgebraicClosure K)]
  have hd' : g ∣ mapRingHom (Vec n) (algebraMap K L) J :=
    (map_laurent_dvd_iff φ _ _).mp (by rw [he]; exact hd)
  obtain ⟨R,hR⟩ := hd'
  refine ⟨R,hR,fun h => ?_⟩
  apply hi.not_isUnit
  apply squarefree_geometric hj
  rw [← he,hR,map_mul]
  exact mul_dvd_mul dvd_rfl (map_dvd (mapRingHom (Vec n) φ) h)

end Schinzel
