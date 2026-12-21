module

public import Schinzel.ToricSheetDenominator
public import Schinzel.ToricGraphTruncate

@[expose] public section

/-!
# The elementary lower bound for the contact divisor

The constants in the pole bound at infinity and in the y-degree of
the model disappear from the result. Only the degree in the integral
generator and the degree of the contact divisor remain.
-/

namespace Schinzel.Toric
open Polynomial Hensel

variable {K L : Type*} [Field K] [Field L] {B d c : ℕ}
    {P : Polynomial (Polynomial (K[X]))} {F G : GraphFactor K}
    {f : K[X]} {ι : K →+* L} {τ : PowerSeries (L[X])}

private theorem bounded_y (P : Polynomial (Polynomial (K[X]))) :
    ∃ D : ℕ, ∀ i j, ((P.coeff i).coeff j).natDegree ≤ D := by
  let h (i : ℕ) := ((P.coeff i).support).sup (fun j => ((P.coeff i).coeff j).natDegree)
  refine ⟨P.support.sup h, fun i j => ?_⟩
  by_cases hi : i ∈ P.support
  · by_cases hj : j ∈ (P.coeff i).support
    · exact (Finset.le_sup (f := fun j => ((P.coeff i).coeff j).natDegree) hj).trans
        (Finset.le_sup (f := h) hi)
    simp [notMem_support_iff.mp hj]
  simp [notMem_support_iff.mp hi]

theorem LiftedPair.approximates (h : LiftedPair P F G)
    (hf : f ≠ 0) (hfin : RegularOff F G f)
    (hinf : ∀ r j, AtInfinity ((layer F r).coeff j) c)
    (hroot : FormalFactorRoot ι F τ) (R : ℕ) :
    SheetRelation ι τ (layer F 0).natDegree (c+2*f.natDegree*R) R := by
  obtain ⟨u,hu,he⟩ := graph_truncate hroot (h.numerator hfin hinf R)
  refine ⟨f^(2*R),u,pow_ne_zero _ hf,?_,hu,he⟩
  rw [natDegree_pow,Nat.mul_right_comm 2 R]
  omega

theorem sheet_contact_bound (hd : 2 ≤ d) (he : P.natDegree = d)
    (hi : Irreducible (P.map (algebraMap _ (FractionRing (Polynomial (K[X]))))))
    (ht : GraphGrowth B 0 τ) (hroot : P.eval₂ (graphExpansion ι) τ = 0)
    (hs : LiftedPair P F G)
    (hk : 0 < (layer F 0).natDegree) (hkd : (layer F 0).natDegree < d)
    (hf : f ≠ 0) (hfin : RegularOff F G f)
    (hinf : ∀ r j, AtInfinity ((layer F r).coeff j) c)
    (hfr : FormalFactorRoot ι F τ) :
    B ≤ 128*d^5*f.natDegree := by
  obtain ⟨D,hD⟩ := bounded_y P
  refine (sheet_approximation ι hd he hi hD ht hroot hk hkd
    (hs.approximates hf hfin hinf hfr)).trans_eq ?_
  ring

end Schinzel.Toric
