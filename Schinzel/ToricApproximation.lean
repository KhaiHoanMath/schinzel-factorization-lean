module

public import Schinzel.ToricGraphGap
public import Schinzel.ToricGraphMap
public import Schinzel.ToricGraphKernel
public import Schinzel.ToricGraphVanish
public import Schinzel.ToricGraphDivide

@[expose] public section

/-!
# An auxiliary polynomial estimate at a corner

A proper relation of degree k on a local sheet expresses each of
the first d powers in terms of the first d−1. Clearing denominators,
the conditions for vanishing to transverse order R are linear over
the ground field. If the cost per order is too small, a nonzero
auxiliary polynomial contradicts the degree of its eliminant.
-/

namespace Schinzel.Toric
open Polynomial

variable {K L : Type*} [Field K] [Field L] {B d k c D a : ℕ}
  {P : Polynomial (Polynomial (K[X]))} {τ : PowerSeries (L[X])}

/-- The leading coefficient g clears denominators of the approximation.
All numerators have y-degree at most H. -/
def SheetRelation (ι : K →+* L) (τ : PowerSeries (L[X])) (k H R : ℕ) : Prop :=
  ∃ (g : K[X]) (u : Fin k → Polynomial (K[X])), g ≠ 0 ∧ g.natDegree ≤ H ∧
    (∀ i j, ((u i).coeff j).natDegree ≤ H) ∧
    (graphExpansion ι X)^R ∣ graphExpansion ι (C g)*τ^k -
      ∑ i, graphExpansion ι (u i)*τ^i.val

theorem sheet_approximation (ι : K →+* L) (hd : 2 ≤ d)
    (he : P.natDegree = d)
    (hi : Irreducible (P.map (algebraMap _ (FractionRing (Polynomial (K[X]))))))
    (hb : ∀ i j, ((P.coeff i).coeff j).natDegree ≤ D)
    (ht : GraphGrowth B 0 τ) (hroot : P.eval₂ (graphExpansion ι) τ = 0)
    (hk : 0 < k) (hkd : k < d)
    (hrel : ∀ R : ℕ, SheetRelation ι τ k (c+a*R) R) :
    B ≤ 64*d^5*a := by
  by_contra! hlarge
  have hh : 64*d^4*(d*a) < B := by
    rwa [show 64*d^4*(d*a) = 64*d^5*a by ring]
  obtain ⟨M,N,R,hgap,hker⟩ := exists_graph_kernel K (c := d*D + d*c) hd hh
  obtain ⟨g,u,hg,hg',hu,hrelation⟩ := hrel R
  obtain ⟨v,hv,hred⟩ := graph_divide (graphExpansion ι) τ hk hkd g u hg' hu hrelation
  have hsize (i j r) : ((v i j).coeff r).natDegree ≤ d*D + d*c + (d*a)*R := by
    refine (hv i j r).trans ?_
    rw [Nat.mul_add d c,← Nat.mul_assoc d a]
    omega
  obtain ⟨φ,hφ⟩ := graph_map (M := M) hsize
  obtain ⟨G,hG,hbox,heq⟩ := hker φ
  have hdiv := graph_vanish_expansion ι τ (pow_ne_zero d hg) hred
    (hφ G (fun i => (hbox i).2) heq)
  have hbound := graph_gap ι hd he hi hb ht hroot hG hbox hdiv
  omega

end Schinzel.Toric
