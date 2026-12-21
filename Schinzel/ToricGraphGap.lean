module

public import Schinzel.ToricGraphGrowth
public import Schinzel.ToricExpansion
public import Schinzel.ToricGraphEliminate

@[expose] public section

/-!
# A degree gap for approximation along a sheet

The order transfer gives a lower bound B(R−N) on the order of a
nonzero eliminant at y=0. The degree in y of the eliminant is at
most dM plus a constant independent of the auxiliary polynomial.
-/

namespace Schinzel.Toric
open Polynomial

variable {K L : Type*} [Field K] [Field L] {B d D M N R : ℕ}
    {P : Polynomial (Polynomial (K[X]))} {τ : PowerSeries (L[X])}

theorem GraphGrowth.eval_word (ι : K →+* L) (ht : GraphGrowth B 0 τ)
    {G : Fin d → Polynomial (K[X])} (hn : ∀ i, (G i).natDegree ≤ N) :
    GraphGrowth B N ((graphWord G).eval₂ (graphExpansion ι) τ) := by
  rw [graphWord,eval₂_finsetSum]
  apply GraphGrowth.sum
  intro i _
  rw [eval₂_monomial]
  apply GraphGrowth.mul _ (ht.pow i.val)
  intro m
  exact (Nat.mul_le_mul_left B ((graphExpansion_degree ι _ m).trans (hn i))).trans
    (Nat.le_add_left ..)

theorem graph_gap (ι : K →+* L) (hd : 2 ≤ d) (he : P.natDegree = d)
    (hi : Irreducible (P.map (algebraMap _ (FractionRing (Polynomial (K[X]))))))
    (hb : ∀ i j, ((P.coeff i).coeff j).natDegree ≤ D)
    (ht : GraphGrowth B 0 τ) (hroot : P.eval₂ (graphExpansion ι) τ = 0)
    {G : Fin d → Polynomial (K[X])} (hg : G ≠ 0)
    (hbox : ∀ i, (G i).natDegree ≤ N ∧ ∀ j, ((G i).coeff j).natDegree ≤ M)
    (hv : (graphExpansion ι X)^R ∣ (graphWord G).eval₂ (graphExpansion ι) τ) :
    B*(R-N) ≤ d*M+d*D := by
  rw [graphExpansion_X] at hv
  have hdiv := (ht.eval_word ι (G := G) (fun i => (hbox i).1)).transfer hv
  obtain ⟨H,hH,hsize,A,C',heq⟩ :=
    graph_eliminate hd he hi hb hg (fun i => (hbox i).2)
  have h := congrArg (Polynomial.eval₂ (graphExpansion ι) τ) heq
  rw [eval₂_add,eval₂_mul,eval₂_mul,eval₂_C,hroot,mul_zero,zero_add] at h
  by_contra! hlt
  apply graphExpansion_bound ι hH (fun i => (hsize i).trans_lt hlt)
  rw [← h]
  exact dvd_mul_of_dvd_right hdiv _

end Schinzel.Toric
