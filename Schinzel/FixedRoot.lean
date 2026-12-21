module

public import Schinzel.GeometricLines
public import Schinzel.ParallelGaps
public import Schinzel.ClusterGap
public import Schinzel.BinomialClusters
public import Schinzel.ExpandingPlace

@[expose] public section

/-!
# Excluding a fixed nontorsion point

The differences of exponents with small projection need not disappear
on generic directions. They do, however, all belong to a single cyclic
subgroup. At an expanding place the terms of a vanishing sum can be
separated along the cosets of that subgroup.
-/

noncomputable section
namespace Schinzel
open AddMonoidAlgebra LaurentPolynomial

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {J : Laurent K n}

/-- The exceptional hyperplanes here may depend on the point. -/
theorem outside_fixed_root (hn : 2 ≤ n) (hj : Irreducible J) (hr : FullRank J)
    {z : (AlgebraicClosure K)ˣ} (hnt : ¬∃ k : ℕ, 0 < k ∧ z ^ k = 1) :
    Outside (fun a => eval₂ (algebraMap K (AlgebraicClosure K)) z (spec a J) ≠ 0) := by
  obtain ⟨ν, hν⟩ := exists_expanding_place hnt
  obtain ⟨s, _, ha, hi, _, ht, _⟩ := geometric_orbit hj
  let ψ := eval₂ (RingHom.id (AlgebraicClosure K)) z
  have hall : Outside (fun a => ∀ G ∈ s, ψ (spec a G) ≠ 0) := by
    apply Outside.all
    intro G hG
    have hgr := fullRank_geometric_factor hr ha hG (ht G hG)
    obtain ⟨M, hM⟩ := cluster_gap ν hν G.coeff.support (fun v => G.coeff v)
    refine (outside_parallel_gaps (by omega : 0 < n) G.coeff.support M).mono ?_
    rintro a ⟨u, hu, hg⟩ hz
    unfold ψ at hz
    rw [eval₂_spec_sum] at hz
    exact not_vanishing_clusters (a := a) (z := z) hn (hi G hG).1 hgr hu (hM a u hg hz)
  refine hall.mono ?_
  intro a h hz
  have hψ : ψ (spec a (geometric J)) = 0 := by
    unfold ψ geometric
    rwa [← map_spec_coeff, eval₂_mapRingHom, RingHom.id_comp]
  have hprod := ((ha.map (spec a)).map ψ).eq_zero_iff.mp hψ
  rw [map_prod, map_prod] at hprod
  exact (Finset.prod_ne_zero_iff.mpr h) hprod

/-- The core eventually avoids any prescribed finite set, including
points of finite order. -/
theorem outside_core_avoids (hn : 2 ≤ n) (hj : Irreducible J) (hr : FullRank J)
    (s : Finset (AlgebraicClosure K)) :
    Outside (fun a => ∀ z : (AlgebraicClosure K)ˣ, z.val ∈ s →
      eval₂ (algebraMap K (AlgebraicClosure K)) z (core (spec a J)) ≠ 0) := by
  have hJ : Outside (fun a => spec a J ≠ 0) :=
    ⟨collisionSet J, fun _ => spec_ne_zero hj.ne_zero⟩
  have hall : Outside (fun a => ∀ x ∈ s, ∀ z : (AlgebraicClosure K)ˣ, z.val = x →
      (¬ ∃ k : ℕ, 0 < k ∧ z ^ k = 1) →
      eval₂ (algebraMap K (AlgebraicClosure K)) z (spec a J) ≠ 0) := by
    apply Outside.all
    intro x _
    by_cases hx : ∃ z : (AlgebraicClosure K)ˣ, z.val = x ∧ ¬∃ k : ℕ, 0 < k ∧ z ^ k = 1
    · obtain ⟨z, rfl, ht⟩ := hx
      refine (outside_fixed_root hn hj hr ht).mono ?_
      intro a ha y he _
      rwa [Units.ext he]
    exact ⟨∅, fun _ _ z he ht => (hx ⟨z, he, ht⟩).elim⟩
  refine (hJ.and hall).mono ?_
  rintro a ⟨ha, hs⟩ z hz he
  obtain ⟨hzero, hnt⟩ := ((isCore_core ha).eval₂_eq_zero_iff z).mp he
  exact hs _ hz z rfl hnt hzero

end Schinzel
