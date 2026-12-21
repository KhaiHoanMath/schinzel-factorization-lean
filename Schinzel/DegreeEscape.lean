module

public import Schinzel.FixedRoot
public import Schinzel.SparseRoots

@[expose] public section

/-!
# Every nontorsion factor has growing degree

The bound applies simultaneously to all factors, including reciprocal
factors. There is no assumption of stability or primitivity.
-/

noncomputable section
namespace Schinzel
open AddMonoidAlgebra LaurentPolynomial
open scoped Polynomial
universe u
variable {K : Type u} [Field K] [NumberField K] {n : ℕ} {J : Laurent K n}

/-- The smallest degree of a nontorsion factor tends to infinity as
the shortest relation on the direction tends to infinity. -/
theorem outside_factor_degree (hn : 2 ≤ n) (hj : Irreducible J) (hr : FullRank J)
    (D : ℕ) :
    Outside (fun a => ∀ f : K[X], Irreducible f → f.coeff 0 ≠ 0 →
      f.toLaurent ∣ core (spec a J) → D < f.natDegree) := by
  obtain ⟨s,hs⟩ := sparse_roots_finite.{u,u} (AlgebraicClosure K)
    (rationalNorm J) (rationalNorm_ne_zero hj.ne_zero) (Module.finrank ℚ K * D)
  have hne : Outside (fun a => spec a J ≠ 0) :=
    ⟨collisionSet J, fun _ => spec_ne_zero hj.ne_zero⟩
  have hgen : Outside (Generic (collisionSet (rationalNorm J))) := ⟨_, fun _ h => h⟩
  refine ((hgen.and hne).and (outside_core_avoids hn hj hr s)).mono ?_
  rintro a ⟨⟨ha, hJ⟩, havoid⟩ f hf h0 hd
  by_contra! hsmall
  let _ : Fact (Irreducible f) := ⟨hf⟩
  let _ : Module.Finite K (AdjoinRoot f) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis hf.ne_zero).basis
  let _ : NumberField (AdjoinRoot f) := NumberField.of_module_finite K _
  have hdeg : Module.finrank ℚ (AdjoinRoot f) ≤ Module.finrank ℚ K * D := by
    rw [← Module.finrank_mul_finrank ℚ K, (AdjoinRoot.powerBasis hf.ne_zero).finrank,
      AdjoinRoot.powerBasis_dim]
    exact Nat.mul_le_mul_left _ hsmall
  have hrdiv := (hd.trans (isCore_core hJ).dvd).trans (map_dvd (spec a) (dvd_rationalNorm J))
  rw [← map_spec_coeff] at hrdiv
  have hw : eval₂ (algebraMap K (AdjoinRoot f)) (rootUnit f h0) f.toLaurent = 0 := by
    rw [eval₂_toLaurent]
    exact AdjoinRoot.eval₂_root f
  have hΦ := eval₂_zero_of_dvd hrdiv hw
  rw [eval₂_mapRingHom, ← IsScalarTower.algebraMap_eq] at hΦ
  obtain ⟨x, hx⟩ := exists_laurent_zero (RankOne.toLaurent_irreducible hf h0).not_isUnit
  apply havoid x _ (eval₂_zero_of_dvd hd hx)
  rw [eval₂_toLaurent] at hx
  have hmem := hs a ha _ hdeg _ hΦ (AdjoinRoot.lift _ _ hx)
  change (AdjoinRoot.lift _ _ hx) (AdjoinRoot.root f) ∈ s at hmem
  rwa [AdjoinRoot.lift_root] at hmem

end Schinzel
