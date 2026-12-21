module

public import Schinzel.UnitObstruction
public import Schinzel.CoreWidth

@[expose] public section

/-!
# Absolute products in the root field

Grouping the absolute embeddings by their restriction to the coefficient
field accounts for all multiplicities. A polynomial representative of the
core has degree comparable to the degree of the root field over ℚ.
-/

noncomputable section
namespace Schinzel
open Polynomial NumberField

variable {K L : Type*} [Field K] [Field L] [NumberField K]

theorem prod_embeddings_eq_relative [NumberField L] [Algebra K L]
    [Module.Finite K L] (b : PowerBasis K L) :
    (∏ φ : L →+* ℂ, max 1 ‖φ b.gen‖) =
      ∏ v : K →+* ℂ, ((minpoly K b.gen).map v).mahlerMeasure := by
  classical
  let res : (L →+* ℂ) → (K →+* ℂ) := fun φ => φ.comp (algebraMap K L)
  rw [← Fintype.prod_fiberwise res]
  apply Finset.prod_congr rfl
  intro v _
  let _ : Algebra K ℂ := v.toAlgebra
  let _ : Fintype (L →ₐ[K] ℂ) := PowerBasis.AlgHom.fintype b
  let e : {φ : L →+* ℂ // res φ = v} ≃ (L →ₐ[K] ℂ) := {
    toFun := fun φ => { φ.val with commutes' := fun r => DFunLike.congr_fun φ.property r }
    invFun := fun φ => ⟨φ.toRingHom, RingHom.ext fun r => φ.commutes r⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  change _ = ((minpoly K b.gen).map (algebraMap K ℂ)).mahlerMeasure
  rw [mahler_minpoly_embeddings b]
  exact Fintype.prod_equiv e _ _ fun _ => rfl

variable {n : ℕ} {J : Laurent K n} {a : Vec n} {f : K[X]}

theorem product_root_bound [hi : Fact (Irreducible f)] [NumberField (AdjoinRoot f)]
    (hJ : J ≠ 0) (ha : Generic (collisionSet J) a)
    (hf : f.coeff 0 ≠ 0) (hd : f.toLaurent ∣ spec a J)
    {p : ℕ} (hp : p.Prime) {z : AdjoinRoot f} (hz : z ^ p = AdjoinRoot.root f) :
    (∏ φ : AdjoinRoot f →+* ℂ, max 1 ‖φ z‖) ≤ ∏ v : K →+* ℂ, measureBound J v := by
  let _ : Module.Finite K (AdjoinRoot f) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis hi.out.ne_zero).basis
  let b := powerBasisOfRootPow hi.out.ne_zero hz
  have h := prod_embeddings_eq_relative b
  rw [show b.gen = z from rfl] at h
  rw [h]
  refine Finset.prod_le_prod₀ (fun _ _ => mahlerMeasure_nonneg _) fun v _ => ?_
  have hm := (minpoly.monic (IsIntegral.of_finite K z)).map v
  have h1 : 1 ≤ ((minpoly K z).map v).mahlerMeasure :=
    one_le_mahlerMeasure_of_one_le_norm_leadingCoeff (by rw [hm.leadingCoeff, norm_one])
  exact (le_self_pow₀ h1 hp.ne_zero).trans (mahler_root_pow_le hJ ha hf hd hz v)

/-- The power root is taken in the root field itself. Its absolute
degree as a field extension therefore controls the radius of the line. -/
theorem FullRank.radius_le_root_degree (hn : 2 ≤ n) (hj : Irreducible J) (hr : FullRank J) :
    ∃ D : ℕ, Outside (fun a => ∀ (f : K[X]) [Fact (Irreducible f)],
      Associated (core (spec a J)) f.toLaurent →
      radius a ≤ D * Module.finrank ℚ (AdjoinRoot f)) := by
  obtain ⟨D, _, h⟩ := hr.core_width hn hj
  refine ⟨D, h.mono ?_⟩
  rintro b ⟨g, hg, he, hb⟩ f hf hfa
  let _ : Module.Finite K (AdjoinRoot f) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis hf.out.ne_zero).basis
  let _ : NumberField (AdjoinRoot f) := NumberField.of_module_finite K _
  have hgf := (RankOne.toLaurent_dvd_iff hg).mp (he.symm.trans hfa).dvd
  have hdeg : g.natDegree ≤ Module.finrank K (AdjoinRoot f) := by
    rw [(AdjoinRoot.powerBasis hf.out.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
    exact natDegree_le_of_dvd hgf hf.out.ne_zero
  exact hb.trans (Nat.mul_le_mul_left D (hdeg.trans
    (Module.finrank_top_le_finrank_of_isScalarTower ℚ K (AdjoinRoot f))))

end Schinzel
