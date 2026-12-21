module

public import Schinzel.FiniteGauss
public import Schinzel.RootNorm
public import Mathlib.RingTheory.Adjoin.PowerBasis
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Polynomial.GaussNorm

@[expose] public section

/-!
# Gauss norms of generators of the same simple extension

Suppose an element x of a number field generates its extension of K and
is equal to z^p inside that same extension. Then z too is a generator.
Their conjugates are indexed by the same embeddings, so the Gauss norm
of the monic minimal polynomial of x is the p-th power of that of z.
-/

noncomputable section
namespace Schinzel
open Polynomial

variable {K : Type*} [Field K] {f : K[X]} {p : ℕ} {z : AdjoinRoot f}

/-- A p-th root of the tautological element inside its own algebra is
again a power basis generator. -/
def powerBasisOfRootPow (hf : f ≠ 0) (hz : z ^ p = AdjoinRoot.root f) :
    PowerBasis K (AdjoinRoot f) := by
  let _ : Module.Finite K (AdjoinRoot f) := Module.Finite.of_basis (AdjoinRoot.powerBasis hf).basis
  apply PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite K z)
  apply PowerBasis.adjoin_eq_top_of_gen_mem_adjoin (B := AdjoinRoot.powerBasis hf)
  rw [AdjoinRoot.powerBasis_gen, ← hz]
  exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) p

@[simp] theorem powerBasisOfRootPow_gen (hf : f ≠ 0) (hz : z ^ p = AdjoinRoot.root f) :
    (powerBasisOfRootPow hf hz).gen = z := rfl

theorem minpoly_degree_of_root_pow (hf : f ≠ 0) (hz : z ^ p = AdjoinRoot.root f) :
    (minpoly K z).natDegree = f.natDegree := by
  have h := (powerBasisOfRootPow hf hz).natDegree_minpoly
  rw [powerBasisOfRootPow_gen, ← (powerBasisOfRootPow hf hz).finrank,
    (AdjoinRoot.powerBasis hf).finrank, AdjoinRoot.powerBasis_dim] at h
  exact h

section Extensions
variable {E L : Type*} [Field E] [Field L] [Algebra K E] [Algebra K L]
  [IsAlgClosed L] [CharZero K] [FiniteDimensional K E]

theorem minpoly_map_eq_prod_embeddings (b : PowerBasis K E) [Fintype (E →ₐ[K] L)] :
    (minpoly K b.gen).map (algebraMap K L) =
      ∏ σ : E →ₐ[K] L, (X - C (σ b.gen)) := by
  classical
  have hsep : (minpoly K b.gen).Separable := Algebra.IsSeparable.isSeparable K b.gen
  rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic ((minpoly.monic b.isIntegral_gen).map _)]
  rw [Fintype.prod_equiv (b.liftEquiv' (B := L)) (fun σ => X - C (σ b.gen))
    (fun x => X - C x.val) (by intro σ; simp only [PowerBasis.liftEquiv'_apply_coe])]
  rw [Finset.prod_mem_multiset _ _ (fun x => X - C x) (by intro x; rfl),
    Finset.prod_eq_multiset_prod, Multiset.toFinset_val, aroots_def,
    Multiset.dedup_eq_self.mpr (nodup_roots (.map hsep))]

/-- The Gauss norm of the minimal polynomial is the product of the
local contributions of the conjugates. -/
theorem gaussNorm_minpoly_embeddings (b : PowerBasis K E) [Fintype (E →ₐ[K] L)]
    (w : AbsoluteValue L ℝ) (hw : IsNonarchimedean w) :
    ((minpoly K b.gen).map (algebraMap K L)).gaussNorm w 1 =
      ∏ σ : E →ₐ[K] L, max 1 (w (σ b.gen)) := by
  let G : L[X] →* ℝ := {
    toFun := fun f => f.gaussNorm w 1
    map_one' := by simpa only [map_one] using gaussNorm_C w 1 1
    map_mul' := gaussNorm_mul hw zero_lt_one }
  rw [minpoly_map_eq_prod_embeddings b]
  change G _ = _
  rw [map_prod]
  exact Finset.prod_congr rfl fun σ _ => gaussNorm_X_sub_C w (σ b.gen)

end Extensions

variable [NumberField K]

theorem gauss_root_pow_extension [hf : Fact (Irreducible f)] (hz : z ^ p = AdjoinRoot.root f)
    (v : NumberField.FinitePlace K)
    {L : Type*} [Field L] [Algebra K L] [IsAlgClosed L] (w : AbsoluteValue L ℝ)
    (hw : IsNonarchimedean w) (he : ∀ x, w (algebraMap K L x) = v x) :
    gauss v f = v f.leadingCoeff * gauss v (minpoly K z) ^ p := by
  let _ : Module.Finite K (AdjoinRoot f) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis hf.out.ne_zero).basis
  let b := powerBasisOfRootPow hf.out.ne_zero hz
  let a := AdjoinRoot.powerBasis hf.out.ne_zero
  let _ : Fintype (AdjoinRoot f →ₐ[K] L) := PowerBasis.AlgHom.fintype a
  have hb := gaussNorm_minpoly_embeddings b w hw
  have ha := gaussNorm_minpoly_embeddings a w hw
  have hb' : b.gen = z := rfl
  have ha' : a.gen = AdjoinRoot.root f := rfl
  rw [gauss_map_extension v _ w he, hb'] at hb
  rw [gauss_map_extension v _ w he, ha', AdjoinRoot.minpoly_root hf.out.ne_zero, gauss_mul,
    gauss_C, ← hz] at ha
  rw [hb, ← Finset.prod_pow]
  simp_rw [map_pow] at ha
  simp_rw [max_pow_of_nonneg zero_le_one (w.nonneg _), one_pow]
  rw [← ha, mul_left_comm, ← map_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hf.out.ne_zero),
    map_one, mul_one]

/-- For any irreducible f, not necessarily monic, the Gauss norm after
dividing out the leading coefficient is an exact p-th power. -/
theorem gauss_root_pow_general [Fact (Irreducible f)] (hz : z ^ p = AdjoinRoot.root f)
    (v : NumberField.FinitePlace K) :
    gauss v f = v f.leadingCoeff * gauss v (minpoly K z) ^ p := by
  obtain ⟨w, hw, he⟩ := exists_gauss_extension v
  exact gauss_root_pow_extension hz v w hw he

theorem gauss_root_pow [Fact (Irreducible f)] (hm : f.Monic) (hz : z ^ p = AdjoinRoot.root f)
    (v : NumberField.FinitePlace K) :
    gauss v f = gauss v (minpoly K z) ^ p := by
  rw [gauss_root_pow_general hz, hm.leadingCoeff, map_one, one_mul]

end Schinzel
