module

public import Schinzel.EvaluationCounts
public import Schinzel.EvaluationShift
public import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section

/-!
# Factoring the completed determinant by sheets

Nonsingularity and the total count force every sheet to have the
full number of points. A simultaneous grouping by sheets then
identifies the squared volume with a product of squared Vandermonde
determinants.
-/

namespace Schinzel
open Matrix Real

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] {m : ℕ}

private theorem full_sheet_equiv (s : ι → σ) (z : ι → ℂ)
    (hg : ((ordinaryPowers m s z)ᴴ * ordinaryPowers m s z).det ≠ 0)
    (hc : Fintype.card ι = Fintype.card σ * m) :
    ∃ e : σ × Fin m ≃ ι, ∀ t k, s (e (t,k)) = t := by
  have hle (t : σ) : Fintype.card {j : ι // s j = t} ≤ m :=
    supported_sheet_card_le _ s (fun i j h => by simp [ordinaryPowers, h]) hg t
  have he (t : σ) : Fintype.card {j : ι // s j = t} = m := by
    by_contra h
    have hlt : (∑ u : σ, Fintype.card {j : ι // s j = u}) < ∑ _ : σ, m :=
      Finset.sum_lt_sum (fun u _ => hle u) ⟨t, Finset.mem_univ _, lt_of_le_of_ne (hle t) h⟩
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv s),
      Finset.sum_const, Finset.card_univ, smul_eq_mul, hc] at hlt
    exact lt_irrefl _ hlt
  let g (t : σ) : Fin m ≃ {j : ι // s j = t} :=
    Fintype.equivOfCardEq ((Fintype.card_fin _).trans (he t).symm)
  let e := (Equiv.sigmaEquivProd σ (Fin m)).symm.trans
    ((Equiv.sigmaCongrRight g).trans (Equiv.sigmaFiberEquiv s))
  exact ⟨e, fun t k => (g t k).property⟩

theorem full_sheet_det (s : ι → σ) (z : ι → ℂ)
    (hg : ((ordinaryPowers m s z)ᴴ * ordinaryPowers m s z).det ≠ 0)
    (hc : Fintype.card ι = Fintype.card σ * m) :
    ∃ e : σ × Fin m ≃ ι, (∀ t k, s (e (t,k)) = t) ∧
      (∀ t, Function.Injective (fun k => z (e (t,k)))) ∧
      log ‖((ordinaryPowers m s z)ᴴ * ordinaryPowers m s z).det‖ =
        ∑ t : σ, log (‖(vandermonde (fun k => z (e (t,k)))).det‖ ^ 2) := by
  obtain ⟨e, he⟩ := full_sheet_equiv s z hg hc
  let r := Equiv.prodComm (Fin m) σ
  let f := r.trans e
  let V (t : σ) := vandermonde (fun k => z (e (t,k)))
  let W := ordinaryPowers m s z
  have hb : W.submatrix r f = blockDiagonal (fun t => (V t)ᵀ) := by
    ext ⟨i,t⟩ ⟨j,u⟩
    change (if t = s (e (u,j)) then z (e (u,j)) ^ i.val else 0) = _
    rw [he, blockDiagonal_apply', transpose_apply]
    by_cases h : t = u <;> simp [h, V]
  have hv : (Wᴴ * W).det = star (∏ t, (V t).det) * (∏ t, (V t).det) := by
    have hp : (W.submatrix r f)ᴴ * W.submatrix r f = (Wᴴ * W).submatrix f f := by
      rw [conjTranspose_submatrix, submatrix_mul_equiv]
    rw [← det_submatrix_equiv_self f, ← hp, hb, det_mul, det_conjTranspose,
      det_blockDiagonal]
    simp_rw [det_transpose]
  have hp : (∏ t, (V t).det) ≠ 0 := right_ne_zero_of_mul (hv ▸ hg : star (∏ t, (V t).det) *
    (∏ t, (V t).det) ≠ 0)
  have hn (t : σ) : (V t).det ≠ 0 := Finset.prod_ne_zero_iff.mp hp _ (Finset.mem_univ t)
  refine ⟨e, he, fun t => det_vandermonde_ne_zero_iff.mp (hn t), ?_⟩
  change log ‖(Wᴴ * W).det‖ = _
  rw [hv, norm_mul, norm_star, ← sq, norm_prod, ← Finset.prod_pow]
  exact log_prod (f := fun t => ‖(V t).det‖ ^ 2) (fun t _ =>
    pow_ne_zero _ (norm_ne_zero_iff.mpr (hn t)))

end Schinzel
