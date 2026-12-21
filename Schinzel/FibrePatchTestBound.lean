module

public import Schinzel.FibrePatchTest
public import Schinzel.FibreCutNorm
public import Schinzel.FibreExponential

@[expose] public section

/-!
# Uniform bound on the test functions

The complementary expression for the truncation absorbs the positive
power of the ordinate when its modulus exceeds one. The remaining
growth depends only on the imaginary part of the parameter.
-/

namespace Schinzel.Grid
open Polynomial Real NumberField Metric

variable {K : Type*} [Field K] {F G : Polynomial (K[X])}
    {q B k L : ℕ} [NeZero q] {v : InfinitePlace K} {g : ℂ → ℂ} {z : ℂ}

theorem branchTest_norm (b : ZMod q) (hgap : L < B) (hg : G ≠ 0)
    (hdeg : ∀ i, (G.coeff i).natDegree ≤ L)
    (hsmall : ((L:ℝ)+q)*|z.im| ≤ log 2)
    (hvan : G.eval₂ (eval₂RingHom v.embedding (fibreExp z)) (Complex.exp (g z)) = 0) :
    ‖branchTest B k G v b g z‖ ≤ 2 := by
  have ha := archSum_pos (planeSpecialize_ne_zero hgap hdeg hg) v
  have hh : 0 < max 1 ‖Complex.exp (g z)‖ := zero_lt_one.trans_le (le_max_left _ _)
  have he := branchExponent_bound B b g hsmall
  have hf := fibre_cut_norm v hgap hdeg _ _ hvan k
  rw [branchTest, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
    div_le_iff₀ ha, norm_mul]
  apply le_of_mul_le_mul_right _ hh
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hf (norm_nonneg _)).trans ?_
  rw [mul_left_comm, mul_comm 2 (archSum _ _), mul_assoc]
  exact mul_le_mul_of_nonneg_left he ha.le

theorem branchTest_on_patch {J R n : ℕ} {bad : ℕ → ℕ} {d e u w M η : ℝ}
    {y : Fin J × Fin R → Fin n → ℂ → ℂ} {i : Fin J × Fin R} {r : Fin n}
    (b : ZMod q) (hgap : L < B) (hg : G ≠ 0)
    (hdeg : ∀ a, (G.coeff a).natDegree ≤ L) (hdvd : F ∣ G)
    (hs : PatchScales L B M w u η) (hq : (q:ℝ) ≤ L*M)
    (hlog : PatchLogs (F.map (mapRingHom v.embedding)) bad d e (3*u) w M y)
    (hr : r.val < n - bad i.1.val) (hz : z ∈ closedBall (patchCenter d e i) (3*u)) :
    DifferentiableAt ℂ (branchTest B k G v b (y i r)) z ∧
      ‖branchTest B k G v b (y i r) z‖ ≤ 2 := by
  have h := hlog.bounds i z hz r hr
  exact ⟨branchTest_differentiable b h.1,
    branchTest_norm b hgap hg hdeg (hs.exponential_small hq hz)
      (fibreEval_factor v.embedding hdvd h.2.2.2.2)⟩

end Schinzel.Grid
