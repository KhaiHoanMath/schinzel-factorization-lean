module

public import Schinzel.FibrePatchSizeBound
public import Schinzel.FibreApproxConstant

@[expose] public section

/-!
# Holomorphic test functions on a single branch

The power of the sheet coordinate uses the logarithm already chosen
for that branch. Substitution into the upper truncation takes place
in the original two variables, before taking the power line.
-/

noncomputable section
namespace Schinzel.Grid
open Polynomial Real NumberField Metric

variable {K : Type*} [Field K] {F G : Polynomial (K[X])} {q B k : ℕ}
    {v : InfinitePlace K} {g : ℂ → ℂ} {z : ℂ}

theorem fibreEval_embedding (φ : K →+* ℂ) (G : Polynomial (K[X])) (x y : ℂ) :
    fibreEval (G.map (mapRingHom φ)) (x,y) =
      G.eval₂ (eval₂RingHom φ x) y := by
  rw [fibreEval, eval_map, eval₂_map]
  have he : (evalRingHom x).comp (mapRingHom φ) = eval₂RingHom φ x :=
    RingHom.ext fun _ => eval_map _ _
  rw [he]

theorem fibreEval_factor (φ : K →+* ℂ) (hdvd : F ∣ G) {x y : ℂ}
    (hf : fibreEval (F.map (mapRingHom φ)) (x,y) = 0) :
    G.eval₂ (eval₂RingHom φ x) y = 0 := by
  rw [fibreEval_embedding] at hf
  obtain ⟨H, rfl⟩ := hdvd
  rw [eval₂_mul, hf, zero_mul]

def branchTest (B k : ℕ) (G : Polynomial (K[X])) (v : InfinitePlace K)
    (b : ZMod q) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.exp (branchExponent B b g z) *
    (upperCut G k).eval₂ (eval₂RingHom v.embedding (fibreExp z)) (Complex.exp (g z)) /
      (archSum (planeSpecialize B G) v : ℂ)

theorem branchTest_differentiable (b : ZMod q) (hg : DifferentiableAt ℂ g z) :
    DifferentiableAt ℂ (branchTest B k G v b g) z := by
  have hh : DifferentiableAt ℂ (branchExponent B b g) z := by
    unfold branchExponent
    fun_prop
  have he : DifferentiableAt ℂ (fun t => (fibreExp t, Complex.exp (g t))) z := by
    unfold fibreExp
    fun_prop
  have hf := (fibreEval_contDiff ((upperCut G k).map (mapRingHom v.embedding))).differentiable
    (by simp)
  have hd := hf.differentiableAt.comp z he
  unfold branchTest
  simp_rw [← fibreEval_embedding]
  exact (hh.cexp.mul hd).div_const _

end Schinzel.Grid
