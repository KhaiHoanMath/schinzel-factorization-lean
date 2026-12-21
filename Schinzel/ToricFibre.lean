module

public import Schinzel.StableExtend
public import Schinzel.FibreFunctionField

@[expose] public section

/-!
# Stability of the multivariate equation for a cyclic cover

Write d for the column of exponents on the new variable. Adjoining
a first row with leading entry one gives the required pullback as a
square isogeny of the extended torus. The determinant is unchanged,
and a lift of r under the base lattice lifts w = r + b d under that
isogeny. This avoids choosing a basis of the enlarged column lattice.
-/

noncomputable section
namespace Schinzel

open Matrix

variable {K : Type*} [Field K] {n : ℕ}

/-- The monomial map whose columns are d followed by those of V. -/
def fibreColumns (d : Vec n) (V : Mat n) : Rect n (n+1) :=
  Matrix.of fun i => Fin.cons (d i) (V i)

/-- Total-space isogeny inducing the above map after projection. -/
def fibreMatrix (d : Vec n) (V : Mat n) : Mat (n+1) :=
  Matrix.of (Fin.cons (Fin.cons 1 (fun _ => 0)) (fun i => Fin.cons (d i) (V i)))

theorem det_fibreMatrix (d : Vec n) (V : Mat n) : (fibreMatrix d V).det = V.det := by
  have hsub : (fibreMatrix d V).submatrix Fin.succ (0 : Fin (n+1)).succAbove = V := by
    ext i j
    simp [fibreMatrix]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, hsub]
  simp [fibreMatrix]

theorem fibreMatrix_direction (d : Vec n) (V : Mat n) (b : ℤ) (u : Vec n) :
    fibreMatrix d V *ᵥ Fin.cons b u = Fin.cons b (V *ᵥ u + b • d) := by
  ext i
  cases i using Fin.cases <;>
    simp [mulVec, dotProduct, Fin.sum_univ_succ, fibreMatrix, add_comm, mul_comm]

theorem fibreMatrix_pull (d : Vec n) (V : Mat n) (G : Laurent K n) :
    pull (fibreMatrix d V) (extend G) = chartPull (fibreColumns d V) G := by
  induction G using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single v c =>
    rw [extend_single, pull_single, chartPull_single]
    congr 1
    ext i
    simp [vecMul, dotProduct, Fin.sum_univ_succ, fibreColumns, fibreMatrix]

theorem StableAlong.fibre {G : Laurent K n} {r d w : Vec n}
    (hs : StableAlong G w) {b : ℤ} (h : w = r+b•d) (V : Mat n)
    (hv : V.det ≠ 0) (hr : r ∈ V.mulVecLin.range) :
    Irreducible (chartPull (fibreColumns d V) G) := by
  obtain ⟨u,hu⟩ := hr
  change V *ᵥ u = r at hu
  have hs' : StableAlong (extend G) (Fin.cons b w) := stableAlong_extend (by simpa using hs)
  rw [← fibreMatrix_pull]
  apply hs' _ (by rwa [det_fibreMatrix])
  refine ⟨Fin.cons b u, ?_⟩
  change fibreMatrix d V *ᵥ Fin.cons b u = Fin.cons b w
  rw [fibreMatrix_direction,hu,← h]

end Schinzel
