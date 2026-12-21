module

public import Schinzel.GridEquationRoot
public import Schinzel.FibreResultantLogFamily
public import Schinzel.FibrePatchPartition

@[expose] public section

/-!
# One logarithm per patch and label

The labels may change at a boundary. Within a patch we keep the
same logarithm for all grid indices, which is needed to recover the
index from the logarithmic equation. Absent labels are padded by zero.
-/

noncomputable section
namespace Schinzel.Grid
open Polynomial Metric Set
open scoped Real

variable {B J K n : ℕ} {b : ℕ → ℕ} {F : Polynomial (ℂ[X])}
  {d e η R r w M : ℝ} {p : Fin J × Fin K} {k : ZMod B} {z : ℂ}

def patchCenter (d e : ℝ) (p : Fin J × Fin K) : ℂ := (patchLeft d e p + e / 2 : ℝ)

theorem patchCenter_dist (he : 0 < e) (hde : K * e = d) (hd : d ≤ 2*w)
    (p : Fin J × Fin K) : dist (patchCenter d e p) (fibreDiscCenter d p.1.val) ≤ w := by
  obtain ⟨hl, hu⟩ := patchLeft_bounds he hde p
  rw [patchCenter, fibreDiscCenter, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_le]
  constructor <;> linarith

theorem gridDisc_in_patch (hR : R < 4*η)
    (hk : gridAngle k ∈ patchInterior d e η p) (hz : z ∈ closedBall (gridAngle k : ℂ) R) :
    z.re ∈ patchWindow d e p := by
  have hh := mem_closedBall.mp hz
  rw [dist_eq_norm] at hh
  have hr := (Complex.abs_re_le_norm _).trans hh
  rw [Complex.sub_re, Complex.ofReal_re, abs_le] at hr
  exact ⟨by linarith only [hr.1, hR, hk.1], by linarith only [hr.2, hR, hk.2]⟩

theorem gridDisc_subset (hr : e / 2 + R ≤ r) (hη : 0 ≤ η)
    (hk : gridAngle k ∈ patchInterior d e η p) :
    closedBall (gridAngle k : ℂ) R ⊆ closedBall (patchCenter d e p) r := by
  intro z hz
  have hh : dist (gridAngle k : ℂ) (patchCenter d e p) ≤ e / 2 := by
    rw [patchCenter, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith only [hk.1,hη], by linarith only [hk.2,hη]⟩
  exact mem_closedBall.mpr ((dist_triangle _ (gridAngle k : ℂ) _).trans
    ((add_le_add (mem_closedBall.mp hz) hh).trans ((add_comm _ _).trans_le hr)))

/-- The logarithm data on a common family of patches. The branch
polynomial and all estimates are independent of the cyclic cover. -/
structure PatchLogs (F : Polynomial (ℂ[X])) (b : ℕ → ℕ) (d e r w M : ℝ)
    (g : Fin J × Fin K → Fin n → ℂ → ℂ) : Prop where
  bounds : ∀ p z, z ∈ closedBall (patchCenter d e p) r →
    ∀ i : Fin n, i.val < n - b p.1.val →
      DifferentiableAt ℂ (g p i) z ∧ ‖deriv (g p i) z‖ ≤ 4*M/w ∧
      ‖g p i z‖ ≤ M + π + 1 ∧ |(g p i z).im| ≤ π + 1 ∧
      fibreEval F (fibreExp z, Complex.exp (g p i z)) = 0
  distinct : ∀ p z, z ∈ closedBall (patchCenter d e p) r →
    InjOn (fun i => Complex.exp (g p i z)) {i : Fin n | i.val < n - b p.1.val}
  absent : ∀ p (i : Fin n), n - b p.1.val ≤ i.val → g p i = 0

theorem exists_patchLogs (he : 0 < e) (hde : K * e = d) (hd : d ≤ 2*w)
    (hw : 0 < w) (hM : 0 < M) (hr : r ≤ w) (hsmall : 4*M*r ≤ w)
    (hsec : ∀ i < J, BoundedFibreSections F (fibreDiscCenter d i) w M (n - b i)) :
    ∃ g : Fin J × Fin K → Fin n → ℂ → ℂ, PatchLogs F b d e r w M g := by
  choose y hy using fun p : Fin J × Fin K =>
    (hsec p.1.val p.1.isLt).log_patch hw hM (patchCenter_dist he hde hd p) hr hsmall
  let g := fun (p : Fin J × Fin K) (i : Fin n) =>
    if hi : i.val < n - b p.1.val then y p ⟨i.val, hi⟩ else 0
  have hg (p) (i : Fin n) (hi : i.val < n - b p.1.val) :
      g p i = y p ⟨i.val, hi⟩ := dite_eq_left hi
  refine ⟨g, ?_, ?_, ?_⟩
  · intro p z hz i hi
    rw [hg p i hi]
    exact (hy p z hz).1 _
  · intro p z hz i hi j hj heq
    change Complex.exp (g p i z) = Complex.exp (g p j z) at heq
    rw [hg p i hi, hg p j hj] at heq
    exact Fin.ext (congrArg (fun a : Fin (n - b p.1.val) => a.val) ((hy p z hz).2 heq))
  · intro p i hi
    exact dite_eq_right (not_lt.mpr hi)

end Schinzel.Grid
