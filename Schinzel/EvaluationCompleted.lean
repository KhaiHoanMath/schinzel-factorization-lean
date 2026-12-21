module

public import Schinzel.EvaluationGrid
public import Schinzel.EvaluationBlock
public import Schinzel.GridEnergy

@[expose] public section

/-!
# Completed Vandermonde determinants on the sheets

Added points come from the same regular m-gon on each sheet.
The loss in logarithmic volume is at most log(card σ · m) per
added point. No continuous choice of maximizing points or derivative
estimate for such a choice is required.
-/

noncomputable section
namespace Schinzel
open Matrix Real

variable {ι σ : Type*} [Fintype ι] [Fintype σ] {m : ℕ} [NeZero m]

/-- The order identifies every point on a completed sheet as an
original point or a prescribed grid point. -/
structure SheetCompletion (m : ℕ) [NeZero m] (s : ι → σ) (z : ι → ℂ) where
  gaps : ℕ
  count : Fintype.card ι + gaps = Fintype.card σ * m
  grid : Fin gaps ↪ σ × Fin m
  order : σ × Fin m ≃ ι ⊕ Fin gaps
  labels : ∀ t k, Sum.elim s (fun j => (grid j).1) (order (t,k)) = t
  injective : ∀ t, Function.Injective (fun k =>
    Sum.elim z (fun j => gridNode (grid j).2) (order (t,k)))

namespace SheetCompletion

variable {s : ι → σ} {z : ι → ℂ}

def points (C : SheetCompletion m s z) (t : σ) (k : Fin m) : ℂ :=
  Sum.elim z (fun j => gridNode (C.grid j).2) (C.order (t,k))

theorem radius (C : SheetCompletion m s z) :
    (∑ t, ∑ k, log (Grid.scale (C.points t k))) = ∑ j, log (Grid.scale (z j)) := by
  let w := Sum.elim z (fun j => gridNode (C.grid j).2)
  let f := fun j => log (Grid.scale (w j))
  have he : (∑ t, ∑ k, log (Grid.scale (C.points t k))) = ∑ j, f j := by
    have h := C.order.sum_comp f
    rw [Fintype.sum_prod_type] at h
    exact h
  rw [he, Fintype.sum_sum_type]
  simp [f, w, Grid.scale, norm_gridNode]

end SheetCompletion

variable [DecidableEq ι] [DecidableEq σ]

omit [NeZero m] in
private theorem ordinary_card_le (s : ι → σ) (z : ι → ℂ)
    (hg : ((ordinaryPowers m s z)ᴴ * ordinaryPowers m s z).det ≠ 0) :
    Fintype.card ι ≤ Fintype.card σ * m := by
  let W := ordinaryPowers m s z
  have hu : IsUnit (Wᴴ * W) := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hg)
  have hli : LinearIndependent ℂ W.col := by
    apply Matrix.mulVec_injective_iff.mp
    intro x y hxy
    apply mulVec_injective_of_isUnit hu
    rw [← mulVec_mulVec, ← mulVec_mulVec, hxy]
  simpa using hli.fintype_card_le_finrank

/-- Completion and the lower bound for the sum of logarithms of
the squared Vandermonde determinants. -/
theorem complete_sheets [Nonempty σ] (s : ι → σ) (z : ι → ℂ)
    (hg : ((ordinaryPowers m s z)ᴴ * ordinaryPowers m s z).det ≠ 0) :
    ∃ C : SheetCompletion m s z,
      log ‖((ordinaryPowers m s z)ᴴ * ordinaryPowers m s z).det‖ -
        C.gaps * log (Fintype.card σ * (m : ℝ)) ≤
          ∑ t, 2 * log ‖(vandermonde (C.points t)).det‖ := by
  let r := Fintype.card σ * m - Fintype.card ι
  have hsize : Fintype.card ι + r = Fintype.card σ * m :=
    Nat.add_sub_of_le (ordinary_card_le s z hg)
  obtain ⟨f, hne, hvol⟩ := grid_completion (ordinaryPowers m s z) hg r hsize
  let s' := Sum.elim s (fun j => (f j).1)
  let z' := Sum.elim z (fun j => gridNode (f j).2)
  have he : fromCols (ordinaryPowers m s z) ((gridBasis σ m).submatrix id f) =
      ordinaryPowers m s' z' := by
    ext i j
    cases j <;> rfl
  rw [he] at hne hvol
  have hc : Fintype.card (ι ⊕ Fin r) = Fintype.card σ * m := by
    rw [Fintype.card_sum, Fintype.card_fin, hsize]
  obtain ⟨e, hlabel, hinj, hlog⟩ := full_sheet_det s' z' hne hc
  let C : SheetCompletion m s z := ⟨r, hsize, f, e, hlabel, hinj⟩
  refine ⟨C, ?_⟩
  have hpos : 0 < (Fintype.card σ : ℝ) * m :=
    mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr (NeZero.pos m))
  have hl := log_le_log (norm_pos_iff.mpr hg) hvol
  rw [log_mul (pow_pos hpos _).ne' (norm_ne_zero_iff.mpr hne), log_pow, hlog] at hl
  simp only [log_pow, Nat.cast_ofNat] at hl
  exact sub_le_iff_le_add'.mpr hl

end Schinzel
end
