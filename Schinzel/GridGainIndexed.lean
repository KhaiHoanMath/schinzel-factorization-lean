module

public import Schinzel.GridGainGeometry
public import Schinzel.IndexedRows

@[expose] public section

/-!
# From the determinant on a cover to estimates on the fixed rows

The determinant uses consecutive indices for the sheets. Passing
back to residues preserves the original row and angular coordinate.
The two selections of columns are nested, so the same radial sum
and the same grid assignment work for every minor.
-/

noncomputable section
namespace Schinzel.IndexedDivisor
open Polynomial NumberField Real Finset Grid Matrix

variable {K : Type*} [Field K] [NumberField K]
  {F G : Polynomial (K[X])} {H : K[X]} {B L n d q m : ℕ}
  {M C₀ : ℝ} {v : InfinitePlace K} (D : IndexedDivisor F G H B L n d M C₀ v)
  {I : Finset (Fin d)} (h : I ⊆ D.T)

def coverSheet (q : ℕ) [NeZero q] (a : ↥I) : Fin n × Fin q :=
  ((D.sheet h q a).1, (gridResidue q).symm (D.sheet h q a).2)

def retainedAddress (U : Finset ↥I) : ↥U ↪ Fin n × ZMod B where
  toFun j := (D.label (D.index h j.val)).val
  inj' j k he := by
    have hx : D.index h j.val = D.index h k.val := D.label.injective (Subtype.ext he)
    have hy := congrArg Subtype.val hx
    exact Subtype.ext (Subtype.ext hy)

def radialMass : ℝ := ∑ j ∈ D.T, |log ‖D.z j‖|

include h in
theorem retained_radial (U : Finset ↥I) : (∑ j : ↥U, |log ‖D.z j.val‖|) ≤ D.radialMass := by
  let f : ↥U → Fin d := fun j => j.val.val
  have hin : Function.Injective f := fun _ _ he => Subtype.ext (Subtype.ext he)
  unfold radialMass
  have hsub : univ.image f ⊆ D.T := by
    intro j hj
    obtain ⟨a, _, rfl⟩ := mem_image.mp hj
    exact h a.val.property
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _))
  rw [sum_image hin.injOn]

variable [NeZero B] [NeZero q] [NeZero m] [NeZero n] {E Δ D₀ A : ℝ}

theorem sheet_estimate (U : Finset ↥I)
    (C : SheetCompletion m (fun j : ↥U => D.coverSheet h q j) (fun j : ↥U => D.z j.val))
    (hB : 4 ≤ B) (hq : q ≤ B) (hm : (m : ℝ) ≤ 2*((B : ℝ)/q))
    (hdet : A ≤ ∑ u, 2 * log ‖(vandermonde (C.points u)).det‖)
    (hE : 720 * ((d : ℝ) - U.card + 3 * (C.gaps : ℝ)) ≤ E)
    (hsize : (n : ℝ)*q*m ≤ D₀)
    (hl : (n : ℝ)*q*m*log ((B : ℝ)/q) - A ≤ D₀)
    (hs : ((B : ℝ)/q)*D.radialMass ≤ D₀) (hΔ : samplingFactor * D₀ ≤ Δ) :
    SheetEstimate D.row d E Δ q := by
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hm' : m*q ≤ 3*B := by
    rw [← mul_div_assoc, le_div_iff₀ hq'] at hm
    have : m*q ≤ 2*B := by exact_mod_cast hm
    omega
  have hc := C.count
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe] at hc
  have hc' : (U.card : ℝ) + C.gaps = (n : ℝ)*q*m := by exact_mod_cast hc
  have hu : (U.card : ℝ) ≤ d := by
    exact_mod_cast (card_le_univ U).trans (by simpa using card_le_univ I)
  have htot : (∑ i, ((D.row i).card : ℝ)) ≤ d := by
    rw [← Nat.cast_sum, D.row_card]
    exact_mod_cast (by simpa using card_le_univ D.T : D.T.card ≤ d)
  have hg : 0 ≤ (C.gaps : ℝ) := Nat.cast_nonneg _
  refine estimate_of_fibre D.row (D.retainedAddress h U)
    (fun j => D.t (D.label (D.index h j.val))) C hB hq hm'
    (fun j => D.label_mem _) (fun j => (D.agree (D.index h j.val)).symm)
    (fun j => D.angular (D.index h j.val)) (D.retained_radial h U) hdet ?_ ?_ ?_
  · intro _
    rw [Fintype.card_coe, add_comm (_ + _), ← le_sub_iff_add_le, abs_le]
    constructor <;> linarith only [hE, htot, hu, hg]
  · rw [Fintype.card_coe]
    linarith only [hE, htot]
  · rw [Fintype.card_coe]
    exact (sampling_budget (by positivity) hm hsize (by linarith only [hc', hsize, hg])
      hl hs).trans hΔ

end Schinzel.IndexedDivisor
