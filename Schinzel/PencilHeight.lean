module

public import Schinzel.PencilHeightLocal

@[expose] public section

/-!
# Sum of the heights of roots of a matrix pencil

Use the product formula for the leading coefficient of the determinant
only once, after adding all the local root bounds. There is no factor
equal to the number of selected roots. Neither a degree assumption on
the determinant nor distinctness of the roots is required.
-/

noncomputable section
namespace Schinzel

open Polynomial NumberField Real

variable {K ι α : Type*} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι] [Fintype α]

/-- The normalized logarithmic cost of envelopes for the coefficients
at the infinite and finite places. -/
def pencilHeight (a : InfinitePlace K → ℝ) (b : FinitePlace K → ℝ) : ℝ :=
  ((∑ w, w.mult * log (a w)) + ∑ᶠ v, log (b v)) / Module.finrank ℚ K

theorem pencilHeight_nonneg (a : InfinitePlace K → ℝ) (b : FinitePlace K → ℝ)
    (ha : ∀ w, 1 ≤ a w) (hb : ∀ v, 1 ≤ b v) : 0 ≤ pencilHeight a b :=
  div_nonneg (add_nonneg
    (Finset.sum_nonneg fun w _ ↦ mul_nonneg (Nat.cast_nonneg _) (log_nonneg (ha w)))
    (finsum_nonneg fun v ↦ log_nonneg (hb v))) (Nat.cast_nonneg _)

private theorem root_log_support (x : K) :
    Function.HasFiniteSupport (fun v : FinitePlace K ↦ posLog (v x)) := by
  by_cases hx : x = 0
  · simp [hx, Function.HasFiniteSupport, Function.support]
  exact (FinitePlace.hasFiniteMulSupport hx).subset fun v hv h ↦
    hv (by simp [show v x = 1 from h])

/-- If the product of the indicated linear factors divides the determinant,
the sum of the absolute logarithmic heights is bounded by the size of the
pencil times its local cost, including the evaluation error at infinity. -/
theorem sum_pointHeight_le_pencil (P : Matrix ι ι K[X]) (t : α → K)
    (a : InfinitePlace K → ℝ) (b : FinitePlace K → ℝ)
    (ha : ∀ w, 1 ≤ a w) (_hb : ∀ v, 1 ≤ b v) (hs : Function.HasFiniteMulSupport b)
    (hp : P.det ≠ 0) (hd : (∏ i, (X - C (t i))) ∣ P.det)
    (hdeg : ∀ i j, (P i j).natDegree ≤ 1)
    (harch : ∀ w : InfinitePlace K, ∀ i j k, w ((P i j).coeff k) ≤ a w)
    (hfin : ∀ v : FinitePlace K, ∀ i j k, v ((P i j).coeff k) ≤ b v) :
    ∑ i, pointHeight (t i) ≤ (Fintype.card ι : ℝ) *
      (log ((Fintype.card ι : ℝ)+1) + log 2 + pencilHeight a b) := by
  classical
  let n := (Fintype.card ι : ℝ)
  let D := (Module.finrank ℚ K : ℝ)
  let A := log (n+1) + log 2
  have hD : 0 < D := Nat.cast_pos.mpr Module.finrank_pos
  have hl := leadingCoeff_ne_zero.mpr hp
  let S := (FinitePlace.hasFiniteMulSupport hl).toFinset ∪ hs.toFinset ∪
    Finset.univ.biUnion (fun i : α ↦ (root_log_support (t i)).toFinset)
  have hS₁ : (FinitePlace.hasFiniteMulSupport hl).toFinset ⊆ S :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have hS₂ : Function.support (fun v ↦ log (b v)) ⊆ (S : Set _) := by
    intro v hv
    apply Finset.mem_union.mpr
    left
    apply Finset.mem_union.mpr
    right
    apply (Set.Finite.mem_toFinset _).mpr
    exact fun h ↦ hv (by simp [show b v = 1 from h])
  have hS₃ (i : α) : (root_log_support (t i)).toFinset ⊆ S :=
    fun _ hv ↦ Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hv⟩))
  have hf := Finset.sum_le_sum fun v (_ : v ∈ S) ↦
    pencil_finite_log_bound P t v (hfin v) hp hd
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hf
  have hi : (∑ w : InfinitePlace K, (w.mult : ℝ) * log (w P.det.leadingCoeff)) +
      (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, posLog (w (t i))) ≤
      n * (D * A + ∑ w : InfinitePlace K, w.mult * log (a w)) := by
    rw [← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * (n * (A + log (a w))) := by
        apply Finset.sum_le_sum
        intro w _
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (pencil_infinite_log_bound P t w (ha w) hdeg
          (harch w) hp hd) (Nat.cast_nonneg _)
      _ = _ := by
        simp only [mul_left_comm (Nat.cast _ : ℝ) n, ← Finset.mul_sum, mul_add,
          Finset.sum_add_distrib, ← Finset.sum_mul, ← Nat.cast_sum,
          InfinitePlace.sum_mult_eq, D]
  have ht (i : α) : pointHeight (t i) =
      ((∑ w : InfinitePlace K, (w.mult : ℝ) * posLog (w (t i))) +
        ∑ v ∈ S, posLog (v (t i))) / D := by
    rw [pointHeight, NumberField.logHeight₁_eq,
      finsum_eq_sum_of_support_toFinset_subset _ (root_log_support (t i)) (hS₃ i)]
  have hsum : ∑ i, pointHeight (t i) =
      ((∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, posLog (w (t i))) +
        ∑ v ∈ S, ∑ i, posLog (v (t i))) / D := by
    simp_rw [ht, Finset.mul_sum]
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_comm]
    congr 2
    exact Finset.sum_comm
  rw [hsum, pencilHeight, finsum_eq_sum_of_support_subset _ hS₂]
  change _ ≤ n * (A + ((∑ w : InfinitePlace K, (w.mult : ℝ) * log (a w)) +
    ∑ v ∈ S, log (b v))/D)
  rw [div_le_iff₀ hD, mul_assoc, add_mul, div_mul_cancel₀ _ hD.ne']
  dsimp [n] at *
  linarith only [hi, hf, determinant_product_formula hl S hS₁]

end Schinzel
