module

public import Schinzel.RamHeightOrder
public import Schinzel.RamHeightTorus
public import Schinzel.PencilWeight

@[expose] public section

/-!
# The aggregate coordinate height of the critical centres

The reduced rectangle controls the number of points and the sum of
their heights. No hypothesis on common components, separability of
the projection, or distinctness of projected coordinates is required.
-/

noncomputable section
namespace Schinzel.Critical.Chart
open Finset NumberField Real Module
open scoped Classical

variable {K ι α : Type*} [Field K] [NumberField K] {s : Finset ι} {a b : ι → ℤ}
  {B C : ℕ} (D : Chart s a b B C) {t u : α → K} {c : ι → K} {H : ℝ}

def mass (T S : K) : ℝ := (B:ℝ) * pointHeight (D.X T S) + (C:ℝ) * pointHeight (D.Y T S)

def total (_D : Chart s a b B C) (c : ι → K) (H : ℝ) : ℝ :=
  2 * (s.card * Pencil.cost ((8*B+1)*(8*C+1))
    ((∑ i ∈ s, pointHeight (c i)) + s.card * (H + log (1+s.card))))

theorem mass_nonneg (T S : K) : 0 ≤ D.mass T S :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg _) (pointHeight_nonneg _))
    (mul_nonneg (Nat.cast_nonneg _) (pointHeight_nonneg _))

theorem total_height [Fintype α]
    (ha : Set.InjOn a s) (hc : ∀ i ∈ s, c i ≠ 0)
    (hinj : Function.Injective (fun r => (t r,u r)))
    (h : ∀ r, Centre s a b c (t r) (u r))
    (hH : 0 ≤ H) (hN : ∀ i ∈ s, ‖(a i : ℂ)‖ ≤ exp H) :
    ∑ r, D.mass (t r) (u r) ≤ D.total c H := by
  obtain ⟨w,v,hw,hv,hs,hwc,hvc,hwd,hvd,hW⟩ := Pencil.exists_weight c hH hN
  have hx (r) := D.point (h r)
  have he : Function.Injective (fun r => (D.X (t r) (u r),D.Y (t r) (u r))) :=
    fun {r r'} e => hinj (D.injOn (h r) (h r') e)
  have hsum := Pencil.height_both D.affine_a D.affine_b D.P_le D.Q_le ha hc he hx hw hv hs
    hwc hvc hwd hvd
  have hr : ∀ r, D.mass (t r) (u r) ≤ (↑(2*B:ℕ):ℝ) * pointHeight (D.X (t r) (u r)) +
      (↑(2*C:ℕ):ℝ) * pointHeight (D.Y (t r) (u r)) := fun r =>
    add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (pointHeight_nonneg _))
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (pointHeight_nonneg _))
  refine ((sum_le_sum fun r _ => hr r).trans hsum).trans ?_
  unfold total
  rw [show 4*(2*B) = 8*B by omega,show 4*(2*C) = 8*C by omega]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Pencil.cost_mono le_rfl (pencilHeight_nonneg w v hw hv) hW) (Nat.cast_nonneg _))
      (by norm_num)

end Schinzel.Critical.Chart
