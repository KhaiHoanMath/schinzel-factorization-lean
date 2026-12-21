module

public import Schinzel.PencilExtension
public import Schinzel.RamHeightTotal

@[expose] public section

/-!
# A simultaneous estimate over the residue fields

The points can be Galois conjugates and can have different degrees.
Only the images in the common field must be pairwise distinct. We
use the common field for the pencil, but charge each point the
logarithmic root discriminant of the field it generates.
-/

namespace Schinzel.Critical.Chart
open NumberField Module Real Witt.ArithmeticPlaces

variable {K L α ι : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  {s : Finset ι} {a b : ι → ℤ} {B C : ℕ} (D : Chart s a b B C)
  {d : ι → ℚ} {H : ℝ}

theorem mass_map (e : K →+* L) (x y : K) : D.mass (e x) (e y) = D.mass x y := by
  simp only [mass,X,Y,← map_zpow₀,← map_mul,pointHeight_map]

theorem total_rat (d : ι → ℚ) (H : ℝ) :
    D.total (fun i => algebraMap ℚ K (d i)) H = D.total d H := by
  simp only [total,pointHeight_map]

theorem residue_cost {x y : K} (ha : Set.InjOn a s) (hc : ∀ i ∈ s, d i ≠ 0)
    (hg : IntermediateField.adjoin ℚ {x,y} = ⊤)
    (h : Centre s a b (fun i => algebraMap ℚ K (d i)) x y) :
    logRootDiscr K ≤ 2 * log (((4*B+1)*(4*C+1) : ℕ) : ℝ) + 8 * D.mass x y := by
  obtain ⟨hd,he⟩ := D.discriminant ha hc hg h
  rw [root_cost]
  refine he.trans (add_le_add
    (mul_le_mul_of_nonneg_left (log_le_log
      (by exact_mod_cast (finrank_pos : 0 < finrank ℚ K)) (Nat.cast_le.mpr hd))
      (by norm_num)) ?_)
  unfold mass pointHeight
  exact le_of_eq (by ring)
variable [Fintype α] {F : α → Type*} [∀ r, Field (F r)] [∀ r, NumberField (F r)]
  {t u : ∀ r, F r}

theorem coordinates (e : ∀ r, F r →+* L)
    (ha : Set.InjOn a s) (hc : ∀ i ∈ s, d i ≠ 0)
    (hinj : Function.Injective (fun r => (e r (t r),e r (u r))))
    (h : ∀ r, Centre s a b (fun i => algebraMap ℚ (F r) (d i)) (t r) (u r))
    (hH : 0 ≤ H) (hN : ∀ i ∈ s, ‖(a i : ℂ)‖ ≤ exp H) :
    Fintype.card α ≤ (4*B+1)*(4*C+1) ∧
      ∑ r, D.mass (t r) (u r) ≤ D.total d H := by
  have h' := fun r => (h r).map_rat (e r)
  have hc' : ∀ i ∈ s, algebraMap ℚ L (d i) ≠ 0 :=
    fun i hi => (map_ne_zero (algebraMap ℚ L)).mpr (hc i hi)
  refine ⟨D.count ha hc' hinj h',?_⟩
  simpa only [mass_map,total_rat] using
    D.total_height ha hc' hinj h' hH hN
theorem residue_sum (e : ∀ r, F r →+* L)
    (ha : Set.InjOn a s) (hc : ∀ i ∈ s, d i ≠ 0)
    (hinj : Function.Injective (fun r => (e r (t r),e r (u r))))
    (hg : ∀ r, IntermediateField.adjoin ℚ {t r,u r} = ⊤)
    (h : ∀ r, Centre s a b (fun i => algebraMap ℚ (F r) (d i)) (t r) (u r))
    (hH : 0 ≤ H) (hN : ∀ i ∈ s, ‖(a i : ℂ)‖ ≤ exp H) :
    (∑ r, (D.mass (t r) (u r) + logRootDiscr (F r))) ≤
      9 * D.total d H + Fintype.card α * (2 * log (((4*B+1)*(4*C+1) : ℕ) : ℝ)) := by
  have hs := (D.coordinates e ha hc hinj h hH hN).2
  apply le_trans _ (add_le_add_left (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 9)) _)
  rw [Finset.mul_sum,← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun r _ => by linarith only [D.residue_cost ha hc (hg r) (h r)]

end Schinzel.Critical.Chart
