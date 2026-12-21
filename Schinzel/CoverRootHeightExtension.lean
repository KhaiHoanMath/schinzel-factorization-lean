module

public import Schinzel.CoverRootHeight
public import Schinzel.CoverRootHeightBase

@[expose] public section

/-!
# Height of a nonexceptional root

Evaluate the plane equation at a point in any number field extension.
The coefficient height on the right is always computed over the base.
-/

namespace Schinzel
open Polynomial NumberField Real
variable {K E : Type*} [Field K] [Field E] [Algebra K E]
  {G : Polynomial (K[X])} {x : E} {L B : ℕ}

theorem planeSpecialize_map (E : Type*) [Field E] [Algebra K E]
    (B : ℕ) (G : Polynomial (K[X])) :
    planeSpecialize B (G.map (mapRingHom (algebraMap K E))) =
      (planeSpecialize B G).map (algebraMap K E) := by
  have h := eval₂_at_apply (p := G) (mapRingHom (algebraMap K E)) (X ^ B)
  rw [map_pow, show mapRingHom (algebraMap K E) X = X from map_X _, eval₂_eq_eval_map] at h
  exact h

theorem inner_degree_map (E : Type*) [Field E] [Algebra K E]
    (hG : ∀ j, (G.coeff j).natDegree ≤ L) (i : ℕ) :
    ((G.map (mapRingHom (algebraMap K E))).coeff i).natDegree ≤ L := by
  rw [coeff_map, coe_mapRingHom]
  exact natDegree_map_le.trans (hG i)

variable [NumberField K] [NumberField E]

theorem planeCoefficientHeight_map (E : Type*) [Field E] [NumberField E] [Algebra K E]
    (hG : ∀ i, (G.coeff i).natDegree ≤ L) :
    planeCoefficientHeight (G.map (mapRingHom (algebraMap K E))) = planeCoefficientHeight G := by
  rw [← coefficientHeight_planeSpecialize (Nat.lt_succ_self L) (inner_degree_map E hG),
    planeSpecialize_map, coefficientHeight_map, coefficientHeight_planeSpecialize
      (Nat.lt_succ_self L) hG]

/-- The fibre polynomial is measured over the field containing x.
The bound does not require that extension to be normal. -/
theorem coefficientHeight_aeval_fibre_le (hG : ∀ i, (G.coeff i).natDegree ≤ L)
    (hn : G.map (aeval x).toRingHom ≠ 0) :
    coefficientHeight (G.map (aeval x).toRingHom) ≤
      planeCoefficientHeight G + L * pointHeight x := by
  have he : (G.map (mapRingHom (algebraMap K E))).map (evalRingHom x) =
      G.map (aeval x).toRingHom := by
    rw [map_map]
    have hc : (evalRingHom x).comp (mapRingHom (algebraMap K E)) =
        (aeval (R := K) x).toRingHom :=
      RingHom.ext fun p => eval_map (algebraMap K E) x
    rw [hc]
  rw [← he] at hn ⊢
  rw [← planeCoefficientHeight_map E hG]
  exact coefficientHeight_eval_fibre_le (inner_degree_map E hG) hn

theorem powerLine_height_le_of_aeval (hG : ∀ i, (G.coeff i).natDegree ≤ L)
    (hn : G.map (aeval x).toRingHom ≠ 0) (hx : aeval x (planeSpecialize B G) = 0) :
    B * pointHeight x ≤ planeCoefficientHeight G + L * pointHeight x := by
  have hr : (G.map (aeval x).toRingHom).eval (x ^ B) = 0 := by
    rw [aeval_def, planeSpecialize_eval₂] at hx
    rw [eval_map]
    exact hx
  rw [← pointHeight_pow]
  exact (pointHeight_le_coefficientHeight hn hr).trans (coefficientHeight_aeval_fibre_le hG hn)

/-- For B larger than the degree in the first variable, nonexceptional
roots have height at most h₁(G)/(B−L). -/
theorem powerLine_height_div (hB : L < B) (hG : ∀ i, (G.coeff i).natDegree ≤ L)
    (hn : G.map (aeval x).toRingHom ≠ 0) (hx : aeval x (planeSpecialize B G) = 0) :
    pointHeight x ≤ planeCoefficientHeight G / ((B : ℝ) - L) := by
  rw [le_div_iff₀ (sub_pos.mpr (Nat.cast_lt.mpr hB)), mul_comm, sub_mul]
  exact sub_le_iff_le_add.mpr (powerLine_height_le_of_aeval hG hn hx)

end Schinzel
