module

public import Schinzel.ToricGraphGrowth

@[expose] public section

/-!
# The formal expansion at the first corner

Substituting z = yᴮ(1+t) in a two-variable power series gives a
series in y with polynomial coefficients in t. The resulting degree
bound characterizes its image. Indeed the original coefficients are
recovered by expanding each row in powers of 1+t.
-/

noncomputable section
namespace Schinzel.Toric
open Polynomial Finset

variable {L : Type*} [Field L] {B : ℕ} {τ : PowerSeries (L[X])}

def cornerSeries (B : ℕ) (b : ℕ → ℕ → L) : PowerSeries (L[X]) :=
  PowerSeries.mk fun m =>
    ∑ j ∈ range (m/B+1), C (b (m-B*j) j) * (1+X)^j

def cornerCoeff (B : ℕ) (τ : PowerSeries (L[X])) (i j : ℕ) : L :=
  ((PowerSeries.coeff (i+B*j) τ).comp (X-1)).coeff j

theorem growth_of_corner (hB : 0 < B)
    (h : ∃ b : ℕ → ℕ → L, ∀ m, PowerSeries.coeff m τ =
      ∑ j ∈ range (m/B+1), C (b (m-B*j) j) * (1+X)^j) : GraphGrowth B 0 τ := by
  obtain ⟨b,hb⟩ := h
  intro m
  rw [hb,mul_zero,add_zero,mul_comm,← Nat.le_div_iff_mul_le hB]
  refine natDegree_sum_le_of_forall_le _ _ (fun j hj => (natDegree_C_mul_le _ _).trans ?_)
  rw [natDegree_pow,add_comm (1:L[X]),show (1:L[X]) = C 1 by simp,
    natDegree_X_add_C,mul_one]
  exact Nat.le_of_lt_succ (mem_range.mp hj)

theorem cornerSeries_growth (hB : 0 < B) (b : ℕ → ℕ → L) :
    GraphGrowth B 0 (cornerSeries B b) :=
  growth_of_corner hB ⟨b,fun m => PowerSeries.coeff_mk m _⟩

theorem cornerCoeff_cornerSeries (hB : 0 < B) (b : ℕ → ℕ → L) :
    cornerCoeff B (cornerSeries B b) = b := by
  funext i j
  have hj : j ≤ (i+B*j)/B :=
    (Nat.le_div_iff_mul_le hB).mpr (by rw [mul_comm]; exact Nat.le_add_left _ _)
  rw [cornerCoeff,cornerSeries,PowerSeries.coeff_mk,Polynomial.sum_comp,finsetSum_coeff]
  have hx : ((1:L[X])+X).comp (X-1) = X := by rw [add_comp,one_comp,X_comp]; ring
  simp only [mul_comp,C_comp,pow_comp,hx,coeff_C_mul_X_pow]
  rw [sum_eq_single_of_mem j (mem_range.mpr (Nat.lt_succ_of_le hj))]
  · simp
  · exact fun k _ hk => ite_eq_right (Ne.symm hk)

theorem cornerSeries_cornerCoeff (hB : 0 < B) (hτ : GraphGrowth B 0 τ) :
    cornerSeries B (cornerCoeff B τ) = τ := by
  ext m : 1
  let p := PowerSeries.coeff m τ
  have hd : (p.comp (X-1)).natDegree < m/B+1 := by
    rw [natDegree_comp,show (1:L[X]) = C 1 by simp,natDegree_X_sub_C,mul_one]
    refine Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hB).mpr ?_)
    rw [mul_comm]
    simpa only [mul_zero,add_zero] using hτ m
  rw [cornerSeries,PowerSeries.coeff_mk]
  calc
    _ = (p.comp (X-1)).comp (1+X) := by
      rw [comp,eval₂_eq_sum_range' C hd]
      refine sum_congr rfl (fun j hj => ?_)
      have hle : B*j ≤ m := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hB).mp (Nat.le_of_lt_succ (mem_range.mp hj))
      rw [cornerCoeff,Nat.sub_add_cancel hle]
    _ = p := by rw [comp_assoc,sub_comp,one_comp,X_comp,show (1:L[X])+X-1 = X by ring,comp_X]

theorem growth_iff_corner (hB : 0 < B) :
    GraphGrowth B 0 τ ↔ ∃ b : ℕ → ℕ → L, ∀ m, PowerSeries.coeff m τ =
      ∑ j ∈ range (m/B+1), C (b (m-B*j) j) * (1+X)^j := by
  refine ⟨fun h => ⟨cornerCoeff B τ,fun m => ?_⟩,growth_of_corner hB⟩
  exact (congrArg (PowerSeries.coeff m) (cornerSeries_cornerCoeff hB h).symm).trans
    (PowerSeries.coeff_mk m _)

/-- The graph coordinate change is faithful even on a formal local sheet. -/
def cornerEquiv (L : Type*) [Field L] {B : ℕ} (hB : 0 < B) :
    (ℕ → ℕ → L) ≃ {τ : PowerSeries (L[X]) // GraphGrowth B 0 τ} where
  toFun b := ⟨cornerSeries B b,cornerSeries_growth hB b⟩
  invFun τ := cornerCoeff B τ.val
  left_inv := cornerCoeff_cornerSeries hB
  right_inv τ := Subtype.ext (cornerSeries_cornerCoeff hB τ.property)

end Schinzel.Toric
