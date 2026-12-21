module

public import Schinzel.ToricCornerProduct
public import Schinzel.ToricExpansion

@[expose] public section

/-!
# Embedding of the completed local ring in the graph chart

Represent L[[y,z]] as L[[y]][[z]]. The substitution z = yᴮ(1+t)
defines an injective ring map into L[t][[y]]. Its image consists
precisely of the series satisfying the graph growth condition.
-/

noncomputable section
namespace Schinzel.Toric
open Polynomial Finset

variable {L : Type*} [Field L] {B : ℕ}

def cornerRows (f : PowerSeries (PowerSeries L)) (i j : ℕ) : L :=
  PowerSeries.coeff i (PowerSeries.coeff j f)

theorem corner_mul (hB : 0 < B) (f g : PowerSeries (PowerSeries L)) :
    cornerSeries B (cornerRows (f*g)) = cornerSeries B (cornerRows f) * cornerSeries B (cornerRows g) := by
  refine cornerCoeff_ext hB (cornerSeries_growth hB _)
    ((cornerSeries_growth hB _).mul (cornerSeries_growth hB _)) ?_
  intro i j
  rw [cornerCoeff_cornerSeries hB,cornerCoeff_mul (cornerSeries_growth hB _)
    (cornerSeries_growth hB _)]
  simp only [cornerCoeff_cornerSeries hB,cornerRows,PowerSeries.coeff_mul,map_sum]

theorem corner_C (B : ℕ) (x : PowerSeries L) :
    cornerSeries B (cornerRows (PowerSeries.C x)) = PowerSeries.map C x := by
  ext m : 1
  rw [cornerSeries,PowerSeries.coeff_mk,PowerSeries.coeff_map]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
  · simp [cornerRows]
  · intro j _ hj
    simp [cornerRows,PowerSeries.coeff_C,hj]

/-- The map y ↦ y, z ↦ yᴮ(1+t) on formal series in two variables. -/
def cornerMap (L : Type*) [Field L] {B : ℕ} (hB : 0 < B) :
    PowerSeries (PowerSeries L) →+* PowerSeries (L[X]) where
  toFun f := cornerSeries B (cornerRows f)
  map_one' := by
    simpa only [map_one] using corner_C B (1 : PowerSeries L)
  map_mul' := corner_mul hB
  map_zero' := by
    simpa only [map_zero] using corner_C B (0 : PowerSeries L)
  map_add' f g := by
    ext m : 1
    simp only [cornerSeries,PowerSeries.coeff_mk,cornerRows,map_add,add_mul,sum_add_distrib]

variable (hB : 0 < B)

theorem cornerMap_growth (f : PowerSeries (PowerSeries L)) :
    GraphGrowth B 0 (cornerMap L hB f) := cornerSeries_growth hB _

theorem cornerMap_coeff (f : PowerSeries (PowerSeries L)) (i j : ℕ) :
    cornerCoeff B (cornerMap L hB f) i j = PowerSeries.coeff i (PowerSeries.coeff j f) :=
  congrFun (congrFun (cornerCoeff_cornerSeries hB (cornerRows f)) i) j

theorem cornerMap_injective : Function.Injective (cornerMap L hB) := by
  intro f g h
  ext j i : 2
  rw [← cornerMap_coeff hB,← cornerMap_coeff hB,h]

theorem cornerMap_range {τ : PowerSeries (L[X])} :
    τ ∈ Set.range (cornerMap L hB) ↔ GraphGrowth B 0 τ := by
  constructor
  · rintro ⟨f,rfl⟩
    exact cornerMap_growth hB _
  intro h
  let f : PowerSeries (PowerSeries L) := PowerSeries.mk fun j =>
    PowerSeries.mk fun i => cornerCoeff B τ i j
  refine ⟨f,cornerCoeff_ext hB (cornerMap_growth hB _) h ?_⟩
  intro i j
  rw [cornerMap_coeff]
  simp only [f,PowerSeries.coeff_mk]

theorem cornerMap_C (x : PowerSeries L) :
    cornerMap L hB (PowerSeries.C x) = PowerSeries.map C x := corner_C _ _

theorem cornerMap_X :
    cornerMap L hB PowerSeries.X = PowerSeries.X^B * PowerSeries.C (1+X) := by
  ext m : 1
  change PowerSeries.coeff m (cornerSeries B (cornerRows PowerSeries.X)) = _
  rw [cornerSeries,PowerSeries.coeff_mk,PowerSeries.coeff_mul_C,PowerSeries.coeff_X_pow]
  by_cases hm : B ≤ m
  · have h₁ : 1 ∈ range (m/B+1) := mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.le_div_iff_mul_le hB).mpr (by simpa)))
    rw [sum_eq_single_of_mem 1 h₁]
    · simp only [cornerRows,PowerSeries.coeff_X,ite_true,mul_one,PowerSeries.coeff_one,pow_one]
      by_cases he : m = B
      · simp [he]
      · simp [he,show m-B ≠ 0 by omega]
    · exact fun j _ hj => by simp [cornerRows,PowerSeries.coeff_X,hj]
  · rw [ite_eq_right (by omega),zero_mul]
    refine sum_eq_zero (fun j hj => ?_)
    have hj' : j ≠ 1 := by
      rw [mem_range,Nat.lt_succ_iff,Nat.le_div_iff_mul_le hB] at hj
      intro h
      rw [h,one_mul] at hj
      exact hm hj
    simp [cornerRows,PowerSeries.coeff_X,hj']

end Schinzel.Toric
