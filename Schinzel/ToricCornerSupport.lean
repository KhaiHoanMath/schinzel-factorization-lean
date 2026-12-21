module

public import Schinzel.ToricEndModels
public import Schinzel.IntermediateSeriesSupport

@[expose] public section

/-!
# Preservation of the full support on the central fibre

On a totally ordered support the weights i + Bj are distinct.
Consequently every coefficient of y^m in the graph substitution
is either zero or a scalar times a power of 1+t. In particular
specialization at t = 0 preserves both the order at zero and the
order at infinity.
-/

namespace Schinzel.Toric
open Polynomial Finset
open scoped Matrix

variable {K : Type*} [Field K] {B : ℕ} {p : Polynomial (K[X])}

private theorem rows_graph (hB : 0 < B) (p : Polynomial (K[X])) (m : ℕ) :
    PowerSeries.coeff m (graphExpansion (RingHom.id K) (graphSubstitution B p)) =
      ∑ j ∈ range (m/B+1), C ((p.coeff j).coeff (m-B*j)) * (1+X)^j := by
  have h := DFunLike.congr_fun (graphExpansion_comp (RingHom.id K) hB) p
  rw [RingHom.comp_apply,RingHom.comp_apply] at h
  rw [h,← cornerSeries_cornerCoeff hB (cornerMap_growth hB _),cornerSeries,
    PowerSeries.coeff_mk]
  simp only [cornerMap_coeff,formalSeries,RingHom.comp_apply,coeToPowerSeries.ringHom_apply,
    coe_mapRingHom,coeff_coe,coeff_map,RingHom.id_apply]

private theorem index_le (hB : 0 < B) {m i j : ℕ} (hi : i ∈ range (m/B+1))
    (hj : j ∈ range (m/B+1))
    (h : ![((m-B*i:ℕ):ℤ),(i:ℤ)] ≤ ![((m-B*j:ℕ):ℤ),(j:ℤ)]) : i = j := by
  have ha : m-B*i ≤ m-B*j := by simpa using h 0
  have hb : i ≤ j := by simpa using h 1
  have h₁ : B*i ≤ m := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hB).mp (Nat.le_of_lt_succ (mem_range.mp hi))
  have h₂ : B*j ≤ m := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hB).mp (Nat.le_of_lt_succ (mem_range.mp hj))
  exact le_antisymm hb (Nat.le_of_mul_le_mul_left (by omega : B*j ≤ B*i) hB)

def PreservesSupport (D : Polynomial (K[X])) : Prop :=
  ∀ m r : ℕ, (D.coeff r).coeff m ≠ 0 → (D.coeff 0).coeff m ≠ 0

theorem graph_preserves_support (hB : 0 < B) (ho : Ordered (cornerBase p)) :
    PreservesSupport (graphSubstitution B p) := by
  intro m r hr
  let g := graphExpansion (RingHom.id K) (graphSubstitution B p)
  have he (i : ℕ) : (PowerSeries.coeff m g).coeff i =
      ((graphSubstitution B p).coeff i).coeff m :=
    graphExpansion_coeff (RingHom.id K) _ _ _
  rw [← he] at hr ⊢
  have hx : PowerSeries.coeff m g ≠ 0 := fun h => hr (by rw [h,coeff_zero])
  have hrow := rows_graph hB p m
  change PowerSeries.coeff m g = _ at hrow
  have hex : ∃ j ∈ range (m/B+1), (p.coeff j).coeff (m-B*j) ≠ 0 := by
    by_contra! h
    exact hx (hrow.trans (sum_eq_zero fun j hj => by rw [h _ hj,map_zero,zero_mul]))
  obtain ⟨j,hj,hne⟩ := hex
  rw [hrow,sum_eq_single_of_mem j hj]
  · rw [coeff_zero_eq_eval_zero,eval_mul,eval_C,eval_pow,eval_add,eval_one,
      eval_X,add_zero,one_pow,mul_one]
    exact hne
  intro i hi hij
  have hc : (p.coeff i).coeff (m-B*i) = 0 := by
    by_contra hni
    rw [← cornerBase_coeff] at hni hne
    have hor := ho _ (Finsupp.mem_support_iff.mpr hni) _ (Finsupp.mem_support_iff.mpr hne)
    exact hij (hor.elim (index_le hB hi hj) (fun h => (index_le hB hj hi h).symm))
  rw [hc,map_zero,zero_mul]

end Schinzel.Toric
