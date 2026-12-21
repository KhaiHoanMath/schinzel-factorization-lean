module

public import Schinzel.ToricGraphRows
public import Schinzel.RamHeightLift

@[expose] public section

/-!
# Selecting the lifted factor which contains the sheet

Collect transverse coefficients in the fraction field of L[[y]].
There the product equation singles out one factor for all orders
at once. Clearing the finitely many coefficients needed at each
order and reflecting divisibility recovers a formal factor root.
-/

noncomputable section
namespace Schinzel.Toric
open Polynomial Finset Hensel
open scoped nonZeroDivisors

variable {K L : Type*} [Field K] [Field L]
  {ι : K →+* L} {f g : (PowerSeries (FractionRing K[X]))[X]} {τ : PowerSeries (L[X])}

private theorem finite_clear (f : (PowerSeries (FractionRing K[X]))[X]) (R : ℕ) :
    ∃ b : K[X], b ≠ 0 ∧ ∃ u : Fin f.natDegree → Polynomial (K[X]),
      ∀ i r, r < R → algebraMap K[X] (FractionRing K[X]) ((u i).coeff r) =
        algebraMap K[X] (FractionRing K[X]) b * PowerSeries.coeff r (f.coeff i.val) := by
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite (K[X])⁰
    (fun v : Fin f.natDegree × Fin R => PowerSeries.coeff v.2.val (f.coeff v.1.val))
  have hh (i : Fin f.natDegree) (r : ℕ) (hr : r < R) :
      ∃ p : K[X], algebraMap K[X] (FractionRing K[X]) p =
      algebraMap K[X] (FractionRing K[X]) b * PowerSeries.coeff r (f.coeff i.val) := by
    have he := hb (i,⟨r,hr⟩)
    rw [Algebra.smul_def] at he
    exact he
  choose! p hp using hh
  refine ⟨b,nonZeroDivisors.ne_zero b.prop,fun i => ∑ r ∈ range R, monomial r (p i r),?_⟩
  intro i r hr
  simp only [finsetSum_coeff,coeff_monomial,Finsupp.single_apply,sum_ite_eq',mem_range,
    ite_eq_left hr,hp i r hr]

private theorem graphFrac_C (ι : K →+* L) (b : K[X]) :
    graphFrac L (graphExpansion ι (C b)) = PowerSeries.C (graphBase ι b) := by
  ext r : 1
  rw [graphFrac_coeff,coeff_C,PowerSeries.coeff_C]
  split <;> simp_all


private theorem clear_jet (R : ℕ) (b : K[X]) (u : Polynomial (K[X]))
    (x : PowerSeries (FractionRing K[X]))
    (h : ∀ j < R, algebraMap K[X] (FractionRing K[X]) (u.coeff j) =
      algebraMap K[X] (FractionRing K[X]) b * PowerSeries.coeff j x) :
    PowerSeries.X ^ R ∣ graphFrac L (graphExpansion ι u) -
      PowerSeries.C (graphBase ι b) * PowerSeries.map (graphEmbedding ι) x := by
  apply PowerSeries.X_pow_dvd_iff.mpr
  intro j hj
  rw [map_sub,graphFrac_coeff,PowerSeries.coeff_C_mul,PowerSeries.coeff_map,
    ← graphEmbedding_base,h _ hj,map_mul,graphEmbedding_base,sub_self]

theorem formal_root_of_eval (hm : f.Monic)
    (h : f.eval₂ (PowerSeries.map (graphEmbedding ι)) (graphFrac L τ) = 0) :
    FormalFactorRoot ι (arrange f) τ := by
  unfold FormalFactorRoot
  rw [layer_zero,hm.natDegree_map]
  intro R
  obtain ⟨b,hb,u,hu⟩ := finite_clear f R
  refine ⟨b,hb,u,fun i r hr => by rw [coeff_layer]; exact hu i r hr,?_⟩
  rw [graphExpansion_X]
  apply graphFrac_reflect
  rw [map_add,map_mul,map_pow,graphFrac_C,map_sum]
  simp only [map_mul,map_pow]
  rw [eval₂_eq_sum_range,sum_range_succ,hm.coeff_natDegree,map_one,one_mul,
    ← Fin.sum_univ_eq_sum_range] at h
  have hd := Finset.dvd_sum (s := univ) fun i _ =>
    dvd_mul_of_dvd_left (clear_jet (ι:=ι) R b (u i) (f.coeff i.val) (hu i))
      ((graphFrac L τ)^i.val)
  simp only [sub_mul,sum_sub_distrib,mul_assoc,← mul_sum] at hd
  rw [eq_neg_of_add_eq_zero_left h,mul_neg,sub_neg_eq_add,add_comm] at hd
  exact hd

end Schinzel.Toric
