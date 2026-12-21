module

public import Schinzel.ToricGraphVanish
public import Schinzel.RamHeightHensel

@[expose] public section

/-!
# Truncation of the lifted factor

The equation of a chosen branch is initially meaningful after
clearing an arbitrary denominator at each order. A common denominator
for the coefficient layers may replace it, with no extra degree cost.
Indeed the two truncations become identical modulo the prescribed
power after cross multiplication. The transverse parameter does not
divide the original denominator.
-/

noncomputable section
namespace Schinzel.Toric
open Polynomial Finset

variable {K L : Type*} [Field K] [Field L]
  {ι : K →+* L} {F : PowerSeries ((FractionRing K[X])[X])} {τ : PowerSeries (L[X])}

/-- A formal factor vanishes on the local sheet at every finite order.
Coefficients are first cleared over the polynomial ring. -/
def FormalFactorRoot (ι : K →+* L) (F : PowerSeries ((FractionRing K[X])[X]))
    (τ : PowerSeries (L[X])) : Prop :=
  ∀ R : ℕ, ∃ b : K[X], b ≠ 0 ∧
    ∃ u : Fin (Hensel.layer F 0).natDegree → Polynomial (K[X]),
      (∀ i r, r < R → algebraMap K[X] (FractionRing K[X]) ((u i).coeff r) =
        algebraMap K[X] (FractionRing K[X]) b * (Hensel.layer F r).coeff i.val) ∧
      (graphExpansion ι X)^R ∣ graphExpansion ι (C b)*τ^(Hensel.layer F 0).natDegree +
        ∑ i, graphExpansion ι (u i)*τ^i.val
private theorem graph_pack {R H : ℕ} (f : ℕ → FractionRing K[X])
    (hf : ∀ r < R, ∃ p : K[X], algebraMap K[X] (FractionRing K[X]) p = f r ∧
      p.natDegree ≤ H) :
    ∃ v : Polynomial (K[X]), (∀ r, (v.coeff r).natDegree ≤ H) ∧
      ∀ r < R, algebraMap K[X] (FractionRing K[X]) (v.coeff r) = f r := by
  choose! p hp hd using hf
  let v := ∑ j ∈ range R, monomial j (p j)
  have he (r : ℕ) : v.coeff r = if r < R then p r else 0 := by
    simp only [v,finsetSum_coeff,coeff_monomial,Finsupp.single_apply]
    simp only [sum_ite_eq',mem_range]
  refine ⟨v,fun r => ?_,fun r hr => ?_⟩
  · rw [he]
    split
    · exact hd _ ‹_›
    · simp
  · rw [he,ite_eq_left hr,hp _ hr]

theorem graph_truncate (h : FormalFactorRoot ι F τ) {H R : ℕ} {g : K[X]}
    (hclear : ∀ r < R, ∀ j, ∃ u : K[X], algebraMap K[X] (FractionRing K[X]) u =
      algebraMap K[X] (FractionRing K[X]) g * (Hensel.layer F r).coeff j ∧ u.natDegree ≤ H) :
    ∃ u : Fin (Hensel.layer F 0).natDegree → Polynomial (K[X]),
      (∀ i r, ((u i).coeff r).natDegree ≤ H) ∧
      (graphExpansion ι X)^R ∣ graphExpansion ι (C g)*τ^(Hensel.layer F 0).natDegree -
        ∑ i, graphExpansion ι (u i)*τ^i.val := by
  let k := (Hensel.layer F 0).natDegree
  let φ := graphExpansion ι
  obtain ⟨b,hb,v,hv,he⟩ := h R
  choose u hu hu' using fun i : Fin k => graph_pack (K:=K) (R := R) (H := H)
    (fun r => algebraMap K[X] (FractionRing K[X]) g * (Hensel.layer F r).coeff i.val)
    (fun r hr => hclear r hr i.val)
  have hcross (i : Fin k) : X^R ∣ C b * u i - C g * v i := by
    apply X_pow_dvd_iff.mpr
    intro j hj
    rw [coeff_sub,coeff_C_mul,coeff_C_mul,sub_eq_zero]
    apply IsFractionRing.injective K[X] (FractionRing K[X])
    rw [map_mul,map_mul,hu' i j hj,hv i j hj,mul_left_comm]
  refine ⟨fun i => -u i,fun i r => ?_,?_⟩
  · rw [coeff_neg,natDegree_neg]
    exact hu _ _
  · simp only [map_neg,neg_mul,sum_neg_distrib,sub_neg_eq_add]
    apply graph_cancel ι _ hb
    have hq : (φ X)^R ∣ ∑ i, φ (C b * u i - C g * v i) * τ^i.val := by
      refine Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left ?_ _
      simpa only [map_pow] using _root_.map_dvd φ (hcross i)
    simp only [map_sub,map_mul,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum] at hq
    have hp := dvd_add (dvd_mul_of_dvd_right he (φ (C g))) hq
    unfold φ at hp
    rw [mul_add,mul_left_comm,add_assoc,add_sub_cancel,← mul_add] at hp
    exact hp

end Schinzel.Toric
