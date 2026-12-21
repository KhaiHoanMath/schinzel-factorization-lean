module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# Overlap after passing from t to exp(i t)

For centres in one period and radii at most π, each point of the
x-plane has at most two lifts in the union of the parameter discs.
Hence passage to the exponential images costs at most a factor two.
-/

namespace Schinzel
open Set Metric Real
open scoped Classical

private theorem fibre_exp_strip (s : ℝ) (x : ℂ) :
    ∃ z : ℂ, ∀ u : ℂ, -π < u.re - s → u.re - s ≤ π →
      Complex.exp (u * Complex.I) = x → u = z := by
  by_cases h : ∃ z : ℂ, -π < z.re - s ∧ z.re - s ≤ π ∧ Complex.exp (z * Complex.I) = x
  · obtain ⟨z, hz, hz', he⟩ := h
    refine ⟨z, fun u hu hu' he' => ?_⟩
    have him (t : ℂ) : (t * Complex.I - s * Complex.I).im = t.re - s := by simp
    have h₁ : Complex.exp (u * Complex.I - s * Complex.I) =
        Complex.exp (z * Complex.I - s * Complex.I) := by
      rw [Complex.exp_sub, Complex.exp_sub, he', he]
    have h₂ := Complex.exp_inj_of_neg_pi_lt_of_le_pi
      (x := u * Complex.I - s * Complex.I) (y := z * Complex.I - s * Complex.I)
      (by rwa [him]) (by rwa [him]) (by rwa [him]) (by rwa [him]) h₁
    exact mul_right_cancel₀ Complex.I_ne_zero (sub_left_inj.mp h₂)
  · exact ⟨0, fun u hu hu' he => (h ⟨u,hu,hu',he⟩).elim⟩

theorem fibre_exp_overlap {ι : Type*} {D : ℕ} {w : ℝ} (T : Finset ι) (c : ι → ℂ)
    (hπ : 8*w ≤ π) (hcen : ∀ i ∈ T, (c i).re ∈ Icc 0 (2*π) ∧ (c i).im = 0)
    (hov : ∀ z, (T.filter fun i => z ∈ ball (c i) (8*w)).card ≤ D) (x : ℂ) :
    (T.filter fun i => x ∈ (fun z : ℂ => Complex.exp (z * Complex.I)) ''
      ball (c i) (8*w)).card ≤ 2 * D := by
  obtain ⟨u, hu⟩ := fibre_exp_strip 0 x
  obtain ⟨v, hv⟩ := fibre_exp_strip (2*π) x
  rw [two_mul]
  refine (Finset.card_le_card ?_).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (hov u) (hov v)))
  intro i hi
  obtain ⟨hit, z, hz, he⟩ := Finset.mem_filter.mp hi
  have hnorm : ‖z - c i‖ < π := by
    rw [← dist_eq_norm]
    exact (mem_ball.mp hz).trans_le hπ
  have hdist := abs_lt.mp ((Complex.abs_re_le_norm (z - c i)).trans_lt hnorm)
  rw [Complex.sub_re] at hdist
  obtain ⟨hlo,hhi⟩ := (hcen i hit).1
  apply Finset.mem_union.mpr
  by_cases h : z.re ≤ π
  · have hzu : z = u := hu z (by linarith) (by linarith) he
    exact Or.inl (Finset.mem_filter.mpr ⟨hit, hzu ▸ hz⟩)
  · have hzv : z = v := hv z (by linarith) (by linarith) he
    exact Or.inr (Finset.mem_filter.mpr ⟨hit, hzv ▸ hz⟩)

end Schinzel
