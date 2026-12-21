module

public import Schinzel.WordJets
public import Schinzel.ComplexBoxes
public import Schinzel.InterpolationBound

@[expose] public section

/-!
# A small polynomial with prescribed multiplicity

Two bounded polynomials have close derivatives at all conjugates.
Their difference has integral derivative values. Each value of norm
strictly less than one at every embedding must vanish.
-/

noncomputable section
namespace Schinzel.Dobrowolski
open Polynomial NumberField

variable {E : Type*} [Field E] [NumberField E] {x D T R : ℕ}

theorem zero_of_small {z : E} (hi : IsIntegral ℤ z)
    (h : ∀ φ : E →+* ℂ, ‖φ z‖ < 1) : z = 0 := by
  by_contra hn
  have hlt : (∏ φ : E →+* ℂ, ‖φ z‖) < ∏ _φ : E →+* ℂ, (1 : ℝ) :=
    Finset.prod_lt_prod_of_nonempty₀ (fun φ _ => norm_pos_iff.mpr
      ((map_ne_zero_iff φ φ.injective).mpr hn)) (fun φ _ => h φ) Finset.univ_nonempty
  exact (one_le_prod_embeddings hn hi).not_gt (by simpa using hlt)

set_option maxHeartbeats 650000 in
/-- Only the product of the local bounds is needed. No estimate for
the largest conjugate enters the interpolation argument. -/
theorem auxiliary {z : E} (hi : IsIntegral ℤ z) (hD : D = Module.finrank ℚ E * x)
    (h1 : 1 ≤ D) (hr : 2 ≤ R) (hm : (∏ φ : E →+* ℂ, max 1 ‖φ z‖) ^ x ≤ R)
    (hc : (16 * (R : ℝ) * (D : ℝ)^(T+1) * R) ^ (2 * T) < (R : ℝ) ^ x) :
    ∃ Q : ℤ[X], Q ≠ 0 ∧ Q.natDegree ≤ D ∧
      (Q.map (algebraMap ℤ ℂ)).sum (fun _ c => ‖c‖) ≤ 2 * (R : ℝ) * (D : ℝ) ∧
      ∀ j : ℕ, j < T → aeval z ((derivative^[j]) Q) = 0 := by
  let I := Fin T × (E →+* ℂ)
  let B (i : I) := (R : ℝ) * (D : ℝ)^(T+1) * max 1 ‖i.2 z‖ ^ D
  let Z (b : Fin D → Fin R) (i : I) :=
    i.2 (aeval z ((derivative^[i.1.val]) (wordPoly b)))
  have hd : 1 ≤ (D : ℝ) := by exact_mod_cast h1
  have hr' : 1 ≤ (R : ℝ) := by exact_mod_cast (by omega : 1 ≤ R)
  have hb (i : I) : 1 ≤ B i := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hr' (one_le_pow₀ hd)) (one_le_pow₀ (le_max_left _ _))
  have hz (b : Fin D → Fin R) (i : I) : ‖Z b i‖ ≤ B i := by
    refine (wordPoly_jet_le h1 b i.1.val z i.2).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hd (Nat.succ_le_succ i.1.isLt.le)) (by positivity)) (by positivity)
  have hcard : (∏ i, (16 * B i)^2) < (Fintype.card (Fin D → Fin R) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
    exact jet_budget (Embeddings.card E ℂ) (Module.finrank_pos (R := ℚ) (M := E))
      hD ((R : ℝ) * (D : ℝ)^(T+1)) (by positivity) (fun φ => max 1 ‖φ z‖) (fun _ => le_max_left _ _) hm (by simpa only [mul_assoc] using hc)
  obtain ⟨b, c, hbc, hclose⟩ := complex_box_collision Z B hb hz hcard
  refine ⟨wordPoly b - wordPoly c, sub_ne_zero.mpr
    (fun he => hbc (wordPoly_injective D R he)), wordPoly_sub_natDegree_le b c,
    wordPoly_sub_sum_le b c, ?_⟩
  intro j hj
  apply zero_of_small
  · let R := integralClosure ℤ E
    let a : R := ⟨z, hi⟩
    have h := (aeval a ((derivative^[j]) (wordPoly b - wordPoly c))).property
    change IsIntegral ℤ (R.val _) at h
    rw [← aeval_algHom_apply, show R.val a = z from rfl] at h
    exact h
  intro φ
  rw [iterate_map_sub, map_sub, map_sub]
  exact hclose (⟨j, hj⟩, φ)

end Schinzel.Dobrowolski
