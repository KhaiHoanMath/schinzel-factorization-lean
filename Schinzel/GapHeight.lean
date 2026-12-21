module

public import Schinzel.GapCoefficients
public import Schinzel.GapLocal
public import Schinzel.HeightPair

@[expose] public section

/-!
# Heights across a gap in the exponents

Clear denominators in the original coefficient field once. In any
extension the same scalar makes both coordinates attached to a gap
integral at every finite place. Their bounds at infinity are uniform
because every embedding restricts to one of the original field.
-/

namespace Schinzel

universe u

/-- Across any gap there is a nonzero denominator giving uniform
bounds on both coordinates at every archimedean and finite place. -/
theorem gap_absolute_values {ι K : Type*} [Field K] [NumberField K] (s : Finset ι) (c : ι → K) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (E : Type u) [Field E] [NumberField E] (φ : K →+* E)
      (z : Eˣ) (l : ι → ℤ) (g : ℕ) (b : ℤ) (t r : Finset ι),
      t ⊆ s → r ⊆ s → (∀ i ∈ t, b + g ≤ l i) → (∀ i ∈ r, l i ≤ b) →
      (∑ i ∈ t, φ (c i) * (z : E) ^ l i) + (∑ i ∈ r, φ (c i) * (z : E) ^ l i) = 0 →
      (∑ i ∈ t, φ (c i) * (z : E) ^ l i) ≠ 0 →
      ∃ y : E, y ≠ 0 ∧
        (∀ σ : E →+* ℂ, ‖σ y‖ ≤ B ∧ ‖σ ((z : E) ^ g * y)‖ ≤ B) ∧
        ∀ v : AbsoluteValue E ℝ, IsNonarchimedean v → v y ≤ 1 ∧ v ((z : E) ^ g * y) ≤ 1 := by
  obtain ⟨m, B, hm, hb, hint, harch⟩ := gap_coefficients s c
  refine ⟨B, hb, ?_⟩
  intro E _ _ φ z l g b t r ht hr hup hlo hsum hne
  let d (i : ι) := φ (m * c i)
  have hscale (w : Finset ι) :
      (∑ i ∈ w, d i * (z : E) ^ l i) = φ m * ∑ i ∈ w, φ (c i) * (z : E) ^ l i := by
    simp only [d, map_mul, Finset.mul_sum, mul_assoc]
  have h : (∑ i ∈ t, d i * (z : E) ^ l i) + (∑ i ∈ r, d i * (z : E) ^ l i) = 0 := by
    rw [hscale, hscale, ← mul_add, hsum, mul_zero]
  let y := (∑ i ∈ t, d i * (z : E) ^ l i) * (z : E) ^ (-(b + (g : ℤ)))
  have hy : y ≠ 0 := by
    dsimp only [y]
    rw [hscale]
    exact mul_ne_zero (mul_ne_zero ((map_ne_zero φ).mpr hm) hne) (zpow_ne_zero _ z.ne_zero)
  refine ⟨y, hy, ?_, ?_⟩
  · intro σ
    let v := NumberField.place σ
    have hS : (∑ i ∈ s, v (d i)) ≤ B := harch (σ.comp φ)
    have hsub (w : Finset ι) (hw : w ⊆ s) : (∑ i ∈ w, v (d i)) ≤ B :=
      (Finset.sum_le_sum_of_subset_of_nonneg hw (fun i _ _ => v.nonneg (d i))).trans hS
    exact gap_local hup hlo h (show y = _ from rfl) v (zero_le_one.trans hb)
      (Or.inl ⟨hsub t ht, hsub r hr⟩)
  · intro v hv
    have hS (i : ι) (hi : i ∈ s) : v (d i) ≤ 1 :=
      nonarchimedean_le_one_of_integral (map_isIntegral_int φ (hint i hi)) v hv
    exact gap_local hup hlo h (show y = _ from rfl) v zero_le_one
      (Or.inr ⟨hv, fun i hi => hS i (ht hi), fun i hi => hS i (hr hi)⟩)

/-- A nonvanishing upper block bounds the height of the root raised to
the length of the gap. The bound is independent of the two blocks and
of the extension containing the root. -/
theorem gap_height {ι K : Type*} [Field K] [NumberField K] (s : Finset ι) (c : ι → K) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (E : Type u) [Field E] [NumberField E] (φ : K →+* E)
      (z : Eˣ) (l : ι → ℤ) (g : ℕ) (b : ℤ) (t r : Finset ι),
      t ⊆ s → r ⊆ s → (∀ i ∈ t, b + g ≤ l i) → (∀ i ∈ r, l i ≤ b) →
      (∑ i ∈ t, φ (c i) * (z : E) ^ l i) + (∑ i ∈ r, φ (c i) * (z : E) ^ l i) = 0 →
      (∑ i ∈ t, φ (c i) * (z : E) ^ l i) ≠ 0 →
      Height.mulHeight₁ (z : E) ^ g ≤ B ^ Module.finrank ℚ E := by
  obtain ⟨B, hb, h⟩ := gap_absolute_values.{u} s c
  refine ⟨B, hb, ?_⟩
  intro E _ _ φ z l g b t r ht hr hup hlo hsum hne
  obtain ⟨y, hy, harch, hfin⟩ := h E φ z l g b t r ht hr hup hlo hsum hne
  exact mulHeight_power_pair hy hb harch hfin

end Schinzel
