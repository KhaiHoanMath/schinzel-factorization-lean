module

public import Schinzel.GapHeight
public import Schinzel.IntegralPlaces

@[expose] public section

/-!
# Integral coordinates across an exponent gap

Membership in the ring of integers is detected by all finite places.
The same coordinates used for the height estimate can therefore be
taken to be algebraic integers, uniformly bounded at infinity.
-/

namespace Schinzel

universe u

/-- A nonvanishing upper block represents the root raised to the gap
as a quotient of algebraic integers of uniformly bounded house. -/
theorem gap_pair {ι K : Type*} [Field K] [NumberField K] (s : Finset ι) (c : ι → K) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (E : Type u) [Field E] [NumberField E] (φ : K →+* E)
      (z : Eˣ) (l : ι → ℤ) (g : ℕ) (b : ℤ) (t r : Finset ι),
      t ⊆ s → r ⊆ s → (∀ i ∈ t, b + g ≤ l i) → (∀ i ∈ r, l i ≤ b) →
      (∑ i ∈ t, φ (c i) * (z : E) ^ l i) + (∑ i ∈ r, φ (c i) * (z : E) ^ l i) = 0 →
      (∑ i ∈ t, φ (c i) * (z : E) ^ l i) ≠ 0 →
      ∃ y : E, y ≠ 0 ∧ IsIntegral ℤ y ∧ IsIntegral ℤ ((z : E) ^ g * y) ∧
        ∀ σ : E →+* ℂ, ‖σ y‖ ≤ B ∧ ‖σ ((z : E) ^ g * y)‖ ≤ B := by
  obtain ⟨B, hb, h⟩ := gap_absolute_values.{u} s c
  refine ⟨B, hb, ?_⟩
  intro E _ _ φ z l g b t r ht hr hup hlo hsum hne
  obtain ⟨y, hy, harch, hfin⟩ := h E φ z l g b t r ht hr hup hlo hsum hne
  have hint (x : E) (hx : ∀ v : NumberField.FinitePlace E, v x ≤ 1) : IsIntegral ℤ x := by
    obtain ⟨w, rfl⟩ := finitePlace_le_one_iff.mp hx
    exact w.2
  exact ⟨y, hy, hint _ (fun v => (hfin v.val v.add_le).1),
    hint _ (fun v => (hfin v.val v.add_le).2), harch⟩

end Schinzel
