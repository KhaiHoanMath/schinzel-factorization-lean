module

public import Schinzel.ToricLine

@[expose] public section

/-!
# Monic Bertini on one-parameter subgroups

Only the single-column specialization at the identity is needed.
The general nonmonic case costs a factor of two in the exponent.
-/

namespace Schinzel

open Polynomial Toric

/-- The single-column, untranslated case of the bounded toric
Bertini theorem. The base dimension ranges from three to n. -/
def MonicLineBertini (E : Type*) [Field E] (n A : ℕ) : Prop :=
  ∀ s D : ℕ, 3 ≤ s → s ≤ n → 2 ≤ D → ∀ p : Polynomial (Laurent E s),
    p.Monic → 0 < p.natDegree → p.natDegree ≤ D →
    (∀ i, p.coeff i ∈ window E s D) →
    (∀ h : ℕ, 0 < h → Irreducible (p.map (powerField E s h))) →
    ∀ r : Vec s, NoShortRelation (D^A) r → Irreducible (p.map (lineField r))

theorem MonicLineBertini.nonmonic {K : Type*} [Field K] {s D n A : ℕ}
    (h : MonicLineBertini K n A)
    (hs : 3 ≤ s) (hs' : s ≤ n) (hD : 2 ≤ D)
    {p : Polynomial (Laurent K s)} (hd : 0 < p.natDegree) (hd' : p.natDegree ≤ D)
    (hw : ∀ i, p.coeff i ∈ window K s D)
    (hp : ∀ e : ℕ, 0 < e → Irreducible (p.map (powerField K s e)))
    {r : Vec s} (hr : NoShortRelation (D^(2*A)) r) (hr' : NoShortRelation (2*D) r) :
    Irreducible (p.map (lineField r)) := by
  have hne := ne_zero_of_natDegree_gt hd
  have hl := leadingCoeff_ne_zero.mpr hne
  have hl' : p.leadingCoeff ∈ window K s D := hw _
  have h₂ : D ≤ D^2 := Nat.le_self_pow (by decide) _
  rw [← normalization_iff (lineField_nonzero hl hl' hr')]
  apply h s (D^2) hs hs' (hD.trans h₂) _ (monic_integralNormalization hne)
  · rwa [natDegree_integralNormalization]
  · rw [natDegree_integralNormalization]
    exact hd'.trans h₂
  · intro i
    refine window_mono ?_ (normalization_window hw hd i)
    rw [pow_two]
    exact Nat.mul_le_mul_right _ hd'
  · intro e he
    have hz : powerField K s e p.leadingCoeff ≠ 0 := by
      rw [powerField,RingHom.comp_apply,map_ne_zero_iff _ (IsFractionRing.injective _ _)]
      exact pull_ne_zero (scale_det s he.ne') hl
    rw [normalization_iff hz]
    exact hp _ he
  · rwa [← pow_mul]

end Schinzel
