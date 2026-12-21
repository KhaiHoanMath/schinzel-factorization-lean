module

public import Schinzel.DeckTwist
public import Schinzel.SaturatedGcd
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.NumberTheory.NumberField.Basic

@[expose] public section

/-!
# Coefficient ratios of a translated rational equation

The field of definition up to multiplication by a constant is generated
by a single power of the translating element. Its exponent is the gcd
of the projected differences of the entire support.
-/

namespace Schinzel

open AddMonoidAlgebra

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

private theorem zpow_mul_mem_field (A : IntermediateField ℚ K) {ζ : Kˣ} {d : ℤ}
    (hd : (ζ ^ d).val ∈ A) (k : ℤ) : (ζ ^ (d * k)).val ∈ A := by
  rw [zpow_mul, Units.val_zpow_eq_zpow_val]
  exact A.pow_mem hd k

/-- Bézout's identity for a finite list of powers in a subfield. -/
private theorem pow_gcd_mem_field {ι : Type*} (s : Finset ι) (d : ι → ℤ)
    (A : IntermediateField ℚ K) (ζ : Kˣ)
    (h : ∀ i ∈ s, (ζ ^ d i).val ∈ A) :
    (ζ ^ s.gcd (fun i => (d i).natAbs)).val ∈ A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    have hi : (ζ ^ ((d i).natAbs : ℤ)).val ∈ A := by
      rw [Int.natCast_natAbs]
      by_cases hp : 0 ≤ d i
      · rw [abs_of_nonneg hp]
        exact h i (Finset.mem_insert_self ..)
      · rw [abs_of_neg (lt_of_not_ge hp), zpow_neg, Units.val_inv_eq_inv_val]
        exact A.inv_mem (h i (Finset.mem_insert_self ..))
    have hs := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    rw [Finset.gcd_insert, ← zpow_natCast]
    change (ζ ^ ((Nat.gcd (d i).natAbs (s.gcd fun j => (d j).natAbs) : ℕ) : ℤ)).val ∈ A
    rw [Nat.gcd_eq_gcd_ab, zpow_add, Units.val_mul]
    rw [← zpow_natCast] at hs
    exact A.mul_mem (zpow_mul_mem_field A hi _) (zpow_mul_mem_field A hs _)

/-- The projective coefficient field is exactly the field of the indicated
power of the translating element. This includes the zero and monomial cases. -/
theorem deck_ratios_field (F : Laurent ℚ n) (a : Vec n) (ζ : Kˣ) :
    let P := deck ζ a (mapRingHom (Vec n) (algebraMap ℚ K) F)
    IntermediateField.adjoin ℚ (Set.range fun p : Vec n × Vec n =>
      P.coeff p.1 / P.coeff p.2) =
    IntermediateField.adjoin ℚ ({(ζ ^ projectedGcd F.coeff.support a).val} : Set K) := by
  intro P
  let S := Set.range fun p : Vec n × Vec n => P.coeff p.1 / P.coeff p.2
  let A := IntermediateField.adjoin ℚ S
  let B := IntermediateField.adjoin ℚ ({(ζ ^ projectedGcd F.coeff.support a).val} : Set K)
  have hratio (v w : Vec n) : P.coeff v / P.coeff w =
      (ζ ^ (line a v - line a w)).val * algebraMap ℚ K (F.coeff v / F.coeff w) := by
    unfold P
    rw [← deck_twist, ← deck_twist, coeff_mapRingHom, coeff_mapRingHom,
      mul_div_mul_comm, zpow_sub, ← div_eq_mul_inv, Units.val_div_eq_div_val, map_div₀]
    rfl
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨v,w⟩, rfl⟩
    change P.coeff v / P.coeff w ∈ B
    rw [hratio]
    by_cases hv : v ∈ F.coeff.support
    · by_cases hw : w ∈ F.coeff.support
      · obtain ⟨k, hk⟩ := projectedGcd_dvd_diff (a := a) hv hw
        rw [hk]
        apply B.mul_mem _ (B.algebraMap_mem _)
        apply zpow_mul_mem_field
        rw [zpow_natCast]
        exact IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
      · simp [Finsupp.notMem_support_iff.mp hw]
    · simp [Finsupp.notMem_support_iff.mp hv]
  · apply IntermediateField.adjoin_le_iff.mpr
    apply Set.singleton_subset_iff.mpr
    refine pow_gcd_mem_field (F.coeff.support ×ˢ F.coeff.support)
      (fun p => line a p.1 - line a p.2) A ζ ?_
    rintro ⟨v,w⟩ hp
    obtain ⟨hv,hw⟩ := Finset.mem_product.mp hp
    have hc : P.coeff v / P.coeff w ∈ A :=
      IntermediateField.subset_adjoin ℚ S ⟨(v,w),rfl⟩
    have hn := div_ne_zero (Finsupp.mem_support_iff.mp hv) (Finsupp.mem_support_iff.mp hw)
    have hq := (map_ne_zero_iff (algebraMap ℚ K) (algebraMap ℚ K).injective).mpr hn
    rw [hratio] at hc
    simpa only [mul_div_cancel_right₀ _ hq] using A.div_mem hc (A.algebraMap_mem (F.coeff v / F.coeff w))

/-- If this power generates the number field, the ratios already generate
the entire field as a rational algebra. -/
theorem deck_ratios {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (F : Laurent ℚ n) (a : Vec n) (ζ : Kˣ)
    (hg : Algebra.adjoin ℚ ({(ζ ^ projectedGcd F.coeff.support a).val} : Set K) = ⊤) :
    let P := deck ζ a (mapRingHom (Vec n) (algebraMap ℚ K) F)
    Algebra.adjoin ℚ (Set.range fun p : Vec n × Vec n => P.coeff p.1 / P.coeff p.2) = ⊤ := by
  apply IntermediateField.adjoin_eq_top_iff.mp
  rw [deck_ratios_field F a ζ]
  exact IntermediateField.adjoin_eq_top_iff.mpr hg

end Schinzel
