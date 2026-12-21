module

public import Schinzel.DeckStability
public import Schinzel.OneVariable
public import Schinzel.ScalarCore

@[expose] public section

/-!
# Specialization of deck translations

Translation in the direction of the specializing line replaces the
parameter T by ζT. If ζ has finite order, every binomial T^m - 1 divides
a binomial fixed by this translation. This suffices to transport the
entire torsion part, including multiplicities.
-/

noncomputable section
namespace Schinzel
open AddMonoidAlgebra LaurentPolynomial

variable {K : Type*} [Field K] {n : ℕ} (ζ : Kˣ)

/-- The univariate automorphism given by T ↦ ζT. -/
def deckParameter : LaurentPolynomial K ≃+* LaurentPolynomial K :=
  RankOne.collapse.symm.trans ((deck ζ (1 : Vec 1)).trans RankOne.collapse)

theorem deckParameter_single (i : ℤ) (r : K) :
    deckParameter ζ (single i r) = single i ((ζ ^ i).val * r) := by
  rw [deckParameter, RingEquiv.trans_apply, RingEquiv.trans_apply, RankOne.collapse,
    symm_mapDomainRingEquiv, mapDomainRingEquiv_single, deck_single,
    mapDomainRingEquiv_single, AddEquiv.apply_symm_apply, dotProduct, Fin.sum_univ_one]
  change single i ((ζ ^ (i * 1)).val * r) = _
  rw [mul_one]

theorem spec_deck (a : Vec n) (P : Laurent K n) :
    spec a (deck ζ a P) = deckParameter ζ (spec a P) := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add, map_add]
  | single v r => rw [deck_single, spec_single, spec_single, deckParameter_single]

/-- Enlarge the exponent by the order of ζ to obtain a fixed binomial. -/
private theorem fixed_binom_multiple (hζ : IsOfFinOrder ζ) (j : ℕ) :
    ∃ k : ℕ, (binom j : LaurentPolynomial K) ∣ binom k ∧
      deckParameter ζ (binom k) = binom k := by
  let m := orderOf ζ * (j + 1)
  have hm : 0 < m := Nat.mul_pos hζ.orderOf_pos (Nat.succ_pos _)
  have he : m - 1 + 1 = m := Nat.sub_add_cancel hm
  refine ⟨m - 1, ?_, ?_⟩
  · have hd := sub_one_dvd_pow_sub_one (T (j + 1 : ℕ) : LaurentPolynomial K) (orderOf ζ)
    rw [T_pow] at hd
    rw [binom, binom, he, show m = orderOf ζ * (j + 1) from rfl, Nat.cast_mul]
    exact hd
  · rw [binom, he, map_sub, map_one, T, deckParameter_single, zpow_natCast,
      show m = orderOf ζ * (j + 1) from rfl, pow_mul, pow_orderOf_eq_one, one_pow,
      Units.val_one, one_mul]

theorem IsCore.deckParameter_map {P C : LaurentPolynomial K} (h : IsCore P C)
    (hζ : IsOfFinOrder ζ) : IsCore (deckParameter ζ P) (deckParameter ζ C) := by
  choose g hd hf using fixed_binom_multiple ζ hζ
  obtain ⟨D, he, l, hl⟩ := h.split
  refine ⟨?_, deckParameter ζ D, ?_, l.map g, ?_⟩
  · intro j
    have hc := (h.free (g j)).map (deckParameter ζ).toRingHom
    change IsCoprime (deckParameter ζ C) (deckParameter ζ (binom (g j))) at hc
    rw [hf] at hc
    exact IsCoprime.of_isCoprime_of_dvd_right hc (hd j)
  · rw [← map_mul]
    exact he.map _
  · refine (map_dvd (deckParameter ζ) hl).trans ?_
    clear hl
    induction l with
    | nil => simp
    | cons j l ih =>
      rw [List.map_cons, List.prod_cons, map_mul, List.map_cons, List.map_cons,
        List.prod_cons]
      have hj := map_dvd (deckParameter ζ) (hd j)
      rw [hf] at hj
      exact mul_dvd_mul hj ih

theorem core_deckParameter (P : LaurentPolynomial K) (hζ : IsOfFinOrder ζ) :
    Associated (core (deckParameter ζ P)) (deckParameter ζ (core P)) := by
  by_cases hp : P = 0
  · simp [hp, core]
  have hne := (map_ne_zero_iff _ (deckParameter ζ).injective).mpr hp
  exact (isCore_core hne).unique (IsCore.deckParameter_map ζ (isCore_core hp) hζ)

theorem core_spec_deck_iff (a : Vec n) (P : Laurent K n) (hζ : IsOfFinOrder ζ) :
    Irreducible (core (spec a (deck ζ a P))) ↔ Irreducible (core (spec a P)) := by
  rw [spec_deck, (core_deckParameter ζ _ hζ).irreducible_iff, MulEquiv.irreducible_iff]

end Schinzel
