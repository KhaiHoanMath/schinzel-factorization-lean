module

public import Schinzel.GridRoundedSheets

@[expose] public section

/-!
# The frequency gain from positive-frequency sums

The representative of a residue of least absolute value need not
be positive. Record its sign as well as its absolute value. This
counts each positive frequency at most twice, including when B is
even. The zero frequency has weight zero.
-/

namespace Schinzel.Grid
open Finset
open scoped ComplexConjugate

variable {B n q : ℕ} [NeZero B] [NeZero q]

/-- Only the norms at nonzero low frequencies are relevant. -/
def MatchesPositive (q : ℕ) (z : ZMod B → ℂ) (y : ℕ → ℂ) : Prop :=
  ∀ k ∈ low B q, k ≠ 0 → ‖z k‖ = ‖y (radius k)‖

/-- It is enough to check the positive and negative representatives
in the first half of the period. -/
theorem matches_of_sign (z : ZMod B → ℂ) (y : ℕ → ℂ)
    (h : ∀ j ∈ Icc 1 (2*B/q), j ≤ B/2 →
      ‖z j‖ = ‖y j‖ ∧ ‖z (-j : ZMod B)‖ = ‖y j‖) :
    MatchesPositive q z y := by
  intro k hk hk0
  have hj : radius k ∈ Icc 1 (2*B/q) := by
    refine mem_Icc.mpr ⟨Nat.pos_of_ne_zero (mt (radius_eq_zero k).mp hk0), ?_⟩
    rw [Nat.le_div_iff_mul_le (NeZero.pos q), Nat.mul_comm]
    exact (mem_filter.mp hk).2
  obtain ⟨hp, hn⟩ := h _ hj (ZMod.natAbs_valMinAbs_le k)
  have he : (radius k : ZMod B) = if k.val ≤ B/2 then k else -k :=
    ZMod.natCast_natAbs_valMinAbs k
  split at he
  · rwa [he] at hp
  · rwa [he, neg_neg] at hn

theorem matches_of_conjugate (z : ZMod B → ℂ) (y : ℕ → ℂ)
    (h : ∀ j ∈ Icc 1 (2*B/q), j ≤ B/2 → ‖z j‖ = ‖y j‖)
    (hc : ∀ k, z (-k) = conj (z k)) :
    MatchesPositive q z y := by
  apply matches_of_sign
  intro j hj hhalf
  exact ⟨h j hj hhalf, by rw [hc, Complex.norm_conj, h j hj hhalf]⟩

omit [NeZero B] [NeZero q] in
private theorem signed_index_injective :
    Function.Injective (fun k : ZMod B => (decide (0 ≤ k.valMinAbs), radius k)) := by
  intro a b he
  have hs : 0 ≤ a.valMinAbs ↔ 0 ≤ b.valMinAbs := by
    simpa using congrArg Prod.fst he
  have hr : a.valMinAbs.natAbs = b.valMinAbs.natAbs := congrArg Prod.snd he
  apply ZMod.injective_valMinAbs
  omega

/-- The two signs cost a factor at most two. The normalization by q
cancels exactly against the reciprocal frequency weight. -/
theorem weightedMass_positive (z : ZMod B → ℂ) (y : ℕ → ℂ)
    (h : MatchesPositive q z y) :
    (q : ℝ) * weightedMass q z ≤
      2 * ∑ j ∈ Icc 1 (2*B/q), ‖y j‖^2 / j := by
  let S := (low B q).erase 0
  have he : (q : ℝ) * weightedMass q z =
      ∑ k ∈ S, ‖y (radius k)‖^2 / radius k := by
    rw [weightedMass, mul_sum, ← sum_subset (subset_univ S)]
    · apply sum_congr rfl
      intro k hk
      obtain ⟨h0, hlow⟩ := mem_erase.mp hk
      have hj := (mem_filter.mp hlow).2
      have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
      rw [invFreq, ite_eq_left hj, h k hlow h0]
      field_simp
    · intro k _ hk
      by_cases h0 : k = 0
      · simp [h0, invFreq, radius]
      have hlow : ¬q * radius k ≤ 2*B :=
        fun h' => hk (mem_erase.mpr ⟨h0, mem_filter.mpr ⟨mem_univ _, h'⟩⟩)
      rw [invFreq, ite_eq_right hlow, zero_mul, mul_zero]
  let f (k : ZMod B) := (decide (0 ≤ k.valMinAbs), radius k)
  rw [he]
  calc
    _ ≤ ∑ p ∈ (univ : Finset Bool) ×ˢ Icc 1 (2*B/q), ‖y p.2‖^2 / p.2 := by
      refine sum_le_sum_of_injOn f signed_index_injective.injOn ?_ (fun _ _ => le_rfl)
        (fun _ _ _ => by positivity)
      intro p hp
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hp
      obtain ⟨h0, hlow⟩ := mem_erase.mp hk
      refine mem_product.mpr ⟨mem_univ _, mem_Icc.mpr ⟨?_, ?_⟩⟩
      · exact Nat.pos_of_ne_zero (mt (radius_eq_zero k).mp h0)
      · rw [Nat.le_div_iff_mul_le (NeZero.pos q), Nat.mul_comm]
        exact (mem_filter.mp hlow).2
    _ = _ := by rw [Finset.sum_product, Fintype.sum_bool, two_mul (∑ j ∈ Icc 1 (2*B/q), ‖y j‖^2 / j)]

theorem sheetGain_positive (z : Fin n → ZMod q → ZMod B → ℂ)
    (y : Fin n → ZMod q → ℕ → ℂ) (h : ∀ i r, MatchesPositive q (z i r) (y i r)) :
    sheetGain z ≤ 2 * ∑ i, ∑ r, ∑ j ∈ Icc 1 (2*B/q), ‖y i r j‖^2 / j := by
  rw [sheetGain, mul_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum, mul_sum]
  exact sum_le_sum fun r _ => weightedMass_positive _ _ (h i r)

end Schinzel.Grid
