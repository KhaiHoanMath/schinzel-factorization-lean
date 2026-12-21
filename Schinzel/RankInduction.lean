module

public import Schinzel.RankInductionStep

@[expose] public section

/-!
# Descending induction on rank

The two remaining geometric and arithmetic inputs are stated in
`RankInductionInputs`. From these, descent supplies a stable divisor
carrying the entire nontorsion part on every nonzero line of a
rectangular section. The exceptional set is uniform over all such
sections of a given rank, including nonsaturated ones.
-/

namespace Schinzel
open Filter Matrix Intermediate
open scoped Matrix

variable {n r : ℕ} {K : Type*} [Field K] {J : Laurent K n}

namespace RankInduction

lemma rank_top (J : Laurent K n) : RankAt J n 0 :=
  fun _ _ hi _ hs => intermediate_top (det_ne_zero hi) hs

variable [NumberField K]

/-- If exceptions of rank `r` persist, pass to a sequence of them
and take one subsequence of fixed intermediate rank. All exponents
for the line comparison are then chosen before selecting any index. -/
theorem rank_lower (hn : 2 ≤ n) (hj : Irreducible J) (hjr : FullRank J)
    (hline : StrongSectionLines J) (hdet : TestDetects J) (hr : 2 ≤ r) (hrn : r < n)
    (hi : ∀ s, r < s → s ≤ n → ∃ X, RankAt J s X) : ∃ X, RankAt J r X := by
  by_contra h
  unfold RankAt at h
  push Not at h
  choose U w hinj ha hstable hbad using h
  have hu : ∀ H, ∀ᶠ i in atTop, NoShortRows H (U i) := by
    intro H
    filter_upwards [eventually_ge_atTop H] with i hle
    exact ((ha i).weaken hle).rows
  obtain ⟨φ,s,A,T,M,hφ,hrs,hs,_,hM,hT,hframe⟩ :=
    exists_intermediate_subsequence hrn hinj hu
  obtain ⟨X,hX⟩ := hi s hrs hs
  obtain ⟨p,H,hp,ht⟩ := hdet (2*n+4)
  obtain ⟨k,Y₀,hℓ⟩ := hline (direction_cost n A p)
  obtain ⟨Y₁,hreg⟩ := regular_threshold hn hj hjr
  let Y := max Y₀ Y₁
  have hl : LinesAt J (direction_cost n A p) k Y :=
    LinesAt.weaken hℓ (le_max_left _ _)
  have hprod := ((Subpower.const hM n).mul hT).mul (Subpower.const hM Y)
  have good : ∀ᶠ (_ : ℕ) in atTop, False := by
    filter_upwards [tendsto_atTop.mp hM 3,tendsto_atTop.mp hM n,
      tendsto_atTop.mp hM (3^n),tendsto_atTop.mp hM H,tendsto_atTop.mp hM n.factorial,
      tendsto_atTop.mp hM (sectionConstant J),tendsto_atTop.mp hM (modulus hjr),
      hT 1,hT k,hprod 1,tendsto_atTop.mp hφ.tendsto_atTop (max X Y)]
      with i hm hn' hd hh hf hc he ht₁ htk hy hxy
    rw [pow_one] at ht₁ hy
    obtain ⟨f⟩ := hframe i
    obtain ⟨G,hcarr,hst⟩ := step hj hjr ht hp hl (hreg.weaken (le_max_right _ _))
      hX hr hrs hs f hm hn' hd hh hf hc he ht₁ htk hy
      ((ha (φ i)).weaken hxy) (hstable (φ i))
    exact hbad (φ i) G hcarr hst
  exact good.exists.choose_spec

theorem all_ranks (hn : 2 ≤ n) (hj : Irreducible J) (hr : FullRank J)
    (hline : StrongSectionLines J) (hdet : TestDetects J) :
    ∀ r, 2 ≤ r → r ≤ n → ∃ X, RankAt J r X := by
  suffices aux : ∀ d r, n ≤ r+d → 2 ≤ r → r ≤ n → ∃ X, RankAt J r X from
    fun r => aux n r (by omega)
  intro d
  induction d with
  | zero =>
    intro r hd _ hrn
    have : r = n := by omega
    subst r
    exact ⟨0,rank_top _⟩
  | succ d ih =>
    intro r hd hr' hrn
    rcases hrn.eq_or_lt with h|h
    · subst r
      exact ⟨0,rank_top _⟩
    exact rank_lower hn hj hr hline hdet hr' h fun s hs => ih s (by omega) (by omega)

end RankInduction

open RankInduction

/-- Uniform form, with no primitivity or saturation restriction. -/
theorem stable_sections_of_lines [NumberField K] (hn : 2 ≤ n)
    (hj : Irreducible J) (hr : FullRank J) (hline : StrongSectionLines J)
    (hdet : TestDetects J) :
    Outside (fun a => StableAlong J a → ∀ s : ℕ, 2 ≤ s → s ≤ n →
      ∀ (V : Rect n s) (w : Vec s), Function.Injective V.mulVec → V *ᵥ w = a →
      ∃ G, CarriesCore J V G ∧ StableAlong G w) := by
  have h (s : ℕ) : ∃ X, 2 ≤ s → s ≤ n → RankAt J s X := by
    by_cases hs : 2 ≤ s ∧ s ≤ n
    · obtain ⟨X,hX⟩ := all_ranks hn hj hr hline hdet s hs.1 hs.2
      exact ⟨X,fun _ _ => hX⟩
    exact ⟨0,fun h₁ h₂ => (hs ⟨h₁,h₂⟩).elim⟩
  choose X hX using h
  apply (eventually_generic_iff _).mpr
  refine ⟨(Finset.range (n+1)).sup X,?_⟩
  rintro _ ha hs s h₂ hsn V w hv rfl
  exact hX s h₂ hsn V w hv
    (ha.weaken (Finset.le_sup (f := X) (Finset.mem_range.mpr (by omega)))) hs

/-- The exact intermediate-factor input used in the plane reduction. -/
theorem intermediate_factors_of_lines [NumberField K] (hn : 2 ≤ n)
    (hj : Irreducible J) (hr : FullRank J) (hline : StrongSectionLines J)
    (hdet : TestDetects J) : IntermediateFactors J :=
  (stable_sections_of_lines hn hj hr hline hdet).mono fun _ h _ hs s h₂ hsn V _ w hl hw =>
    h hs s h₂ hsn.le V w (split_injective hl) hw

end Schinzel
