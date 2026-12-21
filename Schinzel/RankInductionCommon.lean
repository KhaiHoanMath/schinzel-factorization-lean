module

public import Schinzel.RankInductionCommonStep

@[expose] public section

/-!
# Common zeros via descending induction on the dimension

Suppose nontorsion common irreducible factors on generic lines have
degree at least the radius to every fixed exponent below one. In a
hypothetical sequence of failures, the intermediate lattice provides
a fixed positive power saving instead. After proving separation in
ranks at least two, we handle the lines by the same estimate, with
the primitive radius as scale.
-/

namespace Schinzel
open Filter Matrix Intermediate LaurentPolynomial
open scoped Matrix

variable {n r : ℕ} {K : Type*} [Field K] [NumberField K] {J G : Laurent K n}

namespace CommonDescent

theorem separated_lower (hj : Irreducible J) (hgj : ¬ J ∣ G)
    (hl : CommonDegreeLower J G) (hr : 2 ≤ r) (hrn : r < n)
    (hi : ∀ s, r < s → s ≤ n → ∃ X, SeparatedAt J G s X) : ∃ X, SeparatedAt J G r X := by
  by_contra h
  unfold SeparatedAt at h
  push Not at h
  choose U L w hLU ha hbad using h
  have hinj := fun i => split_injective (hLU i)
  have hu : ∀ H, ∀ᶠ i in atTop, NoShortRows H (U i) := by
    intro H
    filter_upwards [eventually_ge_atTop H] with i hle
    exact ((ha i).weaken hle).rows
  obtain ⟨φ,s,A,T,M,hφ,hrs,hs,_,hM,hT,hframe⟩ :=
    exists_intermediate_subsequence hrn hinj hu
  obtain ⟨X,hX⟩ := hi s hrs hs
  obtain ⟨p,H,hp,ht⟩ := test_detects J (2*n+4)
  have hg : G ≠ 0 := fun hz => hgj (by rw [hz]; exact dvd_zero _)
  obtain ⟨Y,hdata⟩ := data_threshold hj.ne_zero hg hl (RankInduction.direction_cost n A p)
  have hprod := ((Subpower.const hM n).mul hT).mul (Subpower.const hM Y)
  have hcost := subpower_loss hM hT n s (width J G)
  have good : ∀ᶠ (_ : ℕ) in atTop, False := by
    filter_upwards [tendsto_atTop.mp hM 3,tendsto_atTop.mp hM n,tendsto_atTop.mp hM (3^n),
      tendsto_atTop.mp hM H,hT 1,hprod 1,hcost.strict hM 2,
      tendsto_atTop.mp hφ.tendsto_atTop (max X Y)] with i hm hn hd hh ht₁ hy he hxy
    rw [pow_one] at ht₁ hy
    obtain ⟨f⟩ := hframe i
    exact hbad (φ i) (step ht hp hdata hX hr hrs hs (hLU _) f hm hn hd hh ht₁ hy he
      ((ha (φ i)).weaken hxy))
  exact good.exists.choose_spec

theorem separated_ranks (hj : Irreducible J) (hgj : ¬ J ∣ G) (hl : CommonDegreeLower J G) :
    ∀ s, 2 ≤ s → s ≤ n → ∃ X, SeparatedAt J G s X := by
  suffices aux : ∀ d r, n ≤ r+d → 2 ≤ r → r ≤ n → ∃ X, SeparatedAt J G r X from
    fun r => aux n r (by omega)
  intro d
  induction d with
  | zero =>
    intro r hd _ hrn
    have : r = n := by omega
    subst r
    exact ⟨0,separated_top hj hgj⟩
  | succ d ih =>
    intro r hd hr hrn
    rcases hrn.eq_or_lt with h|h
    · subst r
      exact ⟨0,separated_top hj hgj⟩
    exact separated_lower hj hgj hl hr h fun s hs => ih s (by omega) (by omega)

end CommonDescent

open CommonDescent

lemma primitivePart_idem (a : Vec n) : primitivePart (primitivePart a) = primitivePart a := by
  by_cases ha : a = 0
  · simp [ha]
  have h := coordGcd_smul_primitivePart (primitivePart a)
  simpa only [primitivePart_coprime ha, Nat.cast_one, one_smul] using h

/-- A common-divisor lower bound with an arbitrary fixed power loss
implies the common-zero assertion for the pair. The second equation
can be reducible or of deficient rank. -/
theorem outside_no_common_of_lower (hn : 2 ≤ n) (hj : Irreducible J)
    (hgj : ¬ J ∣ G) (hl : CommonDegreeLower J G) :
    Outside (fun a => ∀ x : (AlgebraicClosure K)ˣ,
      eval₂ (algebraMap K (AlgebraicClosure K)) x (spec a J) = 0 →
      eval₂ (algebraMap K (AlgebraicClosure K)) x (spec a G) = 0 →
      ∃ k : ℕ, 0 < k ∧ x ^ k = 1) := by
  change Outside (Clean J G)
  apply (eventually_generic_iff _).mpr
  by_contra h
  push Not at h
  choose a hgen hbad using fun i => h (i+1)
  let a' := fun i => primitivePart (a i)
  have hgen' (i : ℕ) : NoShortRelation (i+1) (a' i) :=
    (noShortRelation_primitivePart_iff _).mpr (hgen i)
  have hN : Tendsto (fun i => radius (primitivePart (a i))) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro i
    exact (Nat.le_succ i).trans ((hgen i).lt_radius_primitivePart hn (Nat.succ_pos _)).le
  obtain ⟨φ,s,A,T,M,V,L,w,hφ,hs,hsn,hT,hf⟩ := intermediate_line_subsequence
    (a := a') (by simpa only [a',primitivePart_idem] using hN)
  have hM : Tendsto M atTop atTop := by
    apply tendsto_of_pow_bound (A := A) (hN.comp hφ.tendsto_atTop)
    exact Eventually.of_forall fun i => by
      have hh := (hf i).2.2.2.2.2.2.2
      simpa only [Function.comp_apply,a',primitivePart_idem] using hh
  obtain ⟨X,hX⟩ := separated_ranks hj hgj hl _ hs hsn
  have hg : G ≠ 0 := fun hz => hgj (by rw [hz]; exact dvd_zero _)
  obtain ⟨Y,hY⟩ := data_threshold hj.ne_zero hg hl A
  have hc := subpower_loss hM hT n s (width J G)
  obtain ⟨i,hi,he⟩ := ((tendsto_atTop.mp hφ.tendsto_atTop (max X Y)).and
    (hc.strict hM 2)).exists
  obtain ⟨ht,hm,hlv,hw,hv,hl',hb,hsize⟩ := hf i
  have ha := hgen' (φ i)
  simp only [a',primitivePart_idem] at hsize
  change radius (a' (φ i)) ≤ _ at hsize
  rw [← hw] at ha hsize
  have hsep := hX (V i) (L i) (w i) hlv (ha.weaken (by omega))
  have ha' := ha.weaken (show Y ≤ φ i + 1 by omega)
  obtain ⟨hj₀,hg₀⟩ := hY.2 _ ha'
  have hclean := clean_of_separated (by omega) (by omega) ht hv hl' hlv hsep hb hm he
    hsize hY.1 ha' hj₀ hg₀
  rw [hw] at hclean
  have hne : a (φ i) ≠ 0 := by
    intro hz
    have hpos := radius_pos (by omega) (Nat.succ_pos _) (hgen (φ i))
    simp [hz,radius] at hpos
  have hfinal := hclean.smul (coordGcd_pos hne)
  unfold a' at hfinal
  rw [coordGcd_smul_primitivePart] at hfinal
  exact hbad (φ i) hfinal

end Schinzel
