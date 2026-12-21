module

public import Schinzel.GapHeight
public import Schinzel.MinimalSums

@[expose] public section

/-!
# The span of a minimal vanishing sum

Every strict gap in a minimal vanishing sum separates two nonzero
blocks. Starting at the larger of two exponents, step down to the
greatest strictly smaller exponent. Multiplying the resulting height
estimates costs at most one factor per index of the original set.
-/

namespace Schinzel

universe u

variable {ι : Type*}

/-- An estimate for consecutive distinct exponents extends to the whole
range. Repeated exponents require no ordering among themselves. -/
private theorem span_of_steps {t : Finset ι} {l : ι → ℤ} {X C : ℝ}
    (hx : 1 ≤ X) (hc : 1 ≤ C)
    (hstep : ∀ i ∈ t, ∀ j ∈ t, l j < l i →
      ∃ k ∈ t, l j ≤ l k ∧ l k < l i ∧ X ^ (l i - l k).natAbs ≤ C) :
    ∀ i ∈ t, ∀ j ∈ t, X ^ (l i - l j).natAbs ≤ C ^ t.card := by
  classical
  have hordered (i) (hi : i ∈ t) (j) (hj : j ∈ t) (hij : l j ≤ l i) :
      X ^ (l i - l j).natAbs ≤ C ^ t.card := by
    suffices h : ∀ s : Finset ι, (∀ w ∈ t, l j ≤ l w → l w ≤ l i → w ∈ s) →
        X ^ (l i - l j).natAbs ≤ C ^ s.card from h t (fun _ hw _ _ => hw)
    intro s
    induction s using Finset.strongInductionOn generalizing i with
    | _ s ih =>
      intro hs
      rcases hij.eq_or_lt with he | hlt
      · rw [he, sub_self, Int.natAbs_zero, pow_zero]
        exact one_le_pow₀ hc
      obtain ⟨k, hk, hjk, hki, hgap⟩ := hstep i hi j hj hlt
      have him := hs i hi hij le_rfl
      have hrest : X ^ (l k - l j).natAbs ≤ C ^ (s.erase i).card := by
        apply ih _ (Finset.erase_ssubset him) k hk hjk
        intro w hw hwj hwk
        exact Finset.mem_erase.mpr ⟨fun he => (hwk.trans_lt hki).ne (congrArg l he),
          hs w hw hwj (hwk.trans hki.le)⟩
      rw [show (l i - l j).natAbs = (l k - l j).natAbs + (l i - l k).natAbs by omega,
        pow_add, ← Finset.card_erase_add_one him, pow_succ]
      exact mul_le_mul hrest hgap (pow_nonneg (zero_le_one.trans hx) _)
        (pow_nonneg (zero_le_one.trans hc) _)
  intro i hi j hj
  rcases le_total (l j) (l i) with h | h
  · exact hordered i hi j hj h
  rw [show (l i - l j).natAbs = (l j - l i).natAbs by omega]
  exact hordered j hj i hi h

/-- In any number field extension, each ratio of monomials from a
minimal block has uniformly bounded absolute multiplicative height. -/
theorem minimal_gap_height {K : Type*} [Field K] [NumberField K]
    (s : Finset ι) (c : ι → K) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (E : Type u) [Field E] [NumberField E] (φ : K →+* E)
      (z : Eˣ) (l : ι → ℤ) (t : Finset ι), t ⊆ s →
      MinimalSum (fun i => φ (c i) * (z : E) ^ l i) t →
      ∀ i ∈ t, ∀ j ∈ t, Height.mulHeight₁ (z : E) ^ (l i - l j).natAbs ≤
        B ^ Module.finrank ℚ E := by
  classical
  obtain ⟨B, hb, hgap⟩ := gap_height.{u} s c
  refine ⟨B ^ s.card, one_le_pow₀ hb, ?_⟩
  intro E _ _ φ z l t hts hm
  have hstep : ∀ i ∈ t, ∀ j ∈ t, l j < l i →
      ∃ k ∈ t, l j ≤ l k ∧ l k < l i ∧
        Height.mulHeight₁ (z : E) ^ (l i - l k).natAbs ≤ B ^ Module.finrank ℚ E := by
    intro i hi j hj hji
    let p := fun w => l w < l i
    let r := t.filter p
    let q := t.filter fun w => ¬ p w
    have hjr : j ∈ r := Finset.mem_filter.mpr ⟨hj, hji⟩
    obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image r l ⟨j, hjr⟩
    have hki : l k < l i := (Finset.mem_filter.mp hk).2
    refine ⟨k, (Finset.mem_filter.mp hk).1, hmax j hjr, hki, ?_⟩
    have hq : q ⊂ t := Finset.filter_ssubset.mpr ⟨j, hj, not_not.mpr hji⟩
    have hne : q.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, lt_irrefl _⟩⟩
    refine hgap E φ z l _ (l k) q r (hq.1.trans hts)
      ((Finset.filter_subset _ _).trans hts) ?_ hmax ?_ (hm.2.2 q hq hne)
    · intro w hw
      have hwi : ¬ l w < l i := (Finset.mem_filter.mp hw).2
      omega
    · exact (Finset.sum_filter_not_add_sum_filter t p _).trans hm.2.1
  intro i hi j hj
  have hC : 1 ≤ B ^ Module.finrank ℚ E := one_le_pow₀ hb
  have h := span_of_steps (Height.one_le_mulHeight₁ _) hC hstep i hi j hj
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  exact h.trans (pow_le_pow_right₀ hC (Finset.card_le_card hts))

end Schinzel
