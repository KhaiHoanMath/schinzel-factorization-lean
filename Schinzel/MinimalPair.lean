module

public import Schinzel.GapPair
public import Schinzel.MinimalSums

@[expose] public section

/-!
# Simultaneous integral representatives of a minimal block

For each gap between two consecutive distinct exponents, the gap
estimate supplies an integral pair. Multiplying the pairs successively
gives one scalar which makes all monomials integral and uniformly
bounded at every embedding. Equal exponents require no additional pair.
-/

namespace Schinzel

universe u
variable {ι : Type*}

private theorem simultaneous_of_gaps {E : Type*} [Field E]
    (t : Finset ι) (ht : t.Nonempty) (z : Eˣ) (l : ι → ℤ) {B : ℝ} (hb : 1 ≤ B)
    (step : ∀ i ∈ t, ∀ k ∈ t, l k < l i → (∀ j ∈ t, l j < l i → l j ≤ l k) →
      ∃ v : E, v ≠ 0 ∧ IsIntegral ℤ v ∧ IsIntegral ℤ ((z : E) ^ (l i - l k).natAbs * v) ∧
        ∀ σ : E →+* ℂ, ‖σ v‖ ≤ B ∧ ‖σ ((z : E) ^ (l i - l k).natAbs * v)‖ ≤ B) :
    ∃ y : E, y ≠ 0 ∧ ∀ i ∈ t, IsIntegral ℤ ((z : E) ^ l i * y) ∧
      ∀ σ : E →+* ℂ, ‖σ ((z : E) ^ l i * y)‖ ≤ B ^ t.card := by
  classical
  suffices h : ∀ s : Finset ι, s.Nonempty → s ⊆ t →
      (∀ i ∈ s, ∀ j ∈ t, l j < l i → j ∈ s) →
      ∃ y : E, y ≠ 0 ∧ ∀ i ∈ s, IsIntegral ℤ ((z : E) ^ l i * y) ∧
        ∀ σ : E →+* ℂ, ‖σ ((z : E) ^ l i * y)‖ ≤ B ^ s.card from
    h t ht (Finset.Subset.refl _) (fun _ _ _ hj _ => hj)
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hs hst hdown
    obtain ⟨i,hi,hmax⟩ := s.exists_max_image l hs
    let r := s.filter fun j => l j < l i
    have hr : r ⊂ s := Finset.filter_ssubset.mpr ⟨i,hi,lt_irrefl _⟩
    by_cases hne : r.Nonempty
    · obtain ⟨k,hk,hprev⟩ := r.exists_max_image l hne
      obtain ⟨hks,hki⟩ := Finset.mem_filter.mp hk
      obtain ⟨v,hv,hv₀,hv₁,hvb⟩ := step i (hst hi) k (hst hks) hki fun j hj hji =>
        hprev j (Finset.mem_filter.mpr ⟨hdown i hi j hj hji,hji⟩)
      obtain ⟨y,hy,hyb⟩ := ih r hr hne (hr.1.trans hst) (by
        intro a ha b hbt hba
        exact Finset.mem_filter.mpr ⟨hdown a (hr.1 ha) b hbt hba,
          hba.trans (Finset.mem_filter.mp ha).2⟩)
      refine ⟨y * v, mul_ne_zero hy hv, ?_⟩
      intro j hj
      have hmul (a b : E) (ha : IsIntegral ℤ a) (hb' : IsIntegral ℤ b)
          (haB : ∀ σ : E →+* ℂ, ‖σ a‖ ≤ B ^ r.card)
          (hbB : ∀ σ : E →+* ℂ, ‖σ b‖ ≤ B) :
          IsIntegral ℤ (a * b) ∧ ∀ σ : E →+* ℂ, ‖σ (a * b)‖ ≤ B ^ s.card := by
        refine ⟨ha.mul hb', ?_⟩
        intro σ
        rw [map_mul,norm_mul]
        refine (mul_le_mul (haB σ) (hbB σ) (norm_nonneg _)
          (pow_nonneg (zero_le_one.trans hb) _)).trans ?_
        rw [← pow_succ]
        exact pow_le_pow_right₀ hb (Finset.card_lt_card hr)
      rcases (hmax j hj).eq_or_lt with he | hj'
      · have heq : (z : E) ^ l j * (y * v) =
            ((z : E) ^ l k * y) * ((z : E) ^ (l i - l k).natAbs * v) := by
          rw [mul_mul_mul_comm, ← zpow_natCast, ← zpow_add₀ z.ne_zero,
            show l k + ((l i - l k).natAbs : ℤ) = l j by omega]
        rw [heq]
        exact hmul _ _ (hyb k hk).1 hv₁ (hyb k hk).2 (fun σ => (hvb σ).2)
      · have hjr : j ∈ r := Finset.mem_filter.mpr ⟨hj,hj'⟩
        rw [← mul_assoc]
        exact hmul _ _ (hyb j hjr).1 hv₀ (hyb j hjr).2 (fun σ => (hvb σ).1)
    · refine ⟨(z : E) ^ (-l i), zpow_ne_zero _ z.ne_zero, ?_⟩
      intro j hj
      have he : l j = l i := (hmax j hj).eq_of_not_lt fun h =>
        hne ⟨j,Finset.mem_filter.mpr ⟨hj,h⟩⟩
      rw [he, ← zpow_add₀ z.ne_zero, add_neg_cancel, zpow_zero]
      exact ⟨isIntegral_one, fun σ => by rw [map_one, norm_one]; exact one_le_pow₀ hb⟩

/-- A single scalar gives integral, bounded representatives for every
monomial in a minimal vanishing sum. The bound depends only on the
original coefficients and the finite index set. -/
theorem minimal_pair {K : Type*} [Field K] [NumberField K]
    (s : Finset ι) (c : ι → K) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (E : Type u) [Field E] [NumberField E] (φ : K →+* E)
      (z : Eˣ) (l : ι → ℤ) (t : Finset ι), t ⊆ s →
      MinimalSum (fun i => φ (c i) * (z : E) ^ l i) t →
      ∃ y : E, y ≠ 0 ∧ ∀ i ∈ t, IsIntegral ℤ ((z : E) ^ l i * y) ∧
        ∀ σ : E →+* ℂ, ‖σ ((z : E) ^ l i * y)‖ ≤ B := by
  classical
  obtain ⟨B,hb,hgap⟩ := gap_pair.{u} s c
  refine ⟨B ^ s.card, one_le_pow₀ hb, ?_⟩
  intro E _ _ φ z l t hts hm
  suffices h : ∃ y : E, y ≠ 0 ∧ ∀ i ∈ t, IsIntegral ℤ ((z : E) ^ l i * y) ∧
      ∀ σ : E →+* ℂ, ‖σ ((z : E) ^ l i * y)‖ ≤ B ^ t.card by
    obtain ⟨y,hy,hyB⟩ := h
    exact ⟨y,hy,fun i hi => ⟨(hyB i hi).1, fun σ =>
      ((hyB i hi).2 σ).trans (pow_le_pow_right₀ hb (Finset.card_le_card hts))⟩⟩
  apply simultaneous_of_gaps t hm.1 z l hb
  intro i hi k hk hki hprev
  let p := fun j => l j < l i
  let r := t.filter p
  let q := t.filter fun j => ¬ p j
  have hq : q ⊂ t := Finset.filter_ssubset.mpr ⟨k,hk,not_not.mpr hki⟩
  have hne : q.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,lt_irrefl _⟩⟩
  refine hgap E φ z l _ (l k) q r (hq.1.trans hts)
    ((Finset.filter_subset _ _).trans hts) ?_ ?_ ?_ (hm.2.2 q hq hne)
  · intro j hj
    have hji : ¬ l j < l i := (Finset.mem_filter.mp hj).2
    omega
  · intro j hj
    exact hprev j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2
  · exact (Finset.sum_filter_not_add_sum_filter t p _).trans hm.2.1

end Schinzel
