module

public import Schinzel.ArchExponential

@[expose] public section

/-!
# A separated subsum detects a low Taylor coefficient

Remove a node in each group in turn and subtract the two estimates.
Only the distance across the gap appears in the denominator. Within
either group the frequencies may even coincide.
-/

namespace Schinzel.Arch
open Finset Real

variable {ι : Type*} {s u : Finset ι} {a c : ι → ℂ} {C B g D : ℝ}

private theorem erase_sum [DecidableEq ι] (u : Finset ι) (a c : ι → ℂ) (i : ι) :
    (∑ k ∈ u.erase i, c k * (a k - a i)) = ∑ k ∈ u, c k * (a k - a i) := by
  by_cases hi : i ∈ u
  · rw [sum_erase_eq_sub hi, sub_self, mul_zero, sub_zero]
  · rw [erase_eq_of_notMem hi]

theorem separated_subsum_bound (hC : 0 ≤ C) (hg : 0 < g) (hD : 1 ≤ D)
    (hsep : 2*(1+C) ≤ g*D) (ha : ∀ i ∈ s, ‖a i‖ ≤ C)
    (hu : u ⊆ s) (hgap : ∀ i ∈ u, ∀ j ∈ s, j ∉ u → g ≤ ‖a i - a j‖)
    (hB : 0 ≤ B) (hb : ∀ k < s.card, ‖moment s a c k‖ ≤ B) :
    ‖∑ i ∈ u, c i‖ ≤ D^(s.card-1) * B := by
  classical
  have hD₀ : 0 ≤ D := by linarith
  induction s using Finset.strongInductionOn generalizing u c B with
  | _ s ih =>
    rcases u.eq_empty_or_nonempty with h | ⟨i,hi⟩
    · rw [h,sum_empty,norm_zero]
      positivity
    have his := hu hi
    by_cases hu' : ∀ j ∈ s, j ∈ u
    · have heq : u = s := Subset.antisymm hu fun _ hj => hu' _ hj
      rw [heq, ← moment_zero s a c]
      exact (hb _ (card_pos.mpr ⟨i,his⟩)).trans (le_mul_of_one_le_left hB
        (one_le_pow₀ hD))
    push Not at hu'
    obtain ⟨j,hj,hju⟩ := hu'
    have haux (m : ι) (hm : m ∈ s) :
        ‖∑ k ∈ u, c k * (a k - a m)‖ ≤ D^(s.card-1-1) * ((1+C)*B) := by
      rw [← erase_sum, ← card_erase_of_mem hm]
      refine ih _ (erase_ssubset hm) (fun k hk => ha k (mem_of_mem_erase hk)) ?_ ?_
        (by positivity) (initial_moments_erase hC m hm (ha m hm) hb)
      · exact fun k hk => mem_erase.mpr ⟨(mem_erase.mp hk).1,hu (mem_of_mem_erase hk)⟩
      · exact fun k hk l hl hu' => hgap k (mem_of_mem_erase hk) l (mem_of_mem_erase hl)
          fun hl' => hu' (mem_erase.mpr ⟨(mem_erase.mp hl).1,hl'⟩)
    have hcard : 2 ≤ s.card := by
      have h := card_lt_card (erase_ssubset hj)
      have h' := card_pos.mpr (show (s.erase j).Nonempty from
        ⟨i,mem_erase.mpr ⟨fun he => hju (he ▸ hi),his⟩⟩)
      omega
    have he : (a i - a j)*(∑ k ∈ u, c k) =
        (∑ k ∈ u, c k * (a k - a j)) - ∑ k ∈ u, c k * (a k - a i) := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by ring
    apply le_of_mul_le_mul_left _ hg
    refine (mul_le_mul_of_nonneg_right (hgap i hi j hj hju) (norm_nonneg _)).trans ?_
    rw [← norm_mul, he]
    refine (norm_sub_le _ _).trans ((add_le_add (haux j hj) (haux i his)).trans ?_)
    have hp : D^(s.card-1) = D^(s.card-1-1) * D := by
      rw [← pow_succ, show s.card-1-1+1 = s.card-1 by omega]
    rw [hp]
    linarith only [mul_le_mul_of_nonneg_right hsep
      (show 0 ≤ D^(s.card-1-1)*B by positivity)]

/-- A quantitative version of the archimedean jet bound. -/
theorem separated_jet (hC : 0 ≤ C) (hg : 0 < g) (hD : 1 ≤ D)
    (hsep : 2*(1+C) ≤ g*D) (ha : ∀ i ∈ s, ‖a i‖ ≤ C)
    (hu : u ⊆ s) (hgap : ∀ i ∈ u, ∀ j ∈ s, j ∉ u → g ≤ ‖a i - a j‖)
    (hz : ∑ i ∈ s, c i = 0) (hB : 0 < B) (hl : B ≤ ‖∑ i ∈ u, c i‖) :
    ∃ k < s.card, 0 < k ∧
      B ≤ D^(s.card-1) * ‖iteratedDeriv k (exponentialSum s a c) 0‖ := by
  have hs : s.Nonempty := by
    by_contra! h
    rw [h,subset_empty] at hu
    rw [hu,sum_empty,norm_zero] at hl
    linarith
  obtain ⟨k,hk,hmax⟩ := exists_max_image (range s.card) (fun k => ‖moment s a c k‖)
    ⟨0,mem_range.mpr (card_pos.mpr hs)⟩
  have hh := hl.trans (separated_subsum_bound hC hg hD hsep ha hu hgap
    (norm_nonneg _) (fun j hj => hmax j (mem_range.mpr hj)))
  refine ⟨k,mem_range.mp hk,Nat.pos_of_ne_zero ?_,by rw [exponentialSum_moment]; exact hh⟩
  intro he
  rw [he,moment_zero,hz,norm_zero,mul_zero] at hh
  exact hB.not_ge hh

end Schinzel.Arch
