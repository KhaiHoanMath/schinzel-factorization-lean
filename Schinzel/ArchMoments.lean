module

public import Schinzel.ArchDivision

@[expose] public section

/-!
# Moments of a finite exponential sum

One difference step removes a frequency. For a sum with t terms, the
first t moments control all higher ones, with a bound independent of
the distances between frequencies. The same step gives a uniform
interpolation estimate for a cluster separated from its complement.
-/

namespace Schinzel.Arch
open Finset

variable {ι : Type*} {s : Finset ι} {a c : ι → ℂ} {C B : ℝ}

noncomputable def moment (s : Finset ι) (a c : ι → ℂ) (k : ℕ) : ℂ :=
  ∑ i ∈ s, c i * a i ^ k

@[simp] theorem moment_zero (s : Finset ι) (a c : ι → ℂ) :
    moment s a c 0 = ∑ i ∈ s, c i := by simp [moment]

section Erase
variable [DecidableEq ι]

theorem moment_erase (i : ι) (hi : i ∈ s) (a c : ι → ℂ) (k : ℕ) :
    moment (s.erase i) a (fun j => c j * (a j - a i)) k =
      moment s a c (k+1) - a i * moment s a c k := by
  simp only [moment]
  rw [sum_erase_eq_sub hi, sub_self, mul_zero, zero_mul, sub_zero,
    mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

theorem initial_moments_erase (hC : 0 ≤ C) (i : ι) (hi : i ∈ s) (ha : ‖a i‖ ≤ C)
    (hb : ∀ k < s.card, ‖moment s a c k‖ ≤ B)
    (k : ℕ) (hk : k < (s.erase i).card) :
    ‖moment (s.erase i) a (fun j => c j * (a j - a i)) k‖ ≤ (1+C)*B := by
  rw [moment_erase i hi, add_mul, one_mul]
  rw [card_erase_of_mem hi] at hk
  refine (norm_sub_le _ _).trans (add_le_add (hb _ (by omega)) ?_)
  rw [norm_mul]
  exact mul_le_mul ha (hb _ (by omega)) (norm_nonneg _) hC

end Erase

theorem moment_bound (hC : 0 ≤ C) (ha : ∀ i ∈ s, ‖a i‖ ≤ C)
    (hB : 0 ≤ B) (hb : ∀ k < s.card, ‖moment s a c k‖ ≤ B) (k : ℕ) :
    ‖moment s a c k‖ ≤ (2*C+2)^k * B := by
  classical
  induction s using Finset.induction_on generalizing c B k with
  | empty => simp only [moment, sum_empty, norm_zero]; positivity
  | @insert i s hi ih =>
    have hmem := mem_insert_self i s
    have hc : ‖a i‖ ≤ C := ha _ hmem
    have ha' : ∀ j ∈ s, ‖a j‖ ≤ C := fun j hj => ha j (mem_insert_of_mem hj)
    induction k with
    | zero =>
      rw [pow_zero, one_mul]
      exact hb _ (card_pos.mpr ⟨_,hmem⟩)
    | succ k hk =>
      have hsub := initial_moments_erase hC i hmem hc hb
      have he := moment_erase i hmem a c k
      rw [erase_insert hi] at he hsub
      rw [← sub_add_cancel (moment _ _ _ (k+1)) (a i * moment (insert i s) a c k), ← he]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      refine (add_le_add (ih ha' (by positivity) hsub k)
        (mul_le_mul hc hk (norm_nonneg _) hC)).trans ?_
      rw [pow_succ]
      linarith only [show 0 ≤ (2*C+2)^k * B by positivity]

/-- Vandermonde nonsingularity by the same recurrence. -/
theorem coeff_zero_of_moments (hinj : Set.InjOn a s)
    (hz : ∀ k < s.card, moment s a c k = 0) (i : ι) (hi : i ∈ s) : c i = 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing c i with
  | _ s ih =>
    by_cases ht : ∀ j ∈ s, j = i
    · have hs : s = {i} := by
        ext j
        rw [mem_singleton]
        exact ⟨ht j, fun h => h.symm ▸ hi⟩
      have h := hz 0 (card_pos.mpr ⟨_,hi⟩)
      simpa [hs] using h
    push Not at ht
    obtain ⟨j,hj,hne⟩ := ht
    have hs : ∀ k < (s.erase j).card, moment (s.erase j) a
        (fun l => c l * (a l - a j)) k = 0 := by
      intro k hk
      rw [card_erase_of_mem hj] at hk
      rw [moment_erase j hj, hz _ (by omega), hz _ (by omega), mul_zero, sub_zero]
    have h := ih _ (erase_ssubset hj) (hinj.mono (erase_subset _ _)) hs i
      (mem_erase.mpr ⟨hne.symm,hi⟩)
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr fun he => hne (hinj hj hi he.symm))

end Schinzel.Arch
