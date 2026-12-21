module

public import Mathlib.RingTheory.Binomial
public import Mathlib.NumberTheory.Height.NumberField

@[expose] public section

/-!
# Detecting a short Taylor coefficient at a finite place

Let xᵢ be the exponent of the i-th monomial and cᵢ its value.
To isolate one part of the sum, we only need separation between the
two parts. Multiplication of each weight by xᵢ - b deletes a prescribed
node and maps every Hasse moment to an integral combination of two
consecutive moments. Using one deletion on either side and subtracting
proves the estimate without any interpolation denominators within a part.
-/

namespace Schinzel.FiniteJet
open Finset

variable {ι K : Type*} [Field K]

/-- The k-th coefficient of the binomial expansion. The exponents can
be negative, and the binomial coefficients belong to ℤ. -/
noncomputable def jet (s : Finset ι) (a : ι → ℤ) (c : ι → K) (k : ℕ) : K :=
  ∑ i ∈ s, c i * ((Ring.choose (a i) k : ℤ) : K)

@[simp] theorem jet_zero (s : Finset ι) (a : ι → ℤ) (c : ι → K) :
    jet s a c 0 = ∑ i ∈ s, c i := by
  simp only [jet, Ring.choose_zero_right, Int.cast_one, mul_one]

@[simp] theorem jet_one (s : Finset ι) (a : ι → ℤ) (c : ι → K) :
    jet s a c 1 = ∑ i ∈ s, c i * (a i : K) := by
  simp only [jet, Ring.choose_one_right]

private theorem binom_step (m : ℤ) (k : ℕ) :
    (((k+1 : ℕ) : K) * ((Ring.choose m (k+1) : ℤ) : K)) =
      ((Ring.choose m k : ℤ) : K) * ((m:K) - k) := by
  have h := Ring.choose_smul_choose m (Nat.le_succ k)
  rw [Nat.choose_succ_self_right, show k.succ - k = 1 by omega, Ring.choose_one_right, nsmul_eq_mul] at h
  simpa only [Int.cast_mul, Int.cast_sub, Int.cast_natCast] using
    congrArg (fun z : ℤ => (z:K)) h

private theorem jet_drop [DecidableEq ι] {s : Finset ι} (a : ι → ℤ) (c : ι → K)
    {i : ι} (hi : i ∈ s) (k : ℕ) :
    jet (s.erase i) a (fun j => c j * ((a j:K) - a i)) k =
      ((k:K) - a i) * jet s a c k + ((k+1:ℕ):K) * jet s a c (k+1) := by
  simp only [jet]
  rw [sum_erase_eq_sub hi, sub_self, mul_zero, zero_mul, sub_zero, mul_sum, mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_left_comm ((k+1:ℕ):K), binom_step]
  ring

variable {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)

theorem integral_int (hv : IsNonarchimedean v) (z : ℤ) : v z ≤ 1 :=
  hv.apply_intCast_le_one (map_zero_le v 1) (map_one v) v.map_neg

theorem integral_nat (hv : IsNonarchimedean v) (n : ℕ) : v n ≤ 1 :=
  hv.apply_natCast_le_one (map_zero_le v 1) (map_one v)

include hv

private theorem jet_drop_bound [DecidableEq ι] {s : Finset ι} {a : ι → ℤ} {c : ι → K}
    {i : ι} (hi : i ∈ s) {B : ℝ} (h : ∀ k < s.card, v (jet s a c k) ≤ B) :
    ∀ k < (s.erase i).card, v (jet (s.erase i) a (fun j => c j * ((a j:K) - a i)) k) ≤ B := by
  intro k hk
  rw [card_erase_of_mem hi] at hk
  rw [jet_drop a c hi]
  refine (hv _ _).trans (max_le ?_ ?_)
  · rw [map_mul, ← Int.cast_natCast, ← Int.cast_sub]
    exact (mul_le_of_le_one_left (v.nonneg _) (integral_int hv _)).trans (h k (by omega))
  · rw [map_mul]
    exact (mul_le_of_le_one_left (v.nonneg _) (integral_nat hv _)).trans (h _ (by omega))

omit hv in
private theorem filter_drop [DecidableEq ι] (s : Finset ι) (p : ι → Prop) [DecidablePred p]
    (a : ι → ℤ) (c : ι → K) (i : ι) :
    (∑ j ∈ (s.erase i).filter p, c j * ((a j:K) - a i)) =
      (∑ j ∈ s.filter p, c j * (a j : K)) - (a i:K) * ∑ j ∈ s.filter p, c j := by
  rw [filter_erase, mul_sum, ← sum_sub_distrib]
  by_cases hi : i ∈ s.filter p
  · rw [sum_erase_eq_sub hi, sub_self, mul_zero, sub_zero]
    exact sum_congr rfl fun j _ => by ring
  rw [erase_eq_of_notMem hi]
  exact sum_congr rfl fun j _ => by ring

/-- With two groups separated by g, a single loss of g at each
step suffices even for repeated nodes on the same side. -/
theorem split_bound (s : Finset ι) (p : ι → Prop) [DecidablePred p] (a : ι → ℤ)
    (c : ι → K) {g B : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1) (hB : 0 ≤ B)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, p i → ¬ p j → g ≤ v ((a i:K) - a j))
    (h : ∀ k < s.card, v (jet s a c k) ≤ B) :
    g ^ (s.card - 1) * v (∑ i ∈ s.filter p, c i) ≤ B := by
  classical
  induction s using Finset.strongInductionOn generalizing c with
  | _ s ih =>
    by_cases ha : ∃ i ∈ s, p i
    · obtain ⟨i, hi, hpi⟩ := ha
      by_cases hb : ∃ j ∈ s, ¬ p j
      · obtain ⟨j,hj,hpj⟩ := hb
        have hs : 2 ≤ s.card := by
          have hne : i ≠ j := fun e => hpj (e ▸ hpi)
          exact one_lt_card.mpr ⟨i,hi,j,hj,hne⟩
        let U := ∑ m ∈ s.filter p, c m * (a m : K)
        let V := ∑ m ∈ s.filter p, c m
        have hdrop (l : ι) (hl : l ∈ s) :
            g^(s.card-2) * v (U - (a l:K) * V) ≤ B := by
          have h' := ih (s.erase l) (erase_ssubset hl) (fun m => c m * ((a m:K) - a l))
            (fun u hu w hw => hsep u (mem_of_mem_erase hu) w (mem_of_mem_erase hw))
            (jet_drop_bound hv hl h)
          rw [card_erase_of_mem hl, filter_drop] at h'
          exact h'
        have hdiff := hv (U - (a j : K)*V) (-(U - (a i : K)*V))
        rw [v.map_neg, show U - (a j:K)*V + -(U - (a i:K)*V) = ((a i:K) - a j)*V by ring,
          map_mul] at hdiff
        rw [show s.card - 1 = s.card - 2 + 1 by omega, pow_succ, mul_assoc]
        have hge : 0 ≤ g^(s.card-2) := pow_nonneg hg _
        refine (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
          (hsep i hi j hj hpi hpj) (v.nonneg V)).trans hdiff) hge).trans ?_
        rw [mul_max_of_nonneg _ _ hge]
        exact max_le (hdrop j hj) (hdrop i hi)
      · have hp : s.filter p = s :=
          filter_eq_self.mpr fun j hj => Classical.byContradiction fun h' => hb ⟨j,hj,h'⟩
        have hh := h 0 (card_pos.mpr ⟨i,hi⟩)
        rw [jet_zero] at hh
        rw [hp]
        exact (mul_le_of_le_one_left (v.nonneg _) (pow_le_one₀ hg hg')).trans hh
    · have hp : s.filter p = ∅ :=
        filter_eq_empty_iff.mpr fun i hi h' => ha ⟨i,hi,h'⟩
      rwa [hp, sum_empty, map_zero, mul_zero]

end Schinzel.FiniteJet
