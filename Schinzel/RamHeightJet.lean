module

public import Schinzel.FiniteContactLine

@[expose] public section

/-!
# The order of a critical point

We retain the original (possibly negative) exponents on the line when
forming the binomial jets. In a plane chart only the two monomial
exponents need be shifted to become nonnegative.
-/

namespace Schinzel.Critical
open FiniteJet Finset
open scoped Classical

variable {K ι : Type*} [Field K] {s : Finset ι} {a : ι → ℤ} {c : ι → K}

theorem choose_next (m : ℤ) (k : ℕ) :
    ((k+1 : ℕ) : K) * ((Ring.choose m (k+1) : ℤ) : K) =
      ((Ring.choose m k : ℤ) : K) * ((m:K) - k) := by
  have h := Ring.choose_smul_choose m (Nat.le_succ k)
  rw [Nat.choose_succ_self_right, show k.succ - k = 1 by omega,
    Ring.choose_one_right, nsmul_eq_mul] at h
  simpa only [Int.cast_mul, Int.cast_sub, Int.cast_natCast] using
    congrArg (fun z : ℤ => (z:K)) h

/-- The logarithmic derivative of the k-th jet involves only
the jets of orders k and k+1. -/
theorem jet_step (s : Finset ι) (a : ι → ℤ) (c : ι → K) (k : ℕ) :
    ∑ i ∈ s, c i * ((Ring.choose (a i) k : ℤ) : K) * (a i:K) =
      (k:K) * jet s a c k + ((k+1:ℕ):K) * jet s a c (k+1) := by
  rw [jet, jet, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_left_comm ((k+1:ℕ):K), choose_next]
  ring

variable [CharZero K]

/-- An elementary Vandermonde argument by eliminating one exponent.
This works equally at critical points with vanishing proper subsums. -/
theorem exists_jet_lt (hs : s.Nonempty) (ha : Set.InjOn a s) (hc : ∀ i ∈ s, c i ≠ 0) :
    ∃ k < s.card, jet s a c k ≠ 0 := by
  induction s using Finset.strongInductionOn generalizing c with
  | _ s ih =>
    obtain ⟨i,hi⟩ := hs
    by_contra! hz
    by_cases he : s.erase i = ∅
    · have h := hz 0 (card_pos.mpr ⟨i,hi⟩)
      rw [jet_zero, ← insert_erase hi, he, insert_empty, sum_singleton] at h
      exact hc i hi h
    let d (j : ι) := c j * ((a j:K) - a i)
    have hd (j : ι) (hj : j ∈ s.erase i) : d j ≠ 0 := by
      obtain ⟨hne,hjs⟩ := mem_erase.mp hj
      exact mul_ne_zero (hc j hjs) (sub_ne_zero.mpr (by
        exact_mod_cast (show a j ≠ a i from fun e => hne (ha hjs hi e))))
    obtain ⟨k,hk,hne⟩ := ih (s.erase i) (erase_ssubset hi)
      (nonempty_iff_ne_empty.mpr he) (ha.mono (erase_subset _ _)) hd
    rw [card_erase_of_mem hi] at hk
    have hstep := jet_step s a c k
    rw [hz k (by omega), hz (k+1) (by omega), mul_zero, mul_zero, add_zero] at hstep
    apply hne
    rw [jet,sum_erase_eq_sub hi,show d i = 0 by simp [d],zero_mul,sub_zero]
    calc
      _ = (∑ j ∈ s, c j * ((Ring.choose (a j) k : ℤ) : K) * (a j:K)) -
          jet s a c k * a i := by
        rw [jet,sum_mul,← sum_sub_distrib]
        exact sum_congr rfl fun j _ => by unfold d; ring
      _ = 0 := by rw [hstep,hz k (by omega),zero_mul,sub_zero]

/-- k+1 is the critical order. The k-th jet cuts the original curve
transversally, even if the first derivative has a multiple zero. -/
theorem first_jet (hs : s.Nonempty) (ha : Set.InjOn a s) (hc : ∀ i ∈ s, c i ≠ 0)
    (hf : ∑ i ∈ s, c i = 0) (hr : ∑ i ∈ s, c i * (a i:K) = 0) :
    ∃ k : ℕ, 0 < k ∧ k+1 < s.card ∧ (∀ j ≤ k, jet s a c j = 0) ∧
      jet s a c (k+1) ≠ 0 ∧
      ∑ i ∈ s, c i * ((Ring.choose (a i) k : ℤ) : K) * (a i:K) ≠ 0 := by
  have h := exists_jet_lt hs ha hc
  have hh := Nat.find_spec h
  obtain ⟨j,hj,hj'⟩ := (show ∃ j : ℕ, j < s.card ∧ jet s a c j ≠ 0 ∧
        ∀ l < j, jet s a c l = 0 from
      ⟨Nat.find h,hh.1,hh.2,fun l hl => by
        by_contra he
        exact Nat.find_min h hl ⟨hl.trans hh.1,he⟩⟩)
  obtain ⟨hne,hzero⟩ := hj'
  cases j with
  | zero => exact (hne ((jet_zero _ _ _).trans hf)).elim
  | succ k =>
    have hp : 0 < k := by
      by_contra! hnp
      have : k = 0 := by omega
      subst k
      exact hne ((jet_one _ _ _).trans hr)
    refine ⟨k,hp,hj,fun j hj => hzero j (Nat.lt_succ_of_le hj),hne,?_⟩
    rw [jet_step s a c k,hzero k (Nat.lt_succ_self _),mul_zero,zero_add]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) hne

end Schinzel.Critical
