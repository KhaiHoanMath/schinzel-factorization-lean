module

public import Schinzel.ArchMark
public import Schinzel.RamHeightJet

@[expose] public section

/-!
# Compatibility of the two local parameters

At the first nonzero order, the Taylor coefficients in ζ and in
exp ζ − 1 are equal. The proof uses the triangular recurrence for
binomial jets, including at negative integral exponents.
-/

namespace Schinzel.Arch
open Finset FiniteJet

variable {ι : Type*} {s : Finset ι} {n : ι → ℤ} {c : ι → ℂ}
variable {R : Mark ι} {j : ℕ}

theorem moment_of_jet (h : ∀ k < j, jet s n c k = 0) :
    moment s (fun i => (n i:ℂ)) c j = (j.factorial:ℂ) * jet s n c j := by
  induction j generalizing c with
  | zero => simp [jet_zero]
  | succ j ih =>
    let d (i : ι) := c i * n i
    have hd (k : ℕ) : jet s n d k =
        (k:ℂ) * jet s n c k + ((k+1:ℕ):ℂ) * jet s n c (k+1) := by
      rw [← Critical.jet_step]
      exact sum_congr rfl fun i _ => by unfold d; ring
    have hlow : ∀ k < j, jet s n d k = 0 := by
      intro k hk
      rw [hd,h _ (by omega),h _ (by omega),mul_zero,mul_zero,add_zero]
    have he : moment s (fun i => (n i:ℂ)) c (j+1) =
        moment s (fun i => (n i:ℂ)) d j := by
      exact sum_congr rfl fun i _ => by unfold d; rw [pow_succ]; ring
    rw [he,ih hlow,hd,h j (Nat.lt_succ_self _),mul_zero,zero_add,
      Nat.factorial_succ,Nat.cast_mul]
    ring

theorem taylor_of_jet (h : ∀ k < j, jet s n c k = 0) :
    taylor (exponentialSum s (fun i => (n i:ℂ)) c) j = jet s n c j := by
  rw [taylor,exponentialSum_moment,moment_of_jet h,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]

theorem Mark.leading_jet (hS : R.S = 1)
    (hz : ∀ k < j, jet s n (R.coeff n c) k = 0)
    (hn : jet s n (R.coeff n c) j ≠ 0) :
    R.order s n c = j ∧
      taylor (R.series s n c) (R.order s n c) = jet s n (R.coeff n c) j := by
  have he : R.coeff n c = terms n c R.T := by
    funext i
    simp [Mark.coeff,hS]
  have ht (k : ℕ) (hk : k ≤ j) :
      taylor (R.series s n c) k = jet s n (R.coeff n c) k := by
    rw [series,← he,taylor_of_jet (fun l hl => hz l (hl.trans_le hk))]
  let U := {k : ℕ | taylor (R.series s n c) k ≠ 0}
  have hm : j ∈ U := (ht j le_rfl).trans_ne hn
  have ho : R.order s n c = j := by
    refine le_antisymm (Nat.sInf_le hm) (le_of_not_gt (fun h => ?_))
    exact (show taylor (R.series s n c) (R.order s n c) ≠ 0 from Nat.sInf_mem
      (show U.Nonempty from ⟨j,hm⟩)) ((ht _ h.le).trans (hz _ h))
  exact ⟨ho,by rw [ho,ht _ le_rfl]⟩

end Schinzel.Arch
