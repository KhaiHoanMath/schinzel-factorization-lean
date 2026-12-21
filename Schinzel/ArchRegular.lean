module

public import Schinzel.ArchSpecialization

@[expose] public section

/-!
# The estimates at a regular algebraic root
-/

namespace Schinzel.Arch
open Real NumberField Module LaurentPolynomial Finset

variable {m : ℕ} {a b : Vec m} {F : Laurent ℚ m} {C H D B : ℝ}
variable {L : Type*} [Field L] [NumberField L] {x : Lˣ}
variable {V : Finset (Mark (Vec m))} {u : Finset (Vec m)}

theorem prepared_regular (hf : F ≠ 0) (hfull : FullRank F)
    (h : Prepared F.coeff.support u (line a) (coefficients F) (radius a) C H B)
    (hb : line b ≠ 0)
    (fr : Frame F.coeff.support (line a) (line b) (coefficients F) (radius a) C H B V)
    (hz : eval₂ (algebraMap ℚ L) x (spec a F) = 0) (hr : RamHeight.Regular F a x D)
    (hB : massCost F D ≤ B) :
    ∃ A : (L →+* ℂ) → ℝ,
      (∑ σ, A σ) ≤ (11+2*F.coeff.support.card)*B*(finrank ℚ L:ℝ) ∧
      ∀ σ, RootData F.coeff.support (line a) (coefficients F) (radius a) C H (A σ) (σ x) V := by
  let v := monomial F a x
  have he := hr.rigid.euler_ne_zero hf hfull hb
  rw [FiniteContact.eval_euler] at he
  refine ⟨budget F.coeff.support u v (line b) B,
    sum_budget h.block.1 h.nonempty fr.short h.log_card_le ((monomial_height hr).trans hB),
    fun σ => ?_⟩
  refine h.root fr σ ((map_ne_zero σ).mpr x.ne_zero) (root_eval hz σ) ?_
    (fun i => ?_) (hr.minimal.2.2 u h.block h.nonempty) he
  · rw [normalized_eval]
    exact div_ne_zero ((map_ne_zero σ).mpr hr.simple)
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.cast_pos (α := ℝ) |>.mp
        (zero_lt_one.trans_le h.dir.scale))))
  · have hσ (r : ℚ) : σ (algebraMap ℚ L r) = algebraMap ℚ ℂ r := σ.toRatAlgHom.commutes r
    simp only [v,monomial,map_mul,map_zpow₀,terms,coefficients,hσ]

noncomputable def localConstant (t : ℕ) : ℝ :=
  (160+1200*(t:ℝ)^2)*(11+2*t)+39*t

theorem sum_allowance {κ : Type*} [Fintype κ] {A : κ → ℝ} {t : ℕ} {d : ℕ}
    (hcard : Fintype.card κ = d) (hB : 1 ≤ B) (hD : D ≤ 10*B)
    (hs : (∑ i, A i) ≤ (11+2*t)*B*(d:ℝ)) :
    ∑ i, allowance t (A i) D ≤ localConstant t * B * d := by
  have hlog : log 4 ≤ 3 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  have he (i : κ) : allowance t (A i) D =
      (160+1200*(t:ℝ)^2)*A i + 3*t*(D+log 4) := by unfold allowance; ring
  simp only [he,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,hcard]
  unfold localConstant
  linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ 160+1200*(t:ℝ)^2 by positivity),
    mul_le_mul_of_nonneg_left (show D + log 4 ≤ 13*B by linarith)
      (show 0 ≤ (d:ℝ)*t by positivity)]

end Schinzel.Arch
