module

public import Schinzel.ArchSupportGap

@[expose] public section

/-!
# Uniform parameters from a fixed Laurent support
-/

namespace Schinzel.Arch
open Real Finset NumberField LaurentPolynomial

variable {m : ℕ} {a : Vec m} {F : Laurent ℚ m} {C H D B : ℝ}
variable {L : Type*} [Field L] [NumberField L] {x : Lˣ}

noncomputable def lineSize (F : Laurent ℚ m) : ℝ :=
  (m:ℝ) * (↑(F.coeff.support.sup radius):ℝ)

theorem lineSize_nonneg (F : Laurent ℚ m) : 0 ≤ lineSize F := by
  unfold lineSize
  positivity

theorem exponent_bound (a : Vec m) (i : Vec m) (hi : i ∈ F.coeff.support) :
    ((line a i).natAbs:ℝ) ≤ lineSize F * radius a := by
  have h := (dotProduct_bound (inBox_radius i) (inBox_radius a)).trans
    (Nat.mul_le_mul_left m (Nat.mul_le_mul_right (radius a) (le_sup (f := radius) hi)))
  rw [lineSize,mul_assoc]
  exact_mod_cast h

theorem exponent_norm (a i : Vec m) :
    ‖(line a i:ℂ)‖ = ((line a i).natAbs:ℝ) := by
  rw [Complex.norm_intCast,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

theorem direction_of_size (ha : Generic (collisionSet F) a) (hs : F.coeff.support.Nonempty)
    (hN : 1 ≤ (radius a:ℝ)) (hC : lineSize F ≤ C) (hH : 1 ≤ H)
    (hscale : lineSize F * radius a ≤ exp H) :
    Direction F.coeff.support (line a) (coefficients F) (radius a) C H := by
  refine ⟨hN,(lineSize_nonneg _).trans hC,hH,support_separated F ha,?_,?_,?_⟩
  · obtain ⟨i,hi⟩ := hs
    exact ⟨i,hi,(map_ne_zero _).mpr (Finsupp.mem_support_iff.mp hi)⟩
  · intro i hi
    rw [freq,norm_div,exponent_norm,Complex.ofReal_natCast,Complex.norm_natCast]
    exact (div_le_iff₀ (zero_lt_one.trans_le hN)).mpr
      ((exponent_bound a i hi).trans (mul_le_mul_of_nonneg_right hC (by positivity)))
  · intro i hi
    rw [exponent_norm]
    exact (exponent_bound a i hi).trans hscale

noncomputable def monomial (F : Laurent ℚ m) (a : Vec m) (x : Lˣ) (i : Vec m) : L :=
  algebraMap ℚ L (F.coeff i) * (x:L) ^ line a i

noncomputable def massCost (F : Laurent ℚ m) (D : ℝ) : ℝ :=
  ∑ i ∈ F.coeff.support, (rationalCost (F.coeff i) + lineSize F * D)

theorem monomial_height (h : RamHeight.Regular F a x D) :
    ∑ i ∈ F.coeff.support, pointHeight (monomial F a x i) ≤ massCost F D := by
  refine sum_le_sum fun i hi => ?_
  rw [monomial]
  refine (height_mul _ _).trans (add_le_add (height_rational _ _) ?_)
  rw [height_zpow]
  refine (mul_le_mul_of_nonneg_right (exponent_bound a i hi) (pointHeight_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h.height (lineSize_nonneg _)

theorem prepare_uniform (hf : F ≠ 0) (hr : FullRank F) (hC : lineSize F ≤ C) (D : ℝ) :
    ∃ W : ℝ, 1 ≤ W ∧ massCost F D ≤ W ∧
      ∀ (a : Vec m) (B H : ℝ), Generic (collisionSet F) a → 1 ≤ (radius a:ℝ) →
        W ≤ B → 1 ≤ H → lineSize F * radius a ≤ exp H →
          ∃ u, Prepared F.coeff.support u (line a) (coefficients F) (radius a) C H B := by
  have hs : F.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h
    apply hf
    ext i
    rw [h,AddMonoidAlgebra.coeff_zero]
  obtain ⟨g,hg,hgap⟩ := full_rank_gap hr hs
  let t := F.coeff.support.card
  let K := 1+2*(1+C)/g
  have hc := (lineSize_nonneg _).trans hC
  have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  have hgK : 2*(1+C) ≤ g*K := by
    unfold K
    rw [mul_add g,mul_div_cancel₀ _ hg.ne']
    linarith
  let M := (t:ℝ) * (1+C)^2 * exp (2*C)
  let P := K^(t-1) * (t.factorial:ℝ)
  let W := max (max 1 (massCost F D)) (max M P)
  refine ⟨W,(le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _),?_⟩
  intro a B H ha hN hW hH hscale
  have he : W ≤ exp B := hW.trans (by linarith [add_one_le_exp B])
  obtain ⟨u,hu,hu',hcut⟩ := hgap a hN
  refine ⟨u,direction_of_size ha hs hN hC hH hscale,hu,hu',?_,?_,g,K,hg,hK,hgK,hcut,?_⟩
  · exact le_trans ((le_max_left _ _).trans (le_max_left _ _)) hW
  · exact le_trans ((le_max_left _ _).trans (le_max_right _ _)) he
  · exact le_trans ((le_max_right _ _).trans (le_max_right _ _)) he

end Schinzel.Arch
