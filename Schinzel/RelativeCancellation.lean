module

public import Schinzel.RelativeNorm
public import Schinzel.RelativeContent
public import Schinzel.RelativeAssociated
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic

@[expose] public section

/-!
# Cancellation of the coefficient ideal

Suppose a real number is the logarithm of a positive rational, and
the denominator may be chosen coprime to any prescribed integer.
Then that rational is an integer. This observation lets us compare
discriminants without a principal content ideal.
-/

namespace Schinzel
open Real NumberField Polynomial

theorem log_integer_of_coprime_denominators {x : ℝ}
    (h : ∀ n : ℕ, n ≠ 0 → ∃ a b : ℕ, a ≠ 0 ∧ b ≠ 0 ∧ b.Coprime n ∧
      x = log a - log b) :
    ∃ m : ℕ, m ≠ 0 ∧ x = log m := by
  obtain ⟨a,b,ha,hb,_,he⟩ := h 1 one_ne_zero
  obtain ⟨c,d,hc,hd,hcop,he'⟩ := h b hb
  have heq : (a:ℝ) * d = c * (b:ℝ) := by
    apply log_injOn_pos (by rw [Set.mem_Ioi]; positivity) (by rw [Set.mem_Ioi]; positivity)
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
    linarith only [he,he']
  have hab : b ∣ a := hcop.symm.dvd_of_dvd_mul_right
    (show b ∣ a * d by rw [show a * d = c * b by exact_mod_cast heq]; exact dvd_mul_left b c)
  obtain ⟨m, rfl⟩ := hab
  have hm := right_ne_zero_of_mul ha
  refine ⟨m, hm, ?_⟩
  rw [he, Nat.cast_mul, log_mul (by positivity) (by positivity)]
  ring

theorem relative_content_index {K E : Type*} [Field K] [Field E]
    [NumberField K] [NumberField E] {P : (𝓞 K)[X]} {m : ℤ}
    (hp : P ≠ 0) (hi : Irreducible (P.map (algebraMap (𝓞 K) K)))
    (he : ((NumberField.discr K : ℚ) ^ (P.map (algebraMap (𝓞 K) K)).natDegree) *
      Algebra.norm ℚ (P.map (algebraMap (𝓞 K) K)).discr =
        (m:ℚ)^2 * (NumberField.discr E : ℚ)) :
    m ≠ 0 ∧
    let H := P.map (algebraMap (𝓞 K) K)
    let c := (Ideal.span (Set.range P.coeff)).absNorm
    (Module.finrank ℚ K : ℝ) * discriminantHeight H +
      H.natDegree * log |(NumberField.discr K : ℝ)| - log |(NumberField.discr E : ℝ)| =
      2 * (log m.natAbs - log ((c ^ (H.natDegree - 1) : ℕ) : ℝ)) := by
  let H := P.map (algebraMap (𝓞 K) K)
  have hK := NumberField.discr_ne_zero K
  have hE := NumberField.discr_ne_zero E
  have hD : H.discr ≠ 0 := irreducible_discr_ne_zero hi
  have hN : Algebra.norm ℚ H.discr ≠ 0 := mt Algebra.norm_eq_zero_iff.mp hD
  have hm : m ≠ 0 := by
    intro h
    have := mul_ne_zero (pow_ne_zero H.natDegree (Int.cast_ne_zero (α := ℚ) |>.mpr hK)) hN
    exact this (by rw [show H = _ from rfl, he, h]; norm_num)
  refine ⟨hm, ?_⟩
  have hs := congrArg (fun y : ℚ => log |(y : ℝ)|) he
  simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, abs_mul, abs_pow] at hs
  change log (|(NumberField.discr K : ℝ)| ^ H.natDegree *
      |(Algebra.norm ℚ H.discr : ℝ)|) = _ at hs
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, Nat.cast_ofNat] at hs
  dsimp only
  rw [discriminantHeight_norm hi.ne_zero hD, gauss_content hp, Nat.cast_pow, log_pow,
    Nat.cast_mul, Nat.cast_ofNat, show (m.natAbs : ℝ) = |(m:ℝ)| by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]]
  change (log |(Algebra.norm ℚ H.discr : ℝ)| + _) + H.natDegree * _ - _ = _
  linarith only [hs]

end Schinzel
