module

public import Schinzel.RelativeCancellation
public import Schinzel.RelativeCoprime
public import Schinzel.RelativeBounded
public import Schinzel.RelativeIndex

@[expose] public section

/-!
# The relative discriminant comparison over any number field

Take two integral multiples of the equation with coprime content
norms. For each multiple, the truncations give an integral family.
The absolute index divided by the (d-1)-st power of the content norm
is the same positive rational number in both computations. It is
therefore an integer. This avoids local bases and a freeness
hypothesis on the relative ring of integers.
-/

namespace Schinzel
open Polynomial NumberField Real

variable {K E : Type*} [Field K] [Field E] [NumberField K] [NumberField E]
    [Algebra K E] {H : K[X]}

private theorem coeff_norm_ne_zero {P : (𝓞 K)[X]} (hp : P ≠ 0) :
    (Ideal.span (Set.range P.coeff)).absNorm ≠ 0 := by
  rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_eq_bot]
  intro h
  exact leadingCoeff_ne_zero.mpr hp (h _ ⟨P.natDegree,rfl⟩)

/-- The exact logarithmic index identity, including nonprincipal content. -/
theorem relative_log_index (pb : PowerBasis K E) (hx : pb.gen ≠ 0)
    (hi : Irreducible H) (hr : aeval pb.gen H = 0) :
    ∃ m : ℕ, m ≠ 0 ∧
      (Module.finrank ℚ K : ℝ) * discriminantHeight H +
        H.natDegree * log |(NumberField.discr K : ℝ)| - log |(NumberField.discr E : ℝ)| =
        2 * log m := by
  suffices ∃ m : ℕ, m ≠ 0 ∧
      ((Module.finrank ℚ K : ℝ) * discriminantHeight H +
        H.natDegree * log |(NumberField.discr K : ℝ)| - log |(NumberField.discr E : ℝ)|) / 2 =
        log m by
    obtain ⟨m, hm, he⟩ := this
    exact ⟨m, hm, by linarith only [he]⟩
  apply log_integer_of_coprime_denominators
  intro n hn
  obtain ⟨P,hp,ha,hc⟩ := coprime_content hi.ne_zero n hn
  let F := P.map (algebraMap (𝓞 K) K)
  have hi' : Irreducible F := ha.irreducible hi
  have hd : H.natDegree = F.natDegree :=
    le_antisymm (natDegree_le_of_dvd ha.dvd hi'.ne_zero) (natDegree_le_of_dvd ha.symm.dvd hi.ne_zero)
  have hr' : aeval pb.gen F = 0 := by
    obtain ⟨g, hg⟩ := ha.dvd
    unfold F
    rw [hg, map_mul, hr, zero_mul]
  obtain ⟨m, hm⟩ := relative_index pb hx hi' hr'
  obtain ⟨hne, he⟩ := relative_content_index hp hi' hm
  refine ⟨m.natAbs, (Ideal.span (Set.range P.coeff)).absNorm ^ (F.natDegree - 1),
    Int.natAbs_ne_zero.mpr hne, pow_ne_zero _ (coeff_norm_ne_zero hp),
    (coprime_absNorm hc).pow_left _, ?_⟩
  rw [discriminantHeight_associated ha hi.natDegree_pos, hd]
  exact (div_eq_iff (by norm_num : (2:ℝ) ≠ 0)).mpr (he.trans (mul_comm _ _))

private theorem log_root_norm (L : Type*) [Field L] [NumberField L] :
    (Module.finrank ℚ L : ℝ) * log (rootDiscr L) = log |(NumberField.discr L : ℝ)| := by
  rw [rootDiscr_def, log_rpow (by simpa using discr_ne_zero L),
    Int.cast_abs, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast
      (Module.finrank_pos : 0 < Module.finrank ℚ L).ne'), one_mul]

/-- Section 4.1, in terms of the absolute root discriminants in the tower. -/
theorem relative_root_discriminant_le (pb : PowerBasis K E) (hx : pb.gen ≠ 0)
    (hi : Irreducible H) (hr : aeval pb.gen H = 0) :
    H.natDegree * (log (rootDiscr E) - log (rootDiscr K)) ≤ discriminantHeight H := by
  let _ : Module.Finite K E := Module.Finite.of_restrictScalars_finite ℚ K E
  have ha := (minpoly.irreducible pb.isIntegral_gen).associated_of_dvd hi
    (minpoly.dvd K pb.gen hr)
  have hd : H.natDegree = Module.finrank K E :=
    (le_antisymm (natDegree_le_of_dvd ha.symm.dvd (minpoly.ne_zero pb.isIntegral_gen))
      (natDegree_le_of_dvd ha.dvd hi.ne_zero)).trans (pb.natDegree_minpoly.trans pb.finrank.symm)
  obtain ⟨m, hm, he⟩ := relative_log_index pb hx hi hr
  rw [← log_root_norm K, ← log_root_norm E, ← Module.finrank_mul_finrank ℚ K E, ← hd,
    Nat.cast_mul] at he
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Module.finrank ℚ K from
    Nat.cast_pos.mpr Module.finrank_pos)
  linarith only [he, log_nonneg (show (1:ℝ) ≤ m by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm)]

end Schinzel
