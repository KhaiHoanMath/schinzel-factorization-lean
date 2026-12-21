module

public import Schinzel.RelativeComparison
public import Schinzel.LineRamification
public import Schinzel.LineNorm
public import Schinzel.RootTower
public import Schinzel.ScalarCore

@[expose] public section

/-!
# The rational ramification input in all ranks

At a root of J over K choose an irreducible rational equation R
containing J. The field generated over ℚ by the root embeds into the
field it generates over K. No simplicity assumption on the norm is
necessary. Stability is used only after returning to J.
-/

namespace Schinzel
open NumberField LaurentPolynomial Real

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {J : Laurent K n}

/-- The root-discriminant lower bound for rational irreducible equations
on primitive directions. Stability over ℚ is not required here. -/
def RationalRamification (R : Laurent ℚ n) : Prop :=
  ∃ C : ℝ, 0 < C ∧ Outside (fun a => coordGcd a = 1 →
    ∀ (L : Type) [Field L] [NumberField L] (pb : PowerBasis ℚ L) (x : Lˣ),
      (x : L) = pb.gen → (∀ k : ℕ, 0 < k → x^k ≠ 1) →
      eval₂ (algebraMap ℚ L) x (spec a R) = 0 →
      log (radius a) - C * log (log (radius a)) ≤ log (rootDiscr L))

private theorem map_eval_rat {L E : Type*} [Field L] [NumberField L] [Field E] [NumberField E]
    (ι : L →+* E) {x : Lˣ} {y : Eˣ} (h : Units.map ι.toMonoidHom x = y)
    (P : LaurentPolynomial ℚ) :
    ι (eval₂ (algebraMap ℚ L) x P) = eval₂ (algebraMap ℚ E) y P := by
  induction P using LaurentPolynomial.induction_on' with
  | add P Q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | C_mul_T n a =>
    rw [eval₂_C_mul_T, eval₂_C_mul_T, map_mul, ← h, ← map_zpow]
    simp

private theorem ramification_over_extension {P : LaurentPolynomial ℚ} {u : ℝ}
    (h : ∀ (L : Type) [Field L] [NumberField L] (pb : PowerBasis ℚ L) (x : Lˣ),
      (x : L) = pb.gen → (∀ k : ℕ, 0 < k → x^k ≠ 1) →
      eval₂ (algebraMap ℚ L) x P = 0 → u ≤ log (rootDiscr L))
    {E : Type*} [Field E] [NumberField E] (x : Eˣ) (ht : ∀ k : ℕ, 0 < k → x^k ≠ 1)
    (hr : eval₂ (algebraMap ℚ E) x P = 0) : u ≤ log (rootDiscr E) := by
  let f := minpoly ℚ (x:E)
  have hi : Irreducible f := minpoly.irreducible (IsIntegral.of_finite ℚ _)
  let _ : Fact (Irreducible f) := ⟨hi⟩
  let _ : Module.Finite ℚ (AdjoinRoot f) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis hi.ne_zero).basis
  let _ : NumberField (AdjoinRoot f) := NumberField.of_module_finite ℚ _
  have hx : Polynomial.eval₂ (algebraMap ℚ E) (x:E) f = 0 := minpoly.aeval ℚ (x:E)
  let ι := AdjoinRoot.lift (algebraMap ℚ E) (x:E) hx
  let _ : Algebra (AdjoinRoot f) E := ι.toAlgebra
  have he : ι (AdjoinRoot.root f) = x := AdjoinRoot.lift_root hx
  have hn : AdjoinRoot.root f ≠ 0 :=
    fun e => x.ne_zero (by rw [← he, e, map_zero])
  let y := Units.mk0 (AdjoinRoot.root f) hn
  have hy : Units.map ι.toMonoidHom y = x := Units.ext he
  refine le_trans (h _ (AdjoinRoot.powerBasis hi.ne_zero) y rfl ?_ ?_)
    (log_rootDiscr_mono (AdjoinRoot f) E)
  · intro k hk e
    exact ht k hk (by rw [← hy, ← map_pow, e, map_one])
  · apply ι.injective
    rw [map_eval_rat ι hy, hr, map_zero]

theorem lineRamification_of_rational
    (h : ∀ R : Laurent ℚ n, Irreducible R → FullRank R → RationalRamification R)
    (hi : Irreducible J) (hr : FullRank J) : LineRamification J := by
  obtain ⟨R,hiR,hrR,hd⟩ := rational_equation hi hr
  obtain ⟨C,hC,hR⟩ := h R hiR hrR
  refine ⟨C,hC,hR.mono ?_⟩
  intro a ha hg _ E _ _ _ pb x _ ht hx
  have hdiv := map_dvd (spec a) hd
  rw [← map_spec_coeff] at hdiv
  have hy := eval₂_zero_of_dvd hdiv hx
  rw [eval₂_mapRingHom, ← IsScalarTower.algebraMap_eq] at hy
  exact ramification_over_extension (ha hg) x ht hy

theorem LineRamification.discriminants (hn : 2 ≤ n) (h : LineRamification J) (hj : J ≠ 0) :
    LineDiscriminants J :=
  h.discriminants_of_comparison hn hj fun pb => relative_root_discriminant_le pb

/-- Both plane assertions over an arbitrary number field follow from
the ramification estimate over that same field, on stable lines only. -/
theorem theoremA_plane_of_ramification
    (h : ∀ F : Laurent K 2, Irreducible F → FullRank F → LineRamification F) :
    TheoremA K 2 :=
  theoremA_plane_of_discriminants fun F hi hr =>
    ((h F hi hr).discriminants le_rfl hi.ne_zero).binary

/-- A single arithmetic statement over ℚ suffices for all number fields
in dimension two. -/
theorem theoremA_plane_of_rational_ramification
    (h : ∀ R : Laurent ℚ 2, Irreducible R → FullRank R → RationalRamification R) :
    TheoremA K 2 :=
  theoremA_plane_of_ramification fun _ => lineRamification_of_rational h

end Schinzel
