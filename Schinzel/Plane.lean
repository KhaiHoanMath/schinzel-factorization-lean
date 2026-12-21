module

public import Schinzel.PlaneElimination
public import Schinzel.Descent
public import Schinzel.PlaneRelations

@[expose] public section

/-! # Common zeros in the two-dimensional torus

Eliminate each coordinate separately. The pairs on the two resulting finite
root sets determine only finitely many directions of nontorsion points.
-/

noncomputable section
namespace Schinzel
open LaurentPolynomial Matrix
open scoped Matrix
variable {K : Type*} [Field K]

theorem eval₂_power {L : Type*} [Field L] (f : K →+* L) (x : Lˣ)
    (m : ℤ) (A : LaurentPolynomial K) :
    eval₂ f x (RankOne.power m A) = eval₂ f (x ^ m) A := by
  induction A using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ ha hb => rw [map_add, map_add, ha, hb, map_add]
  | single v c =>
    rw [single_eq_C_mul_T, map_mul, RankOne.power_C, RankOne.power_T, map_mul, map_mul,
      eval₂_C, eval₂_C, eval₂_T, eval₂_T, _root_.zpow_mul]

theorem plane_projection {F G f g : Laurent K 2} {A : LaurentPolynomial K}
    (he : f * F + g * G = extend (RankOne.collapse.symm A))
    {a : Vec 2} {x : (AlgebraicClosure K)ˣ}
    (hf : eval₂ (algebraMap K (AlgebraicClosure K)) x (spec a F) = 0)
    (hg : eval₂ (algebraMap K (AlgebraicClosure K)) x (spec a G) = 0) :
    eval₂ (algebraMap K (AlgebraicClosure K)) (x ^ a 1) A = 0 := by
  have h := congrArg (fun P => eval₂ (algebraMap K (AlgebraicClosure K)) x (spec a P)) he
  simp only [map_add, map_mul, hf, hg, mul_zero, add_zero, spec_extend,
    RankOne.spec_eq_power, RingEquiv.apply_symm_apply, eval₂_power] at h
  exact h.symm

private def τ : Mat 2 := !![0,1;1,0]

private theorem involution : τ * τ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [τ, Matrix.mul_apply, Fin.sum_univ_two]

private theorem swap_direction (a : Vec 2) : (τ *ᵥ a) 1 = a 0 := by
  simp [τ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The common-zero input is unconditional for two variables over any field. -/
theorem commonZeros_plane (K : Type*) [Field K] : CommonZeros K 2 := by
  intro F G hf hg hfg
  have hu : IsUnit τ.det := by
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    exact ⟨⟨τ, τ, involution, involution⟩, rfl⟩
  have hn : ¬Associated (pull τ F) (pull τ G) := by
    intro he
    apply hfg
    have h := he.map (pull τ)
    rwa [← pull_mul, ← pull_mul, involution, pull_one, pull_one] at h
  obtain ⟨B, hb, f, g, he⟩ := plane_elimination hf hg hfg
  obtain ⟨A, ha, p, q, he'⟩ := plane_elimination (F := pull τ F) (G := pull τ G)
    (hf.map (changeVariables τ hu)) (hg.map (changeVariables τ hu)) hn
  apply (plane_relations A B ha hb).mono
  intro a h x hx hy
  apply h x _ (plane_projection he hx hy)
  rw [← swap_direction a]
  apply plane_projection he'
  · rwa [spec_pull, mulVec_mulVec, involution, one_mulVec]
  · rwa [spec_pull, mulVec_mulVec, involution, one_mulVec]

/-- Both assertions of Theorem A in dimension two now require only the
geometric component description and the stable-line theorem. -/
theorem theoremA_plane_of_inputs [NumberField K]
    (hc : ∀ F : Laurent K 2, Irreducible F → NonTorsion F →
      FullRank F → ComponentDescription F)
    (hl : LineTheorem K 2) : TheoremA K 2 := by
  apply theoremA_of_inputs
  intro r hr hr'
  obtain rfl := Nat.le_antisymm hr' hr
  exact ⟨hc, commonZeros_plane K, hl⟩

end Schinzel
