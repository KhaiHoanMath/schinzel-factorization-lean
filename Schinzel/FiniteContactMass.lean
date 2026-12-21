module

public import Schinzel.FiniteContactHeights

@[expose] public section

/-!
# A uniform finite-place budget

For a regular root all terms except the short derivative have bounded
absolute height independently of the direction. The projected gcd is
bounded by the last Smith invariant of the fixed vertex lattice.
-/

noncomputable section
namespace Schinzel.FiniteContact
open NumberField Finset Real Module

variable {n : ℕ} {K : Type*} [Field K] [NumberField K] {a : Vec n} {F : Laurent ℚ n}
  {x : Kˣ} {D B : ℝ} {e : Vec n → ℤ}

private theorem nat_height (K : Type*) [Field K] [NumberField K] {m : ℕ} (hm : 0 < m) :
    pointHeight (m:K) = log (m:ℝ) := by
  rw [← Int.cast_natCast,Arch.height_int]
  simp only [Int.norm_natCast, Real.posLog_def,Pi.sup_apply,Pi.zero_apply]
  exact max_eq_right (log_nonneg (by exact_mod_cast hm))

/-- All fixed costs for the root field, divided by its degree. -/
def fixedCost (F : Laurent ℚ n) (D : ℝ) : ℝ :=
  let s := F.coeff.support
  log (Smith.lastInvariant (Smith.vertexLattice s)) + log s.card.factorial +
    (∑ I ∈ s.powerset, (log I.card + Arch.massCost F D)) +
    (s.card * (Arch.lineSize F * D) + (log s.card + Arch.massCost F D))

private theorem powers_height (h : RamHeight.Regular F a x D) :
    ∑ i ∈ F.coeff.support, pointHeight (((x:K) ^ line a i)⁻¹) ≤
      F.coeff.support.card * (Arch.lineSize F * D) := by
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i hi => ?_
  rw [show pointHeight (((x:K) ^ line a i)⁻¹) = pointHeight ((x:K)^line a i) from
    by simp [pointHeight,Height.logHeight₁_inv],Arch.height_zpow]
  refine (mul_le_mul_of_nonneg_right (Arch.exponent_bound a i hi)
    (pointHeight_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h.height (Arch.lineSize_nonneg _)

theorem mass_bound (h : RamHeight.Regular F a x D) (hr : FullRank F) (ha : coordGcd a = 1)
    (he : ∀ i ∈ F.coeff.support, log⁺ ‖e i‖ ≤ B) :
    rootMass F.coeff.support (line a) e (coefficients K F) (x:K)
      (projectedGcd F.coeff.support a) ≤ fixedCost F D + F.coeff.support.card * B := by
  have hmass : ∑ i ∈ F.coeff.support,
      pointHeight (values (line a) (coefficients K F) (x:K) i) ≤ Arch.massCost F D :=
    Arch.monomial_height h
  obtain ⟨hq,hd⟩ := hr.projectedGcd_bound ha
  have hq' := Nat.le_of_dvd (Smith.lastInvariant_pos (Smith.vertexLattice_rank hr)) hd
  unfold rootMass fixedCost
  dsimp only
  rw [nat_height K hq,nat_height K (Nat.factorial_pos _),add_assoc,add_assoc,add_assoc]
  have hg := Real.log_le_log (Nat.cast_pos (α := ℝ) |>.mpr hq) (Nat.cast_le.mpr hq')
  have hsub : ∑ I ∈ F.coeff.support.powerset, pointHeight
      (∑ i ∈ I, values (line a) (coefficients K F) (x:K) i) ≤
      ∑ I ∈ F.coeff.support.powerset, (log I.card + Arch.massCost F D) := by
    refine sum_le_sum fun I hi => (Arch.height_sum I _).trans (add_le_add_right ?_ _)
    exact (sum_le_sum_of_subset_of_nonneg (mem_powerset.mp hi)
      (fun _ _ _ => pointHeight_nonneg _)).trans hmass
  have hder : pointHeight (slope F.coeff.support e (values (line a) (coefficients K F) (x:K))) ≤
      log F.coeff.support.card + Arch.massCost F D + F.coeff.support.card * B :=
    (Arch.height_sum_weighted _ he).trans (add_le_add_left (add_le_add_right hmass _) _)
  linarith only [hg,hsub,hder,powers_height h]

theorem sum_rootCost_regular (S : Finset (FinitePlace K))
    (h : RamHeight.Regular F a x D) (hr : FullRank F) (ha : coordGcd a = 1)
    (he : ∀ i ∈ F.coeff.support, log⁺ ‖e i‖ ≤ B) :
    ∑ w ∈ S, rootCost w.val F.coeff.support (line a) e (coefficients K F) (x:K)
      (projectedGcd F.coeff.support a) ≤
        (finrank ℚ K:ℝ) * (fixedCost F D + F.coeff.support.card * B) :=
  (sum_rootCost S _ _ _ _ _ _).trans (mul_le_mul_of_nonneg_left (mass_bound h hr ha he)
    (Nat.cast_nonneg _))

end Schinzel.FiniteContact
