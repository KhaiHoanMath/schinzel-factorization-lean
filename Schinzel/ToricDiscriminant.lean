module

public import Schinzel.ToricWeights
public import Schinzel.ToricMonic
public import Mathlib.RingTheory.Radical.Basic

@[expose] public section

/-!
# The derivative resultant and the reduced branch divisor

For a monic equation the derivative resultant agrees with the
discriminant up to sign. We choose a reduced equation supported in
a controlled box by translating the product of the distinct factors.
-/

noncomputable section
namespace Schinzel.Toric

open Polynomial

variable {K : Type*} [Field K] {s D : ℕ}
    {p : Polynomial (Laurent K s)} {Δ : Laurent K s}

def branch (p : Polynomial (Laurent K s)) : Laurent K s :=
  p.resultant p.derivative p.natDegree p.derivative.natDegree

private theorem product_window {ι : Type*} (S : Finset ι) (f : ι → Laurent K s)
    (h : ∀ p ∈ S, f p ∈ window K s D) : (∏ p ∈ S, f p) ∈ window K s (S.card*D) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty,zero_mul]
    exact single_mem_window (v := (0:Vec s)) (by intro i; simp) 1
  | @insert p S hp ih =>
    rw [Finset.prod_insert hp, Finset.card_insert_of_notMem hp, Nat.succ_mul,Nat.add_comm]
    exact window_mul (h p (Finset.mem_insert_self ..))
      (ih fun q hq => h _ (Finset.mem_insert_of_mem hq))

private theorem determinant_window {m : ℕ} (M : Matrix (Fin m) (Fin m) (Laurent K s))
    (h : ∀ i j, M i j ∈ window K s D) : M.det ∈ window K s (m*D) := by
  rw [Matrix.det_apply']
  apply Submodule.sum_mem
  intro σ _
  rw [← zsmul_eq_mul, ← Int.cast_smul_eq_zsmul K]
  apply Submodule.smul_mem
  simpa using product_window Finset.univ (fun i => M (σ i) i) (fun _ _ => h _ _)

theorem branch_window (hd : p.natDegree ≤ D) (hw : ∀ i, p.coeff i ∈ window K s D) :
    branch p ∈ window K s (2*D*D) := by
  have hw' (i : ℕ) : p.derivative.coeff i ∈ window K s D := by
    rw [coeff_derivative,← Nat.cast_succ,mul_comm,← nsmul_eq_mul,← Nat.cast_smul_eq_nsmul K]
    exact Submodule.smul_mem _ _ (hw _)
  have hd' := natDegree_derivative_le p
  refine window_mono (Nat.mul_le_mul_right D (show p.natDegree+p.derivative.natDegree ≤ 2*D
    by omega)) (determinant_window _ ?_)
  intro i j
  induction j using Fin.addCases <;> simp only [sylvester,Matrix.of_apply,Fin.addCases_left,
    Fin.addCases_right] <;> split
  · exact hw' _
  · exact Submodule.zero_mem _
  · exact hw _
  · exact Submodule.zero_mem _

theorem branch_ne_zero [CharZero K]
    (hi : Irreducible (p.map (algebraMap _ (FractionRing (Laurent K s))))) :
    branch p ≠ 0 := by
  have hj := IsFractionRing.injective (Laurent K s) (FractionRing (Laurent K s))
  let _ := charZero_of_injective_algebraMap (algebraMap K (FractionRing (Laurent K s))).injective
  have h := resultant_ne_zero _ _ hi.separable
  rw [derivative_map,natDegree_map_eq_of_injective hj,natDegree_map_eq_of_injective hj,
    resultant_map_map] at h
  intro hz
  unfold branch at hz
  exact h (by rw [hz,map_zero])

def ReducedEquation (Δ A : Laurent K s) : Prop :=
  Squarefree A ∧ A ∣ Δ ∧ ∃ k : ℕ, Δ ∣ A^k

theorem reduced_window (hΔ : Δ ≠ 0) (hw : Δ ∈ window K s D) :
    ∃ A ∈ window K s (2*D), ReducedEquation Δ A := by
  let _ := laurent_ufd K s
  let _ : NormalizationMonoid (Laurent K s) := Classical.choice inferInstance
  let R := UniqueFactorizationMonoid.radical Δ
  have hd : R ∣ Δ := UniqueFactorizationMonoid.radical_dvd_self
  obtain ⟨A,ha,hA⟩ := exists_normal (ne_zero_of_dvd_ne_zero hΔ hd)
  have hdiv := hA.symm.dvd.trans hd
  obtain ⟨k,hk⟩ := UniqueFactorizationMonoid.exists_dvd_radical_self_pow hΔ
  exact ⟨A, ((width_of_window hw).of_dvd hΔ hdiv).window ha,
    hA.squarefree_iff.mp UniqueFactorizationMonoid.squarefree_radical, hdiv,
    k, hk.trans (pow_dvd_pow_of_dvd hA.dvd _)⟩

end Schinzel.Toric
