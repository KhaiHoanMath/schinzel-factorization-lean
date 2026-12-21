module

public import Schinzel.EmbeddingProduct
public import Schinzel.NormPolynomial
public import Schinzel.SparseNorm
public import Schinzel.Isogeny
public import Schinzel.NormPowerRoot
public import Schinzel.FrobeniusPower

@[expose] public section

/-!
# Uniform prime bound for a full-rank equation

Use an integral polynomial Q representing the specialized absolute norm.
For a power root z of the irreducible core we have Q(z^p) = 0 but Q(z) ≠ 0.
The congruence of characteristic polynomials modulo p makes Q(z)^[K:ℚ]/p
integral. The norm estimate bounds p independently of the line.
-/

noncomputable section
namespace Schinzel
open Polynomial NumberField
variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {J : Laurent K n}

/-- Uniformity on all lines with irreducible core. No stability or
primitivity assumption and no restriction on the endpoint ratio. -/
theorem uniform_core_prime_bound (hn : 2 ≤ n) (hj : Irreducible J) (hr : FullRank J) :
    ∃ M : ℕ, 4 ≤ M ∧ Outside (fun a => ∀ f : K[X], Irreducible f → f.coeff 0 ≠ 0 →
      Associated (core (spec a J)) f.toLaurent → RootBound f M) := by
  obtain ⟨B, C, hb, _, hQ⟩ := normPolynomial_bound J
  obtain ⟨D, hd⟩ := hr.radius_le_root_degree hn hj
  obtain ⟨N, hN⟩ := integral_cutoff J
  let H := max B (∏ v : K →+* ℂ, measureBound J v)
  obtain ⟨R, hR⟩ := exists_nat_gt ((H * H ^ (C * D)) ^ Module.finrank ℚ K)
  have hgen : Outside (fun a => Generic (collisionSet J) a) := ⟨_, fun _ h => h⟩
  refine ⟨max 4 (max N R), le_max_left _ _, (hd.and hgen).mono ?_⟩
  rintro a ⟨hw, ha⟩ f hf h0 he p hp z hz
  by_cases hle : p ≤ N
  · exact hle.trans ((le_max_left _ _).trans (le_max_right _ _))
  let _ : Fact (Irreducible f) := ⟨hf⟩
  let _ : Module.Finite K (AdjoinRoot f) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis hf.ne_zero).basis
  let _ : NumberField (AdjoinRoot f) := NumberField.of_module_finite K _
  have hs := spec_ne_zero hj.ne_zero ha
  obtain ⟨Q, _, hm, hdeg, hq⟩ := hQ a hs
  have hdf := he.symm.dvd.trans (isCore_core hs).dvd
  have hi := hN hs h0 hdf (lt_of_not_ge hle) hz
  have hinj := core_power_injective hs h0 he hz
  obtain ⟨heq, hne⟩ := norm_power_root hq hs h0 he hp.one_lt hz hinj
  have hdiv := integral_eval_div_prime hi hp hz Q heq
  have hW : Q.natDegree ≤ C * D * Module.finrank ℚ (AdjoinRoot f) := by
    rw [Nat.mul_assoc]
    exact hdeg.trans (Nat.mul_le_mul_left C (hw f he))
  have hB : B ≤ H := le_max_left _ _
  have hM := (product_root_bound hj.ne_zero ha h0 hdf hp hz).trans (le_max_right B _)
  have h := sparse_norm_bound hp.pos hne hdiv (hm.trans hB) (hb.trans hB) hW hM
  have hpr : p < R := Nat.cast_lt.mp (h.trans_lt hR)
  exact hpr.le.trans ((le_max_right _ _).trans (le_max_right _ _))

theorem uniform_root_bound (hn : 2 ≤ n) (hj : Irreducible J) (hr : FullRank J) :
    UniformRootBound J := by
  obtain ⟨N, hN, h⟩ := uniform_core_prime_bound hn hj hr
  exact ⟨N, hN, h.mono fun _ ha _ _ => ha⟩

theorem lineTheorem_iff_primitive (hn : 2 ≤ n) :
    LineTheorem K n ↔ PrimitiveLines K n := by
  rw [lineTheorem_iff_uniform hn]
  exact and_iff_left (fun _ hj hr => uniform_root_bound hn hj hr)

theorem theoremA_of_primitive (h : ∀ r : ℕ, 2 ≤ r → r ≤ n → PrimitiveLines K r) :
    TheoremA K n :=
  theoremA_of_lines_only fun r hr hle => (lineTheorem_iff_primitive hr).mpr (h r hr hle)

theorem theoremA_all_iff_primitive :
    (∀ n : ℕ, TheoremA K n) ↔ (∀ n : ℕ, 2 ≤ n → PrimitiveLines K n) := by
  rw [theoremA_all_iff_lines]
  exact forall_congr' fun _ => forall_congr' fun hn => lineTheorem_iff_primitive hn

theorem theoremA_plane_iff_primitive : TheoremA K 2 ↔ PrimitiveLines K 2 :=
  ⟨fun h => (lineTheorem_iff_primitive le_rfl).mp (h.line le_rfl),
    fun h => theoremA_plane_of_line ((lineTheorem_iff_primitive le_rfl).mpr h)⟩

end Schinzel
