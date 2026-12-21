module

public import Schinzel.BinomialClusters
public import Schinzel.GeometricOrbit
public import Schinzel.OrbitRank
public import Schinzel.NormRank

@[expose] public section

/-!
# A nonzero cluster over an extension field

Every geometric component of an irreducible equation has the same
affine rank as the original equation. No binomial can therefore divide
the equation after extension of scalars in dimension at least two.
This rules out simultaneous cancellation on all cosets of a cyclic
exponent lattice, even at points outside the coefficient field.
-/

noncomputable section
namespace Schinzel
open AddMonoidAlgebra
open scoped Classical

variable {K : Type*} [Field K] {n : ℕ} {F : Laurent K n}

/-- Every nonunit divisor after extension to the algebraic closure
contains a full-rank geometric component. -/
theorem fullRank_geometric_divisor [CharZero K] (hi : Irreducible F) (hr : FullRank F)
    {B : Laurent (AlgebraicClosure K) n} (hu : ¬ IsUnit B) (hd : B ∣ geometric F) :
    FullRank B := by
  let _ := laurent_ufd (AlgebraicClosure K) n
  have hb := ne_zero_of_dvd_ne_zero ((geometric_eq_zero_iff F).not.mpr hi.ne_zero) hd
  obtain ⟨P, hp, hpb⟩ := WfDvdMonoid.exists_irreducible_factor hu hb
  obtain ⟨s, _, ha, hir, _, ht, _⟩ := geometric_orbit hi
  obtain ⟨G, hG, hpg⟩ :=
    (hp.prime.dvd_finsetProd_iff _).mp (hpb.trans (hd.trans ha.dvd))
  have hg := fullRank_geometric_factor hr ha hG (ht G hG)
  have he := hp.associated_of_dvd (hir G hG).1 hpg
  exact hg.of_dvd (he.symm.dvd.trans hpb) hb

/-- The character along u cannot be constant on a geometric component. -/
theorem no_geometric_binomial [CharZero K] (hn : 2 ≤ n) (hi : Irreducible F)
    (hr : FullRank F) {u : Vec n} (hu : u ≠ 0) {c : AlgebraicClosure K} (hc : c ≠ 0) :
    ¬single u (1 : AlgebraicClosure K) - single 0 c ∣ geometric F := by
  let B : Laurent (AlgebraicClosure K) n := single u 1 - single 0 c
  have hnu : ¬IsUnit B := by
    intro h
    obtain ⟨v, r, hr', he⟩ := unit_single h
    have h₁ : u ∈ B.coeff.support := by
      simp [B, Finsupp.mem_support_iff, coeff_sub, coeff_single, Ne.symm hu]
    have h₂ : 0 ∈ B.coeff.support := by
      simp [B, Finsupp.mem_support_iff, coeff_sub, coeff_single, hu, hc]
    rw [he, coeff_single, Finsupp.support_single _ hr', Finset.mem_singleton] at h₁ h₂
    exact hu (h₁.trans h₂.symm)
  intro hd
  apply OnLine.not_full (F := B) _ hn (fullRank_geometric_divisor hi hr hnu hd)
  refine ⟨0, u, fun w hw => ?_⟩
  by_cases h₁ : u = w
  · exact ⟨1, by rw [one_smul, zero_add, h₁]⟩
  by_cases h₂ : 0 = w
  · exact ⟨0, by rw [zero_smul, add_zero, h₂]⟩
  apply (Finsupp.mem_support_iff.mp hw).elim
  simp [B, coeff_sub, coeff_single, h₁, h₂]

/-- At least one coset of every nonzero cyclic exponent lattice has a
nonvanishing contribution to the specialization at z. -/
theorem no_root_clusters {K E : Type*} [Field K] [NumberField K] [Field E]
    [Algebra K E] [NumberField E] {n : ℕ} {F : Laurent K n}
    (hn : 2 ≤ n) (hi : Irreducible F) (hr : FullRank F)
    (a u : Vec n) (hu : u ≠ 0) (z : Eˣ) :
    ¬ ∀ v ∈ F.coeff.support, (∑ w ∈ F.coeff.support with ∃ k : ℤ, w - v = k • u,
      algebraMap K E (F.coeff w) * (z : E) ^ line a w) = 0 := by
  let _ : Module.Finite K E := Module.Finite.of_restrictScalars_finite ℚ K E
  let φ : E →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let y := Units.mk0 (φ z) ((map_ne_zero_iff _ φ.injective).mpr z.ne_zero)
  intro h
  apply no_geometric_binomial hn hi hr hu (zpow_ne_zero (line a u) y.ne_zero)
  apply binomial_dvd_of_clusters
  rw [support_geometric]
  intro v hv
  have he := congrArg φ (h v hv)
  simp only [map_sum, map_mul, map_zpow₀, φ.commutes, map_zero] at he
  simpa only [geometric_coeff, y, Units.val_mk0] using he

end Schinzel
