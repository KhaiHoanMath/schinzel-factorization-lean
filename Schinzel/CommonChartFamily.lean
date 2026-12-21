module

public import Schinzel.FixedRelations
public import Schinzel.FiniteCommon
public import Schinzel.RankInductionCommonInputs
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section

/-!
# Common factors in a lower-dimensional chart

The family of blocks depends on the root. All its members belong to
fixed finite lists, so one exceptional set works for every partition.
-/
namespace Schinzel
open UniqueFactorizationMonoid Matrix
open scoped Polynomial Matrix Classical
variable {n : ℕ} {K : Type*} [Field K]

theorem nonTorsion_of_not_torsionOnly {p : K[X]} (ht : ¬ TorsionOnly p.toLaurent) :
    RankOne.NonTorsion p := by
  rintro (_ | k) hk hd
  · omega
  apply ht
  refine ⟨[k],?_⟩
  have h := _root_.map_dvd Polynomial.toLaurent hd
  rw [map_sub, Polynomial.toLaurent_X_pow, map_one] at h
  simpa [binom] using h

theorem CommonZeros.finite_independence (hz : CommonZeros K n)
    (S : Finset (Laurent K n)) :
    Outside (fun a => ∀ (p : K[X]), Irreducible p → p.coeff 0 ≠ 0 →
      RankOne.NonTorsion p → ∀ s : Finset (Laurent K n), s ⊆ S →
        (∃ H ∈ s, H ≠ 0) → (∀ R : Laurent K n, (∀ H ∈ s, R ∣ H) → IsUnit R) →
        ¬ ∀ H ∈ s, p.toLaurent ∣ spec a H) := by
  let _ := laurent_ufd K n
  let _ := laurent_pid K
  let T := S.biUnion fun H => (factors H).toFinset
  have step (F) (_ : F ∈ T) (G) (_ : G ∈ S) : Outside (fun a =>
      Irreducible F → ¬ F ∣ G → ∀ p : K[X], Irreducible p → p.coeff 0 ≠ 0 →
        RankOne.NonTorsion p → p.toLaurent ∣ spec a F → ¬ p.toLaurent ∣ spec a G) := by
    by_cases h : Irreducible F ∧ ¬ F ∣ G
    · exact (hz.no_common h.1 h.2).mono fun _ ha _ _ => ha
    · exact ⟨∅,fun _ _ hf hg => (h ⟨hf,hg⟩).elim⟩
  refine (Outside.all fun F hF => Outside.all (step F hF)).mono ?_
  rintro a ha p hp h₀ ht s hs ⟨H,hH,hn⟩ hu hd
  have hprime := (RankOne.toLaurent_irreducible hp h₀).prime
  have h := (hd H hH).trans (((factors_prod hn).symm.map (spec a)).dvd)
  rw [map_multiset_prod] at h
  obtain ⟨F,hF,hdF⟩ := hprime.exists_mem_multiset_map_dvd h
  have hf := irreducible_of_factor F hF
  have hex : ¬ ∀ G ∈ s, F ∣ G := fun h => hf.not_isUnit (hu F h)
  push Not at hex
  obtain ⟨G,hG,hnd⟩ := hex
  have hm : F ∈ T := Finset.mem_biUnion.mpr ⟨H,hs hH,Multiset.mem_toFinset.mpr hF⟩
  exact ha F hm G (hs hG) hf hnd p hp h₀ ht hdF (hd G hG)

theorem chart_inverse_bound {W : Mat n} (hi : Function.Injective W.vecMulLinear.toAddMonoidHom) :
    ∃ C : ℕ, ∀ a : Vec n, radius a ≤ C * radius (W *ᵥ a) := by
  have hn : W.det ≠ 0 := by
    intro hz
    obtain ⟨v,hv,he⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hz
    exact hv (hi (he.trans (zero_vecMul W).symm))
  let D := Finset.univ.sup fun i => radius (W.adjugate.row i)
  have hD : entryBound D W.adjugate := fun i j =>
    (inBox_radius (W.adjugate.row i) j).trans
      (Finset.le_sup (f := fun i => radius (W.adjugate.row i)) (Finset.mem_univ _))
  refine ⟨n*D, fun a => le_trans ?_ (hD.radius_mulVec (W *ᵥ a))⟩
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  refine Finset.sup_le fun i _ => le_trans ?_ (inBox_radius _ i)
  rw [Pi.smul_apply, smul_eq_mul, Int.natAbs_mul]
  exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hn)

theorem commonZeros_rank_one (K : Type*) [Field K] : CommonZeros K 1 := by
  let _ := laurent_pid K
  intro F G hi hg hne
  let e := RankOne.collapse (K := K)
  let _ : IsPrincipalIdealRing (Laurent K 1) :=
    IsPrincipalIdealRing.of_surjective e.symm e.symm.surjective
  have hc' : IsCoprime F G := by
    apply (hi.isCoprime_or_dvd _).resolve_right
    intro hd
    exact hne (hi.associated_of_dvd hg hd)
  refine ⟨∅,fun a _ x hx hy => ?_⟩
  have hh := (hc'.map (spec a)).map (LaurentPolynomial.eval₂
    (algebraMap K (AlgebraicClosure K)) x)
  rw [hx,hy] at hh
  exact (not_isUnit_zero (isCoprime_zero_left.mp hh)).elim

end Schinzel
