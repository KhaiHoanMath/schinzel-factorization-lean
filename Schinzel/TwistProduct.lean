module

public import Schinzel.Galois
public import Schinzel.DeckTwist
public import Schinzel.FactorExistence

@[expose] public section

/-!
# A ground-field equation for the union of torsion translates

Each translate has the same support, and its coefficient at a given exponent
is multiplied by a root of unity. This gives a finite set of polynomials
even when several parameters determine the same translate. Galois
conjugation permutes the set, so the product of its distinct members
descends. The construction works over every field of characteristic zero.
-/

namespace Schinzel
noncomputable section
open AddMonoidAlgebra
variable {K : Type*} [Field K] {n p : ℕ} {J : Laurent K n}

/-- Distinct nontrivial twists of J by the p-torsion subgroup. -/
def deckTwists (J : Laurent K n) (p : ℕ) : Set (Laurent (AlgebraicClosure K) n) :=
  {T | ∃ (ζ : (AlgebraicClosure K)ˣ) (u : Vec n), orderOf ζ = p ∧
    (∃ i, ¬ (p : ℤ) ∣ u i) ∧ T = deck ζ u (geometric J)}

/-- Each coefficient on the support can be modified only by a p-th root of
unity. This counts a finite superset without choosing residue representatives. -/
theorem deckTwists_finite (J : Laurent K n) (hp : p ≠ 0) :
    (deckTwists J p).Finite := by
  classical
  let : NeZero p := ⟨hp⟩
  let P := geometric J
  let s := P.coeff.support
  let image : (↥s → rootsOfUnity p (AlgebraicClosure K)) → Laurent (AlgebraicClosure K) n :=
    fun c => ofCoeff (Finsupp.onFinset s
      (fun v => if hv : v ∈ s then (↑(c ⟨v,hv⟩).val : AlgebraicClosure K) * P.coeff v else 0)
      (by intro v h; by_contra hv; simp [hv] at h))
  apply (Set.finite_range image).subset
  rintro T ⟨ζ, u, hζ, _, rfl⟩
  have hm (v : Vec n) : ζ ^ dotProduct v u ∈ rootsOfUnity p (AlgebraicClosure K) := by
    rw [mem_rootsOfUnity, ← zpow_natCast, ← zpow_mul, zpow_mul', zpow_natCast, ← hζ,
      pow_orderOf_eq_one, one_zpow]
  refine ⟨fun v => ⟨_, hm v.val⟩, ?_⟩
  ext v
  rw [← deck_twist]
  change (if v ∈ s then (↑(ζ ^ dotProduct v u) : AlgebraicClosure K) * P.coeff v else 0) =
    (↑(ζ ^ dotProduct v u) : AlgebraicClosure K) * P.coeff v
  split
  · rfl
  · next h => rw [Finsupp.notMem_support_iff.mp h, mul_zero]

theorem conjugation_deck (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (ζ : (AlgebraicClosure K)ˣ) (u : Vec n) (P : Laurent (AlgebraicClosure K) n) :
    conjugation σ (deck ζ u P) =
      deck (Units.mapEquiv σ.toRingEquiv.toMulEquiv ζ) u (conjugation σ P) := by
  ext v
  rw [conjugation_coeff, ← deck_twist, ← deck_twist, conjugation_coeff, map_mul, ← map_zpow]
  rfl

lemma conjugation_deckTwists (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (T : Laurent (AlgebraicClosure K) n) (hT : T ∈ deckTwists J p) :
    conjugation σ T ∈ deckTwists J p := by
  obtain ⟨ζ, u, hζ, hu, rfl⟩ := hT
  rw [conjugation_deck, conjugation_geometric]
  exact ⟨_, u, (MulEquiv.orderOf_eq _ ζ).trans hζ, hu, rfl⟩

private theorem deckTwists_invariant (hp : p ≠ 0)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    conjugation σ (∏ T ∈ (deckTwists_finite J hp).toFinset, T) =
      ∏ T ∈ (deckTwists_finite J hp).toFinset, T := by
  classical
  rw [map_prod]
  refine Finset.prod_bij (fun T _ => conjugation σ T) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro T hT
    simp only [Set.Finite.mem_toFinset] at hT ⊢
    exact conjugation_deckTwists σ T hT
  · exact fun _ _ _ _ h => (conjugation σ).injective h
  · intro T hT
    refine ⟨conjugation σ.symm T, ?_, ?_⟩
    · simp only [Set.Finite.mem_toFinset] at hT ⊢
      exact conjugation_deckTwists σ.symm T hT
    · ext v
      simp only [conjugation_coeff, AlgEquiv.apply_symm_apply]

/-- Over the ground field, one polynomial cuts out the union of all nontrivial
twists. Relative primality to each individual twist survives the product. -/
theorem exists_relprime_twist_product [CharZero K] (hp : p ≠ 0)
    (hc : ∀ (ζ : (AlgebraicClosure K)ˣ), orderOf ζ = p → ∀ u : Vec n,
      (∃ i, ¬ (p : ℤ) ∣ u i) → IsRelPrime (geometric J) (deck ζ u (geometric J))) :
    ∃ G : Laurent K n, IsRelPrime (geometric J) (geometric G) ∧
      ∀ (ζ : (AlgebraicClosure K)ˣ), orderOf ζ = p → ∀ u : Vec n,
        (∃ i, ¬ (p : ℤ) ∣ u i) → deck ζ u (geometric J) ∣ geometric G := by
  classical
  let _ := laurent_ufd (AlgebraicClosure K) n
  obtain ⟨G, hG⟩ := geometric_of_invariant (deckTwists_invariant (J := J) hp)
  refine ⟨G, ?_⟩
  rw [hG]
  constructor
  · apply IsRelPrime.prod_right
    intro T hT
    rw [Set.Finite.mem_toFinset] at hT
    obtain ⟨ζ, u, hζ, hu, rfl⟩ := hT
    exact hc ζ hζ u hu
  · intro ζ hζ u hu
    apply Finset.dvd_prod_of_mem (fun Q => Q)
    rw [Set.Finite.mem_toFinset]
    exact ⟨ζ, u, hζ, hu, rfl⟩

theorem exists_twist_product [CharZero K] (hJ : Irreducible J) (hp : p.Prime)
    (hc : ∀ (ζ : (AlgebraicClosure K)ˣ), orderOf ζ = p → ∀ u : Vec n,
      (∃ i, ¬ (p : ℤ) ∣ u i) → IsRelPrime (geometric J) (deck ζ u (geometric J))) :
    ∃ G : Laurent K n, ¬ J ∣ G ∧
      ∀ (ζ : (AlgebraicClosure K)ˣ), orderOf ζ = p → ∀ u : Vec n,
        (∃ i, ¬ (p : ℤ) ∣ u i) → deck ζ u (geometric J) ∣ geometric G := by
  obtain ⟨G, hrel, hd⟩ := exists_relprime_twist_product hp.ne_zero hc
  refine ⟨G, ?_, hd⟩
  intro h
  exact hJ.not_isUnit ((isUnit_geometric_iff J).mp
    (hrel.isUnit_of_dvd ((geometric_dvd_geometric_iff J G).mpr h)))

end
end Schinzel
