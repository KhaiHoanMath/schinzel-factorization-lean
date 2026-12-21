module

public import Schinzel.Galois
public import Schinzel.Normal

@[expose] public section

/-!
# Stability on a geometric component over its coefficient field

Representatives carrying a fixed component to the members of its orbit
transport any polynomial fixed by the stabilizer. Their product descends
to the ground field. Applying this separately to the two factors of a
pullback gives a factorization downstairs, so irreducibility downstairs
forces irreducibility on the chosen component over its field of definition.
-/

noncomputable section
namespace Schinzel.OrbitPull
open AddMonoidAlgebra

variable {K : Type*} [Field K] {n m : ℕ}
variable {s : Finset (Laurent (AlgebraicClosure K) n)} {G : Laurent (AlgebraicClosure K) n}
variable {τ : Laurent (AlgebraicClosure K) n → Gal((AlgebraicClosure K)/K)}

theorem choose_representatives (hG : G ∈ s)
    (htrans : ∀ A ∈ s, ∀ B ∈ s, ∃ σ : Gal((AlgebraicClosure K)/K), conjugation σ A = B) :
    ∃ τ : Laurent (AlgebraicClosure K) n → Gal((AlgebraicClosure K)/K),
      ∀ H ∈ s, conjugation (τ H) G = H := by
  classical
  have h (H : Laurent (AlgebraicClosure K) n) :
      ∃ σ : Gal((AlgebraicClosure K)/K), H ∈ s → conjugation σ G = H := by
    by_cases hH : H ∈ s
    · obtain ⟨σ, hσ⟩ := htrans G hG H hH
      exact ⟨σ, fun _ => hσ⟩
    · exact ⟨1, fun h => (hH h).elim⟩
  exact Classical.axiomOfChoice h

theorem comp (σ ρ : Gal((AlgebraicClosure K)/K)) (P : Laurent (AlgebraicClosure K) m) :
    conjugation (σ * ρ) P = conjugation σ (conjugation ρ P) := by
  ext i
  rw [conjugation_coeff, conjugation_coeff, conjugation_coeff]
  rfl

theorem inv_apply (σ : Gal((AlgebraicClosure K)/K)) (P : Laurent (AlgebraicClosure K) m) :
    conjugation σ⁻¹ (conjugation σ P) = P := by
  ext i
  rw [conjugation_coeff, conjugation_coeff]
  exact σ.symm_apply_apply _

/-- The transported polynomial does not depend on the chosen representative. -/
theorem transport_eq {P : Laurent (AlgebraicClosure K) m}
    (hfixed : ∀ σ : Gal((AlgebraicClosure K)/K), conjugation σ G = G → conjugation σ P = P)
    {σ ρ : Gal((AlgebraicClosure K)/K)} (he : conjugation σ G = conjugation ρ G) :
    conjugation σ P = conjugation ρ P := by
  apply (conjugation ρ⁻¹).injective
  rw [inv_apply, ← comp]
  exact hfixed _ (by rw [comp, he, inv_apply])

/-- The exponent lattice of P can differ from that of the orbit labels. -/
def product (s : Finset (Laurent (AlgebraicClosure K) n))
    (τ : Laurent (AlgebraicClosure K) n → Gal((AlgebraicClosure K)/K))
    (P : Laurent (AlgebraicClosure K) m) :
    Laurent (AlgebraicClosure K) m := ∏ H ∈ s, conjugation (τ H) P

theorem product_invariant (hτ : ∀ H ∈ s, conjugation (τ H) G = H)
    (hinv : ∀ H ∈ s, ∀ σ : Gal((AlgebraicClosure K)/K), conjugation σ H ∈ s)
    {P : Laurent (AlgebraicClosure K) m}
    (hfixed : ∀ σ : Gal((AlgebraicClosure K)/K), conjugation σ G = G → conjugation σ P = P)
    (σ : Gal((AlgebraicClosure K)/K)) : conjugation σ (product s τ P) = product s τ P := by
  rw [product, map_prod]
  refine Finset.prod_bij (fun H _ => conjugation σ H) (fun H hH => hinv H hH σ)
    (fun _ _ _ _ he => (conjugation σ).injective he) ?_ ?_
  · intro H hH
    refine ⟨conjugation σ⁻¹ H, hinv H hH σ⁻¹, ?_⟩
    simpa using inv_apply σ⁻¹ H
  · intro H hH
    rw [← comp]
    apply transport_eq hfixed
    rw [comp, hτ H hH, hτ _ (hinv H hH σ)]

theorem descend [CharZero K] (hτ : ∀ H ∈ s, conjugation (τ H) G = H)
    (hinv : ∀ H ∈ s, ∀ σ : Gal((AlgebraicClosure K)/K), conjugation σ H ∈ s)
    {P : Laurent (AlgebraicClosure K) m}
    (hfixed : ∀ σ : Gal((AlgebraicClosure K)/K), conjugation σ G = G → conjugation σ P = P) :
    ∃ Q : Laurent K m, geometric Q = product s τ P :=
  geometric_of_invariant (product_invariant hτ hinv hfixed)

theorem product_mul (s : Finset (Laurent (AlgebraicClosure K) n))
    (τ : Laurent (AlgebraicClosure K) n → Gal((AlgebraicClosure K)/K))
    (P Q : Laurent (AlgebraicClosure K) m) :
    product s τ (P * Q) = product s τ P * product s τ Q := by
  simp only [product, map_mul, Finset.prod_mul_distrib]

theorem isUnit_product_iff (hs : s.Nonempty) {P : Laurent (AlgebraicClosure K) m} :
    IsUnit (product s τ P) ↔ IsUnit P := by
  constructor
  · intro hu
    obtain ⟨H, hH⟩ := hs
    have h : IsUnit (conjugation (τ H) P) := isUnit_of_dvd_unit
      (Finset.dvd_prod_of_mem (fun A => conjugation (τ A) P) hH) hu
    simpa using h.map (conjugation (τ H)).symm
  · intro hu
    exact Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one
      (fun H _ => hu.map (conjugation (τ H)))

theorem isUnit_map_coeff_iff {L D : Type*} [Field L] [Field D] (φ : L →+* D)
    (P : Laurent L m) : IsUnit (mapRingHom (Vec m) φ P) ↔ IsUnit P := by
  refine ⟨fun hu => ?_, fun hu => hu.map _⟩
  obtain ⟨v, r, hr, he⟩ := unit_single hu
  have hv : φ (P.coeff v) = r := by
    rw [← coeff_mapRingHom, he, coeff_single, Finsupp.single_eq_same]
  have hp : P = single v (P.coeff v) := by
    ext i
    apply φ.injective
    rw [← coeff_mapRingHom, ← coeff_mapRingHom, he, mapRingHom_single, hv]
  exact hp.symm ▸ monomial_unit v ((map_ne_zero φ).mp (hv.symm ▸ hr))

variable {L : IntermediateField K (AlgebraicClosure K)}

theorem fixed_map
    (hfix : ∀ σ : Gal((AlgebraicClosure K)/K), conjugation σ G = G → ∀ x : L, σ x.val = x.val)
    (P : Laurent L m) (σ : Gal((AlgebraicClosure K)/K)) (hσ : conjugation σ G = G) :
    conjugation σ (mapRingHom (Vec m) (algebraMap L (AlgebraicClosure K)) P) =
      mapRingHom (Vec m) (algebraMap L (AlgebraicClosure K)) P := by
  ext i
  rw [conjugation_coeff, coeff_mapRingHom]
  exact hfix σ hσ (P.coeff i)

variable [CharZero K]

/-- If an orbit product descends, up to a unit, to an irreducible
polynomial, the selected factor is irreducible over the fixed field. -/
theorem irreducible_of_product (hG : G ∈ s) (hτ : ∀ H ∈ s, conjugation (τ H) G = H)
    (hinv : ∀ H ∈ s, ∀ σ : Gal((AlgebraicClosure K)/K), conjugation σ H ∈ s)
    (hfix : ∀ σ : Gal((AlgebraicClosure K)/K), conjugation σ G = G → ∀ x : L, σ x.val = x.val)
    {F : Laurent K m} {p : Laurent L m} (hf : Irreducible F)
    (he : Associated (geometric F)
      (product s τ (mapRingHom (Vec m) (algebraMap L (AlgebraicClosure K)) p))) :
    Irreducible p := by
  let φ := mapRingHom (Vec m) (algebraMap L (AlgebraicClosure K))
  refine ⟨fun hu => hf.not_isUnit ?_, fun A B hab => ?_⟩
  · exact (isUnit_geometric_iff _).mp (he.isUnit_iff.mpr
      ((isUnit_product_iff ⟨G, hG⟩).mpr (hu.map φ)))
  · obtain ⟨X, hx⟩ := descend hτ hinv (fixed_map hfix A)
    obtain ⟨Y, hy⟩ := descend hτ hinv (fixed_map hfix B)
    have h : Associated F (X * Y) := by
      apply (geometric_associated_iff _ _).mp
      rw [geometric_mul, hx, hy, ← product_mul, ← map_mul, ← hab]
      exact he
    have hunit (P : Laurent L m) (Q : Laurent K m)
        (hq : geometric Q = product s τ (φ P)) (hu : IsUnit Q) : IsUnit P := by
      have h' := (isUnit_geometric_iff Q).mpr hu
      rw [hq] at h'
      exact (isUnit_map_coeff_iff _ _).mp ((isUnit_product_iff ⟨G, hG⟩).mp h')
    exact ((h.irreducible hf).isUnit_or_isUnit rfl).imp (hunit A X hx) (hunit B Y hy)

/-- Stability of an irreducible equation passes to a geometric component
viewed over an intermediate field fixed by its stabilizer. -/
theorem stable {J : Laurent K n} {g : Laurent L n} {a : Vec n}
    (hprod : Associated (geometric J) (∏ H ∈ s, H))
    (htrans : ∀ A ∈ s, ∀ B ∈ s, ∃ σ : Gal((AlgebraicClosure K)/K), conjugation σ A = B)
    (hinv : ∀ H ∈ s, ∀ σ : Gal((AlgebraicClosure K)/K), conjugation σ H ∈ s)
    (hG : G ∈ s) (hg : mapRingHom (Vec n) (algebraMap L (AlgebraicClosure K)) g = G)
    (hfix : ∀ σ : Gal((AlgebraicClosure K)/K), conjugation σ G = G → ∀ x : L, σ x.val = x.val)
    (hs : StableAlong J a) : StableAlong g a := by
  obtain ⟨τ, hτ⟩ := choose_representatives hG htrans
  intro U hU ha
  apply irreducible_of_product hG hτ hinv hfix (hs U hU ha)
  have hu : mapRingHom (Vec n) (algebraMap L (AlgebraicClosure K)) (pull U g) = pull U G := by
    rw [← hg]
    exact DFunLike.congr_fun (mapRingHom_comp_mapDomainRingHom
      (algebraMap L (AlgebraicClosure K)) U.vecMulLinear.toAddMonoidHom) g
  have he : product s τ (pull U G) = pull U (∏ H ∈ s, H) := by
    rw [product, map_prod]
    apply Finset.prod_congr rfl
    intro H hH
    rw [conjugation_pull, hτ H hH]
  rw [geometric_pull, hu, he]
  exact hprod.map (pull U)

end Schinzel.OrbitPull
