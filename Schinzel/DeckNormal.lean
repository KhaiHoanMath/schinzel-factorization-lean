module

public import Schinzel.DeckTwist
public import Schinzel.Normal
public import Schinzel.Galois

@[expose] public section

/-! # Invariance of the normalization under translations and conjugation -/

noncomputable section
namespace Schinzel
variable {K : Type*} [Field K] {n : ℕ}

theorem deck_normal (ζ : Kˣ) (a : Vec n) (P : Laurent K n) (h : Normal P) :
    Normal (deck ζ a P) := by
  constructor
  · rw [← deck_twist, zero_dotProduct, zpow_zero, Units.val_one, one_mul, h.1]
  · rw [← (deck_twist ζ a P).support]
    exact h.2

theorem conjugation_normal (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (P : Laurent (AlgebraicClosure K) n) (h : Normal P) :
    Normal (conjugation σ P) := by
  constructor
  · rw [conjugation_coeff, h.1, map_one]
  · rw [support_conjugation]
    exact h.2

/-- Products over a set of supports descend in two steps. Injectivity
of the power map gives Galois invariance after the first descent. -/
theorem ground_of_fixed [CharZero K] {m : ℕ} {ζ : (AlgebraicClosure K)ˣ}
    (hm : m ≠ 0) (hζ : orderOf ζ = m) {P : Laurent (AlgebraicClosure K) n}
    (ht : ∀ a, deck ζ a P = P)
    (hc : ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, conjugation σ P = P) :
    ∃ F : Laurent K n, pull ((m : ℤ) • (1 : Mat n)) (geometric F) = P := by
  obtain ⟨Q, hQ⟩ := Smith.pull_of_invariant hm hζ (P := P)
    (fun a => by have h := deck_twist ζ a P; rwa [ht a] at h)
  have hu : ((m : ℤ) • (1 : Mat n)).det ≠ 0 := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ (Int.natCast_ne_zero.mpr hm)
  have hq (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) : conjugation σ Q = Q := by
    apply pull_injective hu
    rw [← conjugation_pull, hQ, hc]
  obtain ⟨F, rfl⟩ := geometric_of_invariant hq
  exact ⟨F, hQ⟩

end Schinzel
