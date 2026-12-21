module

public import Schinzel.Equivalence

@[expose] public section

/-!
# Partial reciprocals and the nontorsion part
-/

noncomputable section
namespace Schinzel
open LaurentPolynomial
variable {K : Type*} [Field K] {P A B : LaurentPolynomial K}

def Reciprocal (P : LaurentPolynomial K) : Prop := Associated P (RankOne.power (-1) P)

/-- In every two-factor decomposition, at least one factor is reciprocal. -/
def ReciprocalSplit (P : LaurentPolynomial K) : Prop :=
  ∀ A B, P = A * B → Reciprocal A ∨ Reciprocal B

def FlipLines (K : Type*) [Field K] (n : ℕ) : Prop :=
  ∀ J : Laurent K n, Irreducible J → FullRank J →
    Outside (fun a => StableAlong J a → ReciprocalSplit (core (spec a J)))

theorem reciprocalSplit_of_partial (hp : P ≠ 0)
    (h : ∀ A B, P = A * B → Associated (A * RankOne.power (-1) B) P ∨
      Associated (A * RankOne.power (-1) B) (RankOne.power (-1) P)) :
    ReciprocalSplit P := by
  intro A B he
  rw [he] at hp
  rcases h A B he with h' | h'
  · rw [he] at h'
    exact Or.inr (h'.of_mul_left (Associated.refl _) (left_ne_zero_of_mul hp)).symm
  · rw [he, map_mul] at h'
    exact Or.inl (h'.of_mul_right (Associated.refl _)
      (RankOne.power_ne_zero (by decide) (right_ne_zero_of_mul hp)))

theorem IsCore.reciprocal_of_reciprocal (hc : IsCore P A) (hp : P ≠ 0)
    (h : Reciprocal P) : Reciprocal A :=
  hc.unique ((hc.power hp (show (-1 : ℤ) ≠ 0 by decide)).transport h)

theorem ReciprocalSplit.core (h : ReciprocalSplit P) (hp : P ≠ 0) :
    ReciprocalSplit (Schinzel.core P) := by
  intro A B he
  obtain ⟨D,hD,ht⟩ := (isCore_core hp).split
  have hb : TorsionFreePart B := by
    intro j
    have hh := (isCore_core hp).free j
    rw [he] at hh
    exact IsCoprime.of_isCoprime_of_dvd_left hh (dvd_mul_left _ _)
  obtain ⟨u,hu⟩ := hD.symm
  rw [he, mul_assoc, mul_assoc] at hu
  refine (h A _ hu.symm).imp_right ?_
  intro hrec
  have ht' : TorsionOnly (D * u.val) := ht.mul ⟨[], u.isUnit.dvd⟩
  have hc : IsCore (B * (D * u.val)) B := ⟨hb, _, Associated.refl _, ht'⟩
  exact hc.reciprocal_of_reciprocal (right_ne_zero_of_mul (hu ▸ hp)) hrec

theorem ReciprocalSplit.irreducible (h : ReciprocalSplit P) (hu : ¬IsUnit P)
    (hc : IsCoprime P (RankOne.power (-1) P)) : Irreducible P := by
  refine ⟨hu, fun A B he => ?_⟩
  have key (Q : LaurentPolynomial K) (hQ : Q ∣ P) (hr : Reciprocal Q) : IsUnit Q :=
    hc.isUnit_of_dvd' hQ (hr.dvd.trans (map_dvd _ hQ))
  exact (h A B he).imp (key A ⟨B, he⟩) (key B ⟨A, he.trans (mul_comm ..)⟩)

end Schinzel
