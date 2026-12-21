module

public import Schinzel.Galois
public import Schinzel.Normal

@[expose] public section

/-!
# Affine rank in a geometric orbit

If the support of one geometric factor lies in an affine hyperplane, the
same holds for every conjugate with the same normal vector. Products and
monomial multiples preserve this property, contradicting full rank.
-/

namespace Schinzel
open AddMonoidAlgebra

variable {K : Type*} [Field K] {n : ℕ}

private def constantWeight (ℓ : Vec n →+ ℤ) (P : Laurent K n) : Prop :=
  ∀ v ∈ P.coeff.support, ∀ w ∈ P.coeff.support, ℓ v = ℓ w

private theorem constantWeight.mul {ℓ : Vec n →+ ℤ} {P Q : Laurent K n}
    (hP : constantWeight ℓ P) (hQ : constantWeight ℓ Q) :
    constantWeight ℓ (P * Q) := by
  intro v hv w hw
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset P Q hv)
  obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset P Q hw)
  rw [map_add, map_add, hP a ha c hc, hQ b hb d hd]

private theorem constantWeight.prod {ℓ : Vec n →+ ℤ} {s : Finset (Laurent K n)}
    (h : ∀ H ∈ s, constantWeight ℓ H) : constantWeight ℓ (∏ H ∈ s, H) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [constantWeight, support_coeff_one]
  | @insert H s hn ih =>
    rw [Finset.prod_insert hn]
    exact (h H (Finset.mem_insert_self _ _)).mul
      (ih fun G hG => h G (Finset.mem_insert_of_mem hG))

/-- If all factors have the same support, full rank passes from the
product, up to a Laurent unit, to each of these factors. -/
theorem fullRank_factor_of_common_support {J G : Laurent K n} {s : Finset (Laurent K n)}
    (hr : FullRank J) (ha : Associated J (∏ H ∈ s, H)) (hg : G ∈ s)
    (hc : ∀ P ∈ s, ∀ Q ∈ s, P.coeff.support = Q.coeff.support) : FullRank G := by
  intro ℓ hℓ
  by_contra! he
  have hs : constantWeight ℓ (∏ H ∈ s, H) := by
    apply constantWeight.prod
    intro H hH
    rw [constantWeight, hc H hH G hg]
    exact he
  obtain ⟨a, r, h, ha'⟩ := associated_single ha.symm
  have hJ : constantWeight ℓ J := by
    rw [ha']
    exact constantWeight.mul (by simp [constantWeight, coeff_single, Finsupp.support_single _ h]) hs
  obtain ⟨v, hv, w, hw, hn⟩ := hr ℓ hℓ
  exact hn (hJ v hv w hw)

/-- Each geometric factor has full affine rank when the equation has
full rank and the Galois action on its factors is transitive. -/
theorem fullRank_geometric_factor {J : Laurent K n}
    {s : Finset (Laurent (AlgebraicClosure K) n)} {G : Laurent (AlgebraicClosure K) n}
    (hr : FullRank J) (ha : Associated (geometric J) (∏ H ∈ s, H)) (hg : G ∈ s)
    (ht : ∀ H ∈ s, ∃ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
      conjugation σ G = H) : FullRank G := by
  have hj : FullRank (geometric J) := by simpa only [FullRank, support_geometric] using hr
  refine fullRank_factor_of_common_support hj ha hg ?_
  intro P hP Q hQ
  obtain ⟨σ, rfl⟩ := ht P hP
  obtain ⟨τ, rfl⟩ := ht Q hQ
  rw [support_conjugation, support_conjugation]

end Schinzel
