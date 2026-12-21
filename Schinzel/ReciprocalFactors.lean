module

public import Schinzel.ReciprocalSplit
public import Schinzel.RankOneLaurent

@[expose] public section

/-!
# Small reciprocal factors

For a reciprocal polynomial satisfying the splitting condition, reciprocity
of one factor forces reciprocity of the complementary factor. Thus, in the
reducible case, we may choose an irreducible reciprocal factor of degree at
most half the total degree.
-/

namespace Schinzel
open Polynomial
variable {K : Type*} [Field K] {P : LaurentPolynomial K} {f : K[X]}

theorem all_reciprocal_factors (h : ReciprocalSplit P) (hp : P ≠ 0) (hr : Reciprocal P) :
    ∀ A : LaurentPolynomial K, A ∣ P → Reciprocal A := by
  rintro A ⟨B, he⟩
  rcases h A B he with ha | hb
  · exact ha
  · unfold Reciprocal at hr
    rw [he, map_mul] at hr
    rw [he] at hp
    exact hr.of_mul_right hb (right_ne_zero_of_mul hp)

/-- A nontrivial factorization after inverting X already produces a
small ordinary irreducible factor when the constant term is nonzero. -/
theorem small_ordinary_factor (h0 : f.coeff 0 ≠ 0) (hu : ¬IsUnit f.toLaurent)
    (h : ¬Irreducible f.toLaurent) :
    ∃ q : K[X], Irreducible q ∧ q ∣ f ∧ 2 * q.natDegree ≤ f.natDegree := by
  have hn : f ≠ 0 := by rintro rfl; simp at h0
  by_contra! hlarge
  have maj (g : K[X]) (hd : g ∣ f) (hgu : ¬IsUnit g) :
      f.natDegree < 2 * g.natDegree := by
    have hg := ne_zero_of_dvd_ne_zero hn hd
    obtain ⟨q, hq, hdq⟩ := WfDvdMonoid.exists_irreducible_factor hgu hg
    exact lt_of_lt_of_le (hlarge q hq (hdq.trans hd))
      (Nat.mul_le_mul_left 2 (natDegree_le_of_dvd hdq hg))
  apply h
  refine RankOne.toLaurent_irreducible ⟨fun hv => hu (hv.map _), ?_⟩ h0
  intro g k he
  by_contra! hsplit
  have hg : g ∣ f := ⟨k, he⟩
  have hk : k ∣ f := ⟨g, he.trans (mul_comm _ _)⟩
  have h₁ := maj g hg hsplit.1
  have h₂ := maj k hk hsplit.2
  have heq : f.natDegree = g.natDegree + k.natDegree :=
    (congrArg natDegree he).trans (natDegree_mul (ne_zero_of_dvd_ne_zero hn hg)
      (ne_zero_of_dvd_ne_zero hn hk))
  omega

theorem small_reciprocal_factor (h0 : f.coeff 0 ≠ 0) (hu : ¬IsUnit f.toLaurent)
    (h : ¬Irreducible f.toLaurent) (hs : ReciprocalSplit f.toLaurent)
    (hr : Reciprocal f.toLaurent) :
    ∃ q : K[X], Irreducible q ∧ q ∣ f ∧ 2 * q.natDegree ≤ f.natDegree ∧
      Reciprocal q.toLaurent := by
  obtain ⟨q, hq, hd, hsmall⟩ := small_ordinary_factor h0 hu h
  have hn : f ≠ 0 := by rintro rfl; simp at h0
  exact ⟨q, hq, hd, hsmall, all_reciprocal_factors hs (toLaurent_ne_zero.mpr hn)
    hr _ (_root_.map_dvd toLaurent hd)⟩

end Schinzel
