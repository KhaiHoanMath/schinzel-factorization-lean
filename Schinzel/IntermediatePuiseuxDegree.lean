module

public import Schinzel.IntermediatePuiseuxOrbit

@[expose] public section

/-!
# Bounding the power needed for one sheet by the degree

Fix an exponent of the chosen formal root. Its coefficient is nonzero
at every point in the orbit. The product of these coefficients is
therefore nonzero. Rescaling one coordinate permutes the factors,
while multiplying the product by the corresponding character raised
to the orbit size. This forces the desired exponent divisibility.
-/

namespace Schinzel.Toric
open MvPowerSeries Finset

variable {σ K : Type*} [Field K] {m : ℕ} {f : MvPowerSeries σ K}
    {S : Finset (MvPowerSeries σ K)}

namespace FormalSheet

lemma orbit.permute [DecidableEq (MvPowerSeries σ K)] (hS : orbit m f S)
    (hm : m ≠ 0) {a : σ → K} (ha : deck m a) : S.image (rescale a) = S := by
  apply Finset.eq_of_subset_of_card_le _ (card_image_of_injective _ (ha.injective hm)).ge
  intro g hg
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hg
  obtain ⟨b,hb,rfl⟩ := (hS v).mp hv
  refine (hS _).mpr ⟨b*a,?_,(rescale_rescale f b a).symm⟩
  intro i
  rw [Pi.mul_apply,mul_pow,hb i,ha i,mul_one]

lemma orbit.character (hS : orbit m f S) (hm : m ≠ 0)
    {n : σ →₀ ℕ} (hn : coeff n f ≠ 0) {a : σ → K} (ha : deck m a) :
    (n.prod fun i k => a i ^ k)^S.card = 1 := by
  classical
  have hp : (∏ g ∈ S, coeff n g) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro g hg
    obtain ⟨b,hb,rfl⟩ := (hS _).mp hg
    exact hb.coeff_ne hm hn
  have he : (∏ g ∈ S, coeff n (rescale a g)) = ∏ g ∈ S, coeff n g := by
    rw [← Finset.prod_image (ha.injective hm).injOn, hS.permute hm ha]
  simp only [coeff_rescale,prod_mul_distrib,prod_const] at he
  exact mul_right_cancel₀ hp (he.trans (one_mul _).symm)

lemma orbit.divisibility (hS : orbit m f S) (hm : m ≠ 0)
    {ζ : K} (hζ : IsPrimitiveRoot ζ m) {n : σ →₀ ℕ} (hn : coeff n f ≠ 0) (i : σ) :
    m ∣ S.card * n i := by
  classical
  let a (j : σ) := if j = i then ζ else 1
  have ha : deck m a := by
    intro j
    unfold a
    split
    · exact hζ.pow_eq_one
    · exact one_pow _
  have he : (n.prod fun j k => a j ^ k) = ζ^(n i) := by
    rw [Finsupp.prod, Finset.prod_eq_single i]
    · simp [a]
    · intro j _ hj
      simp [a,hj]
    · intro hi
      simp [a,Finsupp.notMem_support_iff.mp hi]
  have hp := hS.character hm hn ha
  rw [he,← pow_mul,mul_comm (n i)] at hp
  exact hζ.dvd_of_pow_eq_one _ hp

end FormalSheet

theorem exists_small_expansion [CharZero K] [IsAlgClosed K]
    (P : Polynomial (MvPowerSeries σ K)) (hP : P ≠ 0) {m : ℕ} (hm : m ≠ 0)
    (hr : ∃ f, (P.map (expand m hm).toRingHom).IsRoot f) :
    ∃ j : ℕ, ∃ hj : j ≠ 0, j ≤ P.natDegree ∧ ∃ f, (P.map (expand j hj).toRingHom).IsRoot f := by
  let _ : NeZero m := ⟨hm⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K m
  obtain ⟨f,hf⟩ := hr
  obtain ⟨S,hS,hpos,hdegree⟩ := FormalSheet.exists_orbit hP hm hf
  exact ⟨S.card,hpos.ne',hdegree,FormalSheet.descend P hm hf hpos.ne'
    (fun _ hn => hS.divisibility hm hζ hn)⟩

end Schinzel.Toric
