module

public import Schinzel.ToricDeckLattice

@[expose] public section

/-!
# One orbit under the translations coming from a plane

A property invariant under the induced deck transformations and
conjugation is constant on the normalized geometric factors. We use
the two complementary products with their full multiplicities.
-/

namespace Schinzel.Toric

open Matrix

variable {K : Type*} [Field K] {s m : ℕ} {V : Rect s 2} {L W : Mat s}
  {ζ : (AlgebraicClosure K)ˣ} {F : Laurent K s}
  {l : Multiset (Laurent (AlgebraicClosure K) s)}

private theorem filter_fixed {E : Type*} [Field E] (p : Laurent E s → Prop)
    [DecidablePred p] (e : Laurent E s ≃+* Laurent E s)
    (he : ∀ P, p (e P) ↔ p P) {l : Multiset (Laurent E s)} (hl : l.map e = l) :
    e (l.filter p).prod = (l.filter p).prod := by
  have h := congrArg (Multiset.filter p) hl
  rw [Multiset.filter_map] at h
  rw [map_multiset_prod]
  have hh : l.filter (p ∘ e) = l.filter p :=
    Multiset.filter_congr fun Q _ => he Q
  rw [hh] at h
  rw [h]

variable [CharZero K]

private theorem descend_piece (hm : m ≠ 0) (hζ : orderOf ζ = m)
    (hL : L.mulVecLin.range = V.mulVecLin.range ⊔ (scale s m).mulVecLin.range)
    (he : scale s m = L * W) (hW : W.det ≠ 0)
    (hl : Factoring (pull (scale s m) (geometric F)) l)
    (p : Laurent (AlgebraicClosure K) s → Prop) [DecidablePred p]
    (ht : ∀ t P, p (deck ζ (V *ᵥ t) P) ↔ p P)
    (hc : ∀ (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) P,
      p (conjugation σ P) ↔ p P) :
    ∃ A : Laurent K s, Associated (l.filter p).prod (pull W (geometric A)) := by
  have hne := ne_zero_of_dvd_ne_zero hl.ne_zero
    ((Multiset.prod_dvd_prod_of_le (Multiset.filter_le p l)).trans hl.1.symm.dvd)
  apply invariant_descends hm hζ hL he hW hne
  · intro t
    exact filter_fixed p _ (ht t) (hl.deck_map hζ _)
  · intro σ
    exact filter_fixed p _ (hc σ) (hl.map _
      (by rw [conjugation_pull,conjugation_geometric]) (conjugation_normal σ))

theorem one_orbit (hm : m ≠ 0) (hζ : orderOf ζ = m)
    (hf : ∀ A : Mat s, A.det ≠ 0 → V.mulVecLin.range ≤ A.mulVecLin.range →
      Irreducible (pull A F))
    (hl : Factoring (pull (scale s m) (geometric F)) l)
    (p : Laurent (AlgebraicClosure K) s → Prop)
    (ht : ∀ t P, p (deck ζ (V *ᵥ t) P) ↔ p P)
    (hc : ∀ (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) P,
      p (conjugation σ P) ↔ p P) :
    ∀ X ∈ l, ∀ Y ∈ l, p X → p Y := by
  classical
  have hs := scale_det s hm
  obtain ⟨A,hA,hL⟩ := basis_of_range_le hs
    (show _ ≤ V.mulVecLin.range ⊔ (scale s m).mulVecLin.range from le_sup_right)
  obtain ⟨U,hU⟩ := exists_mul_of_range_le
    (show (scale s m).mulVecLin.range ≤ A.mulVecLin.range by rw [hL]; exact le_sup_right)
  have hu : U.det ≠ 0 := by rw [hU,det_mul] at hs; exact right_ne_zero_of_mul hs
  obtain ⟨R,hR⟩ := descend_piece hm hζ hL hU hu hl p ht hc
  obtain ⟨S,hS⟩ := descend_piece hm hζ hL hU hu hl (fun Z => ¬p Z)
    (fun t P => not_congr (ht t P)) (fun σ P => not_congr (hc σ P))
  have ha : Associated (pull A F) (R*S) := by
    apply (geometric_associated_iff _ _).mp
    rw [← dvd_dvd_iff_associated,← pull_dvd_pull_iff hu,← pull_dvd_pull_iff hu
      (geometric (R*S)) (geometric (pull A F)),dvd_dvd_iff_associated,
      geometric_pull,← pull_mul,← hU,geometric_mul,map_mul]
    apply hl.1.trans
    have h := hR.mul_mul hS
    rw [← Multiset.prod_add,Multiset.filter_add_not] at h
    exact h
  intro X hx Y hy hp
  by_contra hn
  rcases (ha.irreducible (hf A hA (by rw [hL]; exact le_sup_left))).isUnit_or_isUnit rfl with h|h
  · exact (hl.2 _ hx).1.not_isUnit (isUnit_of_dvd_unit
      (Multiset.dvd_prod (Multiset.mem_filter.mpr ⟨hx,hp⟩))
      (hR.symm.isUnit (((isUnit_geometric_iff _).mpr h).map _)))
  · exact (hl.2 _ hy).1.not_isUnit (isUnit_of_dvd_unit
      (Multiset.dvd_prod (Multiset.mem_filter.mpr ⟨hy,hn⟩))
      (hS.symm.isUnit (((isUnit_geometric_iff _).mpr h).map _)))

end Schinzel.Toric
