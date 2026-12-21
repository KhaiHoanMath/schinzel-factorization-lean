module

public import Schinzel.DeckNormal
public import Schinzel.NormalFactors

@[expose] public section

/-!
# A common support for all geometric factors

Group the normalized factors of a power substitution by their exact support.
Translation and conjugation preserve each class, so its product descends
to the ground field and the original torus. Two nonempty classes would
contradict irreducibility. Multiplicities are retained throughout.
-/

noncomputable section
namespace Schinzel
variable {K : Type*} [Field K] {n : ℕ}

theorem filter_prod_invariant (l : Multiset (Laurent K n)) (p : Finset (Vec n) → Prop)
    [DecidablePred p] (e : Laurent K n ≃+* Laurent K n)
    (hs : ∀ P, (e P).coeff.support = P.coeff.support) (he : l.map e = l) :
    e (l.filter (fun P => p P.coeff.support)).prod =
      (l.filter (fun P => p P.coeff.support)).prod := by
  have h := congrArg (Multiset.filter (fun P : Laurent K n => p P.coeff.support)) he
  rw [Multiset.filter_map] at h
  rw [map_multiset_prod]
  have hh : l.filter ((fun P : Laurent K n => p P.coeff.support) ∘ e) =
      l.filter (fun P => p P.coeff.support) :=
    Multiset.filter_congr fun Q _ => by simp only [Function.comp_apply, hs]
  rw [hh] at h
  rw [h]

variable [CharZero K] {m : ℕ} {ζ : (AlgebraicClosure K)ˣ}
  {F : Laurent K n} {l : Multiset (Laurent (AlgebraicClosure K) n)}

theorem descend_support_product (hm : m ≠ 0) (hζ : orderOf ζ = m)
    (hl : Factoring (pull ((m : ℤ) • (1 : Mat n)) (geometric F)) l)
    (p : Finset (Vec n) → Prop) [DecidablePred p] :
    ∃ Q : Laurent K n, pull ((m : ℤ) • (1 : Mat n)) (geometric Q) =
      (l.filter (fun P => p P.coeff.support)).prod := by
  apply ground_of_fixed hm hζ
  · intro a
    apply filter_prod_invariant l p (deck ζ a) (fun P => (deck_twist ζ a P).support.symm)
    exact hl.map _ (deck_pull ζ a hζ _) (deck_normal ζ a)
  · intro σ
    apply filter_prod_invariant l p (conjugation σ) (support_conjugation σ)
    exact hl.map _ (by rw [conjugation_pull, conjugation_geometric]) (conjugation_normal σ)

/-- All normalized geometric factors have the same support. This also
holds when the ground-field equation is geometrically reducible. -/
theorem common_support (hf : Irreducible F) (hm : m ≠ 0) (hζ : orderOf ζ = m)
    (hl : Factoring (pull ((m : ℤ) • (1 : Mat n)) (geometric F)) l) :
    ∀ P ∈ l, ∀ Q ∈ l, P.coeff.support = Q.coeff.support := by
  classical
  intro P hp Q hq
  by_contra he
  let p := fun S : Finset (Vec n) => P.coeff.support = S
  obtain ⟨A, ha⟩ := descend_support_product hm hζ hl p
  obtain ⟨B, hb⟩ := descend_support_product hm hζ hl (fun S => ¬p S)
  let M := ((m : ℤ) • (1 : Mat n))
  have hM : M.det ≠ 0 := by
    unfold M
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ (Int.natCast_ne_zero.mpr hm)
  have hprod : pull M (geometric (A * B)) = l.prod := by
    unfold M
    rw [geometric_mul, map_mul, ha, hb, ← Multiset.prod_add,
      Multiset.filter_add_not (fun G : Laurent (AlgebraicClosure K) n => p G.coeff.support)]
  have hass : Associated F (A * B) := by
    apply (geometric_associated_iff _ _).mp
    rw [← dvd_dvd_iff_associated, ← pull_dvd_pull_iff hM, ← pull_dvd_pull_iff hM
      (geometric (A * B)) (geometric F), hprod]
    exact ⟨hl.1.dvd, hl.1.symm.dvd⟩
  rcases (hass.irreducible hf).isUnit_or_isUnit rfl with h | h
  · apply (hl.2 P hp).1.not_isUnit
    have hu := ((isUnit_geometric_iff A).mpr h).map (pull M)
    unfold M at hu
    rw [ha] at hu
    refine isUnit_of_dvd_unit ?_ hu
    exact Multiset.dvd_prod (Multiset.mem_filter.mpr ⟨hp, rfl⟩)
  · apply (hl.2 Q hq).1.not_isUnit
    have hu := ((isUnit_geometric_iff B).mpr h).map (pull M)
    unfold M at hu
    rw [hb] at hu
    refine isUnit_of_dvd_unit ?_ hu
    exact Multiset.dvd_prod (Multiset.mem_filter.mpr ⟨hq, he⟩)

end Schinzel
