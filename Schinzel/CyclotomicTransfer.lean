module

public import Schinzel.DeckRatios
public import Schinzel.DeckStability
public import Schinzel.DeckSpecialization
public import Schinzel.ChangeConstants

@[expose] public section

/-!
# Extension by roots of unity

For a rational equation, translating the variables by powers of ζ
puts ζ raised to the projected gcd into the field of coefficient
ratios. The translated equations form a finite set. This permits an
application of the rational theorem followed by a change of parameter
on the line.
-/

noncomputable section
namespace Schinzel
open AddMonoidAlgebra
variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {F : Laurent ℚ n}

theorem adjoin_coprime_power {ζ : Kˣ} {m : ℕ}
    (h : Algebra.adjoin ℚ ({ζ.val} : Set K) = ⊤) (hm : m.Coprime (orderOf ζ)) :
    Algebra.adjoin ℚ ({(ζ ^ m).val} : Set K) = ⊤ := by
  obtain ⟨k, hk⟩ := exists_pow_eq_self_of_coprime hm
  apply top_unique
  rw [← h]
  apply Algebra.adjoin_le
  apply Set.singleton_subset_iff.mpr
  have hx : (ζ ^ m).val ∈ Algebra.adjoin ℚ ({(ζ ^ m).val} : Set K) :=
    Algebra.subset_adjoin (Set.mem_singleton _)
  have hy := pow_mem hx k
  rwa [← Units.val_pow_eq_pow_val, hk] at hy

/-- The order of ζ need only be coprime to the gcd of the projected
differences. The equation need not have saturated support. -/
theorem cyclotomic_transfer (hn : 2 ≤ n) (hq : LineTheorem ℚ n)
    (hi : Irreducible (geometric F)) (hr : FullRank F)
    {ζ : Kˣ} (hζ : IsOfFinOrder ζ) (hg : Algebra.adjoin ℚ ({ζ.val} : Set K) = ⊤) :
    let G := mapRingHom (Vec n) (algebraMap ℚ K) F
    Outside (fun a => (projectedGcd F.coeff.support a).Coprime (orderOf ζ) →
      StableAlong G a → Irreducible (core (spec a G))) := by
  classical
  let G := mapRingHom (Vec n) (algebraMap ℚ K) F
  have hgi : Irreducible (geometric G) := (geometric_extension_iff ℚ K F).mpr hi
  have hgr : FullRank G := by
    have he : G.coeff.support = F.coeff.support := by
      ext v
      simp [G, Finsupp.mem_support_iff, coeff_mapRingHom]
    unfold FullRank
    rwa [he]
  let s := (finite_deck G hζ).toFinset
  have hall : Outside (fun a => ∀ J ∈ s, SimpleNorm J → StableAlong J a →
      Irreducible (core (spec a J))) := by
    apply Outside.all
    intro J hJ
    obtain ⟨b, rfl⟩ := (Set.Finite.mem_toFinset (finite_deck G hζ)).mp hJ
    by_cases hs : SimpleNorm (deck ζ b G)
    · have hr' : FullRank (deck ζ b G) := by
        unfold FullRank
        rwa [← (deck_twist ζ b G).support]
      have hf := irreducible_of_geometric (irreducible_geometric_deck hgi ζ b)
      exact (hs.stable hq hn hf hr').mono fun _ ha _ => ha
    exact ⟨∅, fun _ _ h => (hs h).elim⟩
  refine hall.mono ?_
  intro a ha hc hs
  apply (core_spec_deck_iff ζ a G hζ).mp
  have hm : deck ζ a G ∈ s := (Set.Finite.mem_toFinset _).mpr ⟨a, rfl⟩
  exact ha _ hm (norm_simple_of_ratios (irreducible_geometric_deck hgi ζ a)
    (deck_ratios F a ζ (adjoin_coprime_power hg hc))) (stableAlong_deck hs ζ)

/-- In particular, for a saturated rational equation and a primitive
direction, no coprimality condition on the cyclotomic field remains. -/
theorem cyclotomic_primitive (hn : 2 ≤ n) (hq : TheoremA ℚ n)
    (hi : Irreducible (geometric F)) (hs : SaturatedSupport F)
    {ζ : Kˣ} (hζ : IsOfFinOrder ζ) (hg : Algebra.adjoin ℚ ({ζ.val} : Set K) = ⊤) :
    let G := mapRingHom (Vec n) (algebraMap ℚ K) F
    Outside (fun a => coordGcd a = 1 → StableAlong G a →
      Irreducible (core (spec a G))) := by
  refine (cyclotomic_transfer hn (hq.line hn) hi hs.fullRank hζ hg).mono ?_
  intro a ha h1
  exact ha (by rw [hs.projectedGcd_eq, h1]; exact Nat.coprime_one_left _)

end Schinzel
