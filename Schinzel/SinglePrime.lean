module

public import Schinzel.MonomialRule
public import Schinzel.MonomialPull
public import Schinzel.PositivePair
public import Schinzel.IndependentSupports
public import Schinzel.VertexProduct
public import Schinzel.NormalizeFactors
public import Schinzel.SurvivingTerms

@[expose] public section

/-!
# Irreducibility from one prime

A nontrivial factorization would have two factors with monomial
reduction. Full rank gives a direction in which neither leading term
survives. Their product then has a vertex coefficient divisible by the
square of the prime. This argument also applies after every isogeny.
-/

namespace Schinzel
open AddMonoidAlgebra
variable {n p : ℕ} {F : Laurent ℤ n}

theorem MonomialAt.irreducible (h : MonomialAt F p) (hn : 2 ≤ n)
    (hr : FullRank (rational F)) : Irreducible (rational F) := by
  have hc := hr.two_terms (by omega)
  have hf : rational F ≠ 0 := by
    intro he
    simp [he] at hc
  constructor
  · intro hu
    obtain ⟨u, c, h0, he⟩ := unit_single hu
    rw [he, coeff_single, Finsupp.support_single _ h0, Finset.card_singleton] at hc
    omega
  intro P R he
  by_contra! hbad
  obtain ⟨A, B, ha, hb, ha', hb', he'⟩ :=
    normalize_factors h.prime he hbad.1 hbad.2 hf
  obtain ⟨heq, hp, ⟨v, hv, hv'⟩, w, hw, hw'⟩ := surviving_terms h ha' hb' he'
  have hr' : FullRank (rational (A * B)) := by
    unfold FullRank at hr ⊢
    simp only [support_rational, heq] at hr ⊢
    exact hr
  obtain ⟨x, hx, y, hy, hi⟩ := independent_supports hn hr' ha hb hv hw
  obtain ⟨a, hg, h₁, h₂⟩ := generic_positive_pair hi
    (collisionSet (rational A) ∪ collisionSet (rational B))
  exact vertex_product_contra hp hv' hw' (a := a)
    (fun _ hm => hg _ (Finset.mem_union_left _ hm))
    (fun _ hm => hg _ (Finset.mem_union_right _ hm)) hx hy h₁ h₂

theorem MonomialAt.stableAlong (h : MonomialAt F p) (hn : 2 ≤ n)
    (hr : FullRank (rational F)) (a : Vec n) : StableAlong (rational F) a := by
  intro B hb _
  rw [← rational_pull]
  exact (h.pull hb).irreducible hn (by rw [rational_pull]; exact hr.pull hb)

/-- Even before removing cyclotomic factors, the generic specialization
is irreducible over the rationals. -/
theorem MonomialAt.generic (h : MonomialAt F p) (hn : 2 ≤ n)
    (hr : FullRank (rational F)) :
    Outside (fun a => Irreducible (spec a (rational F))) := by
  have hn' : 0 < n := by omega
  have hi := h.irreducible hn hr
  obtain ⟨M, hM⟩ := outside_flip_bound (rational F)
  have hg : Outside (Generic (collisionSet (rational F))) := ⟨_, fun _ ha => ha⟩
  refine ((hg.and (h.no_reciprocal hn' hr)).and (hM.and
    (outside_partial hn' (rational F) M))).mono ?_
  rintro a ⟨⟨ha, hrec⟩, hb, hc⟩
  have hne := spec_ne_zero hi.ne_zero ha
  apply hrec.irreducible_of_split dvd_rfl (fun hu => hi.not_isUnit (isUnit_of_spec ha hu))
  apply reciprocalSplit_of_partial hne
  intro A B he
  exact hc (h.stableAlong hn hr a) _ (hb A B he) (by rw [he, flip_identity])

theorem theoremA_of_single_prime (hn : 2 ≤ n) (hr : FullRank (rational F))
    (h : MonomialAt F p) :
    Irreducible (rational F) ∧ Conclusion (rational F) ∧
      ∀ e : ℕ, 0 < e → FiniteRule (rational F) e := by
  have hi := h.generic hn hr
  exact ⟨h.irreducible hn hr, conclusion_of_irreducible_spec hn hr hi,
    fun _ he => finite_rule_of_irreducible_spec hn hr hi he⟩

end Schinzel
