module

public import Schinzel.PrimitiveLift
public import Schinzel.StableExtend

@[expose] public section

/-!
# The conjecture in a fixed ambient dimension

A choice of a single nonsingular matrix for each generic primitive
direction already suffices. Neither a bound on its determinant nor a
finite list chosen in advance is needed as input. Passing through an
unused variable transfers the hypothesis to lower dimensions, even
for directions of arbitrary content.
-/

namespace Schinzel
variable {K : Type*} [Field K] {n : ℕ}

/-- A direction-dependent choice on primitive vectors. -/
def PrimitiveFactorization (K : Type*) [Field K] (n : ℕ) : Prop :=
  ∀ F : Laurent K n, Irreducible F → NonTorsion F →
    Outside (fun a => coordGcd a = 1 →
      ∃ (U : Mat n) (b : Vec n) (l : List (Laurent K n)), U.det ≠ 0 ∧ Induces F a U b l)

/-- Here the equation need not have full affine rank. -/
def PrimitiveStability (K : Type*) [Field K] (n : ℕ) : Prop :=
  ∀ F : Laurent K n, Irreducible F → NonTorsion F →
    Outside (fun a => coordGcd a = 1 → StableAlong F a → Irreducible (core (spec a F)))

theorem PrimitiveFactorization.stability (h : PrimitiveFactorization K n) : PrimitiveStability K n := by
  intro F hf ht
  refine (h F hf ht).mono ?_
  intro a ha hg hs
  obtain ⟨U, b, l, hu, hi⟩ := ha hg
  exact hi.irreducible (hs U hu ⟨b, hi.direction⟩)

theorem PrimitiveStability.lower (h : PrimitiveStability K (n+1)) (hn : 0 < n)
    {F : Laurent K n} (hf : Irreducible F) (ht : NonTorsion F) :
    Outside (fun a => StableAlong F a → Irreducible (core (spec a F))) := by
  obtain ⟨S, hS⟩ := h (extend F) (irreducible_extend_iff.mpr hf) (ht.extend hn)
  refine (primitive_lifts hn S).mono ?_
  rintro a ⟨t, ha, hp⟩ hs
  have he := hS (Fin.cons t a) ha hp (stableAlong_extend (by simpa using hs))
  simpa only [spec_extend, Fin.tail_cons] using he

theorem PrimitiveStability.down (h : PrimitiveStability K n) {r : ℕ}
    (hr : 0 < r) (hle : r ≤ n) : PrimitiveStability K r := by
  induction hle with
  | refl => exact h
  | step hle ih =>
    exact ih fun F hf ht => (h.lower (hr.trans_le hle) hf ht).mono fun _ ha _ => ha

variable [NumberField K]

theorem PrimitiveStability.theoremA (h : PrimitiveStability K n) : TheoremA K n := by
  apply theoremA_of_primitive
  intro r h2 hr F hf hF
  exact h.down (by omega : 0 < r) hr F hf (hF.nonTorsion h2 hf)

theorem TheoremA.primitive (h : TheoremA K n) : PrimitiveFactorization K n := by
  intro F hf ht
  obtain ⟨s, hs, N, hN⟩ := (h F hf ht).1
  apply (eventually_generic_iff _).mpr
  refine ⟨N, ?_⟩
  intro a ha _
  obtain ⟨U, hu, b, l, hi⟩ := hN a ha
  exact ⟨U, b, l, hs _ hu, hi⟩

theorem theoremA_iff_primitive_stability :
    TheoremA K n ↔ PrimitiveStability K n :=
  ⟨fun h => h.primitive.stability, PrimitiveStability.theoremA⟩

theorem theoremA_iff_primitive_factorization :
    TheoremA K n ↔ PrimitiveFactorization K n :=
  ⟨TheoremA.primitive, fun h => h.stability.theoremA⟩

theorem TheoremA.lower (h : TheoremA K n) {r : ℕ} (hr : r ≤ n) : TheoremA K r := by
  by_cases he : 0 < r
  · exact (h.primitive.stability.down he hr).theoremA
  have : r = 0 := by omega
  subst r
  exact fun F hf _ => (not_irreducible_zero_dim F hf).elim

theorem theoremA_iff_primitive_ranks :
    TheoremA K n ↔ ∀ r : ℕ, 2 ≤ r → r ≤ n → PrimitiveLines K r :=
  ⟨fun h _ h2 hr => (lineTheorem_iff_primitive h2).mp ((h.lower hr).line h2),
    theoremA_of_primitive⟩

end Schinzel
