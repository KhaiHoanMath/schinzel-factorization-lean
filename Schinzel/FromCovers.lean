module

public import Schinzel.SmallPowers

@[expose] public section

/-!
# A sufficient set of inputs for Theorem A

This route replaces the stable-line assertion by estimates for cyclic covers.
The latter estimates concern the actual degrees of the factors of the ordinary
polynomial obtained on the line. Their geometric construction is still needed.
-/

noncomputable section
namespace Schinzel
open Polynomial
variable {K : Type*} [Field K] {n : ℕ}

/-- Data used for one stable direction. Write b = g a and represent the
nontorsion part in direction a by an ordinary polynomial f. The range of the
estimates on covers must reach the cutoff for prime powers in the root field. -/
def LineCovers (J : Laurent K n) (b : Vec n) : Prop :=
  ∃ (a : Vec n) (g M : ℕ) (f : K[X]),
    0 < g ∧ b = (g : ℤ) • a ∧ spec a J ≠ 0 ∧
    Associated (core (spec a J)) (toLaurent f) ∧ f.coeff 0 ≠ 0 ∧
    4 ≤ M ∧ RootBound f M ∧
    ∀ t : ℕ, 0 < t → t ∣ g → t ≤ M → Covers (expand K t f)

theorem LineCovers.irreducible {J : Laurent K n} {b : Vec n} (h : LineCovers J b) :
    Irreducible (core (spec b J)) := by
  obtain ⟨a, g, M, f, hg, rfl, hn, ha, hc, hM, hb, ht⟩ := h
  exact scaled_of_small_covers hn ha hc hb hM hg ht

def CoverInput (K : Type*) [Field K] (n : ℕ) : Prop :=
  ∀ J : Laurent K n, Irreducible J → FullRank J →
    Outside (fun b => StableAlong J b → LineCovers J b)

theorem CoverInput.line (h : CoverInput K n) : LineTheorem K n :=
  fun J hj hr => (h J hj hr).mono fun _ hc hs => (hc hs).irreducible

/-- The reduction through cyclic covers. The common-zero hypothesis is
needed only from dimension three onwards. -/
theorem theoremA_of_covers [NumberField K]
    (hD : ∀ r : ℕ, 2 ≤ r → r ≤ n → ∀ F : Laurent K r, Irreducible F →
      NonTorsion F → FullRank F → ComponentDescription F)
    (hz : ∀ r : ℕ, 3 ≤ r → r ≤ n → CommonZeros K r)
    (hc : ∀ r : ℕ, 2 ≤ r → r ≤ n → CoverInput K r) : TheoremA K n := by
  apply theoremA_of_inputs
  intro r hr hn
  refine ⟨hD r hr hn, ?_, (hc r hr hn).line⟩
  rcases hr.eq_or_lt with he | hl
  · subst r
    exact commonZeros_plane K
  · exact hz r hl hn

end Schinzel
