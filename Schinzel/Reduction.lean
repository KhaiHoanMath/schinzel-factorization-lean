module

public import Schinzel.Separation

@[expose] public section

/-!
# Reduction of Theorem A to the stable-line assertion

Only the separation of entire nontorsion parts is needed in the last
step. It follows from a dimension bound and the torsion detector. In
particular the higher-dimensional common-zero theorem is not a hypothesis
of this reduction.
-/

noncomputable section
namespace Schinzel
variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {F : Laurent K n}

/-- The same finite list of isogenies works for all generic directions. -/
theorem finite_rule_of_line (hn : 2 ≤ n) (hf : Irreducible F) (hr : FullRank F)
    (hl : LineTheorem K n) : FiniteRule F (modulus hr) := by
  apply finite_rule_of_fixed (Smith.uniform_list_second.{_,0,0} (F := F) hn hr).1
  intro U hU
  refine fixed_isogeny_of_separation hf hU (countComparison_second hf hr) ?_ ?_
  · intro l hi hd hp
    have hs := separate_fullRank_list hn hi
      (fun J hj => fullRank_factor hU hf hr (hi J hj) (hd J hj)) hp
    exact hs.mono fun _ h _ => h
  · intro J hj hd
    exact hl J hj (fullRank_factor hU hf hr hj hd)

/-- Both assertions of Theorem A follow from irreducibility on stable
lines in ranks two through n. -/
theorem theoremA_of_lines_only
    (hl : ∀ r : ℕ, 2 ≤ r → r ≤ n → LineTheorem K r) : TheoremA K n := by
  intro F hf ht
  refine ⟨reduce_to_full_rank hf ht ?_, fun hn hr => finite_rule_of_line hn hf hr
    (hl n hn le_rfl)⟩
  intro r h2 hr P hp _ hs
  exact (finite_rule_of_line h2 hp hs (hl r h2 hr)).forget

/-- A sufficient version phrased in terms of degree estimates on covers. -/
theorem theoremA_of_covers_only
    (hc : ∀ r : ℕ, 2 ≤ r → r ≤ n → CoverInput K r) : TheoremA K n :=
  theoremA_of_lines_only fun r h2 hr => (hc r h2 hr).line

end Schinzel

