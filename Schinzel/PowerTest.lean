module

public import Schinzel.Capelli
public import Schinzel.Binomial

@[expose] public section

/-!
# Prime and quartic tests for power substitutions

For an irreducible f, the substitutions at primes dividing g detect all
obstructions to the irreducibility of f(X^g), with one extra test at 4
when g is divisible by 4. The tests take place over the original field.
-/

namespace Schinzel
open Polynomial

variable {K : Type*} [Field K] {f : K[X]} {g : ℕ}

/-- The finite power test. Apply Capelli's lemma to all substitutions
using the same root of f. -/
theorem irreducible_expand_of_tests (hf : Irreducible f) (hg : 0 < g)
    (hp : ∀ p : ℕ, p.Prime → p ∣ g → Irreducible (expand K p f))
    (h4 : 4 ∣ g → Irreducible (expand K 4 f)) : Irreducible (expand K g f) := by
  let : Fact (Irreducible f) := ⟨hf⟩
  apply capelli_iff.mpr
  exact irreducible_binomial_of_tests hg (fun p h d ↦ capelli_iff.mp (hp p h d))
    (fun d ↦ capelli_iff.mp (h4 d))

/-- The prime and quartic tests are also necessary. The original
irreducibility condition accounts for the case g = 1. -/
theorem irreducible_expand_iff_tests (hg : 0 < g) :
    Irreducible (expand K g f) ↔ Irreducible f ∧
      (∀ p : ℕ, p.Prime → p ∣ g → Irreducible (expand K p f)) ∧
      (4 ∣ g → Irreducible (expand K 4 f)) := by
  refine ⟨fun h ↦ ⟨(capelli_expand_iff.mp h).1, ?_, ?_⟩, ?_⟩
  · exact fun _ _ hd ↦ irreducible_expand_of_dvd hd h
  · exact fun hd ↦ irreducible_expand_of_dvd hd h
  · rintro ⟨hf, hp, h4⟩
    exact irreducible_expand_of_tests hf hg hp h4

/-- To test every positive power substitution it suffices to test the
primes and 4. Irreducibility at 4 already implies irreducibility at 1. -/
theorem irreducible_all_expands_iff :
    (∀ g : ℕ, 0 < g → Irreducible (expand K g f)) ↔
      (∀ p : ℕ, p.Prime → Irreducible (expand K p f)) ∧ Irreducible (expand K 4 f) := by
  refine ⟨fun h ↦ ⟨fun p hp ↦ h p hp.pos, h 4 (by decide)⟩, ?_⟩
  rintro ⟨hp, h4⟩ g hg
  exact irreducible_expand_of_tests (capelli_expand_iff.mp h4).1 hg
    (fun p h _ ↦ hp p h) (fun _ ↦ h4)

end Schinzel
