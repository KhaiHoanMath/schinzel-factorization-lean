module

public import Schinzel.Descent

@[expose] public section

/-!
# An unconditional family in arbitrary dimension

A Laurent polynomial with support on an affine lattice line can have many
terms and involve every variable. We descend its support one dimension at a
time, keeping track of the finite list of isogenies.
-/

namespace Schinzel

variable {K : Type*} [Field K] {n : ℕ} {F : Laurent K n}

/-- An integral form vanishing on a given direction in dimension at least two. -/
theorem exists_annihilator (hn : 2 ≤ n) (d : Vec n) :
    ∃ f : Vec n →+ ℤ, f ≠ 0 ∧ f d = 0 := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hne : i ≠ j := fun he => Nat.zero_ne_one (Fin.mk.inj he)
  let x (l : Fin n) := Pi.evalAddMonoidHom (fun _ : Fin n => ℤ) l
  by_cases h : d i = 0
  · refine ⟨x i, ?_, h⟩
    intro hz
    have eq := DFunLike.congr_fun hz (Pi.single i 1)
    simp [x] at eq
  refine ⟨d i • x j - d j • x i, ?_, ?_⟩
  · intro hz
    have eq := DFunLike.congr_fun hz (Pi.single j 1)
    simp [x, hne] at eq
    exact h eq
  · simp [x, mul_comm]

theorem OnLine.not_full (h : OnLine F) (hn : 2 ≤ n) : ¬ FullRank F := by
  obtain ⟨o, d, hd⟩ := h
  obtain ⟨f, hf, hz⟩ := exists_annihilator hn d
  intro hr
  obtain ⟨v, hv, w, hw, he⟩ := hr f hf
  obtain ⟨a, rfl⟩ := hd v hv
  obtain ⟨b, rfl⟩ := hd w hw
  exact he (by simp only [map_add, map_zsmul, hz, smul_zero])

/-- Theorem A for every irreducible nontorsion equation supported on
an affine lattice line, in any number of variables. -/
theorem theoremA_onLine [NumberField K] (hf : Irreducible F)
    (ht : NonTorsion F) (hl : OnLine F) : Conclusion F := by
  refine ⟨?_, fun hn hr => (hl.not_full hn hr).elim⟩
  induction n with
  | zero => exact (not_irreducible_zero_dim F hf).elim
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      exact finite_rule_one hf ht
    obtain ⟨U, hu, Q, ha, hQ⟩ := rank_drop_line hf.ne_zero (hl.not_full (by omega))
    obtain ⟨hj, hq⟩ := descend_hypotheses hu ha hf ht
    have h := ih (irreducible_extend_iff.mp hj) (nonTorsion_of_extend hq) (hQ hl)
    exact h.extend.change hu ha

end Schinzel
