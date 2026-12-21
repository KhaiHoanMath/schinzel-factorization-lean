module

public import Schinzel.UniformPrimes

@[expose] public section

/-!
# Necessity of the stable-line assertion

On a stable line the source factorization in Theorem A has exactly one
factor. The identity of the two factorizations therefore yields
irreducibility on that line. Together with the forward implication this
identifies the mathematical content of the missing step.
-/

noncomputable section
namespace Schinzel
open LaurentPolynomial
variable {K : Type*} [Field K] {n : ℕ} {F : Laurent K n}

/-- Full affine rank in dimension at least two excludes every torsion
binomial divisor for an irreducible equation over a number field. -/
theorem FullRank.nonTorsion [NumberField K] (hr : FullRank F) (hn : 2 ≤ n)
    (hf : Irreducible F) : NonTorsion F := by
  intro v hv hd
  have hz : Outside (fun a => spec a F ≠ 0) :=
    ⟨collisionSet F, fun _ => spec_ne_zero hf.ne_zero⟩
  have hgen : Outside (fun a => dotProduct v a ≠ 0) :=
    ⟨{v}, fun _ ha => ha v (Finset.mem_singleton_self _) hv⟩
  obtain ⟨a, ha, hne, hu⟩ :=
    (hgen.and (hz.and (outside_core_nonunit hn hf hr))).exists_direction
  obtain ⟨x, hx⟩ := exists_laurent_zero hu
  obtain ⟨he, hnt⟩ := ((isCore_core hne).eval₂_eq_zero_iff x).mp hx
  have hz' := eval₂_zero_of_dvd (map_dvd (spec a) hd) he
  rw [map_sub, map_one, spec_single, single_eq_C_mul_T, map_one, one_mul, map_sub, map_one,
    eval₂_T, sub_eq_zero] at hz'
  exact hnt ⟨_, Int.natAbs_pos.mpr ha, pow_natAbs_eq_one.mpr (Units.ext hz')⟩

/-- When the source is irreducible, a list inducing the target
factorization must have a single entry. -/
theorem Induces.irreducible {a b : Vec n} {U : Mat n} {l : List (Laurent K n)}
    (h : Induces F a U b l) (hi : Irreducible (pull U F)) :
    Irreducible (core (spec a F)) := by
  have hs := h.source.irreducible hi
  have ht := h.target
  match l with
  | [] => exact (hs.not_isUnit isUnit_one).elim
  | [J] =>
    simp only [List.map_singleton, List.prod_singleton] at ht
    exact ht.symm.irreducible (h.surviving J List.mem_cons_self).2
  | J :: R :: l =>
    have u := (hs.isUnit_or_isUnit (List.prod_cons (a := J) (l := R :: l))).resolve_left
      (h.factors J List.mem_cons_self).not_isUnit
    exact ((h.factors R (by simp)).not_isUnit
      (isUnit_of_dvd_unit (List.dvd_prod List.mem_cons_self) u)).elim

theorem TheoremA.line [NumberField K] (h : TheoremA K n) (hn : 2 ≤ n) :
    LineTheorem K n := by
  intro J hj hr
  obtain ⟨s, hs, N, ha⟩ := (h J hj (hr.nonTorsion hn hj)).1
  apply (eventually_generic_iff _).mpr
  refine ⟨N, fun a hN hst => ?_⟩
  obtain ⟨U, hu, b, l, hi⟩ := ha a hN
  exact hi.irreducible (hst U (hs U hu) ⟨b, hi.direction⟩)

theorem theoremA_all_iff_lines [NumberField K] :
    (∀ n : ℕ, TheoremA K n) ↔ (∀ n : ℕ, 2 ≤ n → LineTheorem K n) :=
  ⟨fun h n => (h n).line, fun h _ => theoremA_of_lines_only fun r hr _ => h r hr⟩

/-- An equivalent formulation of the unrestricted assertion over K.
All bounds in the right-hand side are uniform in the primitive line. -/
theorem theoremA_all_iff_primitive_and_torsion [NumberField K] :
    (∀ n : ℕ, TheoremA K n) ↔
      ∀ n : ℕ, 2 ≤ n → PrimitiveLines K n ∧
        ∀ J : Laurent K n, Irreducible J → FullRank J → TorsionRatioBound J := by
  rw [theoremA_all_iff_lines]
  exact forall_congr' fun _ => forall_congr' fun hn =>
    lineTheorem_iff_primitive_and_torsion hn

end Schinzel
