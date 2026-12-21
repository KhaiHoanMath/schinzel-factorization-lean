module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.RankNullity

@[expose] public section

/-!
# Completing the evaluation rows on a cover

Take the images of the supplementary rows in the quotient by the
prescribed rows. A basis chosen from these images lifts to a completion.
In particular, when working with coefficient vectors modulo H, the
choice can be made over the original field before extending scalars.
-/

namespace Schinzel
open Module Submodule

variable {ι : Type*} [Fintype ι] {d : ℕ}

theorem complete_card (h : Fintype.card ι ≤ d) :
    Nonempty ((ι ⊕ Fin (d - Fintype.card ι)) ≃ Fin d) := by
  apply Fintype.card_eq.mp
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_of_le h]

theorem complete_rows {K : Type*} [Field K] (p : ι → Fin d → K) (hp : LinearIndependent K p)
    (r : Fin d → Fin d → K) (hr : LinearIndependent K r) :
    ∃ s : Fin (d - Fintype.card ι) → Fin d, LinearIndependent K (Sum.elim p (r ∘ s)) := by
  classical
  let U := span K (Set.range p)
  have hr' : span K (Set.range r) = ⊤ :=
    hr.span_eq_top_of_card_eq_finrank' (by simp)
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K (U.mkQ ∘ r)
  let _ : Fintype κ := Fintype.ofInjective a ha
  have hc : d - Fintype.card ι = Fintype.card κ := by
    rw [← finrank_span_eq_card hli, hspan, Set.range_comp, ← Submodule.map_span, hr',
      Submodule.map_top, LinearMap.range_eq_top.mpr U.mkQ_surjective, finrank_top]
    have he := U.finrank_quotient_add_finrank
    rw [finrank_pi, Fintype.card_fin] at he
    have hu : finrank K U = Fintype.card ι := finrank_span_eq_card hp
    omega
  let e : Fin (d - Fintype.card ι) ≃ κ :=
    Fintype.equivOfCardEq ((Fintype.card_fin _).trans hc)
  exact ⟨a ∘ e, LinearIndependent.sumElim_of_quotient (linearIndependent_span hp) _
    (hli.comp e e.injective)⟩

end Schinzel
