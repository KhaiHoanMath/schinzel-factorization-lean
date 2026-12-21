module

public import Schinzel.LogRange
public import Schinzel.PowerCoprime

@[expose] public section

/-!
# Common zeros up to m^m

A common nontorsion factor has degree greater than m^m while the
two-equation dimension estimate places it below the radius.
-/

namespace Schinzel
open scoped Polynomial
variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {F G : Laurent K n}

theorem log_coprime (hi : Irreducible F) (hg : ¬ F ∣ G) :
    LogRange (fun a => IsCoprime (core (spec a F)) (spec a G)) := by
  have hn : 0 < n := by
    by_contra! h
    obtain rfl := Nat.eq_zero_of_le_zero h
    exact not_irreducible_zero_dim F hi
  have hne : Outside (fun a => spec a F ≠ 0) :=
    ⟨collisionSet F, fun _ => spec_ne_zero hi.ne_zero⟩
  obtain ⟨A, hA⟩ := (eventually_generic_iff _).mp
    (hne.and (outside_common_degree hn hi hg Nat.one_pos))
  obtain ⟨C, hc, hC⟩ := log_common_degree hi hg
  refine ⟨A + C, ?_⟩
  intro m hm a ha hr
  have hpos : 0 < m := by omega
  have hl : A ≤ (A + C) * m^3 :=
    (Nat.le_add_right ..).trans (Nat.le_mul_of_pos_right _ (by positivity))
  obtain ⟨hF, hsmall⟩ := hA a (fun v hv h => ha v hv fun i => (h i).trans hl)
  apply isCoprime_core_of_no_common hF
  intro p hp h0 ht hf hd
  have hlo := hC m hpos a (fun v hv h => ha v hv fun i =>
    (h i).trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..))) p hp h0 ht hf hd
  have hup := hsmall p h0 hf hd
  rw [one_mul] at hup
  exact hlo.not_ge (hup.le.trans hr)

end Schinzel
