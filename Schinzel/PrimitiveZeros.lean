module

public import Schinzel.CorePower
public import Schinzel.PowerCoprime
public import Schinzel.TransferRelations

@[expose] public section

/-!
# Common zeros on primitive directions

The finite exceptional set is unchanged on dividing a direction by
its content. A common zero on the original line maps to a common zero
on the primitive line by raising it to that content.
-/

namespace Schinzel
open scoped Polynomial

theorem commonZeros_of_primitive {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n)
    (h : ∀ F G : Laurent K n, Irreducible F → Irreducible G → ¬Associated F G →
      ∃ N : ℕ, ∀ a : Vec n, NoShortRelation N a → coordGcd a = 1 →
        ∀ p : K[X], Irreducible p → p.coeff 0 ≠ 0 → RankOne.NonTorsion p →
          p.toLaurent ∣ spec a F → ¬ p.toLaurent ∣ spec a G) : CommonZeros K n := by
  intro F G hf hg hfg
  obtain ⟨N, hN⟩ := h F G hf hg hfg
  have hne : Outside (fun a => spec a F ≠ 0) :=
    ⟨collisionSet F, fun _ => spec_ne_zero hf.ne_zero⟩
  obtain ⟨M, hM⟩ := (eventually_generic_iff _).mp hne
  apply (eventually_generic_iff _).mpr
  refine ⟨max M N + 1, ?_⟩
  intro a ha x hx hy
  have ha0 : a ≠ 0 := by
    rintro rfl
    have hlt := ha.lt_radius hn (Nat.succ_pos _)
    simp [radius] at hlt
  have hb := (noShortRelation_primitivePart_iff a).mpr ha
  have hF := hM _ (fun v hv hbox => hb v hv fun i => (hbox i).trans (by omega))
  have hc := isCoprime_core_of_no_common hF (hN _ (fun v hv hbox =>
    hb v hv fun i => (hbox i).trans (by omega)) (primitivePart_coprime ha0))
  rw [← coordGcd_smul_primitivePart a, spec_smul, eval₂_power, zpow_natCast] at hx hy
  have ht : ∃ m : ℕ, 0 < m ∧ (x ^ coordGcd a) ^ m = 1 := by
    by_contra hnt
    exact laurent_isCoprime_iff.mp hc _
      (((isCore_core hF).eval₂_eq_zero_iff _).mpr ⟨hx, hnt⟩) hy
  obtain ⟨m, hm, he⟩ := ht
  exact ⟨coordGcd a * m, Nat.mul_pos (coordGcd_pos ha0) hm, (pow_mul ..).trans he⟩

end Schinzel
