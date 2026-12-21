module

public import Schinzel.TransferRelations
public import Schinzel.BoxLower
public import Schinzel.RankOne

@[expose] public section

/-!
# The shortest relation at a point of infinite order

For a nontorsion point on a power line the binomials of its vanishing
ideal are precisely the relations on the direction.
-/

namespace Schinzel
open AddMonoidAlgebra
open scoped Polynomial Matrix

variable {n N : ℕ} {a : Vec n} {K : Type*} [Field K]

theorem shortest_relation (hn : 2 ≤ n) (ha : NoShortRelation N a) :
    ∃ D : ℕ, N ≤ D ∧ NoShortRelation D a ∧
      ∃ v : Vec n, v ≠ 0 ∧ inBox (D+1) v ∧ line a v = 0 := by
  classical
  have he : ∃ t, ¬NoShortRelation t a :=
    ⟨radius a + 1, fun h => by have := h.lt_radius hn (Nat.succ_pos _); omega⟩
  have hl : N < Nat.find he := by
    by_contra! h
    exact Nat.find_spec he (fun v hv h' => ha v hv fun i => (h' i).trans h)
  refine ⟨Nat.find he - 1, by omega, of_not_not (Nat.find_min he (by omega)), ?_⟩
  have h := Nat.find_spec he
  rw [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find he)]
  by_contra hnone
  apply h
  exact fun v hv hs hz => hnone ⟨v,hv,hs,hz⟩

theorem lineEval_binomial {p : K[X]} [hi : Fact (Irreducible p)] (hp : p.coeff 0 ≠ 0)
    (ht : RankOne.NonTorsion p) (a v : Vec n) :
    lineEvalPoly a p hp (single v 1 - 1) = 0 ↔ line a v = 0 := by
  rw [map_sub, map_one, sub_eq_zero, lineEvalPoly_monomial]
  change (rootUnit p hp ^ line a v).val = 1 ↔ _
  refine ⟨fun h => ?_, fun h => by rw [h, zpow_zero]; rfl⟩
  have h' : (rootUnit p hp) ^ line a v = 1 := Units.ext h
  have hu : (rootUnit p hp) ^ (line a v).natAbs = 1 := by
    rcases le_total 0 (line a v) with hpos | hneg
    · rw [← zpow_natCast, Int.natCast_natAbs, abs_of_nonneg hpos, h']
    · rw [← zpow_natCast, Int.natCast_natAbs, abs_of_nonpos hneg, zpow_neg, h', inv_one]
  have hz : (line a v).natAbs = 0 := by
    apply RankOne.root_powers_injective hi.out hp ht
    change (rootUnit p hp).val ^ (line a v).natAbs = (rootUnit p hp).val ^ (0 : ℕ)
    rw [pow_zero, ← Units.val_pow_eq_pow_val, hu, Units.val_one]
  exact Int.natAbs_eq_zero.mp hz

end Schinzel
