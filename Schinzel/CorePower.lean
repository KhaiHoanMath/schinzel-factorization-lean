module

public import Schinzel.Plane

@[expose] public section

/-!
# Torsion removal and power substitutions

A torus point is torsion exactly when its image under a nonzero power map
is torsion. Both pieces of a Laurent factorization therefore pull back to
the corresponding pieces, including multiplicities. The argument works
also in positive characteristic.
-/

noncomputable section

namespace Schinzel
open LaurentPolynomial

variable {K : Type*} [Field K] {P Q : LaurentPolynomial K} {g : ℤ}

theorem RankOne.power_injective (hg : g ≠ 0) :
    Function.Injective (RankOne.power g : LaurentPolynomial K →+* LaurentPolynomial K) :=
  AddMonoidAlgebra.mapDomain_injective (mul_right_injective₀ hg)

theorem RankOne.power_ne_zero (hg : g ≠ 0) (hp : P ≠ 0) :
    RankOne.power g P ≠ 0 :=
  (map_ne_zero_iff _ (RankOne.power_injective hg)).mpr hp

/-- A torsion point cannot become a root of a torsion-free polynomial
after a power substitution. -/
theorem TorsionFreePart.power (h : TorsionFreePart P) (g : ℤ) :
    TorsionFreePart (RankOne.power g P) := by
  apply torsionFreePart_iff.mpr
  rintro x hx ⟨k, hk, he⟩
  rw [eval₂_power] at hx
  apply torsionFreePart_iff.mp h _ hx
  refine ⟨k, hk, ?_⟩
  rw [← zpow_natCast, ← zpow_mul, mul_comm g, zpow_mul, zpow_natCast, he, one_zpow]

/-- Conversely, every preimage of a torsion zero under a nonzero power
map is torsion. -/
theorem TorsionOnly.power (h : TorsionOnly P) (hp : P ≠ 0) (hg : g ≠ 0) :
    TorsionOnly (RankOne.power g P) := by
  apply (torsionOnly_iff (RankOne.power_ne_zero hg hp)).mpr
  intro x hx
  rw [eval₂_power] at hx
  obtain ⟨k, hk, he⟩ := h.root hx
  have hne : g * (k : ℤ) ≠ 0 := mul_ne_zero hg (Int.natCast_ne_zero.mpr hk.ne')
  refine ⟨_, Int.natAbs_pos.mpr hne, pow_natAbs_eq_one.mpr ?_⟩
  rw [zpow_mul, zpow_natCast, he]

/-- Pulling back the original factorization retains multiplicities, even
when the characteristic divides the substitution exponent. -/
theorem IsCore.power (h : IsCore P Q) (hp : P ≠ 0) (hg : g ≠ 0) :
    IsCore (RankOne.power g P) (RankOne.power g Q) := by
  obtain ⟨D, ha, hd⟩ := h.split
  have hn : D ≠ 0 := (mul_ne_zero_iff.mp (ha.ne_zero_iff.mp hp)).2
  refine ⟨h.free.power g, RankOne.power g D, ?_, hd.power hn hg⟩
  rw [← map_mul]
  exact ha.map _

/-- The nontorsion part commutes with signed power substitutions up to a
Laurent unit. -/
theorem core_power (hp : P ≠ 0) (hg : g ≠ 0) :
    Associated (core (RankOne.power g P)) (RankOne.power g (core P)) :=
  (isCore_core (RankOne.power_ne_zero hg hp)).unique ((isCore_core hp).power hp hg)

variable {n : ℕ}

/-- Scaling a specialization direction is a power map on the parameter. -/
theorem spec_smul (g : ℤ) (a : Vec n) (F : Laurent K n) :
    spec (g • a) F = RankOne.power g (spec a F) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => rw [map_add, h₁, h₂, map_add, map_add]
  | single v c =>
    rw [spec_single, spec_single, dotProduct_smul, smul_eq_mul]
    exact AddMonoidAlgebra.mapDomain_single.symm

/-- The imprimitive specialization is obtained from the primitive one by
the same power substitution after torsion factors have been removed. -/
theorem core_spec_smul {a : Vec n} {F : Laurent K n} (hf : spec a F ≠ 0) (hg : g ≠ 0) :
    Associated (core (spec (g • a) F)) (RankOne.power g (core (spec a F))) := by
  rw [spec_smul]
  exact core_power hf hg

/-- Irreducibility in the scaled direction is precisely irreducibility
after the power substitution on the original core. -/
theorem irreducible_core_spec_smul_iff {a : Vec n} {F : Laurent K n}
    (hf : spec a F ≠ 0) (hg : g ≠ 0) :
    Irreducible (core (spec (g • a) F)) ↔ Irreducible (RankOne.power g (core (spec a F))) :=
  ⟨(core_spec_smul hf hg).irreducible, (core_spec_smul hf hg).symm.irreducible⟩

end Schinzel
