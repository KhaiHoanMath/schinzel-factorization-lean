module

public import Schinzel.UnitObstruction
public import Schinzel.AbsoluteOrbit
public import Schinzel.ConjugateInverse
public import Schinzel.Separation

@[expose] public section

/-!
# Inversion and the absolute norm

A reciprocal absolute minimal polynomial forces the whole irreducible
line core to divide a reflected rational equation. Generic separation
then forces divisibility already on the torus.
-/

noncomputable section
namespace Schinzel
open Polynomial AddMonoidAlgebra
variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {J : Laurent K n}

/-- This condition concerns the equation over all embeddings of the
coefficient field. It allows the norm to contain repeated factors. -/
def AbsoluteReciprocal (J : Laurent K n) : Prop :=
  J ∣ mapRingHom (Vec n) (algebraMap ℚ K) (rationalNorm (mirror J))

/-- A rational multiple whose reflection is not a multiple of J rules
out large primes, without a hypothesis on the other conjugates of J. -/
theorem torsion_bound_of_rational_multiple (hn : 2 ≤ n) (hj : Irreducible J)
    (hr : FullRank J) {Q : Laurent ℚ n}
    (hd : J ∣ mapRingHom (Vec n) (algebraMap ℚ K) Q)
    (hm : ¬ J ∣ mirror (mapRingHom (Vec n) (algebraMap ℚ K) Q)) :
    TorsionRatioBound J := by
  apply (torsion_iff_small_units hj.ne_zero).mpr
  have hne : Outside (fun a => spec a J ≠ 0) :=
    ⟨collisionSet J, fun _ => spec_ne_zero hj.ne_zero⟩
  refine ⟨2, by norm_num, 0, (hne.and (outside_core_not_dvd hn hj hr hm)).mono ?_⟩
  rintro a ⟨ha, hb⟩ _ _ f hf _ he _ p z _ hz hu
  have e : spec a (mapRingHom (Vec n) (algebraMap ℚ K) Q) =
      mapRingHom ℤ (algebraMap ℚ K) (spec a Q) :=
    (DFunLike.congr_fun (mapRingHom_comp_mapDomainRingHom (algebraMap ℚ K) (line a)) Q).symm
  exfalso
  apply hb
  rw [spec_mirror, e]
  apply he.dvd.trans
  apply dvd_power_neg_one_of_reciprocal hz hu.ne hu.integral hu.reciprocal
  rw [← e]
  exact he.symm.dvd.trans ((isCore_core ha).dvd.trans (map_dvd (spec a) hd))

theorem torsion_bound_of_not_absolute (hn : 2 ≤ n) (hj : Irreducible J)
    (hr : FullRank J) (h : ¬AbsoluteReciprocal J) : TorsionRatioBound J := by
  apply torsion_bound_of_rational_multiple hn hj hr (dvd_rationalNorm J)
  unfold AbsoluteReciprocal at h
  rw [← mirror_rationalNorm, mirror, laurent_map_pull] at h
  exact h

theorem lineTheorem_iff_small_reciprocal (hn : 2 ≤ n) :
    LineTheorem K n ↔ PrimitiveLines K n ∧
      ∀ J : Laurent K n, Irreducible J → FullRank J → AbsoluteReciprocal J → SmallUnitBound J := by
  rw [lineTheorem_iff_primitive_and_torsion hn]
  refine and_congr_right fun _ => ⟨fun h J hj hr _ =>
    (torsion_iff_small_units hj.ne_zero).mp (h J hj hr), ?_⟩
  intro h J hj hr
  by_cases ha : AbsoluteReciprocal J
  · exact (torsion_iff_small_units hj.ne_zero).mpr (h J hj hr ha)
  · exact torsion_bound_of_not_absolute hn hj hr ha

/-- An equivalent pair of goals in arbitrary dimension, with a
restriction on both the original equation and the power root. -/
theorem theoremA_all_iff_small_reciprocal :
    (∀ n : ℕ, TheoremA K n) ↔ ∀ n : ℕ, 2 ≤ n → PrimitiveLines K n ∧
      ∀ J : Laurent K n, Irreducible J → FullRank J → AbsoluteReciprocal J → SmallUnitBound J := by
  rw [theoremA_all_iff_lines]
  exact forall_congr' fun _ => forall_congr' fun hn => lineTheorem_iff_small_reciprocal hn

end Schinzel
