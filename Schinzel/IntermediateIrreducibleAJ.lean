module

public import Schinzel.IntermediateClosedRoot

@[expose] public section

/-!
# Reduction to an irreducible singular local equation

The remaining local input is needed only for irreducible monic
equations in the complete local ring. In particular, reducible
equations with no simple point on the special fibre are handled by
descent to any proper monic factor of positive degree.
-/

namespace Schinzel.Toric
open Polynomial

variable {K L : Type*} [Field K] [Field L]

def IrreducibleLocalAJ (L : Type*) [Field L] : Prop :=
  ∀ p : Polynomial (MvPowerSeries (Option Unit) L), p.Monic → Irreducible p →
    3 ≤ p.natDegree → NormalCrossings p.discr →
    (∀ a, (p.map MvPowerSeries.constantCoeff).IsRoot a →
      (p.map MvPowerSeries.constantCoeff).derivative.eval a = 0) → SeriesRoot p

theorem seriesRoot_of_irreducible [IsAlgClosed L] [CharZero L]
    (h : IrreducibleLocalAJ L) (p : Polynomial (MvPowerSeries (Option Unit) L))
    (hm : p.Monic) (hp : 0 < p.natDegree) (ho : NormalCrossings p.discr) : SeriesRoot p := by
  let _ : IsDomain (MvPowerSeries (Option Unit) L) := NoZeroDivisors.to_isDomain _
  let _ := charZero_of_injective_algebraMap
    (show Function.Injective (algebraMap L (MvPowerSeries (Option Unit) L)) from
      MvPowerSeries.C_injective)
  induction hd : p.natDegree using Nat.strong_induction_on generalizing p with
  | ind d ih =>
    by_cases h1 : p.natDegree = 1
    · rw [hm.eq_X_add_C h1]
      apply seriesRoot_of_root (f := -p.coeff 0)
      rw [Polynomial.IsRoot.def,eval_add,eval_X,eval_C,neg_add_cancel]
    by_cases h2 : p.natDegree = 2
    · exact ⟨2,two_ne_zero,quadratic_crossings hm h2 ho⟩
    by_cases hi : Irreducible p
    · by_cases hs : ∃ a, (p.map MvPowerSeries.constantCoeff).IsRoot a ∧
          (p.map MvPowerSeries.constantCoeff).derivative.eval a ≠ 0
      · obtain ⟨a,ha,hu⟩ := hs
        obtain ⟨x,hx⟩ := formal_factor_root hm ha hu
        exact seriesRoot_of_root hx
      push Not at hs
      exact h p hm hi (by omega) ho hs
    rw [hm.irreducible_iff_natDegree] at hi
    have hp1 : p ≠ 1 := by
      intro he
      rw [he,natDegree_one] at hp
      omega
    rw [and_iff_right hp1] at hi
    push Not at hi
    obtain ⟨f,g,hf,hg,rfl,hdf,hdg⟩ := hi
    rw [hf.natDegree_mul hg] at hd
    have hfd := Nat.pos_of_ne_zero hdf
    have hgd := Nat.pos_of_ne_zero hdg
    have hc := ho.of_dvd (monic_discr_dvd_mul hf hg hfd hgd)
    obtain ⟨m,hm',x,hx⟩ := ih f.natDegree (by omega) f hf hfd hc rfl
    refine ⟨m,hm',x,?_⟩
    rw [Polynomial.map_mul,Polynomial.IsRoot.def,eval_mul]
    exact mul_eq_zero_of_left hx _

theorem higher_of_irreducible [IsAlgClosed L] [CharZero L]
    (h : IrreducibleLocalAJ L) : HigherLocalAJ L :=
  fun p hm hd ho _ => seriesRoot_of_irreducible h p hm (by omega) ho

theorem cornerRoots_of_irreducible [CharZero K]
    (h : IrreducibleLocalAJ (AlgebraicClosure K)) : CornerRoots K :=
  cornerRoots_of_higher (higher_of_irreducible h)

end Schinzel.Toric
