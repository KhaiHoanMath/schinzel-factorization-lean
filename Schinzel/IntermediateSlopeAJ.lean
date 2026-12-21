module

public import Schinzel.IntermediateSlopeDescent
public import Schinzel.IntermediateStandardAJ
public import Schinzel.ToricAJCenter
public import Schinzel.ToricAJIdeal

@[expose] public section

/-!
# Abhyankar–Jung from the first slope criterion

We induct on the degree. At each recursive call the factor has
both a normal crossing discriminant and strictly smaller degree.
-/

namespace Schinzel.Toric
open Polynomial

variable {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]

theorem FirstSlope.root (h : FirstSlope L) (p : Polynomial (MvPowerSeries (Option Unit) L))
    (hm : p.Monic) (hd : 0 < p.natDegree) (ho : NormalCrossings p.discr) : SeriesRoot p := by
  induction he : p.natDegree using Nat.strong_induction_on generalizing p with
  | ind d ih =>
    by_cases h1 : p.natDegree = 1
    · rw [hm.eq_X_add_C h1]
      apply seriesRoot_of_root (f := -p.coeff 0)
      rw [Polynomial.IsRoot.def,eval_add,eval_X,eval_C,neg_add_cancel]
    by_cases h2 : p.natDegree = 2
    · exact ⟨2,two_ne_zero,quadratic_crossings hm h2 ho⟩
    by_cases hi : Irreducible p
    · apply centered_enough hm hi (by omega) ho
      intro q hq hqi hqd hqo hqz
      have hs := h q hq hqi (by omega) hqo hqz
      obtain ⟨f,hf,hfd,hlt,hfo,hroot⟩ := hs.descent hq (by omega) hqo hqz
      exact hroot (ih _ (by omega) f hf hfd hfo rfl)
    obtain ⟨f,hf,hfd,hlt,hfo,hdiv⟩ := smaller_factor hm hd ho hi
    exact (ih _ (by omega) f hf hfd hfo rfl).of_dvd hdiv

theorem FirstSlope.classicalAJ (h : FirstSlope L) : ClassicalAJ L := by
  apply IrreducibleLocalAJ.classicalAJ
  intro p hm _ hd ho _
  exact h.root p hm (by omega) ho

theorem MonomialCoefficientIdeal.localAJ (h : MonomialCoefficientIdeal L) :
    LocalAbhyankarJung L := h.firstSlope.classicalAJ.localAJ

end Schinzel.Toric
