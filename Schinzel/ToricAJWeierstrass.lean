module

public import Schinzel.ToricAJClosed
public import Schinzel.ToricAJCenter
public import Schinzel.ToricAJFull

@[expose] public section

/-!
# Reduction to the Weierstrass case of Abhyankar–Jung

Only one branch of a centered irreducible equation of degree at
least three is needed. Its lower coefficients vanish at the closed
point. Conversely, a splitting after a simultaneous power substitution
immediately gives such a branch.
-/

namespace Schinzel.Toric
open Polynomial

variable {L : Type*} [Field L]

/-- The one-root form for an irreducible distinguished polynomial. -/
def WeierstrassAJ (L : Type*) [Field L] : Prop :=
  ∀ p : Polynomial (MvPowerSeries (Option Unit) L), p.Monic → Irreducible p →
    3 ≤ p.natDegree → NormalCrossings p.discr → p.nextCoeff = 0 →
    p.map MvPowerSeries.constantCoeff = X ^ p.natDegree → SeriesRoot p

theorem ClassicalAJ.weierstrass (h : ClassicalAJ L) : WeierstrassAJ L := by
  intro p hp _ hd ho _ _
  obtain ⟨m,hm,hs⟩ := h p hp ho
  refine ⟨m,hm,hs.exists_eval_eq_zero ?_⟩
  apply ne_of_gt
  rw [← natDegree_pos_iff_degree_pos,hp.natDegree_map]
  omega

variable [IsAlgClosed L] [CharZero L]

theorem centered_closed (p : Polynomial (MvPowerSeries (Option Unit) L))
    (hp : p.Monic) (hi : Irreducible p) (hd : 2 ≤ p.natDegree)
    (hz : p.nextCoeff = 0) :
    p.map MvPowerSeries.constantCoeff = X ^ p.natDegree := by
  have hl : ∀ i < p.natDegree, ¬ IsUnit (p.coeff i) := fun i hi' hu =>
    centered_reducible p hp hd hz ⟨i,hi',hu⟩ hi
  ext i
  rw [coeff_map,coeff_X_pow]
  rcases lt_trichotomy i p.natDegree with h|h|h
  · rw [ite_eq_right h.ne]
    exact not_ne_iff.mp fun hn => hl i h
      (MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hn))
  · rw [h,hp.coeff_natDegree,map_one,ite_eq_left rfl]
  · rw [ite_eq_right h.ne',coeff_eq_zero_of_natDegree_lt h,map_zero]

theorem WeierstrassAJ.irreducibleLocalAJ (h : WeierstrassAJ L) : IrreducibleLocalAJ L :=
  IrreducibleLocalAJ.of_centered fun p hp hi hd ho hz =>
    h p hp hi hd ho hz (centered_closed p hp hi (by omega) hz)

theorem WeierstrassAJ.classicalAJ (h : WeierstrassAJ L) : ClassicalAJ L :=
  h.irreducibleLocalAJ.classicalAJ

theorem weierstrassAJ_iff : WeierstrassAJ L ↔ ClassicalAJ L :=
  ⟨WeierstrassAJ.classicalAJ,ClassicalAJ.weierstrass⟩

end Schinzel.Toric
