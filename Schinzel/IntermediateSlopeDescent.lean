module

public import Schinzel.IntermediateSlopeNormalize
public import Schinzel.ToricAJScaleCross
public import Schinzel.ToricAJClosed

@[expose] public section

/-!
# Descent to a smaller degree

The first slope supplies a substitution after which, up to a common
scaling of the roots, the equation has a proper factor. Discriminant
divisibility preserves the crossing condition. A formal root of this
factor gives one for the original equation.
-/

namespace Schinzel.Toric
open Polynomial
variable {L : Type*} [Field L]
    {p q : Polynomial (MvPowerSeries (Option Unit) L)}

lemma SeriesRoot.of_scaled {m : ℕ} {hm : m ≠ 0} {a : MvPowerSeries (Option Unit) L}
    (h : SeriesRoot q) (he : p.map (MvPowerSeries.expand m hm).toRingHom = q.scaleRoots a) :
    SeriesRoot p := by
  obtain ⟨k,hk,x,hx⟩ := h
  let e := (MvPowerSeries.expand (σ := Option Unit) (R := L) k hk).toRingHom
  have hc : (MvPowerSeries.expand (k*m) (mul_ne_zero hk hm)).toRingHom =
      e.comp (MvPowerSeries.expand m hm).toRingHom :=
    RingHom.ext (MvPowerSeries.expand_mul k hk m hm)
  refine ⟨k*m,mul_ne_zero hk hm,e a * x,?_⟩
  rw [hc,← Polynomial.map_map,he,Polynomial.IsRoot.def,eval_map]
  exact scaleRoots_eval₂_eq_zero e ((eval_map _ _).symm.trans hx)

lemma SeriesRoot.of_dvd (h : SeriesRoot q) (hd : q ∣ p) : SeriesRoot p := by
  obtain ⟨k,hk,x,hx⟩ := h
  exact ⟨k,hk,x,hx.dvd (Polynomial.map_dvd _ hd)⟩

variable [CharZero L]

lemma smaller_factor (hm : p.Monic) (hd : 0 < p.natDegree) (ho : NormalCrossings p.discr)
    (hi : ¬ Irreducible p) :
    ∃ f : Polynomial (MvPowerSeries (Option Unit) L),
      f.Monic ∧ 0 < f.natDegree ∧ f.natDegree < p.natDegree ∧
      NormalCrossings f.discr ∧ f ∣ p := by
  let _ : IsDomain (MvPowerSeries (Option Unit) L) := NoZeroDivisors.to_isDomain _
  let _ := charZero_of_injective_ringHom
    (MvPowerSeries.C_injective (σ := Option Unit) (R := L))
  have hp1 : p ≠ 1 := by
    intro he
    rw [he,natDegree_one] at hd
    omega
  rw [hm.irreducible_iff_natDegree,and_iff_right hp1] at hi
  push Not at hi
  obtain ⟨f,g,hf,hg,rfl,hdf,hdg⟩ := hi
  have hfd := Nat.pos_of_ne_zero hdf
  have hgd := Nat.pos_of_ne_zero hdg
  exact ⟨f,hf,hfd,by rw [hf.natDegree_mul hg]; omega,
    ho.of_dvd (monic_discr_dvd_mul hf hg hfd hgd),dvd_mul_right _ _⟩

lemma LeastSlope.descent [IsAlgClosed L] (hs : LeastSlope p) (hp : p.Monic)
    (hd : 2 ≤ p.natDegree) (ho : NormalCrossings p.discr) (hz : p.nextCoeff = 0) :
    ∃ f : Polynomial (MvPowerSeries (Option Unit) L), f.Monic ∧ 0 < f.natDegree ∧
      f.natDegree < p.natDegree ∧ NormalCrossings f.discr ∧ (SeriesRoot f → SeriesRoot p) := by
  let _ : IsDomain (MvPowerSeries (Option Unit) L) := NoZeroDivisors.to_isDomain _
  obtain ⟨m,hm,q,a,hq,hqd,hqz,hqu,he⟩ := hs.normalize hp hz
  have hqo : NormalCrossings q.discr := by
    apply normalCrossings_scale hq (by omega) a
    rw [← he,monic_discr_map hp]
    exact ho.expand hm
  obtain ⟨f,hf,hfd,hlt,hfo,hdiv⟩ := smaller_factor hq (by omega) hqo
    (centered_reducible q hq (by omega) hqz hqu)
  exact ⟨f,hf,hfd,hlt.trans_eq hqd,hfo,fun hr => (hr.of_dvd hdiv).of_scaled he⟩

end Schinzel.Toric
