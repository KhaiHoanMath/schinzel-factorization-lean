module

public import Schinzel.ToricPuiseuxSlope

@[expose] public section

/-!
# Newton–Puiseux for a monic equation over a formal disc

Translate the variable to put the sum of the roots at zero, take
the first Newton slope, and divide the roots by the corresponding
power of the parameter. One lower coefficient is then a unit.
Hensel lifting gives two factors of strictly smaller degree.
The argument includes repeated roots.
-/

namespace Schinzel.Toric
open Polynomial

variable {L : Type*} [Field L]

namespace Puiseux

def Resolves (p : (PowerSeries L)[X]) : Prop :=
  ∃ m : ℕ, ∃ hm : m ≠ 0, (p.map (PowerSeries.expand m hm).toRingHom).Splits

variable {p q : (PowerSeries L)[X]}

lemma resolves_of_splits (hs : p.Splits) : Resolves p :=
  ⟨1,one_ne_zero,hs.map _⟩

private lemma expand_twice {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (p : (PowerSeries L)[X]) :
    p.map (PowerSeries.expand (m*n) (mul_ne_zero hm hn)).toRingHom =
      (p.map (PowerSeries.expand n hn).toRingHom).map (PowerSeries.expand m hm).toRingHom := by
  rw [Polynomial.map_map]
  exact congrArg (fun e => p.map e) (RingHom.ext (PowerSeries.expand_mul m hm n hn))

lemma Resolves.mul (hp : Resolves p) (hq : Resolves q) : Resolves (p*q) := by
  obtain ⟨m,hm,hs⟩ := hp
  obtain ⟨n,hn,ht⟩ := hq
  refine ⟨m*n,mul_ne_zero hm hn,?_⟩
  rw [Polynomial.map_mul]
  apply Splits.mul
  · have he : (PowerSeries.expand (m*n) (mul_ne_zero hm hn) (R := L)).toRingHom =
        (PowerSeries.expand (n*m) (mul_ne_zero hn hm)).toRingHom := by
      simp only [mul_comm m n]
    rw [he,expand_twice hn hm]
    exact hs.map _
  · rw [expand_twice hm hn]
    exact ht.map _

lemma resolves_of_translation {r : PowerSeries L} (h : Resolves (taylor r p)) :
    Resolves p := by
  obtain ⟨m,hm,hs⟩ := h
  refine ⟨m,hm,?_⟩
  rw [map_taylor] at hs
  have hu := hs.taylor (-((PowerSeries.expand m hm).toRingHom r))
  rwa [taylor_taylor,neg_add_cancel,taylor_zero] at hu

lemma resolves_of_scale {m : ℕ} {hm : m ≠ 0} {a : PowerSeries L}
    (he : p.map (PowerSeries.expand m hm).toRingHom = q.scaleRoots a)
    (hq : q.Monic) (hs : Resolves q) : Resolves p := by
  obtain ⟨n,hn,ht⟩ := hs
  refine ⟨n*m,mul_ne_zero hn hm,?_⟩
  rw [expand_twice hn hm,he,map_scaleRoots _ _ _ (by rw [hq.leadingCoeff,map_one]; exact one_ne_zero)]
  exact ht.scaleRoots _

variable [IsAlgClosed L] [CharZero L]

theorem resolves (p : (PowerSeries L)[X]) (hp : p.Monic) : Resolves p := by
  induction hdeg : p.natDegree using Nat.strong_induction_on generalizing p with
  | ind d ih =>
    by_cases hzero : p.natDegree = 0
    · rw [hp.natDegree_eq_zero.mp hzero]
      exact resolves_of_splits (by rw [← C_1]; exact Splits.C _)
    by_cases hone : p.natDegree = 1
    · rw [hp.eq_X_add_C hone,← sub_neg_eq_add,← map_neg]
      exact resolves_of_splits (Splits.X_sub_C _)
    have hu : IsUnit (p.natDegree : PowerSeries L) := by
      rw [PowerSeries.isUnit_iff_constantCoeff,map_natCast,isUnit_iff_ne_zero,Nat.cast_ne_zero]
      exact hzero
    obtain ⟨b,hb⟩ := hu.exists_right_inv
    let r := b * -p.nextCoeff
    let A := taylor r p
    have hA : A.Monic := by rw [Monic,leadingCoeff_taylor,hp.leadingCoeff]
    have hdegA : A.natDegree = d := (natDegree_taylor p r).trans hdeg
    have hz : A.nextCoeff = 0 := by
      rw [nextCoeff_taylor hp (by omega)]
      unfold r
      rw [← mul_assoc,hb,one_mul,add_neg_cancel]
    apply resolves_of_translation (r := r)
    change Resolves A
    by_cases hX : A = X^A.natDegree
    · rw [hX]
      exact resolves_of_splits (Splits.X.pow _)
    obtain ⟨m,hm,Q,a,hQ,hdQ,hzQ,huQ,he⟩ := (first A hA hX).normalize hA hz
    refine resolves_of_scale (m := m) (hm := hm) (a := a) he hQ ?_
    have hn := centered_reducible Q hQ (by omega) hzQ huQ
    rw [hQ.irreducible_iff_natDegree,and_iff_right (hQ.natDegree_pos.mp (by omega))] at hn
    push Not at hn
    obtain ⟨f,g,hf,hg,hfg,df,dg⟩ := hn
    have hd : f.natDegree + g.natDegree = d :=
      (hf.natDegree_mul hg).symm.trans ((congrArg natDegree hfg).trans (hdQ.trans hdegA))
    rw [← hfg]
    exact (ih f.natDegree (by omega) f hf rfl).mul (ih g.natDegree (by omega) g hg rfl)

end Puiseux

theorem puiseux_split [IsAlgClosed L] [CharZero L] (p : Polynomial (PowerSeries L))
    (hp : p.Monic) (_hn : p.discr ≠ 0) :
    ∃ m : ℕ, ∃ hm : m ≠ 0, (p.map (PowerSeries.expand m hm).toRingHom).Splits :=
  Puiseux.resolves p hp

end Schinzel.Toric
