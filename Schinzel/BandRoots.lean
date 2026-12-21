module

public import Schinzel.WeightBand
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

/-!
# Nonzero roots in terms of support width

Removing the lowest power of X preserves all nonzero roots. Thus a
weighted interval bounds their number by its width divided by the
weight, even if the displacement of the interval is much larger.
-/

namespace Schinzel
open Polynomial
variable {K L : Type*} [Field K] [Field L]
  {q d : ℕ} {lo hi : ℤ} {P : K[X]}

theorem band_roots (hp : P ≠ 0) (hb : WeightBand q lo hi P)
    (z : Fin d → K) (hz : Function.Injective z) (hn : ∀ i, z i ≠ 0)
    (he : ∀ i, P.eval (z i) = 0) : (q : ℤ) * (d : ℤ) ≤ hi - lo := by
  have hlo := (hb _ (natTrailingDegree_mem_support_of_ne_zero hp)).1
  have hhi := (hb _ (natDegree_mem_support_of_ne_zero hp)).2
  have hdv : X ^ P.natTrailingDegree ∣ P :=
    X_pow_dvd_iff.mpr fun _ h => coeff_eq_zero_of_lt_natTrailingDegree h
  obtain ⟨Q, hQ⟩ := hdv
  have hprod : X ^ P.natTrailingDegree * Q ≠ 0 := hQ.symm.trans_ne hp
  have hne : Q ≠ 0 := right_ne_zero_of_mul hprod
  have hdeg : P.natDegree = P.natTrailingDegree + Q.natDegree := by
    exact (congrArg natDegree hQ).trans
      ((natDegree_mul (left_ne_zero_of_mul hprod) hne).trans (by rw [natDegree_X_pow]))
  have heval (i : Fin d) : Q.eval (z i) = 0 := by
    have h := he i
    rw [hQ, eval_mul, eval_pow, eval_X] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (hn i))
  have hcard : d ≤ Q.natDegree := by
    by_contra! h
    exact hne (eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q hz heval
      (by rwa [Fintype.card_fin]))
  have hle : P.natTrailingDegree + d ≤ P.natDegree :=
    (Nat.add_le_add_left hcard _).trans_eq hdeg.symm
  have hmul : (q : ℤ) * (P.natTrailingDegree + d : ℤ) ≤ (q : ℤ) * (P.natDegree : ℤ) := by
    exact_mod_cast Nat.mul_le_mul_left q hle
  rw [mul_add] at hmul
  omega

/-- The nodes can lie in an arbitrary extension of the coefficient field. -/
theorem band_roots_eval₂ (φ : K →+* L) (hp : P ≠ 0) (hb : WeightBand q lo hi P)
    (z : Fin d → L) (hz : Function.Injective z) (hn : ∀ i, z i ≠ 0)
    (he : ∀ i, P.eval₂ φ (z i) = 0) : (q : ℤ) * (d : ℤ) ≤ hi - lo :=
  band_roots ((Polynomial.map_ne_zero_iff φ.injective).mpr hp)
    (fun k hk => hb k (support_map_subset φ P hk)) z hz hn (fun i => by rw [eval_map, he])

end Schinzel
