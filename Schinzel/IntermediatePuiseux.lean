module

public import Schinzel.ToricClosedContacts
public import Mathlib.RingTheory.MvPowerSeries.Expand
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

@[expose] public section

/-!
# Descent of exponents in a formal sheet

The substitution Xᵢ ↦ Xᵢᵐ is injective. Its image consists of the
series supported on exponents whose coordinates are divisible by m.
If f is a root after the m-th substitution and expanding f by j
puts it in this image, the corresponding contracted series is a
root after the j-th substitution.
-/

namespace Schinzel.Toric.FormalSheet
open MvPowerSeries

variable {σ K : Type*} [Field K] {m j : ℕ}

theorem expand_injective (hm : m ≠ 0) :
    Function.Injective (expand (σ := σ) (R := K) m hm) := by
  intro f g h
  apply MvPowerSeries.ext
  intro n
  rw [← coeff_expand_smul m hm f,← coeff_expand_smul m hm g,h]

theorem in_image (hm : m ≠ 0) (f : MvPowerSeries σ K)
    (h : ∀ n, coeff n f ≠ 0 → ∀ i, m ∣ n i) :
    ∃ g : MvPowerSeries σ K, expand m hm g = f := by
  let g : MvPowerSeries σ K := fun n => coeff (m • n) f
  refine ⟨g, MvPowerSeries.ext fun n => ?_⟩
  by_cases hd : ∀ i, m ∣ n i
  · let l := n.mapRange (fun a => a/m) (Nat.zero_div m)
    have he : m • l = n := Finsupp.ext fun i => (Nat.eq_mul_of_div_eq_right (hd i) rfl).symm
    rw [← he,coeff_expand_smul]
    rfl
  obtain ⟨i,hi⟩ := not_forall.mp hd
  rw [coeff_expand_of_not_dvd m hm g hi]
  exact (not_ne_iff.mp fun hn => hi (h n hn i)).symm

lemma expanded_image (hm : m ≠ 0) (hj : j ≠ 0) (f : MvPowerSeries σ K)
    (h : ∀ n, coeff n f ≠ 0 → ∀ i, m ∣ j*n i) :
    ∃ g : MvPowerSeries σ K, expand m hm g = expand j hj f := by
  apply in_image hm
  intro n hn i
  obtain ⟨k,hk,hkn⟩ := support_expand_subset j hj f (show n ∈ (expand j hj f).support from hn)
  rw [← hkn]
  exact h k hk i

lemma expand_comm (hm : m ≠ 0) (hj : j ≠ 0) :
    ((expand (σ := σ) (R := K) m hm).toRingHom).comp (expand j hj).toRingHom =
      ((expand j hj).toRingHom).comp (expand m hm).toRingHom := by
  apply RingHom.ext
  intro g
  change expand m hm (expand j hj g) = expand j hj (expand m hm g)
  rw [← expand_mul,← expand_mul]
  congr 2
  exact Nat.mul_comm _ _

theorem descend (P : Polynomial (MvPowerSeries σ K)) (hm : m ≠ 0)
    {f : MvPowerSeries σ K} (hf : (P.map (expand m hm).toRingHom).IsRoot f)
    (hj : j ≠ 0) (h : ∀ n, coeff n f ≠ 0 → ∀ i, m ∣ j*n i) :
    ∃ g, (P.map (expand j hj).toRingHom).IsRoot g := by
  obtain ⟨g,hg⟩ := expanded_image hm hj f h
  refine ⟨g,?_⟩
  apply expand_injective hm
  change ((expand m hm).toRingHom) ((P.map (expand j hj).toRingHom).eval g) = _
  rw [map_zero,← Polynomial.eval_map_apply,Polynomial.map_map,expand_comm hm hj,
    ← Polynomial.map_map]
  change ((P.map (expand m hm).toRingHom).map (expand j hj).toRingHom).eval (expand m hm g) = _
  rw [hg]
  exact (Polynomial.eval_map_apply _ _).trans ((congrArg (expand j hj).toRingHom hf).trans
    (map_zero _))

end Schinzel.Toric.FormalSheet
