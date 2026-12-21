module

public import Schinzel.RelativeClasses
public import Mathlib.RingTheory.Polynomial.GaussLemma

@[expose] public section

/-!
# Moving the content away from a prescribed integer

Clear the denominators of the polynomial. Its integral content need
not be principal. Choose an integral representative in the same ideal
class, then realize the change of representative by multiplying the
polynomial by a scalar in the number field.
-/

namespace Schinzel
open Polynomial NumberField
open scoped nonZeroDivisors Pointwise

variable {K : Type*} [Field K] [NumberField K]

private theorem coeff_span_mul {R : Type*} [CommRing R] (a : R) (F : R[X]) :
    Ideal.span (Set.range (C a * F).coeff) =
      Ideal.span {a} * Ideal.span (Set.range F.coeff) := by
  rw [Ideal.span_mul_span, Set.singleton_mul, ← Set.range_comp]
  exact congrArg (fun f : ℕ → R => Ideal.span (Set.range f)) (funext fun _ => coeff_C_mul F)

private theorem coeff_span_ne_zero {R : Type*} [CommRing R] {F : R[X]} (hF : F ≠ 0) :
    Ideal.span (Set.range F.coeff) ≠ 0 := by
  intro h
  rw [Ideal.zero_eq_bot, Ideal.span_eq_bot] at h
  apply hF
  ext i
  rw [coeff_zero]
  exact h _ ⟨i,rfl⟩

private theorem assoc_scale_integral (F : (𝓞 K)[X]) {a : 𝓞 K} (ha : a ≠ 0) :
    Associated (F.map (algebraMap (𝓞 K) K)) ((C a * F).map (algebraMap (𝓞 K) K)) := by
  rw [Polynomial.map_mul, map_C, mul_comm]
  exact associated_mul_unit_right _ _ (isUnit_C.mpr (isUnit_iff_ne_zero.mpr
    ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr ha)))

/-- The ideal equality implies divisibility coefficient by coefficient.
Cancelling the principal factor recovers the prescribed ideal exactly. -/
private theorem coeff_span_change {G : (𝓞 K)[X]} (hg : G ≠ 0) {J : Ideal (𝓞 K)}
    {a b : 𝓞 K} (ha : a ≠ 0) (hb : b ≠ 0)
    (he : Ideal.span {a} * Ideal.span (Set.range G.coeff) = Ideal.span {b} * J) :
    ∃ P : (𝓞 K)[X], P ≠ 0 ∧ Associated (G.map (algebraMap (𝓞 K) K))
        (P.map (algebraMap (𝓞 K) K)) ∧ Ideal.span (Set.range P.coeff) = J := by
  have hd : C b ∣ C a * G := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    apply Ideal.mem_span_singleton.mp
    apply Ideal.mul_le_left (J := J)
    rw [← he, ← coeff_span_mul]
    exact Ideal.subset_span ⟨i,rfl⟩
  obtain ⟨P,hP⟩ := hd
  refine ⟨P,?_,?_,?_⟩
  · intro h
    exact mul_ne_zero (C_ne_zero.mpr ha) hg (by rw [hP,h,mul_zero])
  · have h := assoc_scale_integral G ha
    rw [hP] at h
    exact h.trans (assoc_scale_integral P hb).symm
  · apply (Ideal.span_singleton_mul_right_inj hb).mp
    rw [← he, ← coeff_span_mul, ← coeff_span_mul, hP]

private theorem clear_coefficients {H : K[X]} (h : H ≠ 0) :
    ∃ G : (𝓞 K)[X], G ≠ 0 ∧ Associated H (G.map (algebraMap (𝓞 K) K)) := by
  refine ⟨IsLocalization.integerNormalization (𝓞 K)⁰ H,
    IsFractionRing.integerNormalization_eq_zero_iff.not.mpr h,?_⟩
  obtain ⟨c,hc,he⟩ := IsLocalization.integerNormalization_spec (𝓞 K)⁰ H
  rw [he, ← algebraMap_smul K c H, ← C_mul', mul_comm]
  exact associated_mul_unit_right _ _ (isUnit_C.mpr (isUnit_iff_ne_zero.mpr
    ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr
      (nonZeroDivisors.ne_zero hc))))

/-- An integral associate whose coefficients generate the unit ideal
locally at all primes dividing n. -/
theorem coprime_content {H : K[X]} (h : H ≠ 0) (n : ℕ) (hn : n ≠ 0) :
    ∃ P : (𝓞 K)[X], P ≠ 0 ∧ Associated H (P.map (algebraMap (𝓞 K) K)) ∧
      IsCoprime (Ideal.span (Set.range P.coeff)) (Ideal.span {(n : 𝓞 K)}) := by
  obtain ⟨G,hg,hG⟩ := clear_coefficients h
  let I : (Ideal (𝓞 K))⁰ := ⟨Ideal.span (Set.range G.coeff),
    mem_nonZeroDivisors_of_ne_zero (coeff_span_ne_zero hg)⟩
  obtain ⟨J,hJ,hclass⟩ := coprime_class_ideal I n hn
  obtain ⟨a,b,ha,hb,he⟩ := class_scaled_ideal I J hclass
  obtain ⟨P,hp,hP,hcont⟩ := coeff_span_change hg ha hb he
  exact ⟨P,hp,hG.trans hP,by rw [hcont]; exact hJ⟩

end Schinzel
