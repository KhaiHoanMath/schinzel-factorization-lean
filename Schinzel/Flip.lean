module

public import Schinzel.EisensteinLine
public import Schinzel.BoxWidth

@[expose] public section

/-!
# The length of a partial reciprocal

If F = AB, then H = A(T)B(T⁻¹) has the same autocorrelation as F.
Consequently H is integral if F is integral, and they have the same
sum of squares of coefficients. Thus the number of terms in H for
a rational specialization can be bounded independently of the line.
-/

noncomputable section
namespace Schinzel
open AddMonoidAlgebra LaurentPolynomial

theorem power_neg_one_eq_invert {K : Type*} [Field K] (P : LaurentPolynomial K) :
    RankOne.power (-1) P = invert P := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h k => rw [map_add, map_add, h, k]
  | single v c =>
    rw [single_eq_C_mul_T, map_mul, map_mul, RankOne.power_T, RankOne.power_C,
      invert_T, invert_C, neg_one_mul]

theorem flip_identity {K : Type*} [Field K] (A B : LaurentPolynomial K) :
    (A * RankOne.power (-1) B) * RankOne.power (-1) (A * RankOne.power (-1) B) =
      (A * B) * RankOne.power (-1) (A * B) := by
  simp only [power_neg_one_eq_invert, map_mul, involutive_invert _]
  ac_rfl

namespace Flip
variable {G : Type*} [AddCommGroup G]

def liftQ : AddMonoidAlgebra ℤ G →+* AddMonoidAlgebra ℚ G :=
  mapRingHom G (algebraMap ℤ ℚ)


theorem liftQ_injective : Function.Injective (liftQ (G := G)) := by
  intro A B he
  ext v
  apply (FaithfulSMul.algebraMap_injective ℤ ℚ)
  rw [← coeff_mapRingHom, ← coeff_mapRingHom]
  exact congrArg (fun (P : AddMonoidAlgebra ℚ G) => P.coeff v) he

theorem exists_denominator (P : AddMonoidAlgebra ℚ G) :
    ∃ d : ℕ, 0 < d ∧ ∃ Q : AddMonoidAlgebra ℤ G, liftQ Q = d • P := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨1, Nat.one_pos, 0, by simp⟩
  | single v c =>
    refine ⟨c.den, c.den_pos, single v c.num, ?_⟩
    rw [liftQ, mapRingHom_single, smul_single, nsmul_eq_mul, Rat.den_mul_eq_num]
    rfl
  | add A B h k =>
    obtain ⟨a, ha, A', hA⟩ := h
    obtain ⟨b, hb, B', hB⟩ := k
    refine ⟨a*b, Nat.mul_pos ha hb, b • A' + a • B', ?_⟩
    rw [map_add, map_nsmul, map_nsmul, hA, hB, smul_add, smul_smul, smul_smul, Nat.mul_comm b]

theorem map_invert {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (Q : LaurentPolynomial R) :
    mapRingHom ℤ φ (invert Q) = invert (mapRingHom ℤ φ Q) := by
  ext i
  rw [coeff_mapRingHom, invert_apply, invert_apply, coeff_mapRingHom]

theorem reduce {Q R : LaurentPolynomial ℤ} {p d : ℕ} (hp : p.Prime) (hd : p ∣ d)
    (h : Q * invert Q = d • R) : ∃ U : LaurentPolynomial ℤ, Q = p • U := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  let φ := algebraMap ℤ (ZMod p)
  have he := congrArg (mapRingHom ℤ φ) h
  rw [map_mul, map_invert, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p),
    (ZMod.natCast_eq_zero_iff d p).mpr hd, zero_smul] at he
  have hz : mapRingHom ℤ φ Q = 0 := by
    rcases mul_eq_zero.mp he with h₁|h₁
    · exact h₁
    · exact (map_eq_zero_iff _ invert.injective).mp h₁
  let U : LaurentPolynomial ℤ :=
    coeffEquiv.symm (Q.coeff.mapRange (fun x => x / p) (Int.zero_ediv _))
  refine ⟨U, ?_⟩
  ext i
  have hh := congrArg (fun (P : LaurentPolynomial (ZMod p)) => P.coeff i) hz
  rw [coeff_mapRingHom, coeff_zero, Finsupp.zero_apply] at hh
  have hdi := (ZMod.intCast_zmod_eq_zero_iff_dvd (Q.coeff i) p).mp hh
  rw [coeff_smul, Finsupp.smul_apply, nsmul_eq_mul]
  exact (Int.mul_ediv_cancel' hdi).symm


/-- If the autocorrelation is integral, so is the polynomial. Reducing
a numerator of minimal denominator at a prime dividing the denominator
gives a Laurent polynomial over a field with zero autocorrelation. -/
theorem lift_of_autocorrelation {P : LaurentPolynomial ℚ} {R : LaurentPolynomial ℤ}
    (h : P * invert P = liftQ R) : ∃ U : LaurentPolynomial ℤ, liftQ U = P := by
  classical
  let D := exists_denominator P
  let d := Nat.find D
  obtain ⟨hd, Q, hQ⟩ := Nat.find_spec D
  change 0 < d at hd
  change liftQ Q = d • P at hQ
  by_cases he : d = 1
  · exact ⟨Q, by simpa [he] using hQ⟩
  have heq : Q * invert Q = d • d • R := by
    apply liftQ_injective
    rw [map_mul, show liftQ (invert Q) = invert (liftQ Q) from map_invert _ _, hQ,
      map_nsmul, map_nsmul, map_nsmul, smul_mul_assoc, mul_smul_comm, h]
  let p := d.minFac
  have hp : p.Prime := Nat.minFac_prime he
  obtain ⟨U, hU⟩ := reduce hp (Nat.minFac_dvd d) heq
  obtain ⟨k, hk⟩ := Nat.minFac_dvd d
  change d = p * k at hk
  have hk' : 0 < k := Nat.pos_of_dvd_of_pos (show k ∣ d by rw [hk]; exact dvd_mul_left _ _) hd
  have hkU : liftQ U = k • P := by
    rw [hU, map_nsmul, hk, mul_smul] at hQ
    rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ p] at hQ
    exact smul_right_injective _ (Nat.cast_ne_zero.mpr hp.ne_zero : (p : ℚ) ≠ 0) hQ
  have hdk : d ≤ k := Nat.find_min' D ⟨hk', U, hkU⟩
  rw [hk] at hdk
  exact ((lt_mul_of_one_lt_left hk' hp.one_lt).not_ge hdk).elim

variable {n : ℕ} {F : Laurent ℤ n} {a : Vec n}

/-- Integral specialization before extending the coefficient field. -/
def integralSpec (a : Vec n) (F : Laurent ℤ n) : LaurentPolynomial ℤ :=
  mapDomainRingHom ℤ (line a) F

theorem liftQ_spec (a : Vec n) (F : Laurent ℤ n) :
    liftQ (integralSpec a F) = spec a (rational F) :=
  DFunLike.congr_fun (mapRingHom_comp_mapDomainRingHom (algebraMap ℤ ℚ) (line a)) F

end Flip
open Flip

variable {n : ℕ} {F : Laurent ℤ n} {a : Vec n} {A B : LaurentPolynomial ℚ}

theorem flip_integral (h : spec a (rational F) = A * B) :
    ∃ H : LaurentPolynomial ℤ, mapRingHom ℤ (algebraMap ℤ ℚ) H = A * RankOne.power (-1) B := by
  apply lift_of_autocorrelation (R := integralSpec a F * invert (integralSpec a F))
  rw [← power_neg_one_eq_invert (A * _), flip_identity, ← h, map_mul,
    show liftQ (invert (integralSpec a F)) = invert (liftQ (integralSpec a F)) from
      map_invert _ _, liftQ_spec, power_neg_one_eq_invert]


namespace Flip

theorem autocorrelation_zero (P : LaurentPolynomial ℤ) :
    (P * invert P).coeff 0 = ∑ i ∈ P.coeff.support, P.coeff i ^ 2 := by
  simp only [coeff_mul_apply_left, Finsupp.sum, add_zero, invert_apply, neg_neg, sq]

theorem sum_squares_spec (ha : Generic (collisionSet (rational F)) a) :
    (∑ i ∈ (integralSpec a F).coeff.support, (integralSpec a F).coeff i ^ 2) =
      ∑ v ∈ F.coeff.support, F.coeff v ^ 2 := by
  have hi := support_separated _ ha
  rw [support_rational] at hi
  change (∑ i ∈ (mapDomain (line a) F).coeff.support, (mapDomain (line a) F).coeff i ^ 2) = _
  rw [coeff_mapDomain, Finsupp.mapDomain_support_of_injOn _ hi, Finset.sum_image hi]
  apply Finset.sum_congr rfl
  intro v hv
  rw [Finsupp.mapDomain_apply, Finsupp.sum, Finset.sum_eq_single_of_mem v hv,
    Finsupp.single_eq_same]
  intro w hw hwv
  exact Finsupp.single_eq_of_ne (fun h => hwv (hi hw hv h.symm))

theorem card_le_autocorrelation (P : LaurentPolynomial ℤ) :
    (P.coeff.support.card : ℤ) ≤ (P * invert P).coeff 0 := by
  rw [autocorrelation_zero]
  calc
    _ = ∑ _i ∈ P.coeff.support, (1 : ℤ) := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      have h : 0 < P.coeff i ^ 2 := sq_pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      omega

theorem support_liftQ (H : LaurentPolynomial ℤ) :
    (liftQ H).coeff.support = H.coeff.support := by
  ext i
  simp [liftQ, coeff_mapRingHom]

end Flip

/-- For each factorization, replacing either factor by its reciprocal
leaves the sum of squares equal to the one before specialization. -/
theorem flip_integral_energy (ha : Generic (collisionSet (rational F)) a)
    (h : spec a (rational F) = A * B) :
    ∃ H : LaurentPolynomial ℤ, mapRingHom ℤ (algebraMap ℤ ℚ) H = A * RankOne.power (-1) B ∧
      (∑ i ∈ H.coeff.support, H.coeff i ^ 2) = ∑ v ∈ F.coeff.support, F.coeff v ^ 2 := by
  obtain ⟨H, hH⟩ := flip_integral h
  refine ⟨H, hH, ?_⟩
  rw [← sum_squares_spec ha, ← autocorrelation_zero, ← autocorrelation_zero]
  apply congrArg (fun (P : LaurentPolynomial ℤ) => P.coeff 0)
  apply liftQ_injective
  change liftQ H = _ at hH
  rw [map_mul, map_mul,
    show liftQ (invert H) = invert (liftQ H) from map_invert _ _,
    show liftQ (invert (integralSpec a F)) = invert (liftQ (integralSpec a F)) from
      map_invert _ _, liftQ_spec, hH, h, ← power_neg_one_eq_invert, flip_identity,
      power_neg_one_eq_invert]

theorem flip_bound (ha : Generic (collisionSet (rational F)) a)
    (h : spec a (rational F) = A * B) :
    ((A * RankOne.power (-1) B).coeff.support.card : ℤ) ≤
      ∑ v ∈ F.coeff.support, F.coeff v ^ 2 := by
  obtain ⟨H, hH, he⟩ := flip_integral_energy ha h
  change liftQ H = _ at hH
  rw [← hH, support_liftQ, ← he, ← autocorrelation_zero]
  exact card_le_autocorrelation H


/-- The number of terms of every partial reciprocal is uniformly
bounded off the collision hyperplanes, including for rational F. -/
theorem outside_flip_bound (F : Laurent ℚ n) :
    ∃ M : ℕ, Outside (fun a => ∀ A B : LaurentPolynomial ℚ, spec a F = A * B →
      (A * RankOne.power (-1) B).coeff.support.card ≤ M) := by
  obtain ⟨d, hd, G, hG⟩ := exists_denominator F
  change rational G = _ at hG
  refine ⟨(∑ v ∈ G.coeff.support, G.coeff v ^ 2).toNat,
    collisionSet (rational G), fun a ha A B h => ?_⟩
  have h' : spec a (rational G) = (d • A) * B := by
    rw [hG, map_nsmul, h, smul_mul_assoc]
  have hbound := flip_bound ha h'
  rw [smul_mul_assoc, ← Nat.cast_smul_eq_nsmul ℚ, coeff_smul,
    Finsupp.support_smul_eq (Nat.cast_ne_zero.mpr hd.ne')] at hbound
  omega

end Schinzel
