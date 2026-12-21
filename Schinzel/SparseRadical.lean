module

public import Schinzel.OneVariable
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

@[expose] public section

/-!
# Multiplicity bounds from the number of terms

A shifted Euler derivative removes one prescribed term while lowering each
factor multiplicity by at most one. In characteristic zero this bounds the
multiplicity of every nonunit divisor by one less than the number of terms,
independently of the exponents. For Laurent polynomials in one variable it
gives a uniform power in the divisibility criterion based on geometric zeros.
-/

noncomputable section
namespace Schinzel
open AddMonoidAlgebra LaurentPolynomial

variable {K : Type*} [Field K] {n : ℕ}

/-- Applying an Euler derivation to a multiple of `D^(m+1)` leaves a
multiple of `D^m`. No separability hypothesis is needed. -/
theorem pow_dvd_euler {D F : Laurent K n} {m : ℕ} (ℓ : Vec n →+ ℤ)
    (hd : D ^ (m + 1) ∣ F) : D ^ m ∣ euler ℓ F := by
  induction m generalizing F with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ m ih =>
    obtain ⟨A, rfl⟩ := hd
    rw [pow_succ' D (m + 1), mul_assoc, euler_mul]
    apply dvd_add
    · exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
    · have h := mul_dvd_mul (dvd_refl D) (ih (dvd_mul_right (D ^ (m+1)) A))
      rwa [← pow_succ'] at h

private theorem has_two_terms {F : Laurent K n} (hf : F ≠ 0) (hn : ¬IsUnit F) :
    ∃ v ∈ F.coeff.support, ∃ w ∈ F.coeff.support, w ≠ v := by
  obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr
    (fun h : F.coeff = 0 ↦ hf (coeff_injective (h.trans coeff_zero.symm)))
  refine ⟨v, hv, ?_⟩
  by_contra! he
  have hm : F = single v (F.coeff v) := by
    ext w
    by_cases hw : w = v
    · subst w
      simp
    · have hn' := mt (he w) hw
      simpa [Ne.symm hw] using hn'
  apply hn
  rw [hm]
  exact isUnit_iff_exists_inv.mpr ⟨single (-v) (F.coeff v)⁻¹, by
    rw [single_mul_single, add_neg_cancel, mul_inv_cancel₀ (Finsupp.mem_support_iff.mp hv)]
    rfl⟩

variable [CharZero K]

/-- If a power of a nonunit divides a nonzero Laurent polynomial, the
exponent is strictly smaller than the number of terms. This holds in
arbitrarily many variables. -/
theorem pow_dvd_lt_support {D F : Laurent K n} {m : ℕ}
    (hf : F ≠ 0) (hn : ¬ IsUnit D) (hd : D ^ m ∣ F) : m < F.coeff.support.card := by
  induction m generalizing F with
  | zero =>
    exact Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr
      (fun h ↦ hf (coeff_injective (h.trans coeff_zero.symm))))
  | succ m ih =>
    have hnu : ¬ IsUnit F := fun hu ↦
      hn (isUnit_of_dvd_unit ((dvd_pow_self D (Nat.succ_ne_zero m)).trans hd) hu)
    obtain ⟨v, hv, w, hw, hne⟩ := has_two_terms hf hnu
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ v i := by
      by_contra! h
      exact hne (funext h)
    let ℓ : Vec n →+ ℤ := { toFun := (· i), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    let G := euler ℓ F - single 0 (ℓ v : K) * F
    have hg (t : Vec n) : G.coeff t = ((ℓ t : K) - (ℓ v : K)) * F.coeff t := by
      simp [G, euler_coeff, sub_mul]
    have hg0 : G ≠ 0 := by
      intro hz
      have hgw : G.coeff w ≠ 0 := by
        rw [hg]
        exact mul_ne_zero (sub_ne_zero.mpr (Int.cast_injective.ne hi))
          (Finsupp.mem_support_iff.mp hw)
      exact hgw (by rw [hz]; rfl)
    have hlt : G.coeff.support.card < F.coeff.support.card := by
      apply Finset.card_lt_card
      refine ⟨fun t ht ↦ Finsupp.mem_support_iff.mpr ?_, fun h ↦ ?_⟩
      · intro hz
        exact Finsupp.mem_support_iff.mp ht (by rw [hg, hz, mul_zero])
      · exact Finsupp.mem_support_iff.mp (h hv) (by rw [hg, sub_self, zero_mul])
    have hgD : D ^ m ∣ G :=
      dvd_sub (pow_dvd_euler ℓ hd)
        (dvd_mul_of_dvd_right ((pow_dvd_pow D (Nat.le_succ _)).trans hd) _)
    exact lt_of_le_of_lt (ih hg0 hgD) hlt

variable {P Q D : LaurentPolynomial K}

/-- The same multiplicity bound in the standard one-variable notation. -/
theorem laurent_pow_dvd_lt_support {m : ℕ} (hp : P ≠ 0) (hn : ¬IsUnit D) (hd : D ^ m ∣ P) :
    m < P.coeff.support.card := by
  have hd' := map_dvd RankOne.collapse.symm hd
  rw [map_pow] at hd'
  have hn' : ¬ IsUnit (RankOne.collapse.symm D) := by
    intro hu
    apply hn
    simpa using hu.map RankOne.collapse
  have hp' := (map_ne_zero_iff _ RankOne.collapse.symm.injective).mpr hp
  have h := pow_dvd_lt_support hp' hn' hd'
  change m < (P.coeff.mapDomain RankOne.coordinate.symm).support.card at h
  rwa [Finsupp.mapDomain_support_of_injective RankOne.coordinate.symm.injective,
    Finset.card_image_of_injective _ RankOne.coordinate.symm.injective] at h

/-- The sharp uniform exponent is the number of terms minus one. The
condition concerns geometric zeros on the torus, so monomial factors have
no effect. -/
theorem sparse_radical_of_dvd {A : LaurentPolynomial K} (ha : A ≠ 0) (hpA : P ∣ A)
    (h : ∀ x : (AlgebraicClosure K)ˣ, eval₂ (algebraMap K (AlgebraicClosure K)) x P = 0 →
      eval₂ (algebraMap K (AlgebraicClosure K)) x Q = 0) :
    P ∣ Q ^ (A.coeff.support.card - 1) := by
  have hp : P ≠ 0 := fun he ↦ ha (zero_dvd_iff.mp (he ▸ hpA))
  let _ := laurent_pid K
  apply (UniqueFactorizationMonoid.dvd_iff_emultiplicity_le hp).mpr
  intro D hd
  by_cases hdP : D ∣ P
  · have hdQ : D ∣ Q := by
      apply (hd.irreducible.isCoprime_or_dvd Q).resolve_left
      intro hc
      obtain ⟨x, hx⟩ := exists_laurent_zero hd.not_isUnit
      exact laurent_isCoprime_iff.mp hc x hx (h x (eval₂_zero_of_dvd hdP hx))
    rw [(FiniteMultiplicity.of_prime_left hd hp).emultiplicity_eq_multiplicity,
      ← pow_dvd_iff_le_emultiplicity]
    have hm := laurent_pow_dvd_lt_support ha hd.not_isUnit ((pow_multiplicity_dvd D P).trans hpA)
    exact (pow_dvd_pow D (show multiplicity D P ≤ A.coeff.support.card - 1 by omega)).trans
      (pow_dvd_pow_of_dvd hdQ _)
  · rw [emultiplicity_eq_zero.mpr hdP]
    exact zero_le

/-- Uniform radical test, with the support size as exponent. -/
theorem sparse_radical (hp : P ≠ 0)
    (h : ∀ x : (AlgebraicClosure K)ˣ, eval₂ (algebraMap K (AlgebraicClosure K)) x P = 0 →
      eval₂ (algebraMap K (AlgebraicClosure K)) x Q = 0) :
    P ∣ Q ^ P.coeff.support.card :=
  (sparse_radical_of_dvd hp dvd_rfl h).trans (pow_dvd_pow _ (Nat.sub_le _ _))

/-- A torsion-only divisor is controlled by any polynomial that vanishes
at all the torsion zeros of the ambient sparse polynomial. -/
theorem torsion_sparse_test (hp : P ≠ 0) (hd : D ∣ P) (ht : TorsionOnly D)
    (h : ∀ x : (AlgebraicClosure K)ˣ, eval₂ (algebraMap K (AlgebraicClosure K)) x P = 0 →
      (∃ k : ℕ, 0 < k ∧ x ^ k = 1) → eval₂ (algebraMap K (AlgebraicClosure K)) x Q = 0) :
    D ∣ Q ^ (P.coeff.support.card - 1) :=
  sparse_radical_of_dvd hp hd fun x hx ↦ h x (eval₂_zero_of_dvd hd hx) (ht.root hx)

omit [CharZero K] in
/-- A finite product of binomials admits a common torsion order, namely
the product of their positive exponents. -/
private theorem common_torsion_order (l : List ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∀ x : (AlgebraicClosure K)ˣ,
      eval₂ (algebraMap K (AlgebraicClosure K)) x (l.map binom).prod = 0 → x ^ m = 1 := by
  induction l with
  | nil => exact ⟨1, by decide, by simp⟩
  | cons j l ih =>
    obtain ⟨m, hm, h⟩ := ih
    refine ⟨(j + 1) * m, Nat.mul_pos (Nat.succ_pos _) hm, fun x hx ↦ ?_⟩
    rw [List.map_cons, List.prod_cons, map_mul, mul_eq_zero] at hx
    rcases hx with hj | hl
    · rw [pow_mul, (eval₂_binom_eq_zero_iff _ x j).mp hj, one_pow]
    · rw [Nat.mul_comm, pow_mul, h x hl, one_pow]

/-- A divisor supported on torsion zeros divides a power of a *single*
binomial. The exponent depends only on the ambient number of terms. -/
theorem torsionOnly_iff_binom_power (hp : P ≠ 0) (hd : D ∣ P) :
    TorsionOnly D ↔ ∃ j, D ∣ binom j ^ (P.coeff.support.card - 1) := by
  constructor
  · rintro ⟨l, hl⟩
    obtain ⟨m, hm, h⟩ := common_torsion_order (K := K) l
    cases m with
    | zero => exact (Nat.lt_irrefl _ hm).elim
    | succ j =>
      exact ⟨j, sparse_radical_of_dvd hp hd (fun x hx ↦ (eval₂_binom_eq_zero_iff _ x j).mpr
        (h x (eval₂_zero_of_dvd hl hx)))⟩
  · rintro ⟨j, hj⟩
    exact ⟨List.replicate (P.coeff.support.card - 1) j, by simpa using hj⟩

omit [CharZero K] in
/-- Specialization can merge or cancel terms but cannot create more terms. -/
theorem spec_support_card_le (a : Vec n) (F : Laurent K n) :
    (spec a F).coeff.support.card ≤ F.coeff.support.card := by
  change (F.coeff.mapDomain (line a)).support.card ≤ _
  exact (Finset.card_le_card Finsupp.mapDomain_support).trans Finset.card_image_le

/-- Uniformly in the direction, a divisor of a sparse specialization is
detected by vanishing on its geometric zeros. -/
theorem spec_sparse_radical {F : Laurent K n} {a : Vec n} (hf : spec a F ≠ 0)
    (hd : D ∣ spec a F)
    (h : ∀ x : (AlgebraicClosure K)ˣ, eval₂ (algebraMap K (AlgebraicClosure K)) x D = 0 →
      eval₂ (algebraMap K (AlgebraicClosure K)) x Q = 0) :
    D ∣ Q ^ (F.coeff.support.card - 1) :=
  (sparse_radical_of_dvd hf hd h).trans
    (pow_dvd_pow _ (Nat.sub_le_sub_right (spec_support_card_le a F) 1))

end Schinzel
