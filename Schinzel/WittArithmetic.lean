module

public import Schinzel.WittApproximation
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

@[expose] public section

/-!
# Congruences and denominators for the four local expressions

We construct the residue class with prescribed orders, and a denominator
prime to the modulus. The size bound for the latter is uniform in the
field and in the modulus. Its proof uses the lower bound on Chebyshev's
ψ and the square-root estimate for ψ−θ.
-/

namespace Schinzel.Witt

/-- Every member of the indicated coset, not just a chosen lift,
has order exactly eᵢ at each of the primes Pᵢ. -/
theorem exact_order_coset {O ι : Type*} [CommRing O]
    [IsDedekindDomain O] [Fintype ι] (P : ι → Ideal O) (e : ι → ℕ)
    (hP : Function.Injective P) (hn : ∀ i, P i ≠ ⊥) (hm : ∀ i, (P i).IsMaximal) :
    ∃ a : O, ∀ z : O, z - a ∈ ∏ i, P i ^ (e i + 1) →
      ∀ i, z ∈ (P i) ^ e i ∧ z ∉ (P i) ^ (e i + 1) := by
  classical
  choose x hx hx' using fun i =>
    (P i).exists_mem_pow_notMem_pow_succ (hn i) (hm i).ne_top (e i)
  let I (i : ι) := P i ^ (e i + 1)
  have hI : Pairwise (Function.onFun IsCoprime I) :=
    fun i j hne => Ideal.isCoprime_iff_sup_eq.mpr
      (Ideal.pow_sup_pow_eq_top ((hm i).coprime_of_ne (hm j) (hP.ne hne)))
  obtain ⟨q, hq⟩ := Ideal.quotientInfToPiQuotient_surj hI
    (fun i => Ideal.Quotient.mk (I i) (x i))
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  refine ⟨a, ?_⟩
  intro z hz i
  have hz' : z-a ∈ I i :=
    (Ideal.prod_le_inf.trans (Finset.inf_le (f := I) (Finset.mem_univ i))) hz
  have he : a - x i ∈ I i := Ideal.Quotient.eq.mp (congrFun hq i)
  have hz'' : z - x i ∈ I i := by
    simpa using (I i).add_mem hz' he
  constructor
  · have hze : z - x i ∈ P i ^ e i := Ideal.pow_le_pow_right (Nat.le_succ _) hz''
    simpa using (P i ^ e i).add_mem hze (hx i)
  · intro h
    exact hx' i (by simpa using (I i).sub_mem h hz'')

private theorem theta_le_log_of_forall_dvd {N n : ℕ} (hn : N ≠ 0)
    (h : ∀ p ∈ Nat.primesLE n, p ∣ N) : Chebyshev.theta n ≤ Real.log N := by
  have hsub : Nat.primesLE n ⊆ N.primeFactors :=
    fun p hp => (Nat.prime_of_mem_primesLE hp).mem_primeFactors (h p hp) hn
  have hd : (∏ p ∈ Nat.primesLE n, p) ∣ N :=
    (Finset.prod_dvd_prod_of_subset _ _ (fun p => p) hsub).trans (Nat.prod_primeFactors_dvd N)
  have ht : 0 < ∏ p ∈ Nat.primesLE n, p :=
    Finset.prod_pos (fun _ hp => (Nat.prime_of_mem_primesLE hp).pos)
  rw [Chebyshev.theta_eq_sum_primesLE_log, ← Real.log_prod (fun p hp =>
    Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primesLE hp).ne_zero), ← Nat.cast_prod]
  exact Real.log_le_log (by exact_mod_cast ht) (by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)

/-- The prime may be chosen at most an absolute constant times
1+log N. Applied to N equal to the norm of the congruence ideal. -/
theorem small_avoiding_prime :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℕ, N ≠ 0 →
      ∃ p : ℕ, p.Prime ∧ ¬ p ∣ N ∧ (p : ℝ) ≤ C*(1+Real.log N) := by
  obtain ⟨A, hA⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨16*(1+A^2), by nlinarith [sq_nonneg A], ?_⟩
  intro N hN
  have hl : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hN)
  let n := ⌊16 * (1+A^2+Real.log N)⌋₊
  have hn : 16 * (1+A^2+Real.log N) < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have h7 : 7 ≤ n := by
    exact_mod_cast (show (7:ℝ) ≤ n by linarith [sq_nonneg A])
  have hlog2 : (1:ℝ)/2 ≤ Real.log 2 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at hh
    linarith
  have ht : Real.log N < Chebyshev.theta n := by
    have herror : A*Real.sqrt n ≤ A^2 + n/4 := by
      nlinarith only [Real.sq_sqrt (Nat.cast_nonneg n : (0:ℝ) ≤ n),
        sq_nonneg (A-Real.sqrt n/2)]
    linarith only [hn, hA n, herror, Chebyshev.psi_ge_of_seven_le h7, hl,
      sq_nonneg A, mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg n)]
  obtain ⟨p, hp, hd⟩ : ∃ p ∈ Nat.primesLE n, ¬ p ∣ N := by
    by_contra! hall
    exact ht.not_ge (theta_le_log_of_forall_dvd hN hall)
  refine ⟨p, Nat.prime_of_mem_primesLE hp, hd, ?_⟩
  have hp' : (p : ℝ) ≤ n := by exact_mod_cast Nat.le_of_mem_primesLE hp
  have hu : (n : ℝ) ≤ 16 * (1+A^2+Real.log N) := Nat.floor_le (by positivity)
  linarith only [hu, hp', mul_nonneg (sq_nonneg A) hl]

/-- The denominator can be taken to be a prime power, relatively prime
to N, within a factor p of any required real lower bound. -/
theorem avoiding_denominator :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℕ, N ≠ 0 → ∀ x : ℝ, 1 ≤ x →
      ∃ p b : ℕ, p.Prime ∧ (p : ℝ) ≤ C*(1+Real.log N) ∧ b.Coprime N ∧
        x ≤ b ∧ (b : ℝ) ≤ x*p := by
  obtain ⟨C, hc, h⟩ := small_avoiding_prime
  refine ⟨C, hc, ?_⟩
  intro N hn x hx
  obtain ⟨p, hp, hd, hu⟩ := h N hn
  obtain ⟨m, hlo, hhi⟩ := exists_nat_pow_near hx (show (1:ℝ) < p by exact_mod_cast hp.one_lt)
  refine ⟨p, p^(m+1), hp, hu, (hp.coprime_iff_not_dvd.mpr hd).pow_left _, ?_, ?_⟩
  · exact_mod_cast hhi.le
  · rw [Nat.cast_pow, pow_succ]
    exact mul_le_mul_of_nonneg_right hlo (by positivity)

end Schinzel.Witt
