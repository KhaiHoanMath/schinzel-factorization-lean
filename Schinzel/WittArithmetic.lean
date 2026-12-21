module

public import Schinzel.WittApproximation
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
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

/-- A power of a prime avoiding N gives a coprime denominator
within a factor p of any required real lower bound at least one. -/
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

/-- Absolute constant, chosen once before the field and its primes. -/
noncomputable def denominatorConstant : ℝ := Classical.choose avoiding_denominator

theorem one_le_denominatorConstant : 1 ≤ denominatorConstant :=
  (Classical.choose_spec avoiding_denominator).1

/-- Apply the arithmetic-geometric mean inequality to the moduli of
the scaled dual vector. The index set counts each complex embedding
separately, so μ is the Euclidean norm for the trace pairing.
The final hypothesis is the transference inequality. -/
theorem covering_bound {κ : Type*} [Fintype κ] (x : κ → ℝ) {μ r M : ℝ}
    (hd : 0 < Fintype.card κ) (hx : ∀ i, 0 < x i) (hr : 0 ≤ r) (hμ : 0 ≤ μ)
    (hnorm : μ^2 = ∑ i, (x i)^2)
    (hlog : -(Fintype.card κ : ℝ)*M ≤ ∑ i, Real.log (x i))
    (htr : μ*r ≤ (Fintype.card κ : ℝ)/2) :
    r ≤ Real.sqrt (Fintype.card κ)*Real.exp M/2 := by
  have hd' : (0 : ℝ) < Fintype.card κ := by exact_mod_cast hd
  have ht (i : κ) : 2 * (Real.log (x i) + M) ≤ (x i)^2 * (Real.exp M)^2 - 1 := by
    rw [← mul_pow]
    have h := Real.log_le_sub_one_of_pos (pow_pos (mul_pos (hx i) (Real.exp_pos M)) 2)
    rw [Real.log_pow, Real.log_mul (hx i).ne' (Real.exp_pos M).ne', Real.log_exp,
      Nat.cast_ofNat] at h
    exact h
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ht i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← hnorm, Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul] at hs
  have hamb : Real.sqrt (Fintype.card κ) ≤ μ * Real.exp M := by
    apply (Real.sqrt_le_iff).mpr
    rw [mul_pow]
    exact ⟨by positivity, by linarith only [hs, hlog]⟩
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hd')
  rw [← mul_div_assoc, ← mul_assoc, Real.mul_self_sqrt hd'.le]
  linarith only [mul_le_mul_of_nonneg_right hamb hr,
    mul_le_mul_of_nonneg_right htr (Real.exp_pos M).le]

section Ideal
variable {O ι : Type*} [CommRing O] [IsDedekindDomain O] [Ring.HasFiniteQuotients O]
  [Fintype ι]

omit [Ring.HasFiniteQuotients O] in
/-- A rational denominator coprime to the norm of the modulus is a unit
at every prime in that modulus. -/
theorem denominator_notMem (P : ι → Ideal O) (e : ι → ℕ)
    (hm : ∀ i, (P i).IsMaximal) {b : ℕ}
    (hb : b.Coprime (Ideal.absNorm (∏ i, P i ^ (e i+1)))) (i : ι) : (b : O) ∉ P i := by
  let I (i : ι) := P i ^ (e i+1)
  have hle : ∏ j, I j ≤ P i := by
    have h : I i ≤ P i ^ 1 := Ideal.pow_le_pow_right (Nat.succ_pos _)
    rw [pow_one] at h
    exact (Ideal.prod_le_inf.trans (Finset.inf_le (f := I) (Finset.mem_univ i))).trans h
  have : (P i).IsPrime := (hm i).isPrime
  exact Ideal.IsPrime.notMem_of_isCoprime_of_mem hb.symm.cast (hle (Ideal.absNorm_mem _))

/-- Finite part of the approximation argument. The coset of numerators
and a small denominator leave the choice of an archimedean lift free. -/
theorem finite_approximation :
    ∀ (P : ι → Ideal O) (e : ι → ℕ),
      Function.Injective P → (∀ i, P i ≠ ⊥) → (∀ i, (P i).IsMaximal) →
      ∀ x : ℝ, 1 ≤ x →
      ∃ (a : O) (p b : ℕ), p.Prime ∧
        (p : ℝ) ≤ denominatorConstant*(1+Real.log (Ideal.absNorm (∏ i, P i ^ (e i+1)))) ∧
        x ≤ b ∧ (b : ℝ) ≤ x*p ∧
        ∀ z : O, z-a ∈ ∏ i, P i ^ (e i+1) → ∀ i,
          (b : O) ∉ P i ∧ z ∈ P i ^ e i ∧ z ∉ P i ^ (e i+1) := by
  have hd := (Classical.choose_spec avoiding_denominator).2
  intro P e hP hn hm x hx
  have hn' : Ideal.absNorm (∏ i, P i ^ (e i+1)) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hn i))
  obtain ⟨p, b, hp, hu, hb, hx', hb'⟩ := hd _ hn' _ hx
  obtain ⟨a, ha⟩ := exact_order_coset P e hP hn hm
  exact ⟨a, p, b, hp, hu, hx', hb', fun z hz i =>
    ⟨denominator_notMem P e hm hb i, ha z hz i⟩⟩


/-- The remaining approximation input is the archimedean covering
bound. Here u z b denotes z/b, and X i z the modulus of the image of z.
The three compatibility assumptions express how local logarithms, the
height and the normalized ideal norm are computed in these coordinates. -/
theorem Places.approximation_of_cover {κ α : Type*} [Fintype κ] (D : Places κ)
    (hu : α → ℝ) (s : α → κ → ℝ) (u : O → ℕ → α) (X : κ → O → ℝ)
    {d δ : ℝ} {R : ℕ} (hd : 1 ≤ d) (hδ : 0 ≤ δ) (hr : 4 ≤ R)
    (P : ι → Ideal O) (e : ι → ℕ)
    (hP : Function.Injective P) (hn : ∀ i, P i ≠ ⊥) (hm : ∀ i, (P i).IsMaximal)
    (norm : Real.log (Ideal.absNorm (∏ i, P i ^ (e i+1))) = d * D.A₀ R)
    (finite : ∀ (z : O) (b : ℕ), 0 < b → (∀ i, (b : O) ∉ P i ∧ z ∈ P i ^ e i ∧
      z ∉ P i ^ (e i+1)) → ∀ j, (D.v j).arch = 0 → (D.v j).realizes R (s (u z b) j))
    (infinite : ∀ (z : O) (b : ℕ), 0 < b → ∀ j, (D.v j).arch = 1 →
      s (u z b) j = -Real.log (X j z / b))
    (height : ∀ (z : O) (b : ℕ), 0 < b → (∀ j, (D.v j).arch = 1 → X j z ≤ b) →
      hu (u z b) ≤ Real.log b)
    (cover : ∀ a : O, ∀ y : ℝ, 0 < y → ∃ z : O, z-a ∈ ∏ i, P i ^ (e i+1) ∧
      ∀ j, (D.v j).arch = 1 →
        |Real.exp ((D.v j).target R) * X j z - y| ≤
          Real.sqrt d * Real.exp (δ + D.A₀ R + D.T₀ R)/2) :
    Nonempty (D.Approximation hu s R denominatorConstant d δ) := by
  have hr' : (4:ℝ) ≤ R := by exact_mod_cast hr
  let M := δ + D.A₀ R + D.T₀ R
  have hM : 0 ≤ M := add_nonneg (add_nonneg hδ (D.A₀_nonneg R)) (D.T₀_nonneg hr')
  have hx : 1 ≤ 16 * Real.sqrt d * Real.exp M := by
    have hd' : 1 ≤ Real.sqrt d := by
      simpa using Real.sqrt_le_sqrt hd
    exact one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_exp_iff.mpr hM)
  obtain ⟨a, p, b, hp, hp', hb, hb', horders⟩ := finite_approximation P e hP hn hm _ hx
  rw [norm] at hp'
  have hb0 : (0:ℝ) < b := by linarith
  have hb0' : 0 < b := by exact_mod_cast hb0
  obtain ⟨z, hz, hbox⟩ := cover a (2*b/3) (by positivity)
  have hbox' (j : κ) (hj : (D.v j).arch = 1) :
      |Real.exp ((D.v j).target R) * X j z - 2*b/3| ≤ (b:ℝ)/8 := by
    refine (hbox j hj).trans ?_
    unfold M at hb
    linarith
  refine ⟨⟨u z b, p, b, by exact_mod_cast hp.pos, hb0, hp', hb', height z b hb0' ?_,
    finite z b hb0' (horders z hz), fun j hj => ⟨X j z, infinite z b hb0' j hj, hbox' j hj⟩⟩⟩
  intro j hj
  have hs := (abs_le.mp (hbox' j hj)).2
  have ht := Real.one_le_exp_iff.mpr (((D.v j).target_bound hr').1)
  by_contra! h
  have hu := mul_le_mul_of_nonneg_right ht (hb0.trans h).le
  linarith only [hs, hu, h, hb0]

end Ideal
end Schinzel.Witt
