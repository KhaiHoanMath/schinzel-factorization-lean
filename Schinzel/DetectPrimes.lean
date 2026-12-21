module

public import Schinzel.ToricVisible
public import Mathlib.NumberTheory.Bertrand

@[expose] public section

/-!
# A bounded family of Galois powers for torsion detection

Choose one prime from each of k consecutive dyadic intervals above D.
If all k primes divide the order of a root of unity, its degree over
the rationals is at least D^k. Thus a fixed set of powers suffices
when the degree on the test line is polynomial in D.
-/

namespace Schinzel
open LaurentPolynomial Module IntermediateField
open scoped Polynomial
variable {K : Type*} [Field K] [NumberField K] {n D k : ℕ}

/-- The lower bound is for the totient itself. No estimate for the
inverse totient function is needed. -/
theorem test_primes (hD : 0 < D) (k : ℕ) :
    ∃ S : Finset ℕ, S.card = k ∧
      (∀ p ∈ S, p.Prime ∧ D < p ∧ p ≤ 2^k*D) ∧
      ∀ m : ℕ, 0 < m → (∀ p ∈ S, p ∣ m) → D^k ≤ m.totient := by
  induction k with
  | zero =>
    refine ⟨∅,rfl,by simp,fun m hm _ => ?_⟩
    rw [pow_zero]
    exact Nat.totient_pos.mpr hm
  | succ k ih =>
    obtain ⟨S,hc,hp,hs⟩ := ih
    obtain ⟨q,hq,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (2^k*D) (by positivity)
    have hq' : D < q := (Nat.le_mul_of_pos_left D (by positivity)).trans_lt hl
    have hqn : q ∉ S := fun h => hl.not_ge (hp q h).2.2
    refine ⟨insert q S, by rw [Finset.card_insert_of_notMem hqn,hc], ?_,?_⟩
    · intro p h
      rw [pow_succ', Nat.mul_assoc]
      rcases Finset.mem_insert.mp h with rfl | h
      · exact ⟨hq,hq',hu⟩
      · exact ⟨(hp p h).1,(hp p h).2.1,((hp p h).2.2.trans hl.le).trans hu⟩
    · intro m hm h
      obtain ⟨a,rfl⟩ := h q (Finset.mem_insert_self ..)
      have ha : 0 < a := Nat.pos_of_mul_pos_left hm
      have ha' : ∀ p ∈ S, p ∣ a := by
        intro p hps
        refine ((hp p hps).1.dvd_mul.mp (h p (Finset.mem_insert_of_mem hps))).resolve_left ?_
        intro hd
        have he := ((Nat.dvd_prime hq).mp hd).resolve_left (hp p hps).1.ne_one
        exact hqn (he ▸ hps)
      rw [pow_succ']
      exact (Nat.mul_le_mul (by rw [Nat.totient_prime hq]; omega : D ≤ q.totient)
        (hs a ha ha')).trans (Nat.totient_super_multiplicative q a)

theorem totient_degree_of_spec_zero {x : (AlgebraicClosure K)ˣ} (hx : IsOfFinOrder x)
    {f : K[X]} (hf : f ≠ 0)
    (hz : eval₂ (algebraMap K (AlgebraicClosure K)) x f.toLaurent = 0) :
    (orderOf x).totient ≤ finrank ℚ K * f.natDegree := by
  let E := K⟮(x:AlgebraicClosure K)⟯
  have he : finrank K E ≤ f.natDegree := by
    rw [show finrank K E = (minpoly K (x:AlgebraicClosure K)).natDegree from
      adjoin.finrank (Algebra.IsIntegral.isIntegral _)]
    rw [eval₂_toLaurent] at hz
    exact Polynomial.natDegree_le_of_dvd (minpoly.dvd K _ (show Polynomial.aeval
      (x:AlgebraicClosure K) f = 0 from hz)) hf
  let y : E := ⟨x,mem_adjoin_simple_self _ _⟩
  let : FiniteDimensional ℚ E := FiniteDimensional.trans ℚ K E
  have hy : IsPrimitiveRoot y (orderOf x) := by
    exact (IsPrimitiveRoot.map_iff_of_injective
      (algebraMap E (AlgebraicClosure K)).injective).mp
        (IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.orderOf x))
  have hle := minpoly.natDegree_le (A := ℚ) y
  rw [← Polynomial.cyclotomic_eq_minpoly_rat hy (orderOf_pos_iff.mpr hx),
    Polynomial.natDegree_cyclotomic, ← finrank_mul_finrank ℚ K E] at hle
  exact hle.trans (Nat.mul_le_mul_left _ he)

noncomputable def testPower (P : Laurent K n) (p : ℕ) : Laurent K n :=
  pull (((p^(finrank ℚ K).factorial:ℕ):ℤ) • (1 : Mat n)) P

theorem testPower_zero {P : Laurent K n} {a : Vec n}
    {x : (AlgebraicClosure K)ˣ} (hx : IsOfFinOrder x) {p : ℕ} (hc : p.Coprime (orderOf x))
    (hz : eval₂ (algebraMap K (AlgebraicClosure K)) x (spec a P) = 0) :
    eval₂ (algebraMap K (AlgebraicClosure K)) x (spec a (testPower P p)) = 0 := by
  have hroot : IsPrimitiveRoot (x : AlgebraicClosure K) (orderOf x) :=
    IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.orderOf x)
  obtain ⟨σ,hs⟩ := torsion_power_conjugate hroot (orderOf_pos_iff.mpr hx) hc
  have he : Units.map σ.toRingEquiv.toMonoidHom x = x ^ (p ^ (finrank ℚ K).factorial) :=
    Units.ext (hs.trans (Units.val_pow_eq_pow_val x _).symm)
  rw [testPower, spec_pull, Matrix.smul_mulVec, Matrix.one_mulVec,
    eval₂_scaled_direction, zpow_natCast, ← he, eval₂_conjugate_unit, hz, map_zero]

theorem testPower_product_zero {P : Laurent K n} {a : Vec n} {f : K[X]} {S : Finset ℕ}
    (hf : f ≠ 0) (he : Associated f.toLaurent (spec a P)) (ht : TorsionOnly (spec a P))
    (hS : ∀ p ∈ S, p.Prime) (h : ∀ m : ℕ, 0 < m → (∀ p ∈ S, p ∣ m) → D^k ≤ m.totient)
    (hb : finrank ℚ K * f.natDegree < D^k)
    (x : (AlgebraicClosure K)ˣ) (hz : eval₂ (algebraMap K (AlgebraicClosure K)) x f.toLaurent = 0) :
    eval₂ (algebraMap K (AlgebraicClosure K)) x (spec a (∏ p ∈ S, testPower P p)) = 0 := by
  have hj := eval₂_zero_of_dvd he.dvd hz
  have hx := isOfFinOrder_iff_pow_eq_one.mpr (ht.root hj)
  have hu := (totient_degree_of_spec_zero hx hf hz).trans_lt hb
  have hex : ∃ p ∈ S, ¬ p ∣ orderOf x := by
    by_contra! hall
    exact hu.not_ge (h _ (orderOf_pos_iff.mpr hx) hall)
  obtain ⟨p,hp,hn⟩ := hex
  rw [map_prod,map_prod]
  exact Finset.prod_eq_zero hp (testPower_zero hx ((hS p hp).coprime_iff_not_dvd.mpr hn) hj)

end Schinzel
