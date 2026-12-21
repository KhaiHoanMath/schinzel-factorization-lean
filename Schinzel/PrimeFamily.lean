module

public import Schinzel.SinglePrime

@[expose] public section

/-!
# A family with a single surviving coefficient

Let S contain the origin and all the coordinate vectors. The Laurent
polynomial with coefficient one at the origin and coefficient p at
every other point of S satisfies the one-prime test. There is no
restriction on the remaining points of S. In particular the origin
can be interior, as it is for a centrally symmetric support.
-/

noncomputable section
namespace Schinzel
open AddMonoidAlgebra
variable {n p : ℕ} {S : Finset (Vec n)}

/-- The constant coefficient is one when the origin belongs to S. -/
def primeFamily (p : ℕ) (S : Finset (Vec n)) : Laurent ℤ n :=
  ofCoeff (Finsupp.onFinset S
    (fun v => if v ∈ S then if v = 0 then 1 else (p : ℤ) else 0)
    (by intro v hv; by_contra h; simp [h] at hv))

theorem primeFamily_coeff (p : ℕ) (S : Finset (Vec n)) (v : Vec n) :
    (primeFamily p S).coeff v = if v ∈ S then if v = 0 then 1 else (p : ℤ) else 0 := rfl

theorem support_primeFamily (hp : p.Prime) (S : Finset (Vec n)) :
    (primeFamily p S).coeff.support = S := by
  ext v
  rw [Finsupp.mem_support_iff, primeFamily_coeff]
  by_cases hv : v ∈ S
  · by_cases he : v = 0 <;> simp [hv, he, hp.ne_zero]
  · simp [hv]

theorem monomialAt_primeFamily (hp : p.Prime) (h0 : 0 ∈ S) :
    MonomialAt (primeFamily p S) p := by
  have h1 : ¬ (p : ℤ) ∣ 1 := by exact_mod_cast hp.not_dvd_one
  have h2 : ¬ (p : ℤ)^2 ∣ (p : ℤ) := by
    intro h
    have hd : p * p ∣ p := Int.natCast_dvd_natCast.mp (by simpa only [Nat.cast_mul, sq] using h)
    exact (lt_mul_of_one_lt_left hp.pos hp.one_lt).not_ge (Nat.le_of_dvd hp.pos hd)
  refine ⟨hp, ?_, ?_⟩
  · rw [support_primeFamily hp]
    refine ⟨0, h0, by simpa [primeFamily_coeff, h0] using h1, fun v hv hv0 => ?_⟩
    simp [primeFamily_coeff, hv, hv0]
  · intro v hv
    rw [support_primeFamily hp] at hv
    rw [primeFamily_coeff, ite_eq_left hv.1]
    split
    · exact fun h => h1 ((dvd_pow_self _ (by decide : (2 : ℕ) ≠ 0)).trans h)
    · exact h2

theorem fullRank_primeFamily (hp : p.Prime) (h0 : 0 ∈ S)
    (hs : ∀ i : Fin n, Pi.single i 1 ∈ S) :
    FullRank (rational (primeFamily p S)) := by
  intro ℓ hℓ
  rw [support_rational, support_primeFamily hp]
  by_contra! he
  have hz (i : Fin n) : ℓ (Pi.single i 1) = 0 :=
    (he _ (hs i) _ h0).trans (map_zero ℓ)
  apply hℓ
  apply AddMonoidHom.ext
  intro v
  have hv : v = ∑ i, v i • (Pi.single i 1 : Vec n) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  change ℓ v = 0
  rw [hv, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_zsmul, hz i, smul_zero]

/-- Generic specialization is irreducible even before removing roots of
unity. The finite rule holds with every positive modulus. -/
theorem theoremA_primeFamily (hn : 2 ≤ n) (hp : p.Prime) (h0 : 0 ∈ S)
    (hs : ∀ i : Fin n, Pi.single i 1 ∈ S) :
    let F := rational (primeFamily p S)
    Outside (fun a => Irreducible (spec a F)) ∧ Irreducible F ∧ Conclusion F ∧
      ∀ e : ℕ, 0 < e → FiniteRule F e := by
  have h := monomialAt_primeFamily hp h0
  have hr := fullRank_primeFamily hp h0 hs
  exact ⟨h.generic hn hr, theoremA_of_single_prime hn hr h⟩

end Schinzel
