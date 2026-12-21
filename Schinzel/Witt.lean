module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.RingTheory.Valuation.Basic

@[expose] public section

/-!
# The polynomial obstruction in §2.2

We work multiplicatively with a radius r = exp t, so neither a logarithm nor
a choice of roots in the value group is necessary. The value group may be any
linearly ordered commutative group with zero. The coefficient algebra need
not be reduced or a domain.

The two transfer implications in TwoSteps are hypotheses. This file does not
construct a vanishing chain over a number field.
-/

namespace Schinzel.Witt

noncomputable section

variable {k S Γ σ ι : Type*} [Field k] [CommRing S] [Algebra k S]
  [LinearOrderedCommGroupWithZero Γ]

/-- Weight of a monomial. -/
def weight (w : σ → ℕ) (d : σ →₀ ℕ) : ℕ :=
  ∑ j ∈ d.support, w j * d j

/-- The support formulation works for the zero polynomial as well. -/
def Bounded (w : σ → ℕ) (D : ℕ) (P : MvPolynomial σ k) : Prop :=
  ∀ d ∈ P.support, weight w d ≤ D

/-- Strict bound used for the cofactors in an elimination identity. -/
def Below (w : σ → ℕ) (D : ℕ) (P : MvPolynomial σ k) : Prop :=
  ∀ d ∈ P.support, weight w d < D

section Estimates

variable (v : Valuation S Γ) [v.IsTrivialOn k]

private theorem term_le {w : σ → ℕ} {r : Γ} {x : σ → S}
    (hx : ∀ j, v (x j) ≤ r ^ w j) (c : k) (d : σ →₀ ℕ) :
    v (algebraMap k S c * ∏ j ∈ d.support, x j ^ d j) ≤ r ^ weight w d := by
  rw [v.map_mul, map_prod]
  refine (mul_le_of_le_one_left zero_le
    (Valuation.IsTrivialOn.valuation_algebraMap_le_one v c)).trans ?_
  rw [weight, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod₀ (fun _ _ => zero_le)
  intro j _
  rw [v.map_pow, pow_mul]
  exact pow_le_pow_left₀ zero_le (hx j) _

/-- Weighted monomials in a closed polydisc give a uniform bound. -/
theorem aeval_le {w : σ → ℕ} {D : ℕ} {r : Γ} {x : σ → S}
    {P : MvPolynomial σ k} (hr : 1 ≤ r) (hx : ∀ j, v (x j) ≤ r ^ w j)
    (hP : Bounded w D P) : v (MvPolynomial.aeval x P) ≤ r ^ D := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  exact v.map_sum_le fun d hd =>
    (term_le v hx (P.coeff d) d).trans (pow_le_pow_right₀ hr (hP d hd))

/-- At a radius strictly greater than one, the strict weight bound
on the cofactors gives a strict inequality. -/
theorem aeval_lt {w : σ → ℕ} {D : ℕ} {r : Γ} {x : σ → S}
    {P : MvPolynomial σ k} (hr : 1 < r) (hx : ∀ j, v (x j) ≤ r ^ w j)
    (hP : Below w D P) : v (MvPolynomial.aeval x P) < r ^ D := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  exact v.map_sum_lt' (pow_pos (zero_lt_one.trans hr) _) fun d hd =>
    (term_le v hx (P.coeff d) d).trans_lt (pow_lt_pow_right₀ hr (hP d hd))

/-- No cancellation at the leading term, including when the polynomial
is a nonzero constant. -/
theorem dominant_term {L : Polynomial k} (hL : L ≠ 0) {x : S} (hx : 1 < v x) :
    v (Polynomial.aeval x L) = v x ^ L.natDegree := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
  have htop : v (algebraMap k S (L.coeff L.natDegree)) = 1 :=
    Valuation.IsTrivialOn.eq_one _ (Polynomial.leadingCoeff_ne_zero.mpr hL)
  rw [v.map_sum_eq_of_lt (j := L.natDegree) (Finset.mem_range.mpr (Nat.lt_succ_self _))]
  · rw [v.map_mul, htop, one_mul, v.map_pow]
  · intro i hi
    obtain ⟨hi, hne⟩ := Finset.mem_sdiff.mp hi
    have hlt : i < L.natDegree :=
      lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
        (fun heq => hne (Finset.mem_singleton.mpr heq))
    rw [v.map_mul, v.map_mul, htop, one_mul, v.map_pow, v.map_pow]
    exact (mul_le_of_le_one_left zero_le
      (Valuation.IsTrivialOn.valuation_algebraMap_le_one v _)).trans_lt
      (pow_lt_pow_right₀ hx hlt)

end Estimates

/-- An elimination identity with a distinguished variable j. -/
structure Elimination (k σ ι : Type*) [Field k] [Fintype ι]
    (w : σ → ℕ) (D : ℕ) (j : σ) where
  L : Polynomial k
  nonzero : L ≠ 0
  A : ι → MvPolynomial σ k
  G : ι → MvPolynomial σ k
  strict : ∀ i, Below w D (A i)
  bounded : ∀ i, Bounded w D (G i)
  identity : Polynomial.aeval (MvPolynomial.X j) L = ∑ i, A i * G i

variable [Fintype ι]

/-- A common elimination identity rules out a pole whenever all its
generators have the requisite decay at the same valuation. -/
theorem Elimination.no_pole {w : σ → ℕ} {D : ℕ} {j : σ}
    (E : Elimination k σ ι w D j) (v : Valuation S Γ) [v.IsTrivialOn k]
    {x : σ → S} {r : Γ} (hj : w j = 1)
    (hx : ∀ l, v (x l) ≤ r ^ w l)
    (hG : ∀ i, v (MvPolynomial.aeval x (E.G i)) ≤ (r ^ D)⁻¹) :
    v (x j) ≤ 1 := by
  by_contra! hp
  have hr : 1 < r := hp.trans_le (by simpa [hj] using hx j)
  have hsum : Polynomial.aeval (x j) E.L =
      ∑ i, MvPolynomial.aeval x (E.A i) * MvPolynomial.aeval x (E.G i) := by
    simpa only [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X, map_sum, map_mul]
      using congrArg (MvPolynomial.aeval x) E.identity
  have hsmall : v (Polynomial.aeval (x j) E.L) < 1 := by
    rw [hsum]
    apply v.map_sum_lt one_ne_zero
    intro i _
    rw [v.map_mul]
    refine (mul_le_mul_of_nonneg_left (hG i) zero_le).trans_lt ?_
    rw [mul_inv_lt_iff₀ (pow_pos (zero_lt_one.trans hr) _), one_mul]
    exact aeval_lt v hr hx (E.strict i)
  rw [dominant_term v E.nonzero hp] at hsmall
  exact (one_le_pow₀ hp.le).not_gt hsmall

/-- In each pair the index false denotes coordinate zero. -/
def coordWeight (p : ℕ) : Bool → ℕ
  | false => 1
  | true => p

/-- The two pairs (U,w) that occur in a chart. -/
def chartWeight (p : ℕ) (i : Bool × Bool) : ℕ := coordWeight p i.2

/-- Data of one chart at a Witt point. The multiplier is its index-one
ghost coordinate, i.e. the p-th power of the zeroth Witt coordinate of λ. -/
structure Chart (S : Type*) where
  value : Bool × Bool → S
  multiplier : S

/-- It suffices to test the polynomial criterion on the four charts
after evaluating them at the given point. -/
def Cleared (p D : ℕ) (x : Bool → S) (c : Chart S)
    (P : MvPolynomial Bool k) : Prop :=
  ∃ Q : MvPolynomial (Bool × Bool) k, Bounded (chartWeight p) D Q ∧
    c.multiplier * MvPolynomial.aeval x P = MvPolynomial.aeval c.value Q

/-- All radii at least one are allowed as in the pole-clearing test.
This avoids taking p-th roots in the ordered value group. -/
def Chart.test (c : Chart S) (p D : ℕ) (v : Valuation S Γ) (g : S) : Prop :=
  ∀ r : Γ, 1 ≤ r → (∀ i, v (c.value i) ≤ r ^ chartWeight p i) →
    v (c.multiplier * g) ≤ r ^ D

theorem Cleared.test {p D : ℕ} {x : Bool → S} {c : Chart S} {P : MvPolynomial Bool k}
    (h : Cleared p D x c P) (v : Valuation S Γ) [v.IsTrivialOn k] :
    c.test p D v (MvPolynomial.aeval x P) := by
  obtain ⟨Q, hQ, heq⟩ := h
  intro r hr hc
  rw [heq]
  exact aeval_le v hr hc hQ

/-- The part of a two-step vanishing chain used in Lemma 2.3.
The first transition is restricted to polynomials in the x coordinates.
The second family has no chart coordinates and has multipliers 1 and x.
There is no finiteness assumption on either set of valuations. -/
structure TwoSteps (k Γ : Type*) [Field k] [LinearOrderedCommGroupWithZero Γ]
    {S : Type*} [CommRing S] [Algebra k S] (p D : ℕ)
    (x : Bool → S) (c : Fin 4 → Chart S) where
  V₀ : Set (Valuation S Γ)
  V₁ : Set (Valuation S Γ × Γ)
  π : S →ₐ[k] k
  trivial₀ : ∀ v ∈ V₀, v.IsTrivialOn k
  trivial₁ : ∀ z ∈ V₁, z.1.IsTrivialOn k
  size : ∀ z ∈ V₁, ∀ i, z.1 (x i) ≤ z.2 ^ coordWeight p i
  first : ∀ P : MvPolynomial Bool k, Bounded (coordWeight p) D P →
    (∀ v ∈ V₀, ∀ j, (c j).test p D v (MvPolynomial.aeval x P)) →
    ∀ z ∈ V₁, z.1 (MvPolynomial.aeval x P) ≤ (z.2 ^ D)⁻¹
  second : ∀ P : MvPolynomial Bool k, Bounded (coordWeight p) D P →
    (∀ z ∈ V₁, z.1 (MvPolynomial.aeval x P) ≤ 1 ∧
       z.1 (x false ^ p * MvPolynomial.aeval x P) ≤ 1) →
    π (MvPolynomial.aeval x P) = 0

/-- The valuation argument in §2.2. At each valuation in the second
set, the same identity excludes a pole of the first coordinate. The
second family then clears 1, contradicting that π is a homomorphism. -/
theorem twoStep_obstruction {p D : ℕ} {x : Bool → S} {c : Fin 4 → Chart S}
    (T : TwoSteps k Γ p D x c)
    (E : Elimination k Bool ι (coordWeight p) D false)
    (hclear : ∀ i j, Cleared p D x (c j) (E.G i)) : False := by
  have decay (i : ι) : ∀ z ∈ T.V₁, z.1 (MvPolynomial.aeval x (E.G i)) ≤ (z.2 ^ D)⁻¹ := by
    apply T.first (E.G i) (E.bounded i)
    intro v hv j
    let := T.trivial₀ v hv
    exact (hclear i j).test v
  have hunit : Bounded (coordWeight p) D (1 : MvPolynomial Bool k) := by
    intro d hd
    have hd0 : d = 0 := by simpa using hd
    simp [hd0, weight]
  have h1 := T.second 1 hunit (by
    intro z hz
    let := T.trivial₁ z hz
    have hx : z.1 (x false) ≤ 1 :=
      E.no_pole z.1 rfl (T.size z hz) (fun i => decay i z hz)
    rw [map_one, mul_one, z.1.map_one, z.1.map_pow]
    exact ⟨le_rfl, pow_le_one₀ zero_le hx⟩)
  rw [map_one, map_one] at h1
  exact one_ne_zero h1

end

end Schinzel.Witt
