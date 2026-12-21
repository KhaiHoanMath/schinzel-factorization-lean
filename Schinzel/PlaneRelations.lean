module

public import Schinzel.Specialization

@[expose] public section

/-!
# Avoiding finitely many points on the two-dimensional torus

For a fixed pair of coordinates, a nontorsion parametrization can occur
only along a single rational line. We combine these exceptional lines over
the finite sets of zeros of two univariate Laurent polynomials.
-/

noncomputable section
namespace Schinzel
open LaurentPolynomial

variable {K : Type*} [Field K]

/-- A nonzero Laurent polynomial has finitely many zeros on the torus
over any extension field. -/
theorem finite_laurent_zeros {L : Type*} [Field L] (f : K →+* L)
    {P : LaurentPolynomial K} (hp : P ≠ 0) :
    {x : Lˣ | eval₂ f x P = 0}.Finite := by
  induction P using LaurentPolynomial.induction_on_mul_T with
  | mul_T p n =>
    have h : p ≠ 0 := by
      rintro rfl
      exact hp (by simp)
    have hm : p.map f ≠ 0 := Polynomial.map_ne_zero h
    apply ((Polynomial.finite_setOfPred_isRoot hm).preimage Units.val_injective.injOn).subset
    intro x hx
    change eval₂ f x (p.toLaurent * T (-(n : ℤ))) = 0 at hx
    rw [map_mul, eval₂_toLaurent] at hx
    change (p.map f).eval x.val = 0
    rw [Polynomial.eval_map]
    exact (mul_eq_zero.mp hx).resolve_right (((isUnit_T _).map (eval₂ f x)).ne_zero)

/-- A pair admitting a common power parametrization satisfies a nontrivial
integral relation, even when both coordinates are the identity. -/
private theorem exists_power_relation {G : Type*} [Group G] (x : G) (m n : ℤ) :
    ∃ b c : ℤ, (b ≠ 0 ∨ c ≠ 0) ∧ (x ^ m) ^ b = (x ^ n) ^ c := by
  by_cases hm : m = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hm]⟩
  · exact ⟨n, m, Or.inr hm, by rw [← zpow_mul, ← zpow_mul, mul_comm m n]⟩

/-- If y and z satisfy y^b = z^c, then a parametrization by x forces
x raised to the power b a₀ − c a₁ to be the identity. -/
theorem outside_point {G : Type*} [Group G] (y z : G) :
    Outside (n := 2) (fun a => ∀ x : G, x ^ a 0 = y → x ^ a 1 = z →
      ∃ k : ℕ, 0 < k ∧ x ^ k = 1) := by
  by_cases h : ∃ b c : ℤ, (b ≠ 0 ∨ c ≠ 0) ∧ y ^ b = z ^ c
  · obtain ⟨b, c, hn, he⟩ := h
    let v : Vec 2 := ![b, -c]
    have hv : v ≠ 0 := by
      intro hz
      have hb : b = 0 := congrFun hz 0
      have hc : -c = 0 := congrFun hz 1
      exact hn.elim (fun h ↦ h hb) (fun h ↦ h (neg_eq_zero.mp hc))
    refine ⟨{v}, fun a ha x hx hy ↦ ?_⟩
    have hne : a 0 * b - a 1 * c ≠ 0 := by
      have ht := ha v (Finset.mem_singleton_self v) hv
      rw [dotProduct, Fin.sum_univ_two] at ht
      change b * a 0 + -c * a 1 ≠ 0 at ht
      rwa [neg_mul, ← sub_eq_add_neg, mul_comm b, mul_comm c] at ht
    refine ⟨_, Int.natAbs_pos.mpr hne, pow_natAbs_eq_one.mpr ?_⟩
    rw [zpow_sub, zpow_mul, zpow_mul, hx, hy, he, mul_inv_cancel]
  · refine ⟨∅, fun a _ x hx hy ↦ ?_⟩
    exact (h (hx ▸ hy ▸ exists_power_relation x (a 0) (a 1))).elim

/-- A finite set of points contributes at most finitely many exceptional lines. -/
theorem plane_finite_points {G : Type*} [Group G] {S : Set (G × G)} (hs : S.Finite) :
    Outside (n := 2) (fun a => ∀ x : G, (x ^ a 0, x ^ a 1) ∈ S →
      ∃ k : ℕ, 0 < k ∧ x ^ k = 1) := by
  have h : Outside (n := 2) (fun a => ∀ p ∈ hs.toFinset, ∀ x : G,
      x ^ a 0 = p.1 → x ^ a 1 = p.2 → ∃ k : ℕ, 0 < k ∧ x ^ k = 1) :=
    Outside.all fun p _ ↦ outside_point p.1 p.2
  exact h.mono fun a h' x hx ↦ h' (x ^ a 0, x ^ a 1) (hs.mem_toFinset.mpr hx) x rfl rfl

/-- Outside finitely many rational lines, every simultaneous zero of
A(X^a₀) and B(X^a₁) in the torus is a root of unity. -/
theorem plane_relations (A B : LaurentPolynomial K) (ha : A ≠ 0) (hb : B ≠ 0) :
    Outside (n := 2) (fun a => ∀ x : (AlgebraicClosure K)ˣ,
      eval₂ (algebraMap K (AlgebraicClosure K)) (x ^ a 0) A = 0 →
      eval₂ (algebraMap K (AlgebraicClosure K)) (x ^ a 1) B = 0 →
      ∃ k : ℕ, 0 < k ∧ x ^ k = 1) := by
  let f := algebraMap K (AlgebraicClosure K)
  have h := (finite_laurent_zeros f ha).prod (finite_laurent_zeros f hb)
  exact (plane_finite_points h).mono fun _ h' x hx hy ↦ h' x ⟨hx, hy⟩

end Schinzel
