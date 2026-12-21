module

public import Schinzel.Pad
public import Schinzel.Specialization
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section

/-!
# Adjoining an unused Laurent variable

Irreducibility is preserved because the extension is a Laurent polynomial
ring in one more variable. We transport the finite factorization rule by
adjoining the identity block to each matrix.
-/

noncomputable section

namespace Schinzel
open AddMonoidAlgebra
open scoped Matrix

variable {K : Type*} [Field K] {n : ℕ}

/-- A prime constant remains prime after adjoining an invertible indeterminate.
It is a prime in the polynomial ring and evaluation at one shows that the
localization cannot turn it into a unit. -/
theorem prime_laurent_C {R : Type*} [CommRing R] [IsDomain R] {r : R} (hr : Prime r) :
    Prime (LaurentPolynomial.C r) := by
  let φ := IsLocalization.toLocalizationMap (.powers (Polynomial.X : Polynomial R))
    (LaurentPolynomial R)
  rw [← Polynomial.toLaurent_C]
  apply φ.map_prime (Polynomial.prime_C_iff.mpr hr)
    (Polynomial.toLaurent_ne_zero.mpr (Polynomial.C_ne_zero.mpr hr.ne_zero))
  intro hu
  change IsUnit (Polynomial.toLaurent (Polynomial.C r)) at hu
  rw [Polynomial.toLaurent_C] at hu
  have h := hu.map (LaurentPolynomial.eval₂ (RingHom.id R) 1)
  rw [LaurentPolynomial.eval₂_C] at h
  exact hr.not_isUnit h

/-- The Laurent constant map reflects irreducibility by evaluation at one. -/
theorem irreducible_laurent_C_iff {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {r : R} :
    Irreducible (LaurentPolynomial.C r) ↔ Irreducible r := by
  refine ⟨fun h ↦ ⟨fun hu ↦ h.not_isUnit (hu.map _), ?_⟩,
    fun hr ↦ (prime_laurent_C hr.prime).irreducible⟩
  intro a b he
  have ho := h.isUnit_or_isUnit ((congrArg LaurentPolynomial.C he).trans (map_mul _ _ _))
  have reflect (x : R) (hx : IsUnit (LaurentPolynomial.C x)) : IsUnit x := by
    have h' := hx.map (LaurentPolynomial.eval₂ (RingHom.id R) 1)
    rwa [LaurentPolynomial.eval₂_C] at h'
  exact ho.imp (reflect _) (reflect _)

/-- Split off the added first coordinate of an exponent vector. -/
def unconsVec (n : ℕ) : Vec (n+1) ≃+ ℤ × Vec n where
  toFun v := (v 0, Fin.tail v)
  invFun v := Fin.cons v.1 v.2
  left_inv := Fin.cons_self_tail
  right_inv v := by simp
  map_add' _ _ := rfl

/-- Regard Laurent polynomials in `n+1` variables as Laurent polynomials
in the first variable over the Laurent ring in the other `n` variables. -/
def laurentTower : Laurent K (n+1) ≃+* LaurentPolynomial (Laurent K n) :=
  (mapDomainRingEquiv K (unconsVec n)).trans curryRingEquiv

@[simp] theorem laurentTower_extend (F : Laurent K n) :
    laurentTower (extend F) = LaurentPolynomial.C F := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add]
  | single v c =>
    have hv : unconsVec n (pad n v) = (0, v) := by
      change ((Fin.cons 0 v : Vec (n+1)) 0, Fin.tail (Fin.cons 0 v : Vec (n+1))) = _
      simp
    rw [extend_single, laurentTower, RingEquiv.trans_apply, mapDomainRingEquiv_single,
      hv, curryRingEquiv_single]
    rfl

theorem irreducible_extend_iff {F : Laurent K n} :
    Irreducible (extend F) ↔ Irreducible F := by
  let _ := laurent_ufd K n
  rw [← MulEquiv.irreducible_iff laurentTower, laurentTower_extend,
    irreducible_laurent_C_iff]

/-- Extend the isogeny by the identity in the new coordinate. -/
def extendMatrix (U : Mat n) : Mat (n+1) :=
  Matrix.of (Fin.cons (Fin.cons 1 (fun _ ↦ 0)) (fun i ↦ Fin.cons 0 (U i)))

theorem det_extendMatrix (U : Mat n) : (extendMatrix U).det = U.det := by
  have hsub : (extendMatrix U).submatrix Fin.succ (0 : Fin (n+1)).succAbove = U := by
    ext i j
    simp [extendMatrix]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, hsub]
  simp [extendMatrix]

theorem extendMatrix_direction (U : Mat n) (b : Vec n) (c : ℤ) :
    (extendMatrix U).mulVec (Fin.cons c b) = Fin.cons c (U.mulVec b) := by
  ext i
  cases i using Fin.cases <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, extendMatrix]

theorem pad_vecMul (v : Vec n) (U : Mat n) :
    pad n v ᵥ* extendMatrix U = pad n (v ᵥ* U) := by
  ext i
  cases i using Fin.cases <;>
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, extendMatrix]

theorem pull_extend (U : Mat n) (F : Laurent K n) :
    pull (extendMatrix U) (extend F) = extend (pull U F) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add, map_add]
  | single v c => rw [extend_single, pull_single, pull_single, extend_single, pad_vecMul]

theorem dotProduct_pad (v : Vec n) (a : Vec (n+1)) :
    dotProduct (pad n v) a = dotProduct v (Fin.tail a) := by
  simp [dotProduct, Fin.sum_univ_succ, Fin.tail]

theorem spec_extend (a : Vec (n+1)) (F : Laurent K n) :
    spec a (extend F) = spec (Fin.tail a) F := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add]
  | single v c => rw [extend_single, spec_single, spec_single, dotProduct_pad]

theorem NoShortRelation.tail {N : ℕ} {a : Vec (n+1)} (ha : NoShortRelation N a) :
    NoShortRelation N (Fin.tail a) := by
  intro v hv hvn
  rw [← dotProduct_pad]
  apply ha _ (fun hz ↦ hv (pad_injective n (hz.trans (map_zero _).symm)))
  intro i
  cases i using Fin.cases
  · simp
  · simpa using hvn _

/-- Both factor lists extend with the same indexing. On the target side
the specialized polynomials are literally unchanged. -/
theorem Induces.extend {F : Laurent K n} {a : Vec (n+1)} {U : Mat n}
    {b : Vec n} {l : List (Laurent K n)} (h : Induces F (Fin.tail a) U b l) :
    Induces (Schinzel.extend F) a (extendMatrix U) (Fin.cons (a 0) b)
      (l.map Schinzel.extend) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [extendMatrix_direction, h.direction, Fin.cons_self_tail]
  · rw [spec_extend]
    exact h.nonzero
  · rw [pull_extend, ← map_list_prod]
    exact h.source.map _
  · intro J hj
    obtain ⟨Q, hq, rfl⟩ := List.mem_map.mp hj
    exact irreducible_extend_iff.mpr (h.factors Q hq)
  · intro J hj
    obtain ⟨Q, hq, rfl⟩ := List.mem_map.mp hj
    rw [spec_extend, Fin.tail_cons]
    exact h.surviving Q hq
  · simpa only [List.pairwise_map, spec_extend, Fin.tail_cons] using h.distinct
  · simpa only [List.map_map, Function.comp_def, spec_extend, Fin.tail_cons] using h.target

/-- Adjoining an unused variable preserves the finite factorization rule
with the same bound on short relations. -/
theorem FactorizationRule.extend {F : Laurent K n} (h : FactorizationRule F) :
    FactorizationRule (Schinzel.extend F) := by
  classical
  obtain ⟨s, hs, N, ha⟩ := h
  refine ⟨s.image extendMatrix, ?_, N, fun a hrel ↦ ?_⟩
  · intro V hv
    obtain ⟨U, hu, rfl⟩ := Finset.mem_image.mp hv
    rw [det_extendMatrix]
    exact hs U hu
  · obtain ⟨U, hu, b, l, hi⟩ := ha _ hrel.tail
    exact ⟨_, Finset.mem_image_of_mem _ hu, _, _, hi.extend⟩

end Schinzel
