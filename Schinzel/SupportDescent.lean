module

public import Schinzel.TheoremA

@[expose] public section

/-!
# Descending factors from a common power cover

A support condition on the factors of a power substitution suffices to
compare the numbers of factors over two nested lattices. The proof uses
only the adjugate identity and descent of exponents, so it works over the
original field and requires no compatibility between geometric labels.
-/

noncomputable section
namespace Schinzel
open AddMonoidAlgebra UniqueFactorizationMonoid
open scoped Matrix

/-- The differences of exponents, multiplied by e, lie in mℤⁿ. -/
def Concentrated {K : Type*} [Field K] {n : ℕ} (P : Laurent K n) (m e : ℕ) : Prop :=
  ∀ v ∈ P.coeff.support, ∀ w ∈ P.coeff.support, ∀ i, (m : ℤ) ∣ (e : ℤ) * (v i - w i)

variable {K : Type*} [Field K] {n m e : ℕ} {U V W : Mat n}

/-- A common power cover, with the sign chosen so that its exponent is positive. -/
theorem common_power_cover (A : Mat n) (hA : A.det ≠ 0) :
    ∃ (m : ℕ) (W : Mat n), m ≠ 0 ∧ W.det ≠ 0 ∧
      A * W = (m : ℤ) • (1 : Mat n) ∧ W * A = (m : ℤ) • (1 : Mat n) := by
  let W := A.det.sign • A.adjugate
  have h : A * W = (A.det.natAbs : ℤ) • (1 : Mat n) := by
    unfold W
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, Int.sign_mul_self]
  refine ⟨A.det.natAbs, W, Int.natAbs_ne_zero.mpr hA, ?_, h, ?_⟩
  · have he := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_smul (1 : Mat n), Matrix.det_one, mul_one] at he
    apply right_ne_zero_of_mul (a := A.det)
    rw [he]
    exact pow_ne_zero _ (Int.natCast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hA))
  · unfold W
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, Int.sign_mul_self]

/-- If a row pairs to multiples of m on both summands in the lattice
identity, it does so on the column lattice of U. -/
private theorem divisible_on_columns
    (hl : (U * V).mulVecLin.range ⊔ multiples n e = U.mulVecLin.range)
    {q : Vec n} (hd : ∀ i, (m : ℤ) ∣ (e : ℤ) * q i)
    {d : Vec n} (hq : q ᵥ* (U * V) = (m : ℤ) • d) (i : Fin n) :
    (m : ℤ) ∣ (q ᵥ* U) i := by
  let b : Vec n := Pi.single i 1
  have hb : U *ᵥ b ∈ (U * V).mulVecLin.range ⊔ multiples n e := by
    rw [hl]
    exact ⟨b, rfl⟩
  obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, hxy⟩ := Submodule.mem_sup.mp hb
  change (U * V) *ᵥ x + (e : ℤ) • y = U *ᵥ b at hxy
  rw [← dotProduct_single_one (q ᵥ* U) i, ← Matrix.dotProduct_mulVec]
  change (m : ℤ) ∣ q ⬝ᵥ (U *ᵥ b)
  rw [← hxy, dotProduct_add, Matrix.dotProduct_mulVec, hq, smul_dotProduct,
    dotProduct_smul, ← smul_dotProduct (e : ℤ)]
  apply dvd_add
  · exact dvd_mul_right _ _
  · exact Finset.dvd_sum (fun j _ ↦ dvd_mul_of_dvd_left (hd j) (y j))

/-- In a common cover the pairing criterion gives integral preimages of
the original differences under the row map of V. -/
theorem row_descent (hm : m ≠ 0) (hW : W * (U * V) = (m : ℤ) • (1 : Mat n))
    (hl : (U * V).mulVecLin.range ⊔ multiples n e = U.mulVecLin.range)
    (d : Vec n) (hd : ∀ i, (m : ℤ) ∣ (e : ℤ) * (d ᵥ* W) i) :
    ∃ z : Vec n, z ᵥ* V = d := by
  have hq : (d ᵥ* W) ᵥ* (U * V) = (m : ℤ) • d := by
    rw [Matrix.vecMul_vecMul, hW, Matrix.vecMul_smul, Matrix.vecMul_one]
  choose z hz using divisible_on_columns hl hd hq
  have he : (d ᵥ* W) ᵥ* U = (m : ℤ) • z := funext hz
  refine ⟨z, smul_right_injective (Vec n) (Int.natCast_ne_zero.mpr hm) ?_⟩
  change (m : ℤ) • (z ᵥ* V) = _
  rw [← Matrix.smul_vecMul, ← he, Matrix.vecMul_vecMul _ U V, hq]

/-- A polynomial supported on a translate of the row lattice is a pullback
up to a unit. -/
theorem associated_pull_of_support {J : Laurent K n} (hV : V.det ≠ 0) (hJ : J ≠ 0)
    (hs : ∀ v ∈ J.coeff.support, ∀ w ∈ J.coeff.support, ∃ z, z ᵥ* V = v - w) :
    ∃ T : Laurent K n, Associated J (pull V T) := by
  obtain ⟨w, hw⟩ := Finsupp.support_nonempty_iff.mpr
    (show J.coeff ≠ 0 from fun hz ↦ hJ (by ext v; rw [hz]; rfl))
  let P := J * single (-w) 1
  have hsub : (P.coeff.support : Set (Vec n)) ⊆ Set.range V.vecMulLinear.toAddMonoidHom := by
    intro v hv
    have h := Finsupp.mem_support_iff.mp hv
    change (J * single (-w) 1).coeff v ≠ 0 at h
    rw [coeff_mul_single_apply, neg_neg, mul_one] at h
    obtain ⟨z, hz⟩ := hs _ (Finsupp.mem_support_iff.mpr h) w hw
    exact ⟨z, hz.trans (add_sub_cancel_right ..)⟩
  have hu : IsUnit (single (-w) (1 : K)) := by
    apply isUnit_iff_dvd_one.mpr
    refine ⟨single w 1, ?_⟩
    rw [single_mul_single, neg_add_cancel, one_mul]
    rfl
  let T := comapDomain V.vecMulLinear.toAddMonoidHom (exponent_injective hV) P
  have ht : pull V T = P := mapDomain_comapDomain hsub (exponent_injective hV)
  exact ⟨T, ht.symm ▸ (associated_mul_unit_left J _ hu).symm⟩

/-- Concentration after the common power cover forces descent by V. -/
theorem Concentrated.descend {J : Laurent K n}
    (h : Concentrated (pull W J) m e) (hm : m ≠ 0) (hV : V.det ≠ 0)
    (hW : W.det ≠ 0) (hcover : W * (U * V) = (m : ℤ) • (1 : Mat n))
    (hl : (U * V).mulVecLin.range ⊔ multiples n e = U.mulVecLin.range)
    (hJ : J ≠ 0) : ∃ T : Laurent K n, Associated J (pull V T) := by
  have hs (v : Vec n) (hv : v ∈ J.coeff.support) :
      v ᵥ* W ∈ (pull W J).coeff.support := by
    apply Finsupp.mem_support_iff.mpr
    let f := W.vecMulLinear.toAddMonoidHom
    change J.coeff.mapDomain f (f v) ≠ 0
    rw [Finsupp.mapDomain_apply_of_injective (exponent_injective hW)]
    exact Finsupp.mem_support_iff.mp hv
  apply associated_pull_of_support hV hJ
  intro v hv w hw
  apply row_descent hm hcover hl
  intro i
  rw [Matrix.sub_vecMul, Pi.sub_apply]
  exact h _ (hs v hv) _ (hs w hw) i

attribute [local instance] laurent_ufd

/-- If every irreducible factor descends up to a unit, the pullback adds
no factors, even counting multiplicities. -/
theorem factorCount_eq_of_descent {Q : Laurent K n} (hV : V.det ≠ 0) (hq : Q ≠ 0)
    (hd : ∀ J : Laurent K n, Irreducible J → J ∣ pull V Q →
      ∃ T : Laurent K n, Associated J (pull V T)) :
    factorCount (pull V Q) = factorCount Q := by
  induction Q using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hq rfl).elim
  | unit u hu =>
    unfold factorCount
    rw [(factors_eq_zero (pull_ne_zero hV hq)).mpr (hu.map (pull V)),
      (factors_eq_zero hq).mpr hu]
  | mul a i ha hi ih =>
    rw [map_mul] at hd ⊢
    obtain ⟨J, hj, hjd⟩ := WfDvdMonoid.exists_irreducible_factor
      (mt (isUnit_pull_iff hV i).mp hi.not_isUnit) (pull_ne_zero hV hi.ne_zero)
    obtain ⟨T, ht⟩ := hd J hj (dvd_mul_of_dvd_left hjd _)
    have hti : T ∣ i := (pull_dvd_pull_iff hV T i).mp (ht.symm.dvd.trans hjd)
    have htu : ¬ IsUnit T := fun hu ↦ (ht.irreducible hj).not_isUnit (hu.map (pull V))
    have hit := (hi.dvd_iff.mp hti).resolve_left htu
    have hpi : Irreducible (pull V i) :=
      ((hit.map (pull V)).symm).irreducible (ht.irreducible hj)
    rw [factorCount_mul (pull_ne_zero hV hi.ne_zero) (pull_ne_zero hV ha),
      factorCount_mul hi.ne_zero ha, factorCount_one hi, factorCount_one hpi,
      ih ha (fun J hJ hJd ↦ hd J hJ (dvd_mul_of_dvd_right hJd _))]

/-- It suffices to control the support differences of factors on power
covers. No geometric labelling or characteristic assumption is needed. -/
theorem countComparison_of_concentrated {F : Laurent K n} (hf : Irreducible F) (e : ℕ)
    (h : ∀ m : ℕ, m ≠ 0 → ∀ P : Laurent K n,
      P ∣ pull ((m : ℤ) • (1 : Mat n)) F → Concentrated P m e) :
    CountComparison F e := by
  intro U V hU hV hl
  have hdet : (U * V).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hU hV
  obtain ⟨m, W, hm, hW, h₁, h₂⟩ := common_power_cover _ hdet
  rw [pull_mul]
  apply le_of_eq
  apply factorCount_eq_of_descent hV (pull_ne_zero hU hf.ne_zero)
  intro J hj hd
  have hd' := map_dvd (pull W) hd
  rw [← pull_mul U V, ← pull_mul, h₁] at hd'
  exact (h m hm _ hd').descend hm hV hW h₂ hl hj.ne_zero

end Schinzel
