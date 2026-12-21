module

public import Schinzel.Reduced
public import Schinzel.TestLine

@[expose] public section

/-!
# Affine rank of factors under a monomial substitution

If a factor of the pullback is homogeneous for a weight, it also divides
the Euler derivative for that weight. Regularity modulo the original
polynomial then forces its own Euler derivative to be a multiple of it.
Comparison of extremal exponents shows that the multiple is a scalar.
-/

noncomputable section
namespace Schinzel
open AddMonoidAlgebra
open scoped Matrix

variable {K : Type*} [Field K] {n : ℕ}

/-- The support lies in no affine hyperplane with integral normal vector. -/
def FullRank (F : Laurent K n) : Prop :=
  ∀ ℓ : Vec n →+ ℤ, ℓ ≠ 0 →
    ∃ v ∈ F.coeff.support, ∃ w ∈ F.coeff.support, ℓ v ≠ ℓ w

private theorem support_nonempty {P : Laurent K n} (hp : P ≠ 0) :
    P.coeff.support.Nonempty :=
  Finsupp.support_nonempty_iff.mpr fun h ↦ hp (by ext v; rw [h]; rfl)

/-- If multiplication by Q introduces no new exponent, Q has no exponent
of positive weight for any weight separating its support. -/
private theorem nonpositive_of_support_subset {P Q : Laurent K n} (hp : P ≠ 0)
    (hsub : (P * Q).coeff.support ⊆ P.coeff.support)
    (ℓ : Vec n →+ ℤ) (hℓ : Set.InjOn ℓ (Q.coeff.support : Set (Vec n)))
    (v : Vec n) (hv : v ∈ Q.coeff.support) : ℓ v ≤ 0 := by
  obtain ⟨x, hx, hxmax⟩ := Finset.exists_max_image _ ℓ (support_nonempty hp)
  obtain ⟨y, hy, hymax⟩ := Finset.exists_max_image Q.coeff.support ℓ ⟨v, hv⟩
  have hu : UniqueAdd P.coeff.support Q.coeff.support x y := by
    intro a b ha hb heq
    have h := congrArg ℓ heq
    rw [map_add, map_add] at h
    have hax := hxmax a ha
    have hby := hymax b hb
    have hb' : b = y := hℓ hb hy (by omega)
    subst b
    exact ⟨add_right_cancel heq, rfl⟩
  have hxy : x + y ∈ (P * Q).coeff.support := by
    apply Finsupp.mem_support_iff.mpr
    rw [coeff_mul_add_of_uniqueAdd hu]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp hx) (Finsupp.mem_support_iff.mp hy)
  have h := hxmax (x + y) (hsub hxy)
  rw [map_add] at h
  exact (hymax v hv).trans (by omega)

/-- A support-preserving multiplier is a scalar. -/
theorem scalar_of_support_subset {P Q : Laurent K n} (hp : P ≠ 0)
    (hsub : (P * Q).coeff.support ⊆ P.coeff.support) :
    ∃ c : K, Q = single 0 c := by
  obtain ⟨a, ha⟩ := exists_generic (collisionSet Q ∪ Q.coeff.support)
  have hi := support_separated Q (a := a) (fun v hv ↦ ha v (Finset.mem_union_left _ hv))
  have hz (v : Vec n) (hv : v ∈ Q.coeff.support) : v = 0 := by
    have h₁ := nonpositive_of_support_subset hp hsub (line a) hi v hv
    have h₂ := nonpositive_of_support_subset hp hsub (-(line a))
      (fun _ hu _ hw he ↦ hi hu hw (neg_injective he)) v hv
    change -(line a v) ≤ 0 at h₂
    by_contra hne
    apply ha v (Finset.mem_union_right _ hv) hne
    change line a v = 0
    omega
  refine ⟨Q.coeff 0, ?_⟩
  ext v
  by_cases hv : v = 0
  · subst v
    simp
  · simpa [Ne.symm hv] using mt (hz v) hv

/-- In characteristic zero, no nontrivial Euler derivation preserves
the principal ideal of a full-rank nonzero Laurent polynomial. -/
theorem FullRank.not_dvd_euler [CharZero K] {F : Laurent K n} (hr : FullRank F)
    (hf : F ≠ 0) {ℓ : Vec n →+ ℤ} (hℓ : ℓ ≠ 0) : ¬ F ∣ euler ℓ F := by
  rintro ⟨Q, hQ⟩
  have hsub : (F * Q).coeff.support ⊆ F.coeff.support := by
    rw [← hQ]
    intro v hv
    exact Finsupp.mem_support_iff.mpr fun hz ↦
      Finsupp.mem_support_iff.mp hv (by rw [euler_coeff, hz, mul_zero])
  obtain ⟨c, rfl⟩ := scalar_of_support_subset hf hsub
  have hval (v : Vec n) (hv : v ∈ F.coeff.support) : (ℓ v : K) = c := by
    have h := congrArg (fun P : Laurent K n ↦ P.coeff v) hQ
    change (euler ℓ F).coeff v = (F * single 0 c).coeff v at h
    rw [euler_coeff, coeff_mul_single_zero, mul_comm _ c] at h
    exact mul_right_cancel₀ (Finsupp.mem_support_iff.mp hv) h
  obtain ⟨v, hv, w, hw, hne⟩ := hr ℓ hℓ
  exact hne (Int.cast_injective ((hval v hv).trans (hval w hw).symm))

private theorem weight_comp_ne_zero {U : Mat n} (hU : U.det ≠ 0)
    {ℓ : Vec n →+ ℤ} (hℓ : ℓ ≠ 0) : ℓ.comp U.vecMulLinear.toAddMonoidHom ≠ 0 := by
  intro heq
  apply hℓ
  apply AddMonoidHom.ext
  intro v
  have hv := DFunLike.congr_fun heq (v ᵥ* U.adjugate)
  change ℓ ((v ᵥ* U.adjugate) ᵥ* U) = 0 at hv
  rw [Matrix.vecMul_vecMul, Matrix.adjugate_mul, Matrix.vecMul_smul, Matrix.vecMul_one,
    map_zsmul, smul_eq_mul] at hv
  exact (mul_eq_zero.mp hv).resolve_left hU

/-- The image of a full-rank support under an isogeny still has full rank. -/
theorem FullRank.pull {F : Laurent K n} {U : Mat n} (hr : FullRank F) (hU : U.det ≠ 0) :
    FullRank (Schinzel.pull U F) := by
  let f := U.vecMulLinear.toAddMonoidHom
  have hs (v : Vec n) (hv : v ∈ F.coeff.support) :
      f v ∈ (Schinzel.pull U F).coeff.support := by
    apply Finsupp.mem_support_iff.mpr
    change F.coeff.mapDomain f (f v) ≠ 0
    rw [Finsupp.mapDomain_apply_of_injective (exponent_injective hU)]
    exact Finsupp.mem_support_iff.mp hv
  intro ℓ hℓ
  obtain ⟨v, hv, w, hw, hne⟩ := hr _ (weight_comp_ne_zero hU hℓ)
  exact ⟨f v, hs v hv, f w, hs w hw, hne⟩

/-- A nonunit divisor of a pulled-back prime of full rank has full rank. -/
theorem fullRank_divisor [CharZero K] {F J : Laurent K n} {U : Mat n}
    (hU : U.det ≠ 0) (hf : Prime F) (hr : FullRank F)
    (hj : ¬ IsUnit J) (hd : J ∣ pull U F) : FullRank J := by
  have hne : J ≠ 0 := by
    intro hz
    rw [hz, zero_dvd_iff] at hd
    exact hf.ne_zero (pull_injective hU (hd.trans (map_zero (pull U)).symm))
  obtain ⟨X, hX⟩ := hd
  have hX0 : X ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hX
    exact hf.ne_zero (pull_injective hU (hX.trans (map_zero (pull U)).symm))
  intro ℓ hℓ
  by_contra! h
  obtain ⟨v, hv⟩ := support_nonempty hne
  have hD : euler ℓ J = single 0 (ℓ v : K) * J := by
    ext w
    rw [euler_coeff, coeff_single_zero_mul]
    by_cases hw : w ∈ J.coeff.support
    · rw [h w hw v hv]
    · have hz : J.coeff w = 0 := by simpa using hw
      rw [hz, mul_zero, mul_zero]
  let G := euler (ℓ.comp U.vecMulLinear.toAddMonoidHom) F
  have hG : ¬ F ∣ G := hr.not_dvd_euler hf.ne_zero (weight_comp_ne_zero hU hℓ)
  have hJ : J ∣ pull U G := by
    unfold G
    rw [← euler_pull, hX, euler_mul, hD]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left ..) _) (dvd_mul_right ..)
  have hmul : pull U F ∣ pull U G * X := by
    rw [hX]
    exact mul_dvd_mul hJ dvd_rfl
  have hreg := pull_regular hU hf hG X hmul
  rw [hX] at hreg
  obtain ⟨W, hW⟩ := hreg
  apply hj
  apply isUnit_iff_dvd_one.mpr
  refine ⟨W, mul_left_cancel₀ hX0 ?_⟩
  rw [mul_one, ← mul_assoc, mul_comm X J]
  exact hW

/-- Every irreducible factor of the pullback of a full-rank irreducible
Laurent polynomial by an isogeny has full affine rank. -/
theorem fullRank_factor [CharZero K] {F J : Laurent K n} {U : Mat n}
    (hU : U.det ≠ 0) (hf : Irreducible F) (hr : FullRank F)
    (hj : Irreducible J) (hd : J ∣ pull U F) : FullRank J := by
  let _ := laurent_ufd K n
  exact fullRank_divisor hU hf.prime hr hj.not_isUnit hd

end Schinzel
