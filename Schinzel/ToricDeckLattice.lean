module

public import Schinzel.ToricBinary
public import Schinzel.StableResidue

@[expose] public section

/-!
# Descent from the scalar cover of a plane chart

We need only the translations induced by the plane itself. Their
annihilator consists of the rows that pair to multiples of m with
the columns of the chart. An integral factorization of the scalar
matrix identifies this annihilator with the required row lattice.
-/

namespace Schinzel.Toric

open Matrix

variable {K : Type*} [Field K] {s m : ℕ} {V : Rect s 2} {L W : Mat s}
  {ζ : (AlgebraicClosure K)ˣ}

abbrev scale (s m : ℕ) : Mat s := (m:ℤ) • (1 : Mat s)

theorem scale_det (s : ℕ) (hm : m ≠ 0) : (scale s m).det ≠ 0 := by
  rw [scale,det_smul,det_one,mul_one]
  exact pow_ne_zero _ (Int.natCast_ne_zero.mpr hm)

private theorem scalar_lattice {P : Laurent (AlgebraicClosure K) s}
    (hζ : orderOf ζ = m) (h : ∀ t, deck ζ (V *ᵥ t) P = P) :
    Smith.ScalarOn P ζ (V.mulVecLin.range ⊔ (scale s m).mulVecLin.range).toAddSubgroup := by
  intro u hu
  obtain ⟨_,⟨t,rfl⟩,_,⟨y,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hu
  refine ⟨1,fun z => ?_⟩
  change (↑(ζ ^ dotProduct z (V *ᵥ t + scale s m *ᵥ y)) : AlgebraicClosure K) *
    P.coeff z = _
  rw [scale,smul_mulVec,one_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul,
    _root_.zpow_add,_root_.zpow_mul,zpow_natCast,← hζ,pow_orderOf_eq_one,_root_.one_zpow,mul_one,
    deck_twist,h,one_mul]

theorem invariant_descends [CharZero K] {P : Laurent (AlgebraicClosure K) s}
    (hm : m ≠ 0) (hζ : orderOf ζ = m)
    (hL : L.mulVecLin.range = V.mulVecLin.range ⊔ (scale s m).mulVecLin.range)
    (he : scale s m = L * W) (hW : W.det ≠ 0) (hp : P ≠ 0)
    (ht : ∀ t, deck ζ (V *ᵥ t) P = P)
    (hc : ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, conjugation σ P = P) :
    ∃ A : Laurent K s, Associated P (pull W (geometric A)) := by
  obtain ⟨Q,rfl⟩ := geometric_of_invariant hc
  have hq : Q ≠ 0 := mt (geometric_eq_zero_iff _).mpr hp
  have hu := scalar_lattice hζ ht
  rw [← hL] at hu
  suffices hs : ∀ v ∈ Q.coeff.support, ∀ w ∈ Q.coeff.support, ∃ z, z ᵥ* W = v-w by
    obtain ⟨A,hA⟩ := associated_pull_of_support hW hq hs
    exact ⟨A,by rw [← geometric_pull]; exact (geometric_associated_iff _ _).mpr hA⟩
  intro v hv w hw
  rw [← support_geometric] at hv hw
  have hdiv (i : Fin s) : (m : ℤ) ∣ ((v-w) ᵥ* L) i := by
    rw [← dotProduct_single_one ((v-w) ᵥ* L) i,← dotProduct_mulVec]
    rw [← hζ]
    exact hu.annihilates hv hw (LinearMap.mem_range_self L.mulVecLin (Pi.single i 1))
  choose z hz using hdiv
  have heq : (v-w) ᵥ* L = (m:ℤ) • z := funext hz
  refine ⟨z,smul_right_injective (Vec s) (Int.natCast_ne_zero.mpr hm) ?_⟩
  change (m:ℤ) • (z ᵥ* W) = (m:ℤ) • (v-w)
  rw [← smul_vecMul,← heq,vecMul_vecMul,← he,scale,vecMul_smul,vecMul_one]

end Schinzel.Toric
