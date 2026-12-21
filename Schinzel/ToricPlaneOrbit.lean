module

public import Schinzel.ToricVertical
public import Schinzel.ToricDeckOrbit
public import Schinzel.DeckStability

@[expose] public section

/-!
# Equivariance on a plane

Horizontal divisibility is invariant under translations and Galois
conjugation. Thus a horizontal component on a geometric factor of the
power cover is seen on each of the conjugate factors.
-/

namespace Schinzel.Toric

open AddMonoidAlgebra Matrix

variable {K : Type*} [Field K] {s m : ℕ} {V : Rect s 2}

def Shares (P X : Laurent K 2) : Prop :=
  ∃ A, Irreducible A ∧ ¬ Vertical A ∧ A ∣ P ∧ A ∣ X

private theorem Shares.transport {P X : Laurent K 2} (h : Shares P X)
    (e : Laurent K 2 ≃+* Laurent K 2)
    (he : ∀ A, (e A).coeff.support = A.coeff.support) :
    Shares (e P) (e X) := by
  obtain ⟨A,ha,hv,hp,hx⟩ := h
  refine ⟨e A,ha.map e,?_,_root_.map_dvd e hp,_root_.map_dvd e hx⟩
  unfold Vertical
  rwa [he]

theorem Shares.fixed_iff {P X : Laurent K 2} (e : Laurent K 2 ≃+* Laurent K 2)
    (he : ∀ A, (e A).coeff.support = A.coeff.support) (hx : e X = X) :
    Shares (e P) X ↔ Shares P X := by
  constructor
  · intro h
    have he' (A) : (e.symm A).coeff.support = A.coeff.support := by
      simpa using (he (e.symm A)).symm
    rw [← hx] at h
    simpa using h.transport e.symm he'
  · intro h
    simpa only [hx] using h.transport e he

theorem chart_deck (V : Rect s 2) (ζ : Kˣ) (b : Vec 2) (P : Laurent K s) :
    chartPull V (deck ζ (V *ᵥ b) P) = deck ζ b (chartPull V P) := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp only [map_add,h₁,h₂]
  | single v c => rw [deck_single,chartPull_single,chartPull_single,deck_single,dotProduct_mulVec]

theorem geometric_chart (V : Rect s 2) (P : Laurent K s) :
    geometric (chartPull V P) = chartPull V (geometric P) :=
  DFunLike.congr_fun (mapRingHom_comp_mapDomainRingHom
    (algebraMap K (AlgebraicClosure K)) V.vecMulLinear.toAddMonoidHom) P

theorem conjugation_chart (V : Rect s 2) (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (P : Laurent (AlgebraicClosure K) s) :
    conjugation σ (chartPull V P) = chartPull V (conjugation σ P) :=
  DFunLike.congr_fun (mapRingHom_comp_mapDomainRingHom
    σ.toRingEquiv.toRingHom V.vecMulLinear.toAddMonoidHom) P

noncomputable def liftPower (m : ℕ) (X : Laurent K 2) : Laurent (AlgebraicClosure K) 2 :=
  pull (scale 2 m) (geometric X)

theorem liftPower_chart (m : ℕ) (V : Rect s 2) (F : Laurent K s) :
    liftPower m (chartPull V F) = chartPull V (pull (scale s m) (geometric F)) := by
  rw [liftPower,geometric_chart]
  change chartPull (scale 2 m) _ = chartPull V (chartPull (scale s m) (geometric F))
  rw [← chartPull_mul,← chartPull_mul,scale,scale,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,Matrix.one_mul]

theorem liftPower_horizontal {X : Laurent K 2} (hm : m ≠ 0) (h : ¬ Vertical X) :
    ¬ Vertical (liftPower m X) := by
  have hh (v : Vec 2) (hv : v ∈ X.coeff.support) :
      (m:ℤ) • v ∈ (liftPower m X).coeff.support := by
    rw [← support_geometric] at hv
    let U := scale 2 m
    have he : (m:ℤ) • v = U.vecMulLinear.toAddMonoidHom v := by
      change _ = v ᵥ* U
      unfold U scale
      rw [vecMul_smul,vecMul_one]
    rw [he]
    change _ ∈ ((geometric X).coeff.mapDomain U.vecMulLinear.toAddMonoidHom).support
    rw [Finsupp.mem_support_iff,Finsupp.mapDomain_apply_of_injective (exponent_injective
      (scale_det 2 hm))]
    exact Finsupp.mem_support_iff.mp hv
  intro h'
  apply h
  intro v hv w hw
  exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hm) (h' _ (hh v hv) _ (hh w hw))

end Schinzel.Toric
