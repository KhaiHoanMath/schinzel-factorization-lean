module

public import Schinzel.ToricAbsolute
public import Schinzel.DetectWindow
public import Mathlib.RingTheory.Polynomial.IntegralNormalization

@[expose] public section

/-!
# Making the equation monic

Integral normalization scales the roots by the leading coefficient.
It preserves irreducibility after every map into a field that does
not kill this coefficient. In the torus variables the size of the
box increases by at most the degree of the polynomial.
-/

noncomputable section
namespace Schinzel.Toric

open Polynomial AddMonoidAlgebra

private def rootScaling {L : Type*} [Field L] {a : L} (ha : a ≠ 0) : L[X] ≃* L[X] where
  toFun p := p.scaleRoots a
  invFun q := q.scaleRoots a⁻¹
  left_inv p := by dsimp; rw [← scaleRoots_mul, mul_inv_cancel₀ ha, scaleRoots_one]
  right_inv q := by dsimp; rw [← scaleRoots_mul, inv_mul_cancel₀ ha, scaleRoots_one]
  map_mul' p q := mul_scaleRoots_of_noZeroDivisors p q _

theorem normalization_iff {R L : Type*} [CommRing R] [Field L]
    {p : R[X]} {f : R →+* L} (h : f p.leadingCoeff ≠ 0) :
    Irreducible (p.integralNormalization.map f) ↔ Irreducible (p.map f) := by
  have hu : IsUnit (C (f p.leadingCoeff)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr h)
  rw [← irreducible_mul_isUnit hu, ← map_C, ← Polynomial.map_mul,
    integralNormalization_mul_C_leadingCoeff, map_scaleRoots _ _ _ h]
  exact MulEquiv.irreducible_iff (rootScaling h)

variable {K : Type*} [Field K] {s D : ℕ}

theorem normalization_window {p : Polynomial (Laurent K s)}
    (hw : ∀ i, p.coeff i ∈ window K s D) (hdeg : 0 < p.natDegree) (i : ℕ) :
    p.integralNormalization.coeff i ∈ window K s (p.natDegree * D) := by
  rw [integralNormalization_coeff]
  split
  · exact single_mem_window (v := (0 : Vec s)) (by intro j; simp) 1
  · have hb : p.leadingCoeff ∈ window K s D := hw _
    refine window_mono ?_ (window_mul (hw i) (window_power hb _))
    rw [add_comm, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right D (by omega)

theorem fibrePrime_of_irreducible {P : Laurent K 2} (h : Irreducible (genericFibre P)) :
    FibrePrime P := by
  have hn : P ≠ 0 := fun e => h.ne_zero (e ▸ map_zero _)
  have hv (Q : Laurent K 2) (hu : IsUnit (genericFibre Q)) : Vertical Q := by
    by_contra h'
    obtain ⟨A,hi,ha,hd⟩ := exists_horizontal h'
    have hp : FibrePrime A := ⟨ha,fun _ _ he =>
      (hi.isUnit_or_isUnit he).imp vertical_unit vertical_unit⟩
    exact hp.irreducible.not_isUnit (isUnit_of_dvd_unit (_root_.map_dvd genericFibre hd) hu)
  refine ⟨fun h' => h.not_isUnit (h'.unit hn),?_⟩
  rintro A B rfl
  exact (h.isUnit_or_isUnit (map_mul _ _ _)).imp (hv A) (hv B)

end Schinzel.Toric
