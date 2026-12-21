module

public import Schinzel.ToricNormalization

@[expose] public section

/-!
# Scaling the roots on a toric graph

With a nonzero scalar the operation is a multiplicative equivalence. Its
action on geometric roots preserves distinctness in every characteristic.
-/

noncomputable section
namespace Schinzel.Toric

open Polynomial

variable {K : Type*} [Field K] {q : K[X]}

private def scaleEquiv {m : K} (hm : m ≠ 0) : K[X] ≃* K[X] where
  toFun p := p.scaleRoots m
  invFun p := p.scaleRoots m⁻¹
  left_inv p := by dsimp; rw [← scaleRoots_mul, mul_inv_cancel₀ hm, scaleRoots_one]
  right_inv p := by dsimp; rw [← scaleRoots_mul, inv_mul_cancel₀ hm, scaleRoots_one]
  map_mul' p r := mul_scaleRoots_of_noZeroDivisors p r _

theorem scaled_irreducible_iff {m : K} (hm : m ≠ 0) :
    Irreducible (q.scaleRoots m) ↔ Irreducible q :=
  MulEquiv.irreducible_iff (scaleEquiv hm)

theorem scaled_separable (h : q.Separable) {m : K} (hm : m ≠ 0) :
    (q.scaleRoots m).Separable := by
  let f := algebraMap K (AlgebraicClosure K)
  have hn : f m ≠ 0 := by simpa [f] using hm
  have hq : f q.leadingCoeff ≠ 0 := by simp [f, leadingCoeff_ne_zero.mpr h.ne_zero]
  rw [← separable_map f, map_scaleRoots q m f hq]
  have hs := (separable_map f).mpr h
  rw [← nodup_roots_iff_of_splits (scaleRoots_ne_zero hs.ne_zero _) (IsAlgClosed.splits _),
    roots_scaleRoots _ (isUnit_iff_ne_zero.mpr hn)]
  exact (nodup_roots hs).map (mul_right_injective₀ hn)

end Schinzel.Toric
