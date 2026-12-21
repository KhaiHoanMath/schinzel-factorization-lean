module

public import Schinzel.FibrePatchTest
public import Schinzel.IndexedEntry

@[expose] public section

/-!
# Agreement with the exact entries of the cyclic rows

A single test function per patch suffices for all roots with a given
label. It is set to zero when the label is absent. For a retained root
the grid equation identifies the branch ordinate with its B-th power.
-/

noncomputable section
namespace Schinzel.IndexedDivisor
open Polynomial Grid NumberField

variable {K : Type*} [Field K] [NumberField K] {F G : Polynomial (K[X])} {H : K[X]}
    {B L n d q : ℕ} [NeZero q] {M C₀ : ℝ} {v : InfinitePlace K}
    (D : IndexedDivisor F G H B L n d M C₀ v)

def branchFunction (i : Fin n × Fin q) (r : Fin n) (p : Fin D.J × Fin D.P) : ℂ → ℂ :=
  if r.val < n - D.b p.1.val then
    branchTest B (G.natDegree - i.1.val) G v (gridResidue q i.2) (D.g p r)
  else 0

theorem branchFunction_at (i : Fin n × Fin q) (j : ↥D.T) :
    D.branchFunction i (D.label j).val.1 (D.patch (D.label j)) (D.t (D.label j)) =
      D.branchValue i j := by
  let : Algebra K ℂ := v.embedding.toAlgebra
  have hp : (planeSpecialize B (upperCut G (G.natDegree - i.1.val))).eval₂
      v.embedding (D.z j) = (upperCut G (G.natDegree - i.1.val)).eval₂
        (eval₂RingHom v.embedding (D.z j)) (D.z j ^ B) :=
    planeSpecialize_eval₂ B _ _
  have he : D.z j ^ B =
      Complex.exp (D.g (D.patch (D.label j)) (D.label j).val.1 (D.t (D.label j))) := by
    rw [← D.agree j]
    exact (D.geometry.1.equation (D.label j)).exponential
  rw [branchFunction, ite_eq_left (D.geometry.1.present (D.label j)), branchTest, branchValue,
    hp, he, D.agree j]

end Schinzel.IndexedDivisor
