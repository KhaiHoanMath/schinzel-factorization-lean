module

public import Schinzel.ToricFreeVariable

@[expose] public section

/-!
# Stability over the field of a free coordinate

Raising all coordinates except i to the same positive power is a
nonsingular isogeny. Apply the pullback property on the whole torus,
then use monicity and Gauss's lemma over the smaller Laurent ring.
-/

noncomputable section
namespace Schinzel.Toric

open Polynomial Matrix

variable {K : Type*} [Field K] {s e : ℕ}

def partialPower (i : Fin (s+1)) (e : ℕ) : Mat (s+1) :=
  Matrix.diagonal fun j => if j = i then (1:ℤ) else e

theorem partialPower_det (i : Fin (s+1)) (he : 0 < e) : (partialPower i e).det ≠ 0 := by
  rw [partialPower,det_diagonal]
  refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
  split
  · exact one_ne_zero
  · exact Int.natCast_ne_zero.mpr he.ne'

theorem partialPower_map (K : Type*) [Field K] (i : Fin (s+1)) (e : ℕ) :
    (pull (scale s e)).comp (freeMap (K := K) i) =
      (freeMap i).comp (pull (partialPower i e)) := by
  apply RingHom.ext
  intro F
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single v x =>
    have h₁ : (v ∘ i.succAbove) ᵥ* scale s e = (v ᵥ* partialPower i e) ∘ i.succAbove := by
      ext j
      simp [scale,partialPower,vecMul_diagonal,Fin.succAbove_ne]
    have h₂ : (v ᵥ* partialPower i e) i = v i := by simp [partialPower,vecMul_diagonal]
    rw [RingHom.comp_apply, RingHom.comp_apply, pull_single, freeMap_single, pull_single,
      freeMap_single,h₁,h₂]

theorem monic_field_test {L : Type*} [Field L] {p : Polynomial (Laurent K s)}
    {ψ : Laurent K s →+* L} (hm : p.Monic) (hi : Irreducible (p.map ψ)) :
    Irreducible (p.map (algebraMap _ (FractionRing (Laurent K s)))) := by
  let _ := laurent_ufd K s
  let _ : NormalizedGCDMonoid (Laurent K s) := Classical.choice inferInstance
  exact hm.isPrimitive.irreducible_iff_irreducible_map_fraction_map.mp
    (hm.irreducible_of_irreducible_map ψ p hi)

theorem PowerStable.free {p : Polynomial (Laurent K (s+1))}
    (hp : PowerStable p) (hm : p.Monic) (i : Fin (s+1)) :
    PowerStable (p.map (freeMap i)) := by
  intro e he
  rw [powerField,← Polynomial.map_map,
    Polynomial.map_map (freeMap (K := K) i) (Schinzel.pull (scale s e)),partialPower_map,
    ← Polynomial.map_map]
  obtain ⟨ψ,hψ⟩ := reverse_freeMap K i
  apply monic_field_test (ψ := ψ) ((hm.map _).map _)
  rw [Polynomial.map_map,hψ]
  exact (hp.pull hm (partialPower_det i he)).generic

end Schinzel.Toric
