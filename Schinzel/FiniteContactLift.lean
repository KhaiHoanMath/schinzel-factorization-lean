module

public import Schinzel.FiniteContactMass
public import Mathlib.RingTheory.RamificationInertia.Basic

@[expose] public section

/-!
# Lifting the finite places of the root field

In a finite extension the absolute value normalized by ideal norm
is the ef-th power of the one below it. Summing local costs therefore
multiplies by the relative degree. We keep the exact equality for an
arbitrary embedding, so that different conjugates can later use a
common splitting field.
-/

noncomputable section
namespace Schinzel.FiniteContact
open Finset NumberField Module
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

def Over (φ : K →+* L) (w : FinitePlace K) (v : FinitePlace L) (d : ℕ) : Prop :=
  0 < d ∧ ∀ x, v (φ x) = w x ^ d

section Algebra
variable [Algebra K L]

private def upstairs (w : FinitePlace K)
    (p : w.maximalIdeal.asIdeal.primesOver (𝓞 L)) : FinitePlace L :=
  FinitePlace.equivHeightOneSpectrum.symm
    ⟨p.1,p.2.1,Ideal.ne_bot_of_mem_primesOver w.maximalIdeal.ne_bot p.2⟩

private theorem upstairs_ideal (w : FinitePlace K)
    (p : w.maximalIdeal.asIdeal.primesOver (𝓞 L)) :
    (upstairs w p).maximalIdeal.asIdeal = p.1 := by
  rw [upstairs]
  simp [FinitePlace.equivHeightOneSpectrum,FinitePlace.maximalIdeal_mk]

private theorem upstairs_injective (w : FinitePlace K) :
    Function.Injective (upstairs (L := L) w) := by
  intro p q h
  exact Subtype.ext ((upstairs_ideal w p).symm.trans
    ((congrArg (fun u : FinitePlace L => u.maximalIdeal.asIdeal) h).trans (upstairs_ideal w q)))

private theorem upstairs_over (w : FinitePlace K)
    (p : w.maximalIdeal.asIdeal.primesOver (𝓞 L)) :
    Over (algebraMap K L) w (upstairs w p)
      (p.1.ramificationIdx (𝓞 K) * p.1.inertiaDeg (𝓞 K)) := by
  have : p.1.IsPrime := p.2.1
  have : p.1.LiesOver w.maximalIdeal.asIdeal := p.2.2
  refine ⟨mul_pos (p.1.ramificationIdx_pos _) (p.1.inertiaDeg_pos _),?_⟩
  intro x
  let t : IsDedekindDomain.HeightOneSpectrum (𝓞 L) :=
    ⟨p.1,p.2.1,Ideal.ne_bot_of_mem_primesOver w.maximalIdeal.ne_bot p.2⟩
  have h := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap w.maximalIdeal t x
  have hw : FinitePlace.equivHeightOneSpectrum.symm w.maximalIdeal = w :=
    FinitePlace.mk_maximalIdeal w
  rw [hw] at h
  exact h

private def above (w : FinitePlace K) : Finset (FinitePlace L) :=
  univ.image (upstairs (L := L) w)

private theorem above_sum (w : FinitePlace K) (g : FinitePlace L → ℝ) {a : ℝ}
    (h : ∀ v d, Over (algebraMap K L) w v d → g v = d * a) :
    ∑ v ∈ above w, g v = (finrank K L:ℝ) * a := by
  rw [above,sum_image (upstairs_injective w).injOn]
  simp only [fun p => h _ _ (upstairs_over w p)]
  rw [← sum_mul,← Nat.cast_sum,Ideal.sum_ramification_inertia_eq_finrank,
    ← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L]

private theorem above_disjoint {w w' : FinitePlace K} (hne : w ≠ w') :
    Disjoint (above (L := L) w) (above w') := by
  apply disjoint_left.mpr
  intro v hv hv'
  obtain ⟨p,_,rfl⟩ := mem_image.mp hv
  obtain ⟨q,_,hq⟩ := mem_image.mp hv'
  have hp : p.1.LiesOver w.maximalIdeal.asIdeal := p.2.2
  have hq' : q.1.LiesOver w'.maximalIdeal.asIdeal := q.2.2
  have he : p.1 = q.1 := by rw [← upstairs_ideal w p,← hq,upstairs_ideal]
  exact hne (FinitePlace.maximalIdeal_injective (IsDedekindDomain.HeightOneSpectrum.ext
    (hp.over.trans ((congrArg (Ideal.under (𝓞 K)) he).trans hq'.over.symm))))

end Algebra

theorem lift_weights (φ : K →+* L) (S : Finset (FinitePlace K)) :
    ∃ T : Finset (FinitePlace L), (∀ v ∈ T, ∃ w ∈ S, ∃ d, Over φ w v d) ∧
      ∀ (f : FinitePlace K → ℝ) (g : FinitePlace L → ℝ),
        (∀ w ∈ S, ∀ v d, Over φ w v d → g v = d * f w) →
          (finrank ℚ K:ℝ) * (∑ v ∈ T, g v) = (finrank ℚ L:ℝ) * ∑ w ∈ S, f w := by
  let _ : Algebra K L := φ.toAlgebra
  refine ⟨S.biUnion (above (L := L)),?_,?_⟩
  · intro v hv
    obtain ⟨w,hw,hv'⟩ := mem_biUnion.mp hv
    obtain ⟨p,_,rfl⟩ := mem_image.mp hv'
    exact ⟨w,hw,_,upstairs_over w p⟩
  intro f g h
  rw [sum_biUnion (fun _ _ _ _ hne => above_disjoint hne),
    sum_congr rfl (fun w hw => above_sum w g (h w hw)),← mul_sum,← mul_assoc,← Nat.cast_mul,
    finrank_mul_finrank]

end Schinzel.FiniteContact
