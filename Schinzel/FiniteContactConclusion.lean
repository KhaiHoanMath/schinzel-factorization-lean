module

public import Schinzel.FiniteContactField
public import Schinzel.RamSimpleProduct

@[expose] public section

/-!
# The finite inequality and the root discriminant

For every regular root, the first sum is bounded by the field discriminant,
the second by heights at the root, and the third by costs at distinct critical
points. The last theorem isolates the uniform estimate on these costs needed
along with the archimedean estimate.
-/

namespace Schinzel.FiniteContact
open Finset NumberField Module Real LaurentPolynomial
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
  {m : ℕ} {a e : Vec m} {F : Laurent ℚ m} {x : Kˣ}
  {D B : ℝ} {β : Type} {b : β → Vec m}

theorem finite_regular [Nonempty β] (pb : PowerBasis ℚ K)
    (hx : (x:K) = pb.gen) (hreg : RamHeight.Regular F a x D)
    (hF : F ≠ 0) (hr : FullRank F) (ha : coordGcd a = 1)
    (hsep : Set.InjOn (line a) F.coeff.support)
    (hc : ∀ i ∈ F.coeff.support, ∃ z : ℤ, F.coeff i = z)
    (hspan : (line e : Vec m → ℤ) ∈ Submodule.span ℤ (Set.range (fun i => (line (b i) : Vec m → ℤ))))
    (hne : line e ≠ 0) (he : ∀ i ∈ F.coeff.support, log⁺ ‖line e i‖ ≤ B)
    (S : Finset (FinitePlace K)) :
    ∃ P : FieldCosts F a b x, (∑ w ∈ S, loss w.val (derivativeAt F a x)) ≤
      log ((discr K).natAbs:ℝ) + (3 * F.coeff.support.card * ((finrank ℚ K:ℝ) *
        (fixedCost F D + F.coeff.support.card * B)) + F.coeff.support.card * P.amount) := by
  let y := derivativeAt F a x
  let A := S.filter fun w => ¬ NoSimple w y
  have hA : A ⊆ S := filter_subset _ _
  obtain ⟨P,hp⟩ := away_from_simple pb hx hreg hF hr ha hsep hc hspan hne he (S \ A)
    (fun _ hw hn => (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨(mem_sdiff.mp hw).1,fun h => h hn⟩))
  have hg : (∑ w ∈ A, loss w.val y) ≤ log ((discr K).natAbs:ℝ) :=
    sum_simple A y (fun _ hw => Classical.byContradiction (mem_filter.mp hw).2)
  refine ⟨P,?_⟩
  rw [← sum_sdiff hA,add_comm]
  exact add_le_add hg hp


/-- The remaining estimate concerns the heights and the exceptional
finite places of the critical values. The points, embeddings and places
occurring in the budget are constrained by `Costs.valid`. A single short
direction in the span of the transverse directions suffices. -/
def UniformCosts (F : Laurent ℚ m) (D : ℝ) : Prop :=
  ∃ H : ℝ, 0 < H ∧ Outside (fun a => coordGcd a = 1 →
    ∃ (n : ℕ) (b : Fin (n+1) → Vec m) (e : Vec m) (B : ℝ),
      (line e : Vec m → ℤ) ∈ Submodule.span ℤ (Set.range (fun i => (line (b i) : Vec m → ℤ))) ∧
      line e ≠ 0 ∧ (∀ i ∈ F.coeff.support, log⁺ ‖line e i‖ ≤ B) ∧
      fixedCost F D + F.coeff.support.card * B ≤ H * log (log (radius a)) ∧
      ∀ (L : Type) [Field L] [NumberField L] (pb : PowerBasis ℚ L) (x : Lˣ),
        (x:L) = pb.gen → (∀ k : ℕ, 0 < k → x^k ≠ 1) → RamHeight.Regular F a x D →
        ∀ P : FieldCosts F a b x, P.amount ≤ H * (finrank ℚ L:ℝ) * log (log (radius a)))

theorem rationalRamification_of_costs (hF : F ≠ 0) (hr : FullRank F)
    (hc : ∀ i ∈ F.coeff.support, ∃ z : ℤ, F.coeff i = z)
    (hreg : Outside (fun a => ∀ (L : Type) [Field L] [NumberField L] (pb : PowerBasis ℚ L)
      (x : Lˣ), (x:L) = pb.gen → (∀ k : ℕ, 0 < k → x^k ≠ 1) →
      eval₂ (algebraMap ℚ L) x (spec a F) = 0 → RamHeight.Regular F a x D))
    (harch : ArchimedeanLoss F D) (hfin : UniformCosts F D) : RationalRamification F := by
  obtain ⟨A,hA,ha'⟩ := harch
  obtain ⟨H,hH,hf'⟩ := hfin
  have hsep : Outside (fun a => Set.InjOn (line a) F.coeff.support) :=
    ⟨collisionSet F,fun _ => support_separated F⟩
  let t : ℝ := F.coeff.support.card
  refine rationalRamification_of_budget (C := 4 * t * H + A) (by unfold t; positivity)
    (((hsep.and hreg).and (ha'.and hf')).mono ?_)
  rintro a ⟨⟨hs,hr'⟩,ha,hf⟩ hg L _ _ pb x hgen ht hx
  obtain ⟨n,b,e,B,hspan,hne,he,hB,hcost⟩ := hf hg
  have hrg := hr' L pb x hgen ht hx
  let y := derivativeAt F a x
  let S := (FinitePlace.hasFiniteMulSupport hrg.simple).toFinset
  let T := S.filter fun w => ¬ NoSimple w y
  obtain ⟨P,hp⟩ := away_from_simple pb hgen hrg hF hr hg hs hc hspan hne he (S \ T)
    (fun _ hw hn => (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨(mem_sdiff.mp hw).1,fun h => h hn⟩))
  refine ⟨hrg.simple,S,T,Finset.Subset.refl _, filter_subset _ _,
    fun _ hw => Classical.byContradiction (mem_filter.mp hw).2,?_⟩
  have hB' := mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg (α:=ℝ) (finrank ℚ L))
  have hle := add_le_add (mul_le_mul_of_nonneg_left hB' (show 0 ≤ 3*t by unfold t; positivity))
    (mul_le_mul_of_nonneg_left (hcost L pb x hgen ht hrg P) (show 0 ≤ t by unfold t; positivity))
  exact (add_le_add (hp.trans hle) (ha hg L pb x hgen ht hx hrg)).trans_eq (by ring)

end Schinzel.FiniteContact
