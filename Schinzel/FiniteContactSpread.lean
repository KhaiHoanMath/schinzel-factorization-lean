module

public import Schinzel.FiniteContactLift

@[expose] public section

/-!
# Counting the embeddings without a local choice of algebraic closure

Work in a common number field containing the images of all embeddings
of the root field. For each embedding lift the same finite set of base
places. Then interchange the two sums. The ef weights and the number
of embeddings cancel the root degree exactly.
-/

noncomputable section
namespace Schinzel.FiniteContact

open Finset NumberField Module Real
open scoped Classical
variable {K L κ : Type} [Field K] [NumberField K] [Field L] [NumberField L]

theorem spread [Fintype κ] (φ : κ → K →+* L)
    (hcard : Fintype.card κ = finrank ℚ K) (S : Finset (FinitePlace K)) :
    ∃ (U : Finset (FinitePlace L)) (I : FinitePlace L → Finset κ),
      (∀ v ∈ U, ∀ i ∈ I v, ∃ w ∈ S, ∃ d, Over (φ i) w v d) ∧
      ∀ (f : FinitePlace K → ℝ) (g : FinitePlace L → κ → ℝ),
        (∀ i, ∀ w ∈ S, ∀ v d, Over (φ i) w v d → g v i = d * f w) →
          (∑ v ∈ U, ∑ i ∈ I v, g v i) =
            (finrank ℚ L:ℝ) * ∑ w ∈ S, f w := by
  choose T ht he using fun i => lift_weights (φ i) S
  let U := univ.biUnion T
  let I := fun v => univ.filter (fun i => v ∈ T i)
  refine ⟨U,I,fun v _ i hi => ht i v (mem_filter.mp hi).2,?_⟩
  intro f g h
  have hh (i : κ) : ∑ v ∈ U, (if v ∈ T i then g v i else 0) = ∑ v ∈ T i, g v i := by
    rw [← sum_filter]
    have hset : U.filter (fun v => v ∈ T i) = T i :=
      filter_mem_eq_inter.trans (inter_eq_right.mpr (subset_biUnion_of_mem T (mem_univ i)))
    rw [hset]
  simp only [I,sum_filter]
  rw [sum_comm]
  simp only [hh]
  apply mul_left_cancel₀ (show (finrank ℚ K:ℝ) ≠ 0 by exact_mod_cast finrank_pos.ne')
  rw [mul_sum]
  simp only [fun i => he i f (fun v => g v i) (h i),sum_const,nsmul_eq_mul,card_univ,hcard]

variable {ι : Type*} {φ : K →+* L} {w : FinitePlace K} {v : FinitePlace L} {d : ℕ}

theorem Over.loss_eq (h : Over φ w v d) (x : K) :
    loss v.val (φ x) = d * loss w.val x := by
  rw [loss,loss,← FinitePlace.coe_apply,h.2,Real.log_pow,mul_max_of_nonneg _ _
    (Nat.cast_nonneg d),mul_zero,mul_neg,FinitePlace.coe_apply]

theorem Over.rootCost_eq (h : Over φ w v d) (s : Finset ι) (a e : ι → ℤ)
    (c : ι → K) (x : K) (q : ℕ) :
    rootCost v.val s a e (fun i => φ (c i)) (φ x) q = d * rootCost w.val s a e c x q := by
  have hval : values a (fun i => φ (c i)) (φ x) = fun i => φ (values a c x i) :=
    funext (values_map φ a c x)
  rw [rootCost,rootCost,hval,slope_map,← map_natCast φ,← map_natCast φ s.card.factorial]
  simp only [← map_sum,← map_zpow₀,← map_inv₀,h.loss_eq,mul_add,mul_sum]

theorem Over.no_equation (h : Over φ w v d) {y : K}
    (hn : ¬ ∃ p j : ℕ, p.Prime ∧ 0 < j ∧ w y ^ j = w (p:K) ^ (j-1)) :
    ¬ ∃ p j : ℕ, p.Prime ∧ 0 < j ∧ v (φ y) ^ j = v (p:L) ^ (j-1) := by
  rintro ⟨p,j,hp,hj,he⟩
  apply hn
  refine ⟨p,j,hp,hj,?_⟩
  rw [h.2,← map_natCast φ,h.2,← pow_mul,← pow_mul,mul_comm d j,mul_comm d (j-1),
    pow_mul,pow_mul] at he
  exact (pow_left_inj₀ (pow_nonneg (w.val.nonneg _) _) (pow_nonneg (w.val.nonneg _) _)
    h.1.ne').mp he

end Schinzel.FiniteContact
