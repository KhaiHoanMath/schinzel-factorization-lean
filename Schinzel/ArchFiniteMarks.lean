module

public import Schinzel.ArchDualArea

@[expose] public section

/-!
# The finite critical locus of the retained charts
-/

namespace Schinzel.Arch
open Finset Real
open scoped Classical

variable {ι : Type*} {s : Finset ι} {n : ι → ℤ} {c : ι → ℂ} {U : Finset (Chart ι)}
variable {V : Finset (Mark ι)}

def Locus (s : Finset ι) (n : ι → ℤ) (c : ι → ℂ)
    (U : Finset (Chart ι)) (V : Finset (Mark ι)) : Prop :=
  ∀ R, R ∈ V ↔ R.chart ∈ U ∧ R.Critical s n c

theorem finite_marks (hn : Set.InjOn n s) (hc : ∀ i ∈ s, c i ≠ 0)
    (hr : ∀ q ∈ U, Nonempty (Rectangle s n q)) : ∃ V, Locus s n c U V := by
  have h (q : Chart ι) (hq : q ∈ U) :
      {R : Mark ι | R.chart = q ∧ R.Critical s n c}.Finite := by
    obtain ⟨P⟩ := hr q hq
    have hf := (P.chart.finite_centres hn hc).image
      (fun v : ℂ × ℂ => Mark.mk q v.1 v.2)
    apply hf.subset
    rintro ⟨q',t,u⟩ ⟨he,hc⟩
    change q' = q at he
    subst q'
    exact ⟨(t,u),Mark.centre hc rfl,rfl⟩
  have hall := U.finite_toSet.biUnion h
  refine ⟨hall.toFinset,fun R => ?_⟩
  rw [Set.Finite.mem_toFinset]
  simp only [Set.mem_iUnion,mem_coe,Set.mem_ofPred_eq]
  exact ⟨fun ⟨_,hq,he,hc⟩ => ⟨he.symm ▸ hq,hc⟩,fun ⟨hq,hc⟩ => ⟨_,hq,rfl,hc⟩⟩

theorem Locus.bounds (h : Locus s n c U V) (hn : Set.InjOn n s) (hc : ∀ i ∈ s, c i ≠ 0)
    {A Q : ℝ} (hQ : 0 < Q) (hl : ∀ q ∈ U, Q^4 ≤ ‖q.ℓ‖)
    (ha : ∀ q ∈ U, ∃ P : Rectangle s n q, (P.area:ℝ) * ‖q.ℓ‖ ≤ A) :
    (V.card:ℝ)*Q^4 ≤ U.card * A ∧ (∑ R ∈ V, ‖R.chart.ℓ‖) ≤ U.card * A := by
  have hm : ∀ R ∈ V, R.chart ∈ U ∧ R.Critical s n c := fun R hR => (h R).mp hR
  have hw : (∑ R ∈ V, ‖R.chart.ℓ‖) ≤ U.card * A := by
    have hcap : ∀ q ∈ U, ∃ P : Rectangle s n q, (P.area:ℝ) ≤ A / ‖q.ℓ‖ := by
      intro q hq
      obtain ⟨P,hP⟩ := ha q hq
      exact ⟨P,(le_div_iff₀ ((pow_pos hQ _).trans_le (hl q hq))).mpr hP⟩
    refine (count_weighted hn hc hm (cap := fun q => A / ‖q.ℓ‖) hcap
      (fun q => ‖q.ℓ‖) (fun _ _ => norm_nonneg _)).trans ?_
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun q hq => (div_mul_cancel₀ _ ((pow_pos hQ _).trans_le (hl q hq)).ne').le
  refine ⟨le_trans ?_ hw,hw⟩
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun R hR => hl R.chart (hm R hR).1

end Schinzel.Arch
