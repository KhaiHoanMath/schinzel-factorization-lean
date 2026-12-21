module

public import Schinzel.ArchBudget

@[expose] public section

/-!
# One short direction supplies a transverse derivative

The frame is fixed over the entire set of embeddings. Its decomposition
of an integer weight e determines which transverse chart can be used
at a given root.
-/

namespace Schinzel.Arch
open Real Finset

variable {ι : Type*}

structure Frame (s : Finset ι) (n e : ι → ℤ) (c : ι → ℂ) (N C H B : ℝ)
    (V : Finset (Mark ι)) where
  charts : Finset (Chart ι)
  p : ℂ
  weight : Chart ι → ℂ
  bound : ‖p‖ + (∑ q ∈ charts, ‖weight q‖) < exp B
  split : ∀ i ∈ s, (e i:ℂ) = p*freq n N i + ∑ q ∈ charts, weight q * q.trans n i
  short : ∀ i ∈ s, log⁺ ‖e i‖ ≤ B
  offset : ∀ q ∈ charts, ‖q.d‖ ≤ exp H
  width : ∀ q ∈ charts, ‖q.ℓ‖ ≤ exp H
  indices : ∀ q ∈ charts, ∀ i ∈ s, ‖(q.m i:ℂ)‖ ≤ exp H
  frequencies : ∀ q ∈ charts, ∀ i ∈ s, ‖q.trans n i‖ ≤ C
  cover : ∀ q ∈ charts, ∀ R : Mark ι, R.chart = q → R.Critical s n c → R ∈ V

variable {s : Finset ι} {n e : ι → ℤ} {c : ι → ℂ} {N C H B A : ℝ}
variable {V : Finset (Mark ι)} {x : ℂ}

theorem Frame.expand (fr : Frame s n e c N C H B V) (v : ι → ℂ) :
    ∑ i ∈ s, v i * e i = fr.p * (∑ i ∈ s, v i * freq n N i) +
      ∑ q ∈ fr.charts, fr.weight q * (∑ i ∈ s, v i * q.trans n i) := by
  simp only [mul_sum]
  rw [sum_comm (s := fr.charts),← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [fr.split i hi,mul_add,mul_sum]
  exact congrArg₂ (· + ·) (by ring) (sum_congr rfl fun q _ => by ring)

theorem Frame.select (fr : Frame s n e c N C H B V)
    (hl : exp B * exp (-A) ≤ ‖∑ i ∈ s, terms n c x i * e i‖)
    (hA : 0 ≤ A) (he : A < loss s n c N x) (hn : normalized s n c N x ≠ 0) :
    ∃ q ∈ fr.charts, exp (-A) ≤ ‖∑ i ∈ s, terms n c x i * q.trans n i‖ := by
  by_contra! h
  have hx : ‖normalized s n c N x‖ ≤ exp (-A) := by
    have h' := (lt_max_iff.mp he).resolve_left hA.not_gt
    exact (log_le_iff_le_exp (norm_pos_iff.mpr hn)).mp (by linarith)
  rw [fr.expand] at hl
  apply (mul_lt_mul_of_pos_right fr.bound (exp_pos (-A))).not_ge
  refine hl.trans ((norm_add_le _ _).trans ?_)
  rw [add_mul,norm_mul,sum_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
    ((norm_sum_le _ _).trans (sum_le_sum fun q hq => ?_))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h q hq).le (norm_nonneg _)

end Schinzel.Arch
