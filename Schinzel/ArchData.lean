module

public import Schinzel.ArchSelect
public import Schinzel.ArchCoarse

@[expose] public section

/-!
# Input from the line and the transverse directions

The frequencies and the separating gap are independent of the
embedding. The chart and the logarithmic budget may vary with the
root. If the normalized derivative is large the chart is unnecessary.
-/

namespace Schinzel.Arch
open Real Finset

variable {ι : Type*}

noncomputable def normalized (s : Finset ι) (n : ι → ℤ) (c : ι → ℂ) (N : ℝ) (x : ℂ) : ℂ :=
  ∑ i ∈ s, terms n c x i * freq n N i

noncomputable def loss (s : Finset ι) (n : ι → ℤ) (c : ι → ℂ) (N : ℝ) (x : ℂ) : ℝ :=
  max 0 (-log ‖normalized s n c N x‖)

structure Direction (s : Finset ι) (n : ι → ℤ) (c : ι → ℂ) (N C H : ℝ) : Prop where
  scale : 1 ≤ N
  pos : 0 ≤ C
  height : 1 ≤ H
  distinct : Set.InjOn n s
  nonzero : ∃ i ∈ s, c i ≠ 0
  frequencies : ∀ i ∈ s, ‖freq n N i‖ ≤ C
  exponents : ∀ i ∈ s, ‖(n i:ℂ)‖ ≤ exp H

structure ChartData (s : Finset ι) (n : ι → ℤ) (c : ι → ℂ) (N C H A : ℝ)
    (x : ℂ) (q : Chart ι) : Prop where
  offset : ‖q.d‖ ≤ exp H
  width : ‖q.ℓ‖ ≤ exp H
  indices : ∀ i ∈ s, ‖(q.m i:ℂ)‖ ≤ exp H
  frequencies : ∀ i ∈ s, ‖q.trans n i‖ ≤ C
  lower : exp (-A) ≤ ‖∑ i ∈ s, terms n c x i * q.trans n i‖
  upper : (∑ i ∈ s, ‖terms n c x i‖) * (1+C)^2 * exp (2*C) ≤ exp A
  gap : ∃ (u : Finset ι) (g K : ℝ), 0 < g ∧ 1 ≤ K ∧ 2*(1+C) ≤ g*K ∧
    u ⊆ s ∧ (∀ i ∈ u, ∀ j ∈ s, j ∉ u → g ≤ ‖freq n N i - freq n N j‖) ∧
    K^(s.card-1) * (s.card.factorial:ℝ) ≤ exp A ∧ exp (-A) ≤ ‖∑ i ∈ u, terms n c x i‖

structure RootData (s : Finset ι) (n : ι → ℤ) (c : ι → ℂ) (N C H A : ℝ)
    (x : ℂ) (V : Finset (Mark ι)) : Prop where
  budget : 1 ≤ A
  nonzero : x ≠ 0
  root : ∑ i ∈ s, terms n c x i = 0
  simple : normalized s n c N x ≠ 0
  chart : A < loss s n c N x → ∃ q : Chart ι, ChartData s n c N C H A x q ∧
    ∀ R : Mark ι, R.chart = q → R.Critical s n c → R ∈ V

variable {s : Finset ι} {n : ι → ℤ} {c : ι → ℂ} {N C H A D : ℝ}
variable {x : ℂ} {q : Chart ι} {V : Finset (Mark ι)}

theorem Direction.terms_pos (h : Direction s n c N C H) : 0 < s.card := by
  obtain ⟨i,hi,_⟩ := h.nonzero
  exact card_pos.mpr ⟨i,hi⟩

theorem Direction.inj (h : Direction s n c N C H) : Set.InjOn (freq n N) s := by
  have hn : (N:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [h.scale])
  intro i hi j hj he
  apply h.distinct hi hj
  exact Int.cast_injective (α := ℂ) ((div_left_inj₀ hn).mp he)

end Schinzel.Arch
