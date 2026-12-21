module

public import Schinzel.FibreApproxWeight

@[expose] public section

/-!
# Joining disjoint patches on one period

At each point the sum is locally a single summand or identically
zero. Thus no factor for the number of patches enters the derivative
bound, even as their number increases.
-/

namespace Schinzel
open Filter Metric Set Real Finset
open scoped Topology

variable {ι : Type*} [Fintype ι] {η : ℝ} {a b : ι → ℝ} {f : ι → ℂ → ℂ}

theorem fibre_join_patches (s : ℕ) (hη : 0 < η)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, b i ≤ 2*π)
    (hdis : ∀ i j x, x ∈ Set.Ioo (a i) (b i) → x ∈ Set.Ioo (a j) (b j) → i = j)
    (hf : ∀ i, ∀ x ∈ Set.Ioo (a i) (b i), DiffContOnCl ℂ (f i) (ball (x:ℂ) η))
    (hbound : ∀ i, ∀ x ∈ Set.Ioo (a i) (b i), ∀ z ∈ closedBall (x:ℂ) η, ‖f i z‖ ≤ 2) :
    ∃ g : ℝ → ℂ, ContDiff ℝ s g ∧ (∀ x, ‖g x‖ ≤ 2) ∧
      (∀ x, ‖iteratedDeriv s g x‖ ≤ 2*(2*(4*(s+1 : ℝ)/η))^s) ∧
      (g =ᶠ[𝓝 0] fun _ => 0) ∧ (g =ᶠ[𝓝 (2*π)] fun _ => 0) ∧
      ∀ i x, a i + 2*η ≤ x → x ≤ b i - 2*η → g x = f i x := by
  classical
  choose H hd hn hh hz he using fun i => fibre_weight s hη (hf i) (hbound i)
  let g (x : ℝ) := ∑ i, H i x
  have hzero (x : ℝ) (hx : ∀ i, x ∉ Set.Ioo (a i) (b i)) :
      g =ᶠ[𝓝 x] fun _ => 0 := by
    have h : ∀ᶠ y in 𝓝 x, ∀ i, H i y = 0 :=
      eventually_all.mpr fun i => hz i x (hx i)
    filter_upwards [h] with y hy
    exact sum_eq_zero fun i _ => hy i
  have heq (i : ι) (x : ℝ) (hx : x ∈ Set.Ioo (a i) (b i)) : g =ᶠ[𝓝 x] H i := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    unfold g
    refine sum_eq_single i (fun j _ hji => ?_) (by simp)
    exact (hz j y (fun hj => hji (hdis j i _ hj hy))).eq_of_nhds
  have Hx (x : ℝ) : ‖g x‖ ≤ 2 ∧
      ‖iteratedDeriv s g x‖ ≤ 2*(2*(4*(s+1 : ℝ)/η))^s := by
    by_cases hx : ∃ i, x ∈ Set.Ioo (a i) (b i)
    · obtain ⟨i, hi⟩ := hx
      rw [(heq i x hi).eq_of_nhds, (heq i x hi).iteratedDeriv_eq]
      exact ⟨hn i x,hh i x⟩
    · have h := hzero x (not_exists.mp hx)
      rw [h.eq_of_nhds, h.iteratedDeriv_eq]
      simp
      positivity
  refine ⟨g,?_,fun x => (Hx x).1,fun x => (Hx x).2,hzero 0 ?_,hzero _ ?_,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : ∃ i, x ∈ Set.Ioo (a i) (b i)
    · obtain ⟨i, hi⟩ := hx
      exact (hd i).contDiffAt.congr_of_eventuallyEq (heq i x hi)
    · exact contDiffAt_const.congr_of_eventuallyEq (hzero x (not_exists.mp hx))
  · intro i h
    exact (ha i).not_gt h.1
  · intro i h
    exact (hb i).not_gt h.2
  · intro i x hx hy
    exact (heq i x ⟨by linarith, by linarith⟩).eq_of_nhds.trans (he i x hx hy)

end Schinzel
