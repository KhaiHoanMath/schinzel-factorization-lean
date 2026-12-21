module

public import Schinzel.FibreApproxFourier
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

/-!
# Periodizing a smooth function away from the ends of a period
-/

namespace Schinzel
open Metric Filter Real Set
open scoped Topology

local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

theorem fibre_periodize {s : ℕ} {g : ℝ → ℂ} {B : ℝ}
    (hg : ContDiff ℝ s g) (h₁ : ∀ x, ‖g x‖ ≤ 2) (h₂ : ∀ x, ‖iteratedDeriv s g x‖ ≤ B)
    (hl : g =ᶠ[𝓝 0] fun _ => 0) (hr : g =ᶠ[𝓝 (2*π)] fun _ => 0) :
    ∃ F : ℕ → C(AddCircle (2*π), ℂ),
      (∀ j < s, ∀ x ∈ Set.Ioo 0 (2*π), HasDerivAt (fun u : ℝ => F j u) (F (j+1) x) x) ∧
      (∀ t, ‖F s t‖ ≤ B) ∧ (∀ t, ‖F 0 t‖ ≤ 2) ∧
      ∀ x ∈ Set.Ico 0 (2*π), F 0 x = g x := by
  obtain ⟨hc,hd⟩ := contDiff_nat_iff_iteratedDeriv.mp hg
  have he (j : ℕ) : iteratedDeriv j g 0 = iteratedDeriv j g (2*π) := by
    rw [hl.iteratedDeriv_eq,hr.iteratedDeriv_eq]
    simp
  let F (j : ℕ) : C(AddCircle (2*π), ℂ) := if h : j ≤ s then
      ⟨AddCircle.liftIco (2*π) 0 (iteratedDeriv j g), AddCircle.liftIco_zero_continuous
        (he j) (hc j h).continuousOn⟩ else 0
  have hx (j : ℕ) (hj : j ≤ s) (x : ℝ) (hx : x ∈ Set.Ico 0 (2*π)) :
      F j x = iteratedDeriv j g x := by
    unfold F
    rw [dite_eq_left hj]
    exact AddCircle.liftIco_zero_coe_apply (f := iteratedDeriv j g) hx
  have hall (j : ℕ) (hj : j ≤ s) (t : AddCircle (2*π)) :
      F j t = iteratedDeriv j g (AddCircle.equivIco (2*π) 0 t) := by
    unfold F
    rw [dite_eq_left hj]
    rfl
  refine ⟨F,?_,fun t => ?_,fun t => ?_,fun x h => ?_⟩
  · intro j hj x h
    rw [hx (j+1) hj x ⟨h.1.le,h.2⟩, iteratedDeriv_succ]
    apply ((hd j hj) x).hasDerivAt.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds h] with y hy
    exact hx j hj.le y ⟨hy.1.le,hy.2⟩
  · rw [hall _ le_rfl]
    exact h₂ _
  · rw [hall _ (Nat.zero_le _), iteratedDeriv_zero]
    exact h₁ _
  · rw [hx _ (Nat.zero_le _) x h, iteratedDeriv_zero]

end Schinzel
