module

public import Schinzel.ArchGraphWitness

@[expose] public section

/-!
# Local archimedean estimate at both scales

The same implicit graph works for every sufficiently small scale.
The list supplied by the zero estimate records repeated divisions,
so no simplicity assumption on a critical point is required.
-/

namespace Schinzel.Arch
open Metric Real

variable {f fx fy : ℂ → ℂ → ℂ} {M r E L : ℝ} {φ : ℂ → ℂ} {j t : ℕ}

/-- A local conclusion in coordinates adapted to the implicit graph. -/
def CriticalEstimate (f fx fy : ℂ → ℂ → ℂ) (φ : ℂ → ℂ)
    (t : ℕ) (E L : ℝ) : Prop :=
  ∃ l : List ℂ, l.length < t-1 ∧
    (∀ z ∈ l, z ≠ 0 ∧ ‖z‖ < exp (-L) ∧ ‖φ z‖ ≤ exp E * ‖z‖ ∧
      f z (φ z) = 0 ∧ fx z (φ z) = 0 ∧ ‖fy 0 0‖/2 ≤ ‖fy z (φ z)‖) ∧
    max 0 (-log ‖fx 0 0‖) ≤ 8*E + 3*t*(L+log 4) +
      (l.map fun z => log (exp (-L)/‖z‖)).sum

theorem critical_weight_nonneg {l : List ℂ}
    (hl : ∀ z ∈ l, z ≠ 0 ∧ ‖z‖ < exp (-L)) :
    0 ≤ (l.map fun z => log (exp (-L)/‖z‖)).sum := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  exact log_nonneg ((one_le_div (norm_pos_iff.mpr (hl z hz).1)).mpr (hl z hz).2.le)

theorem ImplicitGraph.critical_estimate (hg : ImplicitGraph f fx fy φ M r)
    (h : BidiscData f fx fy M) (hr : r ≤ 1) (hn : fx 0 0 ≠ 0)
    (he : 1 ≤ E) (hR : exp (-E) < r^2) (hm : exp (-E) ≤ ‖fy 0 0‖)
    (hs : 2*M/‖fy 0 0‖ ≤ exp E)
    (hj : M * j.factorial * exp (-E) ≤ ‖iteratedDeriv j (fun z => f z 0) 0‖)
    (hj₀ : 0 < j) (ht : j < t) (hl : 20 * t * E ≤ L) :
    CriticalEstimate f fx fy φ t E L := by
  have h₀ : (0:ℂ) ∈ ball (0:ℂ) (r^2) := mem_ball_self ((exp_pos _).trans hR)
  have heq : fx 0 0 = -(fy 0 0 * deriv φ 0) := by
    have hi := hg.implicit 0 h₀
    rw [hg.origin] at hi
    exact eq_neg_of_add_eq_zero_left hi
  have hd₀ : deriv φ 0 ≠ 0 := by
    intro h0
    rw [heq,h0,mul_zero,neg_zero] at hn
    exact hn rfl
  have ht' : (↑(t-1:ℕ):ℝ) + 1 = t := by
    exact_mod_cast (show t-1+1 = t by omega)
  have hsub : closedBall (0:ℂ) (exp (-E)) ⊆ ball 0 (r^2) := closedBall_subset_ball hR
  obtain ⟨l,hlen,hz,hb⟩ := witness_small_zeros (L := L) he (show j-1 < t-1 by omega)
    (by rw [ht']; exact hl) le_rfl ((hg.diff.deriv isOpen_ball).mono hsub)
    (fun z hz => (hg.slope z (hsub hz)).trans hs) hd₀
    (fun ρ hp hρ => hg.slope_witness h hr hj hp (hρ.trans_lt hR))
  have hE : 0 ≤ E := by linarith
  have hL : E ≤ L := by
    have hp : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
    linarith only [hl,hE,mul_le_mul_of_nonneg_right hp hE]
  refine ⟨l,hlen,?_,max_le ?_ ?_⟩
  · intro z hz'
    obtain ⟨hd,hnz,hrz⟩ := hz z hz'
    have hmem := hsub (mem_closedBall_zero_iff.mpr (hrz.le.trans
      (exp_le_exp.mpr (neg_le_neg hL))))
    have hx := hg.implicit z hmem
    rw [hd,mul_zero,add_zero] at hx
    exact ⟨hnz,hrz,(hg.growth z hmem).trans
      (mul_le_mul_of_nonneg_right hs (norm_nonneg _)),hg.eqn z hmem,hx,hg.lower z hmem⟩
  · have hp := critical_weight_nonneg fun z h => (hz z h).2
    have hL₀ := hE.trans hL
    have hlog : 0 ≤ log 4 := log_nonneg (by norm_num)
    positivity
  · have hm' := log_le_log (exp_pos _) hm
    rw [log_exp] at hm'
    rw [heq,norm_neg,norm_mul,log_mul ((exp_pos _).trans_le hm).ne'
      (norm_ne_zero_iff.mpr hd₀)]
    rw [← ht']
    linarith only [hb,hm',hE,hL,log_nonneg (by norm_num : (1:ℝ) ≤ 4)]

end Schinzel.Arch
