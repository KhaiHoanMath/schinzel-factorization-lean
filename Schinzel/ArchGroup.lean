module

public import Schinzel.ArchCentre

@[expose] public section

/-!
# The loss for one group of close roots

For a finite collection of distinct zeros of a holomorphic function on
the disc of radius 2r, the sum of log(r/|z|) over the collection is
controlled by the supremum and the first nonzero Taylor coefficient.
The extra factor two in the outer radius replaces Jensen's formula
by repeated application of the maximum modulus principle.
-/

namespace Schinzel.Arch
open Metric Real Finset

variable {f : ℂ → ℂ} {M r : ℝ} {j : ℕ}
variable {κ : Type*} {u : Finset κ} {p : κ → ℂ}

theorem group_bound (hr : 0 < r) (hM : 0 < M)
    (hf : DifferentiableOn ℂ f (closedBall 0 (2*r)))
    (hb : ∀ z ∈ closedBall 0 (2*r), ‖f z‖ ≤ M) (h0 : f 0 ≠ 0)
    (hinj : Set.InjOn p u) (hz : ∀ i ∈ u, ‖p i‖ ≤ r ∧ f (p i) = 0) :
    ∑ i ∈ u, log (r/‖p i‖) ≤ log M - log ‖f 0‖ := by
  classical
  induction u using Finset.induction_on generalizing f M with
  | empty =>
    rw [sum_empty,sub_nonneg]
    exact log_le_log (norm_pos_iff.mpr h0) (hb _ (mem_closedBall_self (by positivity)))
  | @insert i u hi ih =>
    have hmem := mem_insert_self i u
    obtain ⟨hn,h⟩ := hz i hmem
    have hpi : p i ≠ 0 := fun he => h0 (he ▸ h)
    obtain ⟨hd,hb'⟩ := remove_bound hn (show r < 2*r by linarith) h hf hb
    rw [show 2*r-r = r by ring] at hb'
    have h0' : dslope f (p i) 0 ≠ 0 := right_ne_zero_of_mul ((remove_eq h 0).trans_ne h0)
    have hu := ih (div_pos hM hr) hd hb' h0' (hinj.mono (subset_insert i u)) (fun k hk => by
      have hk' : k ∈ insert i u := mem_insert_of_mem hk
      refine ⟨(hz k hk').1,?_⟩
      have he := (remove_eq h (p k)).trans (hz k hk').2
      exact (mul_eq_zero.mp he).resolve_left
        (sub_ne_zero.mpr fun h => hi ((hinj hk' hmem h) ▸ hk)))
    rw [log_div hM.ne' hr.ne'] at hu
    rw [sum_insert hi,log_div hr.ne' (norm_ne_zero_iff.mpr hpi),
      ← remove_eq h 0,zero_sub,norm_mul,norm_neg,
      log_mul (norm_ne_zero_iff.mpr hpi) (norm_ne_zero_iff.mpr h0')]
    linarith only [hu]

theorem group_taylor (hr : 0 < r) (hM : 0 < M)
    (hf : DifferentiableOn ℂ f (closedBall 0 (2*r)))
    (hb : ∀ z ∈ closedBall 0 (2*r), ‖f z‖ ≤ M)
    (hord : ∀ k < j, taylor f k = 0) (hne : taylor f j ≠ 0)
    (hinj : Set.InjOn p u) (hz : ∀ i ∈ u, p i ≠ 0 ∧ ‖p i‖ ≤ r ∧ f (p i) = 0) :
    ∑ i ∈ u, log (r/‖p i‖) ≤ log M - j*log (2*r) - log ‖taylor f j‖ := by
  obtain ⟨g,hg,hb',hg₀,he⟩ := remove_centre (by positivity) hM hf hb hord
  have hg₀' := hg₀.trans_ne hne
  have h := group_bound hr (by positivity) hg hb' hg₀' hinj (fun i hi => by
    obtain ⟨hpi,hn,hz'⟩ := hz i hi
    rw [he] at hz'
    exact ⟨hn,(mul_eq_zero.mp hz').resolve_left (pow_ne_zero _ hpi)⟩)
  rw [log_div hM.ne' (by positivity),log_pow,hg₀] at h
  exact h

end Schinzel.Arch
