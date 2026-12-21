module

public import Schinzel.ArchDivision
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

/-!
# Removing a zero of prescribed order

Repeated division by the coordinate costs exactly one inverse
radius per step in the supremum norm. At the end the new value at
zero is the first nonvanishing Taylor coefficient.
-/

namespace Schinzel.Arch
open Metric Finset

variable {f : ℂ → ℂ} {M R : ℝ} {j : ℕ}

noncomputable def taylor (f : ℂ → ℂ) (j : ℕ) : ℂ :=
  iteratedDeriv j f 0 / (j.factorial:ℂ)

@[simp] theorem taylor_zero (f : ℂ → ℂ) : taylor f 0 = f 0 := by simp [taylor]

theorem taylor_step (hR : 0 < R) (h0 : f 0 = 0)
    (hd : DifferentiableOn ℂ (dslope f 0) (closedBall 0 R)) (j : ℕ) :
    taylor (dslope f 0) j = taylor f (j+1) := by
  have he : f = (fun x : ℂ => x) * dslope f 0 := by
    funext x
    simpa using (remove_eq h0 x).symm
  have ha := (hd.mono ball_subset_closedBall).analyticOnNhd isOpen_ball 0 (mem_ball_self hR)
  have hi : iteratedDeriv (j+1) f 0 = ((j+1:ℕ):ℂ) * iteratedDeriv j (dslope f 0) 0 := by
    conv_lhs => rw [he]
    rw [iteratedDeriv_mul (by fun_prop) ha.contDiffAt, sum_eq_single 1]
    · simp [iteratedDeriv_fun_id_zero]
    · intro i _ hi
      simp [iteratedDeriv_fun_id_zero,hi]
    · simp
  rw [taylor,taylor,hi,Nat.factorial_succ,Nat.cast_mul]
  have hn : ((j+1:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  rw [mul_div_mul_left _ _ hn]

theorem remove_centre (hR : 0 < R) (hM : 0 < M)
    (hf : DifferentiableOn ℂ f (closedBall 0 R)) (hb : ∀ z ∈ closedBall 0 R, ‖f z‖ ≤ M)
    (hz : ∀ k < j, taylor f k = 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (closedBall 0 R) ∧
      (∀ z ∈ closedBall 0 R, ‖g z‖ ≤ M/R^j) ∧ g 0 = taylor f j ∧
      ∀ z : ℂ, f z = z^j * g z := by
  induction j generalizing f M with
  | zero => exact ⟨f,hf,by simpa using hb,by simp,by simp⟩
  | succ j ih =>
    have h0 : f 0 = 0 := by simpa using hz 0 (Nat.succ_pos _)
    obtain ⟨hd,hb'⟩ := remove_bound (norm_zero (E := ℂ)).le hR h0 hf hb
    simp only [sub_zero] at hb'
    obtain ⟨g,hg,hg',hg₀,he⟩ := ih (div_pos hM hR) hd hb'
      (fun k hk => by rw [taylor_step hR h0 hd,hz _ (Nat.succ_lt_succ hk)])
    refine ⟨g,hg,?_,hg₀.trans (taylor_step hR h0 hd j),fun z => ?_⟩
    · rw [pow_succ',div_mul_eq_div_div]
      exact hg'
    · rw [← remove_eq h0 z,he z,sub_zero,pow_succ',mul_assoc]

end Schinzel.Arch
