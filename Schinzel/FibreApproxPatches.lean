module

public import Schinzel.FibreApproxPeriod
public import Schinzel.FibreApproxJoin

@[expose] public section

/-!
# Simultaneous Fourier approximation on disjoint patches

A single Laurent polynomial works on every prescribed patch, including
points off the real axis. All constants and inequalities are explicit.
The proof uses s+2 integrations by parts, so two powers pay for the
entire tail and s control the decay.
-/

namespace Schinzel
open Real Metric Set

theorem fibre_approx_patches {ι : Type*} [Fintype ι] {η S : ℝ} {P s : ℕ}
    {a b : ι → ℝ} {f : ι → ℂ → ℂ}
    (hη : 0 < η) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, b i ≤ 2*π)
    (hdis : ∀ i j x, x ∈ Ioo (a i) (b i) → x ∈ Ioo (a j) (b j) → i = j)
    (hf : ∀ i, ∀ x ∈ Ioo (a i) (b i), DiffContOnCl ℂ (f i) (ball (x:ℂ) η))
    (hbound : ∀ i, ∀ x ∈ Ioo (a i) (b i), ∀ z ∈ closedBall (x:ℂ) η, ‖f i z‖ ≤ 2)
    (hP : 0 < P) (hstep : 1/(P:ℝ) < η) (hS : 0 ≤ S) (hlarge : 2+3*exp 1 ≤ exp S)
    (hsmall : 2*(2*(4*((s+2:ℕ)+1 : ℝ)/η))^(s+2) / (P:ℝ)^s * fibreFourierConstant ≤
      exp (-(3*S))) :
    ∃ p : Fin (2*P+1) → ℂ, (∀ z : ℂ, ‖z‖ = 1 → ‖fibreLaurent p z‖ ≤ 3) ∧
      ∀ i (t:ℂ), a i + 3*η ≤ t.re → t.re ≤ b i - 3*η → P * |t.im| ≤ 1/8 →
      ‖f i t - fibreLaurent p (Complex.exp (t*Complex.I))‖ ≤ exp (-S) := by
  obtain ⟨g,hg,hn,hj,hl,hr,he⟩ := fibre_join_patches (s+2) hη ha hb hdis hf hbound
  obtain ⟨F,hD,hB,h₀,hF⟩ := fibre_periodize hg hn hj hl hr
  obtain ⟨p,hp,hp'⟩ := fibre_approx_fourier hP (by positivity) hS hlarge hsmall F hD hB h₀
  refine ⟨p,hp,fun i t ht₁ ht₂ ht => ?_⟩
  have hx : t.re ∈ Ioo (a i) (b i) := ⟨by linarith, by linarith⟩
  refine hp' (f i) t ht ((hf i _ hx).differentiableOn.mono
    (closedBall_subset_ball hstep)) (fun z hz => hbound i _ hx z (closedBall_subset_closedBall
      hstep.le hz)) ?_
  intro u hu
  obtain ⟨hl,hr⟩ := abs_le.mp hu
  rw [hF u ⟨by linarith [ha i],by linarith [hb i]⟩]
  exact he i u (by linarith) (by linarith)

end Schinzel
