module

public import Schinzel.FibreApproxConstant

@[expose] public section

/-!
# The Fourier approximation lemma

For any finite collection of disjoint open subintervals of a period,
prescribe a bounded holomorphic function on each thickened interval.
The same Laurent polynomial approximates all prescriptions inside the
shrunken intervals, throughout a complex strip of half-width 1/(8P).
Its exponents range from −P to P, and its norm on the circle is at most 3.
-/

namespace Schinzel
open Real Metric Set

/-- Quantitative form of the simultaneous approximation lemma.
The degree P is large enough that Pη ≥ 240S, where exp(-S) is
the error sought. The upper restriction on P pays for two extra
derivatives reserved for absolute convergence. -/
theorem fibre_approx {ι : Type*} [Fintype ι] {η S : ℝ} {P : ℕ}
    {a b : ι → ℝ} {f : ι → ℂ → ℂ}
    (hη : 0 < η) (hS : 12 ≤ S) (hp : (P:ℝ) ≤ exp S) (hmargin : 240*S ≤ P*η)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, b i ≤ 2*π)
    (hdis : ∀ i j x, x ∈ Ioo (a i) (b i) → x ∈ Ioo (a j) (b j) → i = j)
    (hf : ∀ i, ∀ x ∈ Ioo (a i) (b i), DiffContOnCl ℂ (f i) (ball (x:ℂ) η))
    (hbound : ∀ i, ∀ x ∈ Ioo (a i) (b i), ∀ z ∈ closedBall (x:ℂ) η, ‖f i z‖ ≤ 2) :
    ∃ p : Fin (2*P+1) → ℂ,
      (∀ z : ℂ, ‖z‖ = 1 → ‖∑ k, p k * z ^ ((k.val : ℤ) - P)‖ ≤ 3) ∧
      ∀ i (t:ℂ), a i + 3*η ≤ t.re → t.re ≤ b i - 3*η → P * |t.im| ≤ 1/8 →
        ‖f i t - ∑ k, p k * Complex.exp (t*Complex.I) ^ ((k.val : ℤ) - P)‖ ≤ exp (-S) := by
  obtain ⟨s,hP,hstep,hS₀,hlarge,hsmall⟩ :=
    fibre_approx_size hη hS (fibre_fourier_constant_exp hS) hp hmargin
  exact fibre_approx_patches hη ha hb hdis hf hbound hP hstep hS₀ hlarge hsmall

/-- Open-neighbourhood version. Shrinking the radius by a factor of two
avoids any regularity assumption on the outer boundary. -/
theorem fibre_approx_open {ι : Type*} [Fintype ι] {η S : ℝ} {P : ℕ}
    {a b : ι → ℝ} {f : ι → ℂ → ℂ}
    (hη : 0 < η) (hS : 12 ≤ S) (hp : (P:ℝ) ≤ exp S) (hmargin : 480*S ≤ P*η)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, b i ≤ 2*π)
    (hdis : ∀ i j x, x ∈ Ioo (a i) (b i) → x ∈ Ioo (a j) (b j) → i = j)
    (hf : ∀ i, ∀ x ∈ Ioo (a i) (b i), DifferentiableOn ℂ (f i) (ball (x:ℂ) η))
    (hbound : ∀ i, ∀ x ∈ Ioo (a i) (b i), ∀ z ∈ ball (x:ℂ) η, ‖f i z‖ ≤ 2) :
    ∃ p : Fin (2*P+1) → ℂ,
      (∀ z : ℂ, ‖z‖ = 1 → ‖∑ k, p k * z ^ ((k.val : ℤ) - P)‖ ≤ 3) ∧
      ∀ i (t:ℂ), a i + 3*η ≤ t.re → t.re ≤ b i - 3*η → P * |t.im| ≤ 1/8 →
        ‖f i t - ∑ k, p k * Complex.exp (t*Complex.I) ^ ((k.val : ℤ) - P)‖ ≤ exp (-S) := by
  have hsub (x : ℝ) : closedBall (x:ℂ) (η/2) ⊆ ball (x:ℂ) η :=
    closedBall_subset_ball (by linarith)
  obtain ⟨p,hp₁,hp₂⟩ := fibre_approx (f := f) (half_pos hη) hS hp (by linarith) ha hb hdis
    (fun i x hx => (hf i x hx).diffContOnCl_ball (hsub x))
    (fun i x hx z hz => hbound i x hx z (hsub x hz))
  exact ⟨p,hp₁,fun i t hl hr => hp₂ i t (by linarith) (by linarith)⟩

end Schinzel
