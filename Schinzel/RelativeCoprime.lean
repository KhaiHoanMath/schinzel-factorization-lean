module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

@[expose] public section

/-!
# Coprimality of the absolute ideal norm

A rational prime dividing the absolute norm of an ideal has a prime
above it that divides the ideal. This applies even to the zero ideal.
-/

namespace Schinzel
open NumberField

/-- An integer coprime to an ideal is coprime to its absolute norm. -/
theorem coprime_absNorm {K : Type*} [Field K] [NumberField K]
    {J : Ideal (𝓞 K)} {n : ℕ} (h : IsCoprime J (Ideal.span {(n : 𝓞 K)})) :
    Nat.Coprime J.absNorm n := by
  refine Nat.coprime_of_dvd fun p hp hJ hn ↦ ?_
  obtain ⟨P, hP, hu, hd⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp J hJ
  have hm : (n : ℤ) ∈ P.under ℤ := by
    rw [hu, Ideal.mem_span_singleton]
    exact_mod_cast hn
  have hn' : (n : 𝓞 K) ∈ P := by
    simpa [Ideal.under, Ideal.mem_comap] using hm
  have hle := sup_le (Ideal.le_of_dvd hd) ((Ideal.span_singleton_le_iff_mem P).mpr hn')
  rw [h.sup_eq] at hle
  exact hP.ne_top (top_unique hle)

end Schinzel
