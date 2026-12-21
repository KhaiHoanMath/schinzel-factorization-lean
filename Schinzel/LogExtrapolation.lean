module

public import Schinzel.BoundedAuxiliary
public import Schinzel.DistinctPowers
public import Schinzel.JetFrobenius
public import Schinzel.LogPrimes
public import Schinzel.LogParameters

@[expose] public section

/-!
# Extrapolation at prime powers

If a prime power of the generator has full degree, vanishing there
costs a whole block of d roots. More than x such blocks cannot fit
in a nonzero polynomial of degree at most dx.
-/

namespace Schinzel.Dobrowolski
open Polynomial NumberField Module

theorem extrapolate {E : Type*} [Field E] [NumberField E]
    {z : E} (hi : IsIntegral ℤ z) (hz : Function.Injective (fun j : ℕ => z ^ j))
    (hdeg : ∀ p : ℕ, p.Prime → (minpoly ℚ (z ^ p)).natDegree = finrank ℚ E)
    {m : ℕ} (hm : 2 ^ 20 ≤ m) (hle : finrank ℚ E ≤ m^m) :
    2 < (∏ φ : E →+* ℂ, max 1 ‖φ z‖) ^ (2^30 * m^3) := by
  by_contra! hsmall
  let x := 1024 * m^2
  let T := 8*m
  let R := m^m
  have hd := finrank_pos (R := ℚ) (M := E)
  obtain ⟨hr, hx, hc, hex⟩ := log_parameters hm hd hle
  obtain ⟨s, hs, hp⟩ := log_primes m hm
  have h1 : 1 ≤ ∏ φ : E →+* ℂ, max 1 ‖φ z‖ :=
    Finset.one_le_prod₀ (fun _ _ => le_max_left ..)
  have hb1 : 1 ≤ 2^20 * m^2 * Nat.log 2 m := by
    have hp' := (Finset.card_pos.mp ((Nat.zero_le _).trans_lt hs))
    obtain ⟨p,h⟩ := hp'
    exact (hp p h).1.pos.trans_le (hp p h).2.2
  have haux := log_mahler_budget hm hb1 h1 hsmall
  rw [one_mul] at haux
  obtain ⟨Q, hne, hq, hb, hv⟩ := auxiliary (x := x) (T := T) (R := R) hi rfl
    (Nat.mul_pos hd hx) hr haux hc
  have hv' (p : ℕ) (h : p ∈ s) : aeval (z ^ p) Q = 0 := by
    obtain ⟨hpr, hl, hu⟩ := hp p h
    by_contra hq'
    exact (hex p hl).not_ge (extrapolation_bound (x := x) (R := R) hpr.pos hq'
      (integral_jet_frobenius hi hv hpr) rfl hq hb (log_mahler_budget hm hu h1 hsmall))
  exact (Nat.mul_lt_mul_of_pos_left hs hd).not_ge ((degree_mul_card_le hz
    (fun p h => (hp p h).1.pos) (fun p h => hdeg p (hp p h).1) hne hv').trans hq)

end Schinzel.Dobrowolski
