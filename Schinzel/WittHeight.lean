module

public import Schinzel.WittLocal
public import Schinzel.WittCoordinates

@[expose] public section

/-!
# From two-step vanishing to the asymmetric bound

This file makes the arithmetic inputs to §2 explicit. The statement
`Transfer` records the existence assertion required of Witt vanishing.
It is an input to the theorems, and no axiom is added for it.

The numerical argument is uniform in the exponent A ≥ 3 and the constant
C in the auxiliary height estimate. In the paper A = 32^18. The parameter
q is the mean of the logarithms of the multipliers and hu = h(u).
-/

namespace Schinzel.Witt
noncomputable section

/-- The portion of a vanishing chain used by the algebraic obstruction.
Only the first two Witt coordinates of x and u are used. -/
structure Witness (R p : ℕ) [Fact p.Prime] where
  k : Type
  [field : Field k]
  [char : CharP k p]
  S : Type
  [ring : CommRing S]
  [charS : CharP S p]
  [alg : Algebra k S]
  Γ : Type
  [ordered : LinearOrderedCommGroupWithZero Γ]
  u : (TruncatedWittVector p 2 S)ˣ
  x : TruncatedWittVector p 2 S
  chain : TwoSteps k Γ p (budget R p) (coords₂ x) (wittCharts₂ R u x)

/-- Specialized arithmetic input, for two chart families. The second
family has empty lists and multipliers 1 and x, hence mean h. -/
def Transfer (R : ℕ) (base h hu q : ℝ) : Prop :=
  ∀ H : ℝ, base ≤ H → h ≤ H → hu ≤ H →
    H/((R : ℝ)^32)^2 ≤ h → H/((R : ℝ)^32)^2 ≤ q →
    ∀ N : ℕ, ∃ (p : ℕ) (_ : Fact p.Prime), N < p ∧ Nonempty (Witness R p)

/-- Polynomial consequence of the two-step input, specialized to the four
charts in the local calculation. No elimination hypothesis is needed. -/
theorem Transfer.strict {R : ℕ} {base h hu q H : ℝ} (ht : Transfer R base h hu q)
    (hR : 4 ≤ R) (hb : base ≤ H) (hh : h ≤ H) (hu' : hu ≤ H)
    (hl : H/((R : ℝ)^32)^2 ≤ h) : q < H/((R : ℝ)^32)^2 := by
  by_contra! hq
  obtain ⟨p, hp, hbig, ⟨w⟩⟩ := ht H hb hh hu' hl hq ((2 * R^2 + 1) * R^2)
  rcases w with @⟨k, _, _, S, _, _, _, Γ, _, u, x, T⟩
  exact no_witt_chain₂ k Γ hR hbig u x ⟨T⟩

/-- The three height regimes. The coefficient 40+2C is explicit. -/
theorem height_bound {R A : ℕ} {h hu q E ρ C ℒ δ : ℝ}
    (hR : 4 ≤ R) (hA : 3 ≤ A) (hc : 0 ≤ C) (hh : 0 ≤ h) (hrho : 0 ≤ ρ)
    (hL : 1 ≤ ℒ) (hd : 0 ≤ δ) (he : E ≤ h+1) (hu' : hu ≤ C*(h+ℒ+δ))
    (hm : (R : ℝ)/2*E - 2*h - 20*(R : ℝ)^4*(1+ρ) ≤ q)
    (ht : Transfer R ((R : ℝ)^A*(ℒ^A+δ)) h hu q) :
    E ≤ (40+2*C)*(h/R + (R : ℝ)^3*ρ + (R : ℝ)^A*(ℒ^A+δ)) := by
  have hr4 : (4 : ℝ) ≤ R := by exact_mod_cast hR
  have hr1 : (1 : ℝ) ≤ R := by linarith
  have hr : (0 : ℝ) < R := by linarith
  have hrdiv : (R : ℝ)*(h/R) = h := by field_simp
  have hrp : (R : ℝ)^3 ≤ (R : ℝ)^A := pow_le_pow_right₀ hr1 hA
  have hlp : ℒ ≤ ℒ^A := by
    simpa only [pow_one] using pow_le_pow_right₀ hL (show 1 ≤ A by omega)
  set b := (R : ℝ)^A*(ℒ^A+δ)
  have hb : (R : ℝ)^3 ≤ b :=
    hrp.trans (le_mul_of_one_le_right (by positivity) (by linarith))
  have hbase : ℒ+δ ≤ b :=
    (add_le_add_left hlp δ).trans (le_mul_of_one_le_left (by linarith) (one_le_pow₀ hr1))
  have hb1 : 1 ≤ b := by linarith
  have hnon : 0 ≤ (R : ℝ)^3*ρ := by positivity
  have hx : 0 ≤ h/(R : ℝ) := by positivity
  have hrem : 0 ≤ 2*C*((R : ℝ)^3*ρ + b) :=
    mul_nonneg (by positivity) (by linarith)
  have hrem' : 0 ≤ 2*C*(h/(R : ℝ)) := by positivity
  by_cases hsmall : h < b
  · linarith only [hsmall, he, hb1, hrem, hrem', hx, hnon]
  by_cases hsmallR : (R : ℝ) ≤ 2*C
  · linarith only [mul_le_mul_of_nonneg_right hsmallR hx, hrdiv, he, hb1, hrem, hx, hnon]
  have hub : hu ≤ R*h := by
    have h' : h+ℒ+δ ≤ 2*h := by linarith
    linarith only [hu', mul_le_mul_of_nonneg_left h' hc,
      mul_le_mul_of_nonneg_right (le_of_not_ge hsmallR) hh]
  have hh' : h ≤ R*h := le_mul_of_one_le_left hh hr1
  have hl : (R : ℝ)*h/((R : ℝ)^32)^2 ≤ h := by
    rw [div_le_iff₀ (by positivity), mul_comm h, ← pow_mul]
    apply mul_le_mul_of_nonneg_right _ hh
    simpa only [pow_one] using pow_le_pow_right₀ hr1 (show 1 ≤ 32*2 by decide)
  have hq := (ht.strict hR ((le_of_not_gt hsmall).trans hh') hh' hub hl).trans_le hl
  have hE : E ≤ 6*(h/R) + 40*(R : ℝ)^3*(1+ρ) := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [hm, hq, hrdiv]
  linarith only [hE, hb, hrem, hrem', hx]

/-- The asymmetric inequality from local choices and the arithmetic
transfer hypothesis. Places with all summands zero may be omitted. -/
theorem asymmetric_height {ι : Type*} [Fintype ι] {w L E ε cost : ι → ℝ}
    {R A : ℕ} {h hu e ρ C ℒ δ : ℝ}
    (hR : 4 ≤ R) (hA : 3 ≤ A) (hc : 0 ≤ C) (hh : 0 ≤ h) (hrho : 0 ≤ ρ)
    (hL : 1 ≤ ℒ) (hd : 0 ≤ δ) (he : e ≤ h+1) (hu' : hu ≤ C*(h+ℒ+δ))
    (hw : ∀ i, 0 ≤ w i) (heps : ∀ i, 0 ≤ ε i)
    (hchoice : ∀ i, Choice R (L i) (E i) (ε i) (cost i))
    (hprod : mean w L = 0) (hh' : mean w (fun i => max (-L i) 0) = h)
    (hex : mean w E = e) (hrad : mean w ε = 1+ρ)
    (ht : Transfer R ((R : ℝ)^A*(ℒ^A+δ)) h hu (-mean w cost)) :
    e ≤ (40+2*C)*(h/R + (R : ℝ)^3*ρ + (R : ℝ)^A*(ℒ^A+δ)) :=
  height_bound hR hA hc hh hrho hL hd he hu'
    (mean_lower (by exact_mod_cast hR) hw heps hchoice hprod hh' hex hrad) ht

end
end Schinzel.Witt
