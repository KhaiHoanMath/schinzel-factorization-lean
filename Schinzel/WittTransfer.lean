module

public import Schinzel.WittCoordinates

@[expose] public section

/-!
# Restriction of the two transfers to the coordinates of x

The external input in §2.2 is stated for polynomials in all six
coordinates of x, u and its inverse. Both chart families are available
at either transition. Here we retain the order of those quantifiers
and deduce the specialized two steps used in the algebraic proof.
-/

namespace Schinzel.Witt

noncomputable section

open MvPolynomial

variable {p R : ℕ} [Fact p.Prime] {S : Type*} [CommRing S]
  {k Γ : Type*} [Field k] [Algebra k S] [LinearOrderedCommGroupWithZero Γ]

local notation "W₂" => TruncatedWittVector p 2 S

/-- Each of x, u and u⁻¹ contributes coordinates of weights 1 and p. -/
def sixWeight (p : ℕ) (i : Fin 3 × Bool) : ℕ := coordWeight p i.2

def sixValues (u : (W₂)ˣ) (x : W₂) (i : Fin 3 × Bool) : S :=
  match i.1.val with
  | 0 => coords₂ x i.2
  | 1 => coords₂ (↑u : W₂) i.2
  | _ => coords₂ (↑u⁻¹ : W₂) i.2

/-- The first family has four charts. The second has the two empty
charts, with multipliers 1 and x. A single family must work throughout V. -/
def Passes (R : ℕ) (u : (W₂)ˣ) (x : W₂) (V : Set (Valuation S Γ × Γ)) (g : S) : Prop :=
  (∀ z ∈ V, ∀ i, (wittCharts₂ R u x i).test p (budget R p) z.1 g) ∨
  (∀ z ∈ V, z.1 g ≤ 1 ∧ z.1 (coords₂ x false ^ p * g) ≤ 1)

/-- The two transfer rules specialized only to the two families of §2.2.
The second coordinate of a pair in V is the multiplicative radius exp(t).
The existence of such data is conditional on the arithmetic input. -/
structure SixVariableTransfer (k Γ : Type*) [Field k] [LinearOrderedCommGroupWithZero Γ]
    [Algebra k S] (R : ℕ) (u : (W₂)ˣ) (x : W₂) where
  V : Bool → Set (Valuation S Γ × Γ)
  π : S →ₐ[k] k
  trivial : ∀ j, ∀ z ∈ V j, z.1.IsTrivialOn k
  radius : ∀ j, ∀ z ∈ V j, 1 ≤ z.2
  size : ∀ j, ∀ z ∈ V j, ∀ i, z.1 (sixValues u x i) ≤ z.2 ^ sixWeight p i
  step : ∀ P : MvPolynomial (Fin 3 × Bool) k, Bounded (sixWeight p) (budget R p) P →
    ∀ j : Bool, Passes R u x (V j) (aeval (sixValues u x) P) →
    if j then π (aeval (sixValues u x) P) = 0
    else ∀ z ∈ V true, z.1 (aeval (sixValues u x) P) ≤ (z.2 ^ budget R p)⁻¹

variable {u : (TruncatedWittVector p 2 S)ˣ} {x : TruncatedWittVector p 2 S}

theorem restrict_step (T : SixVariableTransfer k Γ R u x) (P : MvPolynomial Bool k)
    (hP : Bounded (coordWeight p) (budget R p) P)
    (j : Bool) (hg : Passes R u x (T.V j) (aeval (coords₂ x) P)) :
    if j then T.π (aeval (coords₂ x) P) = 0
    else ∀ z ∈ T.V true, z.1 (aeval (coords₂ x) P) ≤ (z.2 ^ budget R p)⁻¹ := by
  let Q : MvPolynomial (Fin 3 × Bool) k := aeval (fun b => X ((0 : Fin 3), b)) P
  have hQ : Bounded (sixWeight p) (budget R p) Q :=
    hP.substitute (fun b => Bounded.var (sixWeight p) (0,b))
  have he : aeval (sixValues u x) Q = aeval (coords₂ x) P := by
    unfold Q
    rw [comp_aeval_apply]
    simp [sixValues]
  have h := T.step Q hQ j
  rw [he] at h
  exact h hg

/-- Restrict to polynomials in the two coordinates of x. Forget the
initial radius, which does not enter the test on the first family. -/
def SixVariableTransfer.toTwoSteps (T : SixVariableTransfer k Γ R u x) :
    TwoSteps k Γ p (budget R p) (coords₂ x) (wittCharts₂ R u x) where
  V₀ := Prod.fst '' T.V false
  V₁ := T.V true
  π := T.π
  trivial₀ := by
    rintro _ ⟨z, hz, rfl⟩
    exact T.trivial false z hz
  trivial₁ := T.trivial true
  size z hz b := T.size true z hz (0, b)
  first P hP h := restrict_step T P hP false (Or.inl fun z hz => h z.1 ⟨z, hz, rfl⟩)
  second P hP h := restrict_step T P hP true (Or.inr h)

/-- At the large primes required for clearing the four charts, the
conclusion of the external two-step theorem is impossible. -/
theorem no_six_variable_transfer [CharP k p] [CharP S p] (hR : 4 ≤ R)
    (hp : (2 * R^2 + 1) * R^2 < p) (T : SixVariableTransfer k Γ R u x) : False :=
  no_witt_chain₂ k Γ hR hp u x ⟨T.toTwoSteps⟩

end
end Schinzel.Witt
