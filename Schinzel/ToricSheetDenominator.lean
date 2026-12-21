module

public import Schinzel.RamHeightDenominator
public import Schinzel.ToricApproximation

@[expose] public section

/-!
# Denominators and the place at infinity

A central factor is lifted transversely to the graph. At points away
from the contacts its coefficients are regular. At the contacts the
resultant gives a linear bound for the growth of poles. A uniform
bound at infinity then controls the degree of the numerators.
-/

namespace Schinzel.Toric
open Polynomial Hensel

variable {K : Type*} [Field K] {d c : ℕ} {f : K[X]}
    {P : Polynomial (Polynomial (K[X]))}

abbrev GraphFactor (K : Type*) [Field K] := PowerSeries ((FractionRing K[X])[X])

/-- A rational function whose pole order at infinity is at most c.
There is no restriction on the zeros of the denominator. -/
def AtInfinity (x : FractionRing K[X]) (c : ℕ) : Prop :=
  ∃ b u : K[X], b ≠ 0 ∧ algebraMap K[X] _ b * x = algebraMap K[X] _ u ∧
    u.natDegree ≤ b.natDegree + c

theorem AtInfinity.bound {x : FractionRing K[X]} (h : AtInfinity x c)
    {b u : K[X]} (he : algebraMap K[X] _ u = algebraMap K[X] _ b * x) :
    u.natDegree ≤ c+b.natDegree := by
  obtain ⟨v,w,hv,hw,hd⟩ := h
  have heq : v*u = b*w := by
    apply IsFractionRing.injective K[X] (FractionRing K[X])
    rw [map_mul,map_mul,he,← hw,mul_left_comm]
  by_cases hu : u = 0
  · simp [hu]
  have hle := natDegree_mul_le (p := b) (q := w)
  rw [← heq,natDegree_mul hv hu] at hle
  omega

/-- A monic factorization in the transverse completion. In the
application P is a polynomial in the integral coordinate, with
coefficients polynomial in y and t. -/
structure LiftedPair (P : Polynomial (Polynomial (K[X]))) (F G : GraphFactor K) : Prop where
  eq : ∀ r i, (layer (F*G) r).coeff i =
    algebraMap K[X] _ ((P.coeff i).coeff r)
  first : layer F 0 ∈ over (algebraMap K[X] (FractionRing K[X])).range
  second : layer G 0 ∈ over (algebraMap K[X] (FractionRing K[X])).range
  monic₁ : (layer F 0).Monic
  monic₂ : (layer G 0).Monic
  lower₁ : ∀ n, (layer F (n+1)).natDegree < (layer F 0).natDegree
  lower₂ : ∀ n, (layer G (n+1)).natDegree < (layer G 0).natDegree

/-- The factor g accounts for the part of the central resultant
at which the lifted coefficients are integral. The remaining part
is included in f with multiplicity. -/
def RegularOff (F G : GraphFactor K) (f : K[X]) : Prop :=
  ∃ β g : K[X], divisor F G = algebraMap K[X] _ β ∧ β ∣ f*g ∧
    ∀ r j : ℕ, ∃ b u : K[X], IsCoprime b g ∧
      algebraMap K[X] _ b * (layer F r).coeff j = algebraMap K[X] _ u

variable {F G : GraphFactor K}

theorem LiftedPair.numerator (h : LiftedPair P F G) (hfin : RegularOff F G f)
    (hinf : ∀ r j, AtInfinity ((layer F r).coeff j) c)
    (R : ℕ) :
    ∀ r < R, ∀ j : ℕ, ∃ u : K[X],
      algebraMap K[X] _ u = algebraMap K[X] _ (f^(2*R)) * (layer F r).coeff j ∧
      u.natDegree ≤ c+2*f.natDegree*R := by
  obtain ⟨β,g,hβ,hg,hgood⟩ := hfin
  have hprod : ∀ r, layer (F*G) r ∈ over (algebraMap K[X] (FractionRing K[X])).range :=
    fun r => mem_over.mpr fun j => RingHom.mem_range.mpr ⟨_,(h.eq r j).symm⟩
  intro r hr j
  obtain ⟨u,hu⟩ := clear_contacts hprod h.first h.second h.monic₁ h.monic₂
    h.lower₁ h.lower₂ hβ hg (fun r _ => hgood r) _ hr j
  refine ⟨u,hu,((hinf r j).bound hu).trans ?_⟩
  rw [natDegree_pow,Nat.mul_right_comm 2 R]

end Schinzel.Toric
