module

public import Schinzel.RamHeight
public import Schinzel.RationalRamification
public import Schinzel.FiniteContactLine

@[expose] public section

/-!
# The two error terms in the rational ramification estimate

The archimedean term measures how far below the scale of the direction
the Euler derivative lies. Only positive valuations at finite places
without a simple contact need enter the other error term.
-/

namespace Schinzel
open LaurentPolynomial NumberField Real Module

variable {n : ℕ}

def ArchimedeanLoss (F : Laurent ℚ n) (D : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ Outside (fun a => coordGcd a = 1 →
    ∀ (L : Type) [Field L] [NumberField L] (pb : PowerBasis ℚ L) (x : Lˣ),
      (x:L) = pb.gen → (∀ k : ℕ, 0 < k → x^k ≠ 1) →
      eval₂ (algebraMap ℚ L) x (spec a F) = 0 → RamHeight.Regular F a x D →
      ∑ w : InfinitePlace L, (w.mult : ℝ) * max 0
        (log (radius a) - log (w (eval₂ (algebraMap ℚ L) x (spec a (euler (line a) F))))) ≤
          C * (finrank ℚ L : ℝ) * log (log (radius a)))

/-- The valued extension for a simple contact may depend on the prime. -/
def HasContact {L : Type*} [Field L] [NumberField L] (w : FinitePlace L)
    (F : Laurent ℚ n) (a : Vec n) (x : Lˣ) : Prop :=
  ∃ (E : Type) (_ : Field E), FiniteContact.GoodAt E w F a x

/-- Uniform control away from simple contact, independent of the choice of
a finite set of places. No support hypothesis is needed in this formulation. -/
def FiniteLoss (F : Laurent ℚ n) (D : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ Outside (fun a => coordGcd a = 1 →
    ∀ (L : Type) [Field L] [NumberField L] (pb : PowerBasis ℚ L) (x : Lˣ),
      (x:L) = pb.gen → (∀ k : ℕ, 0 < k → x^k ≠ 1) →
      eval₂ (algebraMap ℚ L) x (spec a F) = 0 → RamHeight.Regular F a x D →
      ∀ S : Finset (FinitePlace L), (∀ w ∈ S, ¬ HasContact w F a x) →
      ∑ w ∈ S, max 0 (-log (w (eval₂ (algebraMap ℚ L) x (spec a (euler (line a) F))))) ≤
        C * (finrank ℚ L : ℝ) * log (log (radius a)))

end Schinzel
