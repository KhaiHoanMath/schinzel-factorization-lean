module

public import Schinzel.Auxiliary
public import Schinzel.WittPole
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Four charts and the two transfers

This joins the construction of the strip polynomial, its differentiated
support bounds, and the signed pole calculation to the valuation argument.
The elimination identity and the existence of the two transfers are
explicit inputs to the final contradiction.
-/

namespace Schinzel.Witt

noncomputable section

open MvPolynomial
open Schinzel.Auxiliary

variable {k S Γ : Type*} [Field k] [CommRing S] [Algebra k S]
  [LinearOrderedCommGroupWithZero Γ]
variable {R p D : ℕ}

/-- This is the row data determined by one auxiliary Witt unit U, with
the three choices of w allowed to vary. -/
structure ChartData (S : Type*) [CommRing S] where
  u : Sˣ
  u₁ : S
  plus : Bool → S
  minus : Bool → S
  one : Bool → S

namespace ChartData

variable (r : ChartData S) (R p : ℕ)

def positive : Row S where
  u := r.u
  u₁ := r.u₁
  w₀ := r.plus false
  w₁ := r.plus true
  m := ((2 * R ^ 2 : ℕ) : ℤ)
  ν := -(((R ^ 2 : ℕ) : ℤ) - 1) * ((2 * R ^ 2 : ℕ) : ℤ) + (R ^ 2 : ℕ)

def negative : Row S where
  u := r.u
  u₁ := r.u₁
  w₀ := r.minus false
  w₁ := r.minus true
  m := -((2 * R ^ 2 : ℕ) : ℤ)
  ν := ((R ^ 2 : ℕ) : ℤ) * (((2 * R ^ 2 : ℕ) : ℤ) + 1)

def shifted : Row S where
  u := r.u
  u₁ := r.u₁
  w₀ := r.one false
  w₁ := r.one true
  m := 2
  ν := -(R : ℤ)

/-- The first chart family in the order 0, +, −, 1 of §2.1. -/
def charts (x : Bool → S) (i : Fin 4) : Chart S :=
  match i.val with
  | 0 => zeroChart x
  | 1 => (r.positive R).chart p
  | 2 => (r.negative R).chart p
  | _ => (r.shifted R).chart p

/-- In the last row, add (1,0) using the Witt correction polynomial. -/
structure Represents (k : Type*) [Field k] [Algebra k S] (x : Bool → S) : Prop where
  pos : (r.positive R).point p = x
  neg : (r.negative R).point p = x
  shifted₀ : ((r.shifted R).point p false) + 1 = x false
  shifted₁ : ((r.shifted R).point p true) +
    aeval ((r.shifted R).point p) (correction k p) = x true

end ChartData

variable {r : ChartData S} {x : Bool → S}

theorem ChartData.Represents.eval_shifted (h : r.Represents R p k x)
    (P : MvPolynomial Bool k) :
    aeval x P = aeval ((r.shifted R).point p) (translate k p P) := by
  unfold translate
  rw [MvPolynomial.comp_aeval_apply]
  congr 2
  funext b
  cases b
  · simpa only [map_add, map_one, aeval_X] using h.shifted₀.symm
  · simpa only [map_add, aeval_X] using h.shifted₁.symm

/-- The simultaneous support estimates on one derivative. -/
def StripBounds (R p a : ℕ) (P : MvPolynomial Bool k) : Prop :=
  (∀ d ∈ P.support, (R^2 - 1) * p ≤ d false + p * d true + a ∧
    d false + p * d true + a ≤ R^2 * p) ∧
  ∀ d ∈ (translate k p P).support, (R+1) * p ≤ d false + p * d true + a ∧
    d false + p * d true + a ≤ R^2 * p

/-- The uniform pole bound in Lemma 2.4. -/
def poleBound (R p : ℕ) : ℕ := 4 * R^2 * (2 * R^2 + 2) * p

theorem base_le_poleBound (R p : ℕ) : R^2 * p ≤ poleBound R p := by
  apply Nat.mul_le_mul_right
  nlinarith [Nat.zero_le (R^2*R^2)]

theorem StripBounds.bounded {P : MvPolynomial Bool k} {a : ℕ} (h : StripBounds R p a P) :
    Bounded (coordWeight p) (R^2 * p) P := by
  intro d hd
  rw [weight_pair]
  exact (Nat.le_add_right _ _).trans (h.1 d hd).2


/-- For every pair of the prescribed sparse and translated supports, the
multiplier clears the polynomial in all four charts. -/
theorem clear_four {a : ℕ} {P : MvPolynomial Bool k} (hR : 4 ≤ R)
    (hp : (2 * R^2 + 1) * R^2 < p) (ha : a ≤ R^2)
    (hP : StripBounds R p a P) (h : r.Represents R p k x) (j : Fin 4) :
    Cleared p (poleBound R p) x (r.charts R p x j) P := by
  have hB : 1 ≤ R^2 := by nlinarith
  have hK : 1 ≤ 2 * R^2 := by omega
  fin_cases j
  · exact cleared_zero (hP.bounded.mono (base_le_poleBound R p)) x
  · change Cleared p _ x ((r.positive R).chart p) P
    rw [← h.pos]
    apply cleared_of_safe
    intro d hd
    obtain ⟨hl, hu⟩ := hP.1 d hd
    exact safe_plus hB hK hp ha hl ((Nat.le_add_right _ _).trans hu)
  · change Cleared p _ x ((r.negative R).chart p) P
    rw [← h.neg]
    apply cleared_of_safe
    intro d hd
    exact safe_minus hK ((Nat.le_add_right _ _).trans (hP.1 d hd).2)
  · change Cleared p _ x ((r.shifted R).chart p) P
    apply cleared_of_safe_after_translation _ _ _ _ (h.eval_shifted P)
    intro d hd
    obtain ⟨hl, hu⟩ := hP.2 d hd
    exact safe_one hp ha hl ((Nat.le_add_right _ _).trans hu)

/-- The full existence and pole calculation, before elimination. The
choice of P is independent of the algebra, Witt point and all valuations. -/
theorem exists_clearing_auxiliary (k : Type*) [Field k] (hR : 4 ≤ R)
    (hprime : p.Prime) (hp : (2 * R^2 + 1) * R^2 < p) :
    ∃ P : MvPolynomial Bool k, P ≠ 0 ∧
      (∀ a : ℕ, StripBounds R p a ((deriv k p)^[a] P)) ∧
      ∀ (S : Type*) [CommRing S] [Algebra k S] (x : Bool → S) (r : ChartData S),
        r.Represents R p k x → ∀ a ≤ R^2, ∀ j : Fin 4,
          Cleared p (poleBound R p) x (r.charts R p x j) ((deriv k p)^[a] P) := by
  obtain ⟨P, hn, h⟩ := exists_witt_auxiliary k hR hprime
  exact ⟨P, hn, h, fun _ _ _ _ _ hr a ha j => clear_four hR hp ha (h a) hr j⟩


/-- The algebraic input, proved in `WittObstruction`, is isolated here. It concerns only the
polynomial ring over k, not a valuation or any points in a k-algebra. -/
def Eliminates (B p : ℕ) (P : MvPolynomial Bool k) : Prop :=
  ∃ (L : Polynomial k) (A : Fin (B+1) → MvPolynomial Bool k),
    L ≠ 0 ∧ (∀ i, Bounded (coordWeight p) (2 * B^2 * p) (A i)) ∧
    Polynomial.aeval (X false) L = ∑ i, A i * ((deriv k p)^[i.val] P)

/-- The transfer degree Y²p of §2.2, with Y = R³². -/
def budget (R p : ℕ) : ℕ := (R^32)^2 * p

theorem pole_lt_budget (hR : 4 ≤ R) (hp : 0 < p) :
    poleBound R p < budget R p := by
  unfold poleBound budget
  apply Nat.mul_lt_mul_of_pos_right _ hp
  have hr : 16 ≤ R^2 := by nlinarith
  have hpow : R^6 ≤ R^64 := Nat.pow_le_pow_right (by omega) (by decide)
  rw [← pow_mul]
  refine lt_of_lt_of_le ?_ hpow
  have : 4 * (2 * R^2 + 2) < R^2 * R^2 := by nlinarith
  calc
    _ = R^2 * (4 * (2 * R^2 + 2)) := by ring
    _ < R^2 * (R^2 * R^2) := Nat.mul_lt_mul_of_pos_left this (by omega)
    _ = R^6 := by ring

theorem cofactor_lt_budget (hR : 4 ≤ R) (hp : 0 < p) :
    2 * (R^2)^2 * p < budget R p := by
  apply lt_of_le_of_lt _ (pole_lt_budget hR hp)
  unfold poleBound
  apply Nat.mul_le_mul_right
  nlinarith [Nat.zero_le (R^2*R^2)]

/-- Once a bounded elimination identity for the auxiliary polynomial is
available, the two transfers cannot coexist on the four chart family. -/
theorem obstruction_of_eliminates
    {P : MvPolynomial Bool k}
    (hR : 4 ≤ R) (hp : (2 * R^2 + 1) * R^2 < p)
    (hs : ∀ a : ℕ, StripBounds R p a ((deriv k p)^[a] P))
    (helim : Eliminates (R^2) p P)
    (hr : r.Represents R p k x)
    (T : TwoSteps k Γ p (budget R p) x (r.charts R p x)) : False := by
  obtain ⟨L, A, hn, hA, hL⟩ := helim
  have hp' : 0 < p := by omega
  have hD := (pole_lt_budget hR hp').le
  let E : Elimination k Bool (Fin (R^2 + 1)) (coordWeight p) (budget R p) false :=
    { L := L
      nonzero := hn
      A := A
      G := fun i => (deriv k p)^[i.val] P
      strict := fun i d hd => (hA i d hd).trans_lt (cofactor_lt_budget hR hp')
      bounded := fun i => (hs i.val).bounded.mono ((base_le_poleBound R p).trans hD)
      identity := hL }
  apply twoStep_obstruction T E
  intro i j
  obtain ⟨Q, hQ, heq⟩ := clear_four hR hp (Nat.le_of_lt_succ i.isLt) (hs i.val) hr j
  exact ⟨Q, hQ.mono hD, heq⟩

/-- The implication from Lemma 2.5 to the contradiction at an arbitrary
sufficiently large prime, without assuming a polynomial has been found. -/
theorem obstruction_of_elimination_lemma
    (hR : 4 ≤ R) (hprime : p.Prime) (hp : (2 * R^2 + 1) * R^2 < p)
    (helim : ∀ P : MvPolynomial Bool k, P ≠ 0 →
      Bounded (coordWeight p) (R^2 * p) P → Eliminates (R^2) p P)
    (hr : r.Represents R p k x)
    (T : TwoSteps k Γ p (budget R p) x (r.charts R p x)) : False := by
  obtain ⟨P, hn, hs⟩ := exists_witt_auxiliary k hR hprime
  have hb : StripBounds R p 0 P := hs 0
  exact obstruction_of_eliminates hR hp hs (helim P hn hb.bounded) hr T

end

end Schinzel.Witt

