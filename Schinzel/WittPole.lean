module

public import Schinzel.Witt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Clearing the poles in §2.3

For a signed exponent m we factor the second coordinate of U^m w as

    U₀^((m−1)p) (U₀^p w₁ + m U₁ w₀^p).

The term in parentheses is a polynomial of weight 2p. The signed exponent
of U₀ outside the parentheses is the only possible pole. This avoids a
binomial expansion and works for negative m over any coefficient algebra.
-/

namespace Schinzel.Witt

noncomputable section

open MvPolynomial
open scoped Pointwise

variable {k S σ ι : Type*} [Field k] [CommRing S] [Algebra k S]

theorem weight_add (w : σ → ℕ) (d e : σ →₀ ℕ) :
    weight w (d + e) = weight w d + weight w e := by
  exact Finsupp.sum_add_index' (h := fun j n => w j * n)
    (fun j => Nat.mul_zero _) (fun j a b => Nat.mul_add _ _ _)

theorem weight_pair (p : ℕ) (d : Bool →₀ ℕ) :
    weight (coordWeight p) d = d false + p * d true := by
  change d.sum (fun j n => coordWeight p j * n) = _
  rw [Finsupp.sum_fintype _ _ (by simp), Fintype.sum_bool]
  simp [coordWeight, Nat.add_comm]

namespace Bounded

variable {w : σ → ℕ} {D E : ℕ} {P Q : MvPolynomial σ k}

theorem mono (h : Bounded w D P) (hle : D ≤ E) : Bounded w E P :=
  fun d hd => (h d hd).trans hle

theorem add (hp : Bounded w D P) (hq : Bounded w D Q) : Bounded w D (P + Q) := by
  classical
  intro d hd
  rcases Finset.mem_union.mp (support_add hd) with h|h
  · exact hp d h
  · exact hq d h

theorem mul (hp : Bounded w D P) (hq : Bounded w E Q) : Bounded w (D + E) (P * Q) := by
  classical
  intro d hd
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hd)
  rw [weight_add]
  exact Nat.add_le_add (hp a ha) (hq b hb)

theorem pow (hp : Bounded w D P) (n : ℕ) : Bounded w (D * n) (P ^ n) := by
  induction n with
  | zero =>
    intro d hd
    have hd' : d = 0 := by simpa using hd
    simp [hd', weight]
  | succ n ih =>
    rw [pow_succ, Nat.mul_succ]
    exact ih.mul hp

theorem const (w : σ → ℕ) (a : k) : Bounded w 0 (C a) := by
  intro d hd
  have hd' : d = 0 := Finset.mem_singleton.mp (support_monomial_subset hd)
  simp [hd', weight]

theorem var (w : σ → ℕ) (j : σ) : Bounded w (w j) (X j : MvPolynomial σ k) := by
  intro d hd
  rw [support_X, Finset.mem_singleton] at hd
  subst d
  simp [weight]

theorem sum {s : Finset ι} {f : ι → MvPolynomial σ k}
    (h : ∀ i ∈ s, Bounded w D (f i)) : Bounded w D (∑ i ∈ s, f i) := by
  classical
  intro d hd
  obtain ⟨i, hi, hdi⟩ := Finset.mem_biUnion.mp (support_sum hd)
  exact h i hi d hdi

end Bounded


/-- Data in one row before translation by (c,0). -/
structure Row (S : Type*) [CommRing S] where
  u : Sˣ
  u₁ : S
  w₀ : S
  w₁ : S
  m : ℤ
  ν : ℤ

namespace Row

variable (r : Row S) (p : ℕ)

def coords : Bool × Bool → S
  | (false,false) => r.u
  | (false,true) => r.u₁
  | (true,false) => r.w₀
  | (true,true) => r.w₁

/-- λ₀^p evaluated at the point. -/
def chart : Chart S :=
  ⟨r.coords, ↑(r.u ^ ((p : ℤ) * r.ν))⟩

/-- The two coordinates before translation. -/
def point : Bool → S
  | false => ↑(r.u ^ r.m) * r.w₀
  | true => ↑(r.u ^ ((r.m - 1) * (p : ℤ))) *
      ((r.u : S) ^ p * r.w₁ + (r.m : S) * r.u₁ * r.w₀ ^ p)

/-- This is exactly the two-term formula of Lemma 2.4. -/
theorem point_second :
    r.point p true = ↑(r.u ^ (r.m * (p : ℤ))) * r.w₁ +
      (r.m : S) * ↑(r.u ^ ((r.m - 1) * (p : ℤ))) * r.u₁ * r.w₀ ^ p := by
  have h : (↑(r.u ^ ((r.m - 1) * (p : ℤ))) : S) * (r.u : S) ^ p =
      ↑(r.u ^ (r.m * (p : ℤ))) := by
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← Units.val_mul, ← zpow_add]
    congr 2
    ring
  simp only [point, mul_add, ← mul_assoc, h]
  ring

end Row

/-- Residual polynomial inside the second coordinate. -/
def residual (k : Type*) [Field k] (p : ℕ) (m : ℤ) : MvPolynomial (Bool × Bool) k :=
  X (false,false) ^ p * X (true,true) +
    C (m : k) * X (false,true) * X (true,false) ^ p

theorem residual_bounded (p : ℕ) (m : ℤ) :
    Bounded (chartWeight p) (p + p) (residual k p m) := by
  have h := Bounded.var (k := k) (chartWeight p)
  exact Bounded.add (by
    simpa [chartWeight, coordWeight] using ((h (false,false)).pow p).mul (h (true,true)))
    (by simpa [chartWeight, coordWeight] using
      (((Bounded.const (chartWeight p) (m : k)).mul (h (false,true))).mul
        ((h (true,false)).pow p)))

theorem residual_value (r : Row S) (p : ℕ) :
    aeval r.coords (residual k p r.m) =
      (r.u : S) ^ p * r.w₁ + (r.m : S) * r.u₁ * r.w₀ ^ p := by
  simp [residual, Row.coords]


/-- The true exponent of U₀ left after factoring the residual. -/
def exponent (p : ℕ) (m ν : ℤ) (i j : ℕ) : ℤ :=
  p * ν + m * i + ((m - 1) * p) * j

/-- A sufficient pair of linear inequalities in the weight t = i + pj. -/
def Safe (p D : ℕ) (m ν : ℤ) (t : ℕ) : Prop :=
  0 ≤ p * ν + (m - 1) * t ∧ p * ν + (m + 1) * t ≤ D

theorem Safe.exponent_bounds {p D i j : ℕ} {m ν : ℤ}
    (h : Safe p D m ν (i + p * j)) :
    0 ≤ exponent p m ν i j ∧ (exponent p m ν i j).toNat + i + (p + p) * j ≤ D := by
  unfold Safe at h
  unfold exponent
  push_cast at h
  have h₀ : 0 ≤ (p : ℤ) * ν + m * i + ((m - 1) * p) * j := by
    linarith only [h.1, Int.natCast_nonneg i]
  refine ⟨h₀, ?_⟩
  apply Int.ofNat_le.mp
  push_cast
  rw [Int.toNat_of_nonneg h₀]
  linarith only [h.2]

/-- Candidate polynomial for the transformed monomial a X^i Z^j. -/
def transformed (p : ℕ) (m ν : ℤ) (a : k) (i j : ℕ) :
    MvPolynomial (Bool × Bool) k :=
  C a * X (false,false) ^ (exponent p m ν i j).toNat *
    X (true,false) ^ i * residual k p m ^ j

theorem transformed_bounded {p D i j : ℕ} {m ν : ℤ} (a : k)
    (h : Safe p D m ν (i + p * j)) :
    Bounded (chartWeight p) D (transformed p m ν a i j) := by
  have hv := Bounded.var (k := k) (chartWeight p)
  apply Bounded.mono _ h.exponent_bounds.2
  simpa [chartWeight, coordWeight, transformed] using
    ((((Bounded.const (chartWeight p) a).mul
      ((hv (false,false)).pow (exponent p m ν i j).toNat)).mul
      ((hv (true,false)).pow i)).mul ((residual_bounded p m).pow j))


private theorem unit_exponent {p i j : ℕ} (r : Row S)
    (h : 0 ≤ exponent p r.m r.ν i j) :
    (r.u : S) ^ (exponent p r.m r.ν i j).toNat =
      (↑(r.u ^ ((p : ℤ) * r.ν)) : S) * (↑(r.u ^ r.m) : S) ^ i *
        (↑(r.u ^ ((r.m - 1) * (p : ℤ))) : S) ^ j := by
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
    ← zpow_natCast, Int.toNat_of_nonneg h, ← zpow_natCast (r.u ^ r.m),
    ← zpow_natCast (r.u ^ ((r.m - 1) * (p : ℤ))), ← zpow_mul, ← zpow_mul,
    ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
  rfl

theorem transformed_value {p D i j : ℕ} (r : Row S) (a : k)
    (h : Safe p D r.m r.ν (i + p * j)) :
    aeval r.coords (transformed p r.m r.ν a i j) =
      (r.chart p).multiplier *
        (algebraMap k S a * (r.point p true ^ j * r.point p false ^ i)) := by
  simp only [transformed, map_mul, map_pow, aeval_C, aeval_X, residual_value,
    Row.coords, Row.chart, Row.point, unit_exponent r h.exponent_bounds.1, mul_pow]
  ring


/-- An explicit polynomial that clears all monomials simultaneously. -/
theorem cleared_of_safe {p D : ℕ} (r : Row S) (P : MvPolynomial Bool k)
    (hs : ∀ d ∈ P.support, Safe p D r.m r.ν (d false + p * d true)) :
    Cleared p D (r.point p) (r.chart p) P := by
  refine ⟨∑ d ∈ P.support, transformed p r.m r.ν (P.coeff d) (d false) (d true),
    Bounded.sum (fun d hd => transformed_bounded _ (hs d hd)), ?_⟩
  rw [map_sum, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Fintype.prod_bool]
  exact (transformed_value r _ (hs d hd)).symm

/-- In the translated row the point is x = τ₁(U^m w). Only the equality
of the two evaluations is needed, so the same argument works with any
translation satisfying the given support bounds. -/
theorem cleared_of_safe_after_translation {p D : ℕ} (r : Row S)
    (P Q : MvPolynomial Bool k) (x : Bool → S)
    (h : aeval x P = aeval (r.point p) Q)
    (hs : ∀ d ∈ Q.support, Safe p D r.m r.ν (d false + p * d true)) :
    Cleared p D x (r.chart p) P := by
  unfold Cleared
  rw [h]
  exact cleared_of_safe r Q hs


section Inequalities

variable {p B K R a t : ℕ}

/-- Row +. The margin survives a differentiations. -/
theorem safe_plus (hB : 1 ≤ B) (hK : 1 ≤ K) (hp : (K + 1) * B < p)
    (ha : a ≤ B) (hl : (B - 1) * p ≤ t + a) (hu : t ≤ B * p) :
    Safe p (4 * B * (K + 2) * p) K (-((B : ℤ) - 1) * K + B) t := by
  rw [Nat.sub_mul, one_mul] at hl
  have h₁ : (B : ℤ) * p ≤ t + B + (p : ℤ) := by
    exact_mod_cast (show B * p ≤ t + B + p by omega)
  have h₂ : ((K : ℤ) + 1) * B < p := by exact_mod_cast hp
  have h₃ : (t : ℤ) ≤ (B : ℤ) * p := by exact_mod_cast hu
  have hb : 1 ≤ (B : ℤ) := by exact_mod_cast hB
  have hk : 1 ≤ (K : ℤ) := by exact_mod_cast hK
  unfold Safe
  push_cast
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hk), h₂, hb]
  · have hq : (2 : ℤ) * B + K ≤ 4 * B * (K + 2) := by
      nlinarith only [hb, hk]
    linarith only [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (K : ℤ) + 1 by omega),
      mul_le_mul_of_nonneg_right hq (Int.natCast_nonneg p)]

/-- Row −, including the equality case on the upper edge of the strip. -/
theorem safe_minus (hK : 1 ≤ K) (hu : t ≤ B * p) :
    Safe p (4 * B * (K + 2) * p) (-(K : ℤ)) ((B : ℤ) * (K + 1)) t := by
  have hk : 1 ≤ (K : ℤ) := by exact_mod_cast hK
  have h₁ : (t : ℤ) ≤ (B : ℤ) * p := by exact_mod_cast hu
  unfold Safe
  push_cast
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (K : ℤ) + 1 by omega)]
  · have hq : (K : ℤ) + 1 ≤ 4 * (K + 2) := by omega
    have hmul := mul_le_mul_of_nonneg_right hq (Int.natCast_nonneg (B * p))
    push_cast at hmul
    linarith only [mul_nonneg (sub_nonneg.mpr hk) (Int.natCast_nonneg t), hmul]

/-- Row 1. The margin is p − a. -/
theorem safe_one (hp : (K + 1) * B < p) (ha : a ≤ B)
    (hl : (R + 1) * p ≤ t + a) (hu : t ≤ B * p) :
    Safe p (4 * B * (K + 2) * p) 2 (-(R : ℤ)) t := by
  have h₁ : ((R : ℤ) + 1) * p ≤ (t : ℤ) + a := by exact_mod_cast hl
  have h₂ : (a : ℤ) < p := by
    rw [Nat.add_mul, Nat.one_mul] at hp
    exact_mod_cast (show a < p by omega)
  have h₃ : (t : ℤ) ≤ (B : ℤ) * p := by exact_mod_cast hu
  unfold Safe
  push_cast
  constructor
  · linarith only [h₁, h₂]
  · have hq : (3 : ℤ) ≤ 4 * (K + 2) := by omega
    have hmul := mul_le_mul_of_nonneg_right hq (Int.natCast_nonneg (B * p))
    push_cast at hmul
    linarith only [h₃, hmul, mul_nonneg (Int.natCast_nonneg R) (Int.natCast_nonneg p)]

end Inequalities


/-- Substitution of a pair of polynomials of weights at most 1 and p
preserves the weight bound, even if the target has more variables. -/
theorem Bounded.substitute {w : σ → ℕ} {p D : ℕ}
    {P : MvPolynomial Bool k} (hP : Bounded (coordWeight p) D P)
    {f : Bool → MvPolynomial σ k} (hf : ∀ i, Bounded w (coordWeight p i) (f i)) :
    Bounded w D (aeval f P) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  apply Bounded.sum
  intro d hd
  rw [Fintype.prod_bool]
  have hb := hP d hd
  rw [weight_pair] at hb
  refine Bounded.mono
    ((Bounded.const w (P.coeff d)).mul
      (((hf true).pow (d true)).mul ((hf false).pow (d false)))) ?_
  simpa [coordWeight, Nat.add_comm] using hb

/-- In row zero, w is the original Witt point and U = 1. -/
def zeroChart (x : Bool → S) : Chart S where
  value := fun i => if i.1 then x i.2 else if i.2 then 0 else 1
  multiplier := 1

theorem cleared_zero {p D : ℕ} {P : MvPolynomial Bool k}
    (hP : Bounded (coordWeight p) D P) (x : Bool → S) :
    Cleared p D x (zeroChart x) P := by
  refine ⟨aeval (fun b => X (true,b)) P,
    hP.substitute (fun b => Bounded.var (chartWeight p) (true,b)), ?_⟩
  rw [MvPolynomial.comp_aeval_apply]
  simp [zeroChart]

end

end Schinzel.Witt

