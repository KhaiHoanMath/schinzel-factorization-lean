module

public import Schinzel.WittObstruction
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing

@[expose] public section

/-!
# Evaluation of the four charts in the Witt ring

The first two coefficients of an actual Witt point satisfy the coordinate
identities used in the pole calculation. To verify them even over rings
with zero divisors we first lift Witt vectors to a polynomial algebra
over the integers, where the ghost equation can be divided by p. We then
specialize to S. For negative powers the relevant observation is that
u₁/u₀^p is additive under multiplication of Witt units in characteristic p.

The theorem `no_witt_chain` combines this computation with the algebraic
obstruction. A lift of units through truncation then gives `no_witt_chain₂`
for vectors of length two as in §2.2. Producing such a chain from
number-field data is a separate arithmetic input.
-/

namespace Schinzel.Witt
noncomputable section

open MvPolynomial WittVector Schinzel.Auxiliary

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S]

lemma ghost_one (x : WittVector p S) :
    ghostComponent 1 x = x.coeff 0 ^ p + p * x.coeff 1 := by
  simp [ghostComponent_apply, wittPolynomial_eq_sum_C_mul_X_pow, Finset.sum_range_succ]

/-- A surjection from a characteristic-zero domain onto any coefficient ring. -/
private lemma lift_eval : Function.Surjective
    ((aeval (R := ℤ) (id : S → S)).toRingHom) := by
  exact fun s => ⟨X s, aeval_X _ _⟩

private lemma mul_second_aux [IsDomain S] [CharZero S] (x y : WittVector p S) :
    (x * y).coeff 1 =
      x.coeff 0 ^ p * y.coeff 1 + x.coeff 1 * y.coeff 0 ^ p +
        p * (x.coeff 1 * y.coeff 1) := by
  have h := map_mul (ghostComponent 1) x y
  simp only [ghost_one, mul_coeff_zero, mul_pow] at h
  apply mul_left_cancel₀ (show (p : S) ≠ 0 from Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  linear_combination h

lemma mul_second [CharP S p] (x y : WittVector p S) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + x.coeff 1 * y.coeff 0 ^ p := by
  obtain ⟨x, rfl⟩ := WittVector.map_surjective _ (lift_eval (S := S)) x
  obtain ⟨y, rfl⟩ := WittVector.map_surjective _ (lift_eval (S := S)) y
  rw [← map_mul, WittVector.map_coeff, mul_second_aux]
  simp only [WittVector.map_coeff, map_add, map_mul, map_pow, map_natCast,
    CharP.cast_eq_zero S p, zero_mul, add_zero]

/-- The second-coordinate carry on adding 1, with integral coefficients. -/
private def carry (p : ℕ) (x : S) : S :=
  -∑ i ∈ Finset.range (p-1), ((p.choose (i+1) / p : ℕ) : S) * x ^ (i+1)

private lemma carry_identity (x : S) :
    x^p + 1 - (x+1)^p = p * carry p x := by
  have hp : p.Prime := Fact.out
  rw [add_pow, Finset.sum_range_succ]
  simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one]
  rw [show Finset.range p = Finset.range (p - 1 + 1) by rw [Nat.sub_add_cancel hp.pos],
    Finset.sum_range_succ']
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  unfold carry
  rw [mul_neg, Finset.mul_sum, show ∀ y : S, x ^ p + 1 - (y + 1 + x^p) = -y by intro; ring]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' (hp.dvd_choose_self
    (by omega) (by have := Finset.mem_range.mp hi; omega)), mul_comm]

private lemma add_one_second_aux [IsDomain S] [CharZero S] (x : WittVector p S) :
    (x + 1).coeff 1 = x.coeff 1 + carry p (x.coeff 0) := by
  have h := map_add (ghostComponent 1) x 1
  rw [map_one, ghost_one, ghost_one, add_coeff_zero, WittVector.one_coeff_zero] at h
  apply mul_left_cancel₀ (show (p : S) ≠ 0 from Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  linear_combination h + carry_identity (p := p) (x.coeff 0)

private lemma add_one_second (x : WittVector p S) :
    (x + 1).coeff 1 = x.coeff 1 + carry p (x.coeff 0) := by
  obtain ⟨x, rfl⟩ := WittVector.map_surjective _ (lift_eval (S := S)) x
  rw [← map_one (WittVector.map (aeval (R := ℤ) (id : S → S)).toRingHom (p := p)),
    ← map_add, WittVector.map_coeff, add_one_second_aux]
  simp only [WittVector.map_coeff, carry, map_add, map_neg, map_sum, map_mul, map_pow, map_natCast]

/-- The length-two truncation written as a pair. -/
def coords (x : WittVector p S) : Bool → S
  | false => x.coeff 0
  | true => x.coeff 1

lemma add_one_coordinate (k : Type*) [Field k] [Algebra k S] (x : WittVector p S) :
    coords (x + 1) true =
      coords x true + aeval (coords x) (correction k p) := by
  simp [coords, add_one_second, carry, correction]

/-- The image of a Witt unit under the constant-coefficient homomorphism. -/
def base (u : (WittVector p S)ˣ) : Sˣ :=
  Units.map WittVector.constantCoeff.toMonoidHom u

lemma zpow_zero (u : (WittVector p S)ˣ) (m : ℤ) :
    (↑(u ^ m) : WittVector p S).coeff 0 = ↑(base u ^ m) := by
  rw [← WittVector.constantCoeff_apply, base, ← map_zpow]
  rfl

variable [CharP S p]

private def ratio (u : (WittVector p S)ˣ) : S :=
  (↑u : WittVector p S).coeff 1 * ↑((base u ^ p)⁻¹)

private lemma ratio_mul (u v : (WittVector p S)ˣ) :
    ratio (u*v) = ratio u + ratio v := by
  have hb : base (u * v) = base u * base v := map_mul _ _ _
  have hu : (↑u : WittVector p S).coeff 0 = ↑(base u) := rfl
  have hv : (↑v : WittVector p S).coeff 0 = ↑(base v) := rfl
  unfold ratio
  rw [Units.val_mul, mul_second, hb, hu, hv, mul_pow, mul_inv, Units.val_mul,
    ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val]
  linear_combination
    (↑v : WittVector p S).coeff 1 * (↑((base v ^ p)⁻¹) : S) * (Units.mul_inv (base u ^ p)) +
    (↑u : WittVector p S).coeff 1 * (↑((base u ^ p)⁻¹) : S) * (Units.mul_inv (base v ^ p))

private lemma ratio_zpow (u : (WittVector p S)ˣ) (m : ℤ) :
    ratio (u^m) = m * ratio u := by
  induction m using Int.induction_on with
  | zero =>
    simp [ratio]
  | succ n ih =>
    rw [zpow_add, zpow_one, ratio_mul, ih, Int.cast_add, Int.cast_one, add_mul, one_mul]
  | pred n ih =>
    have h := ratio_mul (u ^ (-(n:ℤ) - 1)) u
    rw [← zpow_add_one, sub_add_cancel, ih] at h
    rw [Int.cast_sub, Int.cast_one]
    linear_combination -h

/-- The second Witt coefficient of an arbitrary signed power of a unit. -/
lemma zpow_second (u : (WittVector p S)ˣ) (m : ℤ) :
    (↑(u ^ m) : WittVector p S).coeff 1 =
      (m : S) * ↑(base u ^ ((m - 1) * p)) * (↑u : WittVector p S).coeff 1 := by
  have h := congrArg (fun z : S => z * ↑(base (u ^ m) ^ p)) (ratio_zpow u m)
  have hb : base (u ^ m) = base u ^ m := map_zpow _ _ _
  simp only [ratio, mul_assoc, Units.inv_mul, mul_one, hb] at h
  rw [h, sub_mul, one_mul, zpow_sub, zpow_mul, zpow_natCast, zpow_natCast,
    Units.val_mul]
  ring

def row (u : (WittVector p S)ˣ) (w : WittVector p S) (m ν : ℤ) : Row S where
  u := base u
  u₁ := (↑u : WittVector p S).coeff 1
  w₀ := w.coeff 0
  w₁ := w.coeff 1
  m := m
  ν := ν

theorem point_row (u : (WittVector p S)ˣ) (w : WittVector p S) (m ν : ℤ) :
    (row u w m ν).point p = coords ((↑(u ^ m) : WittVector p S) * w) := by
  funext b
  cases b with
  | false => exact (show ↑(base u ^ m) * w.coeff 0 = (↑(u ^ m) * w).coeff 0 by
      rw [mul_coeff_zero, zpow_zero])
  | true =>
    rw [Row.point_second]
    simp only [row, coords, mul_second, zpow_second, zpow_zero, zpow_mul, zpow_natCast,
      Units.val_pow_eq_pow_val]

def factor (u : (WittVector p S)ˣ) (x : WittVector p S) (m : ℤ) : WittVector p S :=
  x * ↑(u ^ (-m))

lemma point_factor (u : (WittVector p S)ˣ) (x : WittVector p S) (m ν : ℤ) :
    (row u (factor u x m) m ν).point p = coords x := by
  rw [point_row, factor, mul_left_comm, ← Units.val_mul, ← zpow_add]
  simp

def rows (R : ℕ) (u : (WittVector p S)ˣ) (x : WittVector p S) : ChartData S where
  u := base u
  u₁ := (↑u : WittVector p S).coeff 1
  plus := coords (factor u x ((2 * R ^ 2 : ℕ) : ℤ))
  minus := coords (factor u x (-((2 * R ^ 2 : ℕ) : ℤ)))
  one := coords (factor u (x-1) 2)

/-- The four coordinate identities hold for every Witt point and unit. -/
theorem represents (k : Type*) [Field k] [Algebra k S] (R : ℕ)
    (u : (WittVector p S)ˣ) (x : WittVector p S) :
    (rows R u x).Represents R p k (coords x) := by
  have h : ((rows R u x).shifted R).point p = coords (x-1) :=
    point_factor u (x-1) 2 (-(R : ℤ))
  constructor
  · exact point_factor u x ((2 * R ^ 2 : ℕ) : ℤ) (((rows R u x).positive R).ν)
  · exact point_factor u x (-((2 * R ^ 2 : ℕ) : ℤ)) (((rows R u x).negative R).ν)
  · rw [h]
    have he := add_coeff_zero (x-1) 1
    rw [sub_add_cancel, WittVector.one_coeff_zero] at he
    exact he.symm
  · rw [h, ← add_one_coordinate, sub_add_cancel]

/-- A chart whose coordinates and multiplier are evaluated in the Witt ring. -/
def ofWitt (u w mult : WittVector p S) : Chart S where
  value i := if i.1 then coords w i.2 else coords u i.2
  multiplier := ghostComponent 1 mult

omit [CharP S p] in
theorem ofWitt_one (x : WittVector p S) :
    ofWitt 1 x 1 = zeroChart (coords x) := by
  unfold ofWitt zeroChart
  congr 1
  · funext ⟨b, i⟩
    cases b <;> cases i <;> simp [coords]
  · exact map_one _

theorem ofWitt_row (u : (WittVector p S)ˣ) (w : WittVector p S) (m ν : ℤ) :
    ofWitt ↑u w ↑(u ^ ν) = (row u w m ν).chart p := by
  unfold ofWitt Row.chart
  congr 1
  · funext ⟨b, i⟩
    cases b <;> cases i <;> rfl
  · simp only [row, ghost_one, CharP.cast_eq_zero S p, zero_mul, add_zero, zpow_zero,
      mul_comm (p : ℤ) ν, zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val]

/-- The four rows evaluated by addition, multiplication and integer powers in W(S). -/
def wittCharts (R : ℕ) (u : (WittVector p S)ˣ) (x : WittVector p S) (i : Fin 4) :
    Chart S :=
  let B : ℤ := (R ^ 2 : ℕ)
  let K : ℤ := (2 * R ^ 2 : ℕ)
  match i.val with
  | 0 => ofWitt 1 x 1
  | 1 => ofWitt ↑u (x * ↑(u ^ (-K))) ↑(u ^ (-(B-1)*K + B))
  | 2 => ofWitt ↑u (x * ↑(u ^ K)) ↑(u ^ (B*(K+1)))
  | _ => ofWitt ↑u ((x-1) * ↑(u ^ (-2 : ℤ))) ↑(u ^ (-(R:ℤ)))

theorem wittCharts_eq (R : ℕ) (u : (WittVector p S)ˣ) (x : WittVector p S) :
    wittCharts R u x = (rows R u x).charts R p (coords x) := by
  funext i
  fin_cases i
  · exact ofWitt_one x
  · exact ofWitt_row u _ ((2 * R ^ 2 : ℕ) : ℤ) ((rows R u x).positive R).ν
  · have h := ofWitt_row u (factor u x (-((2 * R ^ 2 : ℕ) : ℤ)))
      (-((2 * R ^ 2 : ℕ) : ℤ)) ((rows R u x).negative R).ν
    conv_lhs at h => rw [factor, neg_neg]
    exact h
  · exact ofWitt_row u _ 2 ((rows R u x).shifted R).ν

/-- The two transfer laws cannot hold at any point and unit of W(S)
with the four chart functions of §2.1. -/
theorem no_witt_chain (k Γ : Type*) [Field k] [LinearOrderedCommGroupWithZero Γ]
    [CharP k p] [Algebra k S] {R : ℕ} (hR : 4 ≤ R)
    (hp : (2 * R^2 + 1) * R^2 < p) (u : (WittVector p S)ˣ) (x : WittVector p S) :
    ¬ Nonempty (TwoSteps k Γ p (budget R p) (coords x) (wittCharts R u x)) := by
  rw [wittCharts_eq]
  exact no_two_step_chain hR Fact.out hp (represents k R u x)

section Truncated

local notation "W₂" => TruncatedWittVector p 2 S

/-- The two coordinates of a length-two Witt vector. -/
def coords₂ (x : W₂) : Bool → S
  | false => x.coeff 0
  | true => x.coeff 1

omit [CharP S p] in
lemma coords₂_truncate (x : WittVector p S) :
    coords₂ (truncate 2 x) = coords x := by
  funext i
  cases i
  · exact coeff_truncate x (0 : Fin 2)
  · exact coeff_truncate x (1 : Fin 2)

/-- Every unit of W₂(S) lifts to a unit of W(S). Lift the inverse as
a vector to see that the original lift has invertible constant term. -/
theorem truncate_units_surjective :
    Function.Surjective (Units.map ((truncate 2 : WittVector p S →+* W₂).toMonoidHom)) := by
  intro u
  obtain ⟨x, hx⟩ := truncate_surjective p 2 S (↑u : W₂)
  obtain ⟨y, hy⟩ := truncate_surjective p 2 S (↑u⁻¹ : W₂)
  have hxy : truncate 2 (x * y) = (1 : W₂) := by
    rw [map_mul, hx, hy, Units.mul_inv]
  have h0 : x.coeff 0 * y.coeff 0 = 1 := by
    have h := congrArg (fun z => coords₂ z false) hxy
    rw [← map_one (truncate 2 : WittVector p S →+* W₂), coords₂_truncate,
      coords₂_truncate] at h
    simpa only [coords, mul_coeff_zero, one_coeff_zero] using h
  let a : Sˣ := Units.mkOfMulEqOne _ _ h0
  exact ⟨WittVector.mkUnit (a := a) (A := x) rfl, Units.ext hx⟩

/-- A chart on the truncated Witt ring with the multiplier raised to
the p-th power in its constant coordinate. -/
def ofWitt₂ (u w mult : W₂) : Chart S where
  value i := if i.1 then coords₂ w i.2 else coords₂ u i.2
  multiplier := mult.coeff 0 ^ p

lemma ofWitt₂_truncate (u w mult : WittVector p S) :
    ofWitt₂ (truncate 2 u) (truncate 2 w) (truncate 2 mult) = ofWitt u w mult := by
  unfold ofWitt₂ ofWitt
  simp only [coords₂_truncate, coeff_truncate, ghost_one, CharP.cast_eq_zero S p,
    zero_mul, add_zero]
  rfl

/-- The functions prescribed by the chart table over W₂(S). -/
def wittCharts₂ (R : ℕ) (u : (W₂)ˣ) (x : W₂) (i : Fin 4) : Chart S :=
  let B : ℤ := (R ^ 2 : ℕ)
  let K : ℤ := (2 * R ^ 2 : ℕ)
  match i.val with
  | 0 => ofWitt₂ 1 x 1
  | 1 => ofWitt₂ ↑u (x * ↑(u ^ (-K))) ↑(u ^ (-(B-1)*K + B))
  | 2 => ofWitt₂ ↑u (x * ↑(u ^ K)) ↑(u ^ (B*(K+1)))
  | _ => ofWitt₂ ↑u ((x-1) * ↑(u ^ (-2 : ℤ))) ↑(u ^ (-(R:ℤ)))

lemma wittCharts₂_truncate (R : ℕ) (u : (WittVector p S)ˣ) (x : WittVector p S) :
    wittCharts₂ R (Units.map (truncate 2).toMonoidHom u) (truncate 2 x) = wittCharts R u x := by
  have hu (m : ℤ) : (↑((Units.map (truncate 2).toMonoidHom u) ^ m) : W₂) =
      truncate 2 (↑(u ^ m) : WittVector p S) := by
    rw [← map_zpow]
    rfl
  have h₀ : (↑(Units.map (truncate 2).toMonoidHom u) : W₂) =
      truncate 2 (↑u : WittVector p S) := rfl
  funext i
  fin_cases i <;> simp only [wittCharts₂, wittCharts] <;> rw [← ofWitt₂_truncate]
  · simp only [map_one]
  · simp only [map_mul, h₀, hu]
  · simp only [map_mul, h₀, hu]
  · simp only [map_mul, h₀, hu, map_sub, map_one]

/-- For the length-two Witt points of §2.2, the two transfer laws
with the stated chart families are incompatible. -/
theorem no_witt_chain₂ (k Γ : Type*) [Field k] [LinearOrderedCommGroupWithZero Γ]
    [CharP k p] [Algebra k S] {R : ℕ} (hR : 4 ≤ R)
    (hp : (2 * R^2 + 1) * R^2 < p) (u : (W₂)ˣ) (x : W₂) :
    ¬ Nonempty (TwoSteps k Γ p (budget R p) (coords₂ x) (wittCharts₂ R u x)) := by
  obtain ⟨u, rfl⟩ := truncate_units_surjective u
  obtain ⟨x, rfl⟩ := truncate_surjective p 2 S x
  rw [wittCharts₂_truncate, coords₂_truncate]
  exact no_witt_chain k Γ hR hp u x

end Truncated

end
end Schinzel.Witt
