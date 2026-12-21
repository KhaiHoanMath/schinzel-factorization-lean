module

public import Schinzel.WittAtlasData
public import Schinzel.WittCovering

/-!
# Four charts and the first transition of a vanishing chain

This is the application of Witt vanishing to the asymmetric estimate.
We prove integrality of the first Witt coordinate on the first successor
set, using the clearing rule just once. We then check the size bounds
and the local multiplier inequality, and derive the estimate under the
general affine-height criterion stated in `AffineVanishing`.
-/

@[expose] public section

namespace Schinzel.Witt.LineAtlas
noncomputable section
open MvPolynomial WittVanishing Real
open scoped NNReal

abbrev Vars := Bool ⊕ Unit

variable (A : Type) [CommRing A]

def upow (m : ℤ) : MvPolynomial Vars A := unitVarPow A true () true m

/-- The multiplier exponent in each of the four rows. -/
def exponent (R : ℕ) (i : Fin 4) : ℤ :=
  let B : ℤ := (R^2 : ℕ)
  let K : ℤ := (2*R^2 : ℕ)
  match i.val with
  | 0 => 0
  | 1 => -(B-1)*K + B
  | 2 => B*(K+1)
  | _ => -(R : ℤ)

def secondCoord (R : ℕ) (i : Fin 4) : MvPolynomial Vars A :=
  let x : MvPolynomial Vars A := X (.inl false)
  let K : ℤ := (2*R^2 : ℕ)
  match i.val with
  | 0 => x
  | 1 => x * upow A (-K)
  | 2 => x * upow A K
  | _ => (x-1) * upow A (-2)

def family (R : ℕ) : ChartFamily A Vars where
  ChartIndex := Fin 4
  CoordIndex := Bool
  coord i b := if b then secondCoord A R i else if i = 0 then 1 else X (.inl true)
  multiplier i := upow A (exponent R i)
  coordWeight := 0
  γ := 0

def atlas (R : ℕ) : Atlas A Bool Unit where
  J := Unit
  den _ := X true
  chartFamily _ := family A R

variable {A} {R p : ℕ}

theorem eval_upow {B : Type} [CommRing B] (φ : A →+* B) {z : Vars → B} (u : Bˣ)
    (hi : z (.inl true) = u) (hj : z (.inr ()) = u⁻¹.val) (m : ℤ) :
    eval₂ φ z (upow A m) = (u ^ m).val :=
  eval₂_unitVarPow true m φ u hi hj

variable [Fact p.Prime] {S : Type} [CommRing S] [Algebra 𝔽̄_[p] S]

/-- The chart in the ambient Witt ring, prior to taking the two coordinates. -/
def evaluated (R : ℕ) (φ : A →+* WittVector p S) (z : Vars → WittVector p S)
    (i : Fin 4) : Chart S :=
  ofWitt (eval₂ φ z ((family A R).coord i false))
    (eval₂ φ z ((family A R).coord i true))
    (eval₂ φ z ((family A R).multiplier i))

omit [Algebra 𝔽̄_[p] S] in
theorem evaluated_eq (R : ℕ) (φ : A →+* WittVector p S) (z : Vars → WittVector p S)
    (u : (WittVector p S)ˣ) (hi : z (.inl true) = u) (hj : z (.inr ()) = u⁻¹.val) :
    evaluated R φ z = wittCharts R u (z (.inl false)) := by
  funext i
  fin_cases i <;>
    simp [evaluated, family, secondCoord, exponent, wittCharts, eval_upow φ u hi hj, hi]

private def radius (r : ℝ) : ℝ≥0 := ⟨exp r, exp_nonneg r⟩

private theorem radius_pow (r : ℝ) (n : ℕ) :
    ((radius r ^ n : ℝ≥0) : ℝ) = exp (n * r) :=
  (NNReal.coe_pow (radius r) n).trans (exp_nat_mul r n).symm

private theorem valuation_size {v : Valuation S ℝ≥0} {r : ℝ} {w : WittVector p S}
    (h : v.WittSizeLE 𝔽̄_[p] 2 r w) (b : Bool) :
    v (coords w b) ≤ radius r ^ coordWeight p b := by
  apply NNReal.coe_le_coe.mp
  rw [radius_pow]
  cases b
  · simpa [coords, coordWeight, Valuation.mem_ball] using h 0 (by decide)
  · simpa [coords, coordWeight, Valuation.mem_ball, nsmul_eq_mul, exp_nat_mul] using h 1 (by decide)

/-- A polynomial in the two coordinates embeds weight-preservingly in
the full jet ring of the atlas. -/
private theorem degree_bound (z : Vars → WittVector p S)
    (P : MvPolynomial Bool 𝔽̄_[p]) (hP : Bounded (coordWeight p) (budget R p) P) :
    aeval (coords (z (.inl false))) P ∈ valuesDegreeLE 2 ((R^32)^2) z := by
  classical
  let j : Bool → WittJet.WittIndex Vars 2 :=
    fun b ↦ ⟨.inl false, if b then 1 else 0⟩
  have inj : Function.Injective j := by
    intro b c
    cases b <;> cases c <;> simp [j]
  refine ⟨rename j P, ?_, ?_⟩
  · apply (mem_restrictSupport_iff _).mpr
    rw [support_rename_of_injective inj]
    intro d hd
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
    let w := WittJet.coordWeight p 2 (1 : Vars → ℕ)
    change Finsupp.linearCombination ℕ w (Finsupp.mapDomain j e) ≤ (R^32)^2 * p ^ (2-1)
    rw [Finsupp.linearCombination_mapDomain, show w ∘ j = coordWeight p by
      funext b; cases b <;> simp [j, w, WittJet.coordWeight, coordWeight]]
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul, weight, budget,
      mul_comm] using hP e he
  · change aeval (fun i : WittJet.WittIndex Vars 2 ↦ (z i.1).coeff i.2) (rename j P) = _
    rw [aeval_rename]
    congr 2
    funext b
    cases b <;> rfl

private theorem clearing (σ : A →+* WittVector p 𝔽̄_[p]) (z : Vars → WittVector p S)
    (v : Valuation S ℝ≥0) (g : S) (h : ∀ i, (evaluated R (baseChange S σ) z i).test p
      (budget R p) v g) :
    (family A R).ClearsPoles 2 ((R^32)^2) σ z v g := by
  intro i α _ r hr hb
  have hb' (j : Bool) := hb j
  simp only [family, Pi.zero_apply, mul_zero, zero_add] at hb'
  have h₀ : 1 ≤ radius r := NNReal.coe_le_coe.mp (one_le_exp hr)
  have h₁ := h i (radius r) h₀ (by
    rintro ⟨b, j⟩
    cases b
    · exact valuation_size (hb' false) j
    · exact valuation_size (hb' true) j)
  apply Valuation.mem_ball.mpr
  refine (NNReal.coe_le_coe.mpr h₁).trans_eq ?_
  rw [radius_pow]
  simp only [family, mul_zero, zero_add, budget, Nat.cast_pow,
    Nat.cast_mul, show (2 : ℕ) - 1 = 1 by decide, pow_one]
  congr 1
  ring

/-- The full transfer theorem is used only through this integral-coordinate
criterion for the four-chart family. -/
theorem integral_first (hR : 4 ≤ R)
    (T : (atlas A R).VanishingChain 2 2 ((R^32)^2))
    (hp : (2 * R^2 + 1) * R^2 < T.p)
    (V : BoundedValuation 2 T.x) (hV : V ∈ T.T 1) :
    V.v ((T.x (.inl false)).coeff 0) ≤ 1 := by
  let x := T.x (.inl false)
  have hi : T.x (.inl true) * T.x (.inr ()) = 1 := by
    simpa [atlas] using T.isPoint ()
  let u : (WittVector T.p T.S)ˣ := ⟨_, _, hi, (mul_comm _ _).trans hi⟩
  obtain ⟨E, cleared⟩ := exists_certificate 𝔽̄_[T.p] hR Fact.out hp
  have hcoords : ∀ l, V.v (coords x l) ≤ radius V.bound ^ coordWeight T.p l :=
    valuation_size (V.le (.inl false))
  refine E.no_pole V.v rfl hcoords (fun i ↦ ?_)
  have hc (v : Valuation T.S ℝ≥0) :
      (family A R).ClearsPoles 2 ((R^32)^2) T.σ T.x v (aeval (coords x) (E.G i)) := by
    apply clearing
    rw [evaluated_eq R _ T.x u rfl rfl, wittCharts_eq]
    exact fun j ↦ (cleared T.S (coords x) (rows R u x) (represents _ _ _ _) i j).test v
  have decay := (T.cleared () 0 _ (degree_bound T.x (E.G i) (E.bounded i))
    (fun W _ ↦ hc W.v)).1 V hV
  apply NNReal.coe_le_coe.mp
  refine (Valuation.mem_ball.mp decay).trans_eq ?_
  rw [NNReal.coe_inv, radius_pow, ← exp_neg]
  simp only [budget, Nat.cast_pow, Nat.cast_mul,
    show (2 : ℕ) - 1 = 1 by decide, pow_one]
  congr 1
  ring

end
end Schinzel.Witt.LineAtlas

/-! ## Width and polynomial size -/

namespace Schinzel.Witt.LineAtlas
noncomputable section
open MvPolynomial WittVanishing Size

variable {A : Type} [CommRing A] {R : ℕ}

theorem room (A : Type) [CommRing A] (R : ℕ) :
    (atlas A R).width + 2 * Fintype.card (Fin 1) + 3 ≤ 32 := by
  change Fintype.card Unit + Fintype.card Bool + Fintype.card Unit + 2 +
    (∑ _ : Unit, Fintype.card (Fin 4) * (Fintype.card Bool + 2)) +
      2 * Fintype.card (Fin 1) + 3 ≤ 32
  simp

private theorem largeExponent (hR : 4 ≤ R) : 4 * R^4 ≤ R^32 := by
  calc
    _ ≤ R * R^4 := Nat.mul_le_mul_right _ hR
    _ = R^5 := by ring
    _ ≤ R^32 := Nat.pow_le_pow_right (by omega) (by decide)

private theorem exponent_bound (hR : 4 ≤ R) (i : Fin 4) :
    (exponent R i).natAbs ≤ R^32 := by
  have h1 : 1 ≤ R^2 := Nat.one_le_pow _ _ (by omega)
  have h2 : R^2 ≤ R^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have h3 : R ≤ R^4 := Nat.le_self_pow (by decide) _
  have h2i : (R : ℤ)^2 ≤ (R : ℤ)^4 := by exact_mod_cast h2
  have h3i : (R : ℤ) ≤ (R : ℤ)^4 := by exact_mod_cast h3
  have h1i : 1 ≤ (R : ℤ)^2 := by exact_mod_cast h1
  have h0i : 0 ≤ (R : ℤ) := by positivity
  apply le_trans _ (largeExponent hR)
  have h : |exponent R i| ≤ 4 * (R : ℤ)^4 := by
    apply abs_le.mpr
    constructor <;> fin_cases i <;> simp [exponent] <;>
      linarith only [h0i, h1i, h2i, h3i]
  rw [← Int.natCast_natAbs] at h
  exact_mod_cast h

private abbrev generators (C₀ : Set A) (ι : Type) :=
  MvPolynomial.C '' C₀ ∪ Set.range (MvPolynomial.X : ι → MvPolynomial ι A)

private theorem variable_sum {ι : Type} (C₀ : Set A) (j : ι) :
    IsSignedMonomialSum (generators C₀ ι) 1 1 (X j) :=
  .of_mem (Or.inr (Set.mem_range_self j))

private theorem power_sum (C₀ : Set A) (j : Vars) (d : ℕ) :
    IsSignedMonomialSum (generators C₀ Vars) 1 d (X j ^ d) := by
  induction d with
  | zero => simpa using (IsSignedMonomialSum.one (S := generators C₀ Vars) (d := 0))
  | succ d ih =>
    rw [pow_succ']
    exact .mul_left (Or.inr (Set.mem_range_self j)) ih

private theorem upow_sum (C₀ : Set A) (e : ℤ) :
    IsSignedMonomialSum (generators C₀ Vars) 1 e.natAbs (upow A e) := by
  have eq : e.toNat + (-e).toNat = e.natAbs := by omega
  rw [← eq]
  exact (power_sum C₀ (.inl true) _).mul (power_sum C₀ (.inr ()) _)

theorem X_small {ι : Type} (C₀ : Set A) (hR : 4 ≤ R) (j : ι) :
    X j ∈ smallPolysOver (R^32) C₀ ι :=
  (variable_sum C₀ j).mono (Nat.one_le_pow _ _ (by decide)) (Nat.one_le_pow _ _ (by omega))

theorem size (C₀ : Set A) (hR : 4 ≤ R) :
    (atlas A R).SizeLE (R^32) C₀ := by
  have h4 := largeExponent hR
  have h1 : 1 ≤ R^2 := Nat.one_le_pow _ _ (by omega)
  have h2 : R^2 ≤ R^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have ht : 2 ≤ 2 ^ (R^32) := Nat.le_self_pow (by omega) _
  have hs := variable_sum C₀ (Sum.inl false : Vars)
  have hm := hs.sub (IsSignedMonomialSum.one (S := generators C₀ Vars) (d := 1))
  constructor
  · exact fun _ ↦ X_small C₀ hR true
  · intro _ i b
    change Fin 4 at i
    change Bool at b
    change (family A R).coord i b ∈ _
    cases b
    · change (if i = 0 then 1 else (X (.inl true) : MvPolynomial Vars A)) ∈ _
      split
      · exact IsSignedMonomialSum.one.mono (by omega) le_rfl
      · exact X_small C₀ hR _
    · change secondCoord A R i ∈ _
      change IsSignedMonomialSum (generators C₀ Vars) _ _ _
      fin_cases i
      · exact hs.mono (by omega) (by omega)
      · exact (hs.mul (upow_sum C₀ (-((2 * R^2 : ℕ) : ℤ)))).mono (by omega) (by omega)
      · exact (hs.mul (upow_sum C₀ ((2 * R^2 : ℕ) : ℤ))).mono (by omega) (by omega)
      · exact (hm.mul (upow_sum C₀ (-2))).mono (by omega) (by omega)
  · intro _ i
    exact (upow_sum C₀ (exponent R i)).mono (by omega) (exponent_bound hR i)

end
end Schinzel.Witt.LineAtlas

/-! ## Chart selection at all places -/

namespace Schinzel.Witt.LineAtlas
noncomputable section
open MvPolynomial NumberField Real ArithmeticPlaces

variable {K : Type} [Field K] [NumberField K]

def point (x : K) (u : Kˣ) : Vars → K
  | .inl false => x
  | .inl true => u
  | .inr _ => u⁻¹.val

omit [NumberField K] in
theorem aeval_upow (x : K) (u : Kˣ) (e : ℤ) :
    aeval (point x u) (upow (𝓞 K) e) = (u ^ e).val :=
  eval_upow (algebraMap (𝓞 K) K) u rfl rfl e

omit [NumberField K] in
private theorem log_upow (v : AbsoluteValue K ℝ) (u : Kˣ) (e : ℤ) :
    log (v ((u ^ e).val)) = e * log (v u.val) := by
  obtain ⟨m, rfl | rfl⟩ := e.eq_nat_or_neg <;>
    simp [← inv_pow, log_inv, log_pow, Units.val_pow_eq_pow_val]

omit [NumberField K] in
private theorem local_coord_le (v : AbsoluteValue K ℝ) {x : K} (hx : x ≠ 0)
    (u : Kˣ) {e : ℤ} (hle : log (v x) + e * log (v u.val) ≤ 0) :
    v (x * (u ^ e).val) ≤ 1 := by
  have hu := (u ^ e).ne_zero
  rw [← log_le_log_iff (v.pos (mul_ne_zero hx hu)) zero_lt_one, log_one, map_mul,
    log_mul (v.ne_zero hx) (v.ne_zero hu), log_upow]
  exact hle

set_option maxHeartbeats 600000 in
omit [NumberField K] in
/-- The integer exponents used in the atlas reproduce the signed row costs
for every absolute value, with no completeness or normalization assumption. -/
theorem row_choice {x : K} (hx : x ≠ 0) (hy : x - 1 ≠ 0)
    (v : AbsoluteValue K ℝ) (u : Kˣ) (R : ℕ) {c : ℝ}
    (ha : Admits R (-log (v x)) (max (-log (v (x-1))) 0) (-log (v u.val)) c) :
    ∃ i : Fin 4, (∀ b : Bool, v (aeval (point x u) ((family (𝓞 K) R).coord i b)) ≤ 1) ∧
      log (v (aeval (point x u) ((family (𝓞 K) R).multiplier i))) = -c := by
  have hu (hs : 0 ≤ -log (v u.val)) : v u.val ≤ 1 := by
    rw [← log_le_log_iff (v.pos u.ne_zero) zero_lt_one, log_one]
    linarith
  have mult (j : Fin 4) : log (v (aeval (point x u) ((family (𝓞 K) R).multiplier j))) =
      exponent R j * log (v u.val) := by
    change log (v (aeval _ (upow (𝓞 K) _))) = _
    rw [aeval_upow, log_upow]
  cases ha with
  | zero hl =>
    refine ⟨0, ?_, ?_⟩
    · have h : v x ≤ 1 := by
        rw [← log_le_log_iff (v.pos hx) zero_lt_one, log_one]
        linarith
      intro b
      cases b <;> simp [family, secondCoord, point, h]
    · rw [mult]; simp [exponent]
  | pos hs hw =>
    refine ⟨1, ?_, ?_⟩
    · intro b
      cases b
      · simpa [family, point] using hu hs
      · have h := local_coord_le v hx u (e := -(2 * (R : ℤ)^2)) (by push_cast; linarith)
        simpa [family, secondCoord, aeval_upow, point] using h
    · rw [mult]; simp [exponent, posCost]
  | neg hs hw =>
    refine ⟨2, ?_, ?_⟩
    · intro b
      cases b
      · simpa [family, point] using hu hs
      · have h := local_coord_le v hx u (e := 2 * (R : ℤ)^2) (by push_cast; linarith)
        simpa [family, secondCoord, aeval_upow, point] using h
    · rw [mult]; simp [exponent, negCost]
  | near hs hw =>
    have h : 2 * -log (v u.val) ≤ -log (v (x-1)) :=
      (le_max_iff.mp hw).resolve_right (by linarith)
    refine ⟨3, ?_, ?_⟩
    · intro b
      cases b
      · simpa [family, point] using hu hs.le
      · simpa [family, secondCoord, aeval_upow, point] using
          local_coord_le v hy u (e := -2) (by push_cast; linarith)
    · rw [mult]; simp [exponent]

private def atPlace (S : Finset (FinitePlace K)) : Index S → NumberField.Place K
  | .inl v => .infinite v
  | .inr v => .finite v.val.maximalIdeal

private theorem atPlace_injective (S : Finset (FinitePlace K)) :
    Function.Injective (atPlace S) := by
  intro a b
  cases a <;> cases b <;> simp only [atPlace, reduceCtorEq, NumberField.Place.infinite.injEq,
    NumberField.Place.finite.injEq, Sum.inl.injEq, Sum.inr.injEq] <;> try tauto
  exact fun h ↦ Subtype.ext (FinitePlace.maximalIdeal_injective h)

private def localAbs (S : Finset (FinitePlace K)) : Index S → AbsoluteValue K ℝ
  | .inl v => v.val
  | .inr v => v.val.val

private theorem norm_of_small (S : Finset (FinitePlace K)) (i : Index S) (z : K)
    (hz : localAbs S i z ≤ 1) : (atPlace S i).norm z ≤ 1 := by
  cases i with
  | inl v => exact pow_le_one₀ (apply_nonneg v z) hz
  | inr v =>
    change FinitePlace.mk v.val.maximalIdeal z ≤ 1
    rw [FinitePlace.mk_maximalIdeal]
    exact hz

/-- Outside the finite support of the original point, the chart with
multiplier 1 is always admissible, even when the auxiliary unit is not
integral at that place. -/
private theorem exterior (S : Finset (FinitePlace K)) {x : K} (hs : Supports S x)
    (w : NumberField.Place K) (hw : ¬∃ i, atPlace S i = w) : w.norm x = 1 := by
  cases w with
  | infinite v => exact (hw ⟨.inl v, rfl⟩).elim
  | finite v =>
    by_contra ne
    have hv : FinitePlace.mk v ∈ S := hs ne
    exact hw ⟨.inr ⟨_, hv⟩, congrArg NumberField.Place.finite (FinitePlace.maximalIdeal_mk v)⟩

/-- The two normalizations of a local absolute value agree after the
multiplicity at infinity has been included. -/
private theorem mean_norm (S : Finset (FinitePlace K)) (z : NumberField.Place K → K)
    (hz : ∀ w, (¬∃ i, atPlace S i = w) → w.norm (z w) = 1) :
    (∑ᶠ w : NumberField.Place K, log (w.norm (z w))) / degree K =
      mean (ArithmeticPlaces.weight S) (fun i ↦ log (localAbs S i (z (atPlace S i)))) := by
  classical
  have supp : Function.support (fun w : NumberField.Place K ↦ log (w.norm (z w))) ⊆
      (Finset.univ.image (atPlace S) : Set (NumberField.Place K)) := by
    intro w hw
    by_contra he
    have h : ¬∃ i, atPlace S i = w := by simpa using he
    exact hw (by simp [hz w h])
  rw [finsum_eq_sum_of_support_subset _ supp, Finset.sum_image (atPlace_injective S).injOn,
    Fintype.sum_sum_type, mean_eq]
  simp only [atPlace, NumberField.Place.norm, localAbs, FinitePlace.mk_maximalIdeal, log_pow]
  rfl

/-- Each admissible vector of signed costs gives a choice of charts at
all places. Its negative mean is the exact logarithmic multiplier gain. -/
theorem chart_selection {x : K} (hx : x ≠ 0) (hy : x-1 ≠ 0) (u : Kˣ) (R : ℕ)
    (cost : Index (ArithmeticPlaces.support hx hy) → ℝ)
    (ha : ∀ i, Admits R ((canonical hx hy).v i).L ((canonical hx hy).v i).J
      (localLog (ArithmeticPlaces.support hx hy) u.val i) (cost i)) :
    ∃ f : NumberField.Place K → Fin 4,
      (∀ (w : NumberField.Place K) b, w.norm (aeval (point x u) ((family (𝓞 K) R).coord (f w) b)) ≤ 1) ∧
      (∀ w, aeval (point x u) ((family (𝓞 K) R).multiplier (f w)) ≠ 0) ∧
      (∑ᶠ w : NumberField.Place K, log (w.norm (aeval (point x u) ((family (𝓞 K) R).multiplier (f w))))) /
        degree K = -mean (canonical hx hy).w cost := by
  classical
  let S := ArithmeticPlaces.support hx hy
  have hs : Supports S x := fun _ hv ↦ (Set.Finite.mem_toFinset _).mpr (.inl hv)
  have hn (i : Index S) : Admits R (-log (localAbs S i x)) (max (-log (localAbs S i (x-1))) 0)
      (-log (localAbs S i u.val)) (cost i) := by
    have h := ha i
    change Admits _ (ArithmeticPlaces.row S hx hy i).L (max (ArithmeticPlaces.row S hx hy i).M 0) (localLog S u.val i) _ at h
    rw [row_L, row_M] at h
    cases i <;> exact h
  choose b hb using fun i ↦ row_choice hx hy (localAbs S i) u R (hn i)
  let f := Function.extend (atPlace S) b (fun _ ↦ 0)
  have hf (i) : f (atPlace S i) = b i := (atPlace_injective S).extend_apply _ _ _
  have hz (w) (hw : ¬∃ i, atPlace S i = w) : f w = 0 := Function.extend_apply' _ _ w hw
  refine ⟨f, ?_, ?_, ?_⟩
  · intro w j
    by_cases hw : ∃ i, atPlace S i = w
    · obtain ⟨i, rfl⟩ := hw
      rw [hf]
      exact norm_of_small _ _ _ ((hb i).1 j)
    · rw [hz w hw]
      have he := exterior S hs w hw
      have h1 : w.norm 1 = 1 := by cases w <;> simp [NumberField.Place.norm]
      change Bool at j
      cases j <;> simp [family, secondCoord, point, he, h1]
  · intro w
    change aeval _ (upow (𝓞 K) _) ≠ 0
    rw [aeval_upow]
    exact Units.ne_zero _
  · let z (w) := aeval (point x u) ((family (𝓞 K) R).multiplier (f w))
    have hout (w) (hw : ¬∃ i, atPlace S i = w) : w.norm (z w) = 1 := by
      have h1 : w.norm 1 = 1 := by cases w <;> simp [NumberField.Place.norm]
      simp [z, hz w hw, family, aeval_upow, exponent, h1]
    rw [mean_norm S z hout]
    have hfun : (fun i ↦ log (localAbs S i (z (atPlace S i)))) = fun i ↦ -cost i := by
      funext i
      unfold z
      rw [hf]
      exact (hb i).2
    rw [hfun]
    simp only [mean, mul_neg, Finset.sum_neg_distrib]
    rfl

end
end Schinzel.Witt.LineAtlas

/-! ## Application of the affine-height criterion -/

namespace Schinzel.Witt.LineAtlas
noncomputable section
open MvPolynomial NumberField Real ArithmeticPlaces WittVanishing Size

/-- The affine-height theorem for one polynomial in depth two and two
rounds. All weights and the coefficient height parameter are zero. In
the product-formula normalization the local degrees occur inside the
logarithm. No auxiliary constants are needed in the size bounds. -/
def AffineVanishing (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ {ι δ : Type} [Fintype ι] [Fintype δ] (A : Atlas (𝓞 K) ι δ)
    (z : ι ⊕ δ → K) (μ : MvPolynomial (ι ⊕ δ) (𝓞 K)) (R : ℕ) (H : ℝ),
    4 ≤ R →
    (R : ℝ)^(32^18 : ℕ) * ((1+log (degree K))^(32^18 : ℕ) + logRootDiscr K) ≤ H →
    A.width + 2 * Fintype.card (Fin 1) + 3 ≤ 32 →
    (∀ C₀, A.SizeLE (R^32) C₀) →
    (∀ C₀, μ ∈ smallPolysOver (R^32) C₀ _) →
    A.IsPoint (algebraMap (𝓞 K) K) z →
    (∀ l, height (z (.inl l)) ≤ H) →
    (∀ j i, (A.chartFamily j).coordWeight i = 0) →
    (∀ j, (A.chartFamily j).γ = 0) →
    (∀ j, let F := A.chartFamily j
      ∃ f : NumberField.Place K → F.ChartIndex,
        (∀ (w : NumberField.Place K) b, w.norm (aeval z (F.coord (f w) b)) ≤ 1) ∧
        (∀ w, aeval z (F.multiplier (f w)) ≠ 0) ∧
        H / ((R : ℝ)^32)^2 ≤
          (∑ᶠ w : NumberField.Place K, log (w.norm (aeval z (F.multiplier (f w))))) / degree K) →
    ∀ N : ℕ,
      (∀ T : A.VanishingChain 2 2 ((R^32)^2), N < T.p →
        ∀ V ∈ T.T 1, V.v ((T.value μ).coeff 0) ≤ 1) →
      height (aeval z μ) < H / ((R : ℝ)^32)^2

variable {K : Type} [Field K] [NumberField K]

/-- The affine-height criterion gives the transfer premise in the
number-field approximation theorem. -/
theorem vanishing_of_affine (h : AffineVanishing K)
    {x : K} (hx : x ≠ 0) (hy : x-1 ≠ 0) {R : ℕ} (hr : 4 ≤ R) (u : Kˣ) :
    (canonical hx hy).Vanishing R
      ((R : ℝ)^(32^18 : ℕ)*((1+log (degree K))^(32^18 : ℕ)+logRootDiscr K))
      (height (u : K)) (localLog (ArithmeticPlaces.support hx hy) (u : K)) := by
  intro cost hc H hb he hu hl hq _
  have heq : (canonical hx hy).h = height x := by unfold canonical; apply places_h
  rw [heq] at he hl
  exfalso
  apply (not_lt_of_ge hl)
  let μ : MvPolynomial Vars (𝓞 K) := X (.inl false)
  have hμ : aeval (point x u) μ = x := by simp [μ, point]
  rw [← hμ]
  refine h (atlas (𝓞 K) R) (point x u) μ R H hr hb (room _ _) (fun C₀ ↦ size C₀ hr)
    (fun C₀ ↦ X_small C₀ hr _) ?_ ?_ (fun _ _ ↦ rfl) (fun _ ↦ rfl) ?_
    ((2 * R^2 + 1) * R^2) ?_
  · intro j
    simp [atlas, point]
  · intro l
    cases l
    · exact he
    · exact hu
  · intro _
    obtain ⟨f, hf, hn, hsum⟩ := chart_selection hx hy u R cost hc
    exact ⟨f, hf, hn, hq.trans_eq hsum.symm⟩
  · intro T hp V hV
    simpa only [μ, Atlas.VanishingChain.value, eval₂_X] using integral_first hr T hp V hV

/-- The asymmetric bound, conditional only on the affine-height form of
Witt vanishing. All archimedean and finite-place estimates are internal. -/
theorem asymmetric_of_affine (h : AffineVanishing K)
    {x : K} (hx : x ≠ 0) (hy : x-1 ≠ 0) {R : ℕ} (hr : 4 ≤ R) :
    (canonical hx hy).E ≤ (40+18*(6*(16+denominatorConstant))) *
      (height x/R + (R : ℝ)^3*(canonical hx hy).ρ +
        (R : ℝ)^(32^18 : ℕ)*((1+log (degree K))^(32^18 : ℕ)+logRootDiscr K)) :=
  asymmetric_of_vanishing hx hy hr (vanishing_of_affine h hx hy hr)

end
end Schinzel.Witt.LineAtlas
