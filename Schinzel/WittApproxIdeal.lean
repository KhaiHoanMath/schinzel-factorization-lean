module

public import Schinzel.WittArithmetic
public import Mathlib.NumberTheory.Height.NumberField

@[expose] public section

/-!
# Approximation at the places of a number field

We normalize a finite place by |π| = 1/N𝔭 and give it weight 1/[K:ℚ].
In particular, the step in the logarithmic valuation is log N𝔭.
Prescribing the valuation at 𝔭 requires a congruence modulo one power
more than the required order. The norm of the resulting modulus accounts
for precisely the finite-place contribution to the approximation bound.
-/

namespace Schinzel.Witt
noncomputable section
open NumberField IsDedekindDomain
variable {K : Type*} [Field K] [NumberField K]

def primeIdeal (v : FinitePlace K) : Ideal (𝓞 K) := v.maximalIdeal.asIdeal

def primeStep (v : FinitePlace K) : ℝ := Real.log (Ideal.absNorm (primeIdeal v))

def primeOrder (v : FinitePlace K) (x : K) : ℤ :=
  -(v.maximalIdeal.valuation K x).log

theorem primeStep_pos (v : FinitePlace K) : 0 < primeStep v := by
  exact Real.log_pos (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)

theorem primeOrder_log (v : FinitePlace K) {x : K} (hx : x ≠ 0) :
    -Real.log (v x) = (primeOrder v x : ℝ) * primeStep v := by
  rw [← FinitePlace.norm_embedding_eq v x, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ ((v.maximalIdeal.valuation K).ne_zero_iff.mpr hx),
    NNReal.coe_zpow, NNReal.coe_natCast, Real.log_zpow]
  simp [primeOrder, primeStep, primeIdeal]

theorem primeIdeal_injective : Function.Injective (primeIdeal (K := K)) :=
  IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.comp FinitePlace.maximalIdeal_injective

theorem valuation_of_exact_order (v : FinitePlace K) {z : 𝓞 K} {e : ℕ}
    (h₁ : z ∈ primeIdeal v ^ e) (h₂ : z ∉ primeIdeal v ^ (e+1)) :
    v.maximalIdeal.valuation K (z : K) = WithZero.exp (-(e : ℤ)) := by
  rw [RingOfIntegers.coe_eq_algebraMap, v.maximalIdeal.valuation_of_algebraMap]
  refine le_antisymm ((v.maximalIdeal.intValuation_le_pow_iff_mem z e).mpr h₁) ?_
  rw [v.maximalIdeal.exp_le_intValuation_iff_emultiplicity_le, ← ENat.lt_natCast_add_one_iff,
    ← Nat.cast_succ, emultiplicity_lt_iff_not_dvd, Ideal.dvd_span_singleton]
  exact h₂

theorem primeOrder_div_nat (v : FinitePlace K) {z : 𝓞 K} {e b : ℕ}
    (hb : (b : 𝓞 K) ∉ primeIdeal v) (h₁ : z ∈ primeIdeal v ^ e)
    (h₂ : z ∉ primeIdeal v ^ (e+1)) :
    primeOrder v ((z : K)/b) = e := by
  have h : v.maximalIdeal.valuation K (b : K) = 1 := by
    simpa only [map_natCast] using (v.maximalIdeal.valuation_eq_one_iff_notMem (K := K)).mpr hb
  rw [primeOrder, map_div₀, valuation_of_exact_order v h₁ h₂, h, div_one, WithZero.log_exp, neg_neg]

theorem primeLog_div_nat (v : FinitePlace K) {z : 𝓞 K} {e b : ℕ}
    (hb : (b : 𝓞 K) ∉ primeIdeal v) (h₁ : z ∈ primeIdeal v ^ e)
    (h₂ : z ∉ primeIdeal v ^ (e+1)) :
    -Real.log (v ((z : K)/b)) = (e : ℝ) * primeStep v := by
  have hz : z ≠ 0 := by rintro rfl; exact h₂ (Ideal.zero_mem _)
  have hb' : b ≠ 0 := by rintro rfl; simp at hb
  rw [primeOrder_log v (div_ne_zero (by exact_mod_cast hz) (by exact_mod_cast hb')),
    primeOrder_div_nat v hb h₁ h₂, Int.cast_natCast]

def orderModulus (S : Finset (FinitePlace K)) (e : ↥S → ℕ) : Ideal (𝓞 K) :=
  ∏ v : ↥S, (primeIdeal v.val) ^ (e v + 1)

theorem log_orderModulus (S : Finset (FinitePlace K)) (e : ↥S → ℕ) :
    Real.log (Ideal.absNorm (orderModulus S e)) =
      ∑ v : ↥S, ((e v : ℝ) + 1) * primeStep v.val := by
  have ht (v : ↥S) : Ideal.absNorm (primeIdeal v.val) ≠ 0 :=
    (Nat.lt_trans Nat.zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm
      v.val.maximalIdeal)).ne'
  rw [orderModulus, map_prod, Nat.cast_prod, Real.log_prod]
  · apply Finset.sum_congr rfl
    intro i _
    rw [map_pow, Nat.cast_pow, Real.log_pow, Nat.cast_succ, primeStep]
  · intro v _
    rw [map_pow, Nat.cast_pow]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (ht v))

/-- Exact prescribed orders for a single nonzero algebraic integer, with
no restriction at any other finite place. The family may be empty. -/
theorem exists_integer_exact_orders (S : Finset (FinitePlace K)) (e : ↥S → ℕ) :
    ∃ a : 𝓞 K, a ≠ 0 ∧ ∀ v : ↥S, primeOrder v.val (a : K) = e v := by
  classical
  by_cases hs : Nonempty ↥S
  · obtain ⟨a, ha⟩ := exact_order_coset (fun v : ↥S => primeIdeal v.val) e
      (primeIdeal_injective.comp Subtype.val_injective) (fun v => v.val.maximalIdeal.ne_bot)
      (fun v => v.val.maximalIdeal.isMaximal)
    have ha' := ha a (by simp)
    refine ⟨a, ?_, fun v => ?_⟩
    · obtain ⟨v⟩ := hs
      exact fun he => (ha' v).2 (he.symm ▸ Ideal.zero_mem _)
    · rw [primeOrder, valuation_of_exact_order v.val (ha' v).1 (ha' v).2,
        WithZero.log_exp, neg_neg]
  · exact ⟨1, one_ne_zero, fun v => (hs ⟨v⟩).elim⟩

/-- A congruence class of numerators and a common denominator.
The logarithmic equalities hold for every representative of the class. -/
theorem exists_fraction_coset (S : Finset (FinitePlace K)) (e : ↥S → ℕ)
    {t : ℝ} (ht : 1 ≤ t) :
    ∃ (a : 𝓞 K) (p b : ℕ), p.Prime ∧
      (p : ℝ) ≤ denominatorConstant * (1 + Real.log (Ideal.absNorm (orderModulus S e))) ∧
      t ≤ b ∧ (b : ℝ) ≤ t*p ∧ ∀ z : 𝓞 K, z-a ∈ orderModulus S e → ∀ v : ↥S,
        -Real.log (v.val ((z : K)/b)) = (e v : ℝ) * primeStep v.val := by
  obtain ⟨a, p, b, hp, hp', hb, hb', h⟩ := finite_approximation
    (fun v : ↥S => primeIdeal v.val) e (primeIdeal_injective.comp Subtype.val_injective)
    (fun v => v.val.maximalIdeal.ne_bot) (fun v => v.val.maximalIdeal.isMaximal) t ht
  refine ⟨a, p, b, hp, hp', hb, hb', fun z hz v => ?_⟩
  obtain ⟨hd, he, he'⟩ := h z hz v
  exact primeLog_div_nat v.val hd he he'

namespace ArithmeticPlaces

/-- The two inequalities defining a nonarchimedean row. -/
theorem order_shift (v : FinitePlace K) {x : K} (hx : x ≠ 0) (hy : x-1 ≠ 0) :
    min (primeOrder v x) 0 ≤ primeOrder v (x-1) ∧
    (primeOrder v x ≠ 0 → primeOrder v (x-1) ≤ 0) := by
  have h := v.add_le x (-1)
  rw [map_neg_eq_map, map_one, ← sub_eq_add_neg] at h
  have hl := Real.log_le_log (v.pos_iff.mpr hy) h
  have hσ := primeStep_pos v
  have hm := primeOrder_log v hx
  have hn := primeOrder_log v hy
  constructor
  · rcases le_total (v x) 1 with h'|h'
    · rw [max_eq_right h', Real.log_one] at hl
      apply (min_le_right _ _).trans
      have : (0:ℝ) ≤ primeOrder v (x-1) := nonneg_of_mul_nonneg_left (by linarith) hσ
      exact_mod_cast this
    · rw [max_eq_left h'] at hl
      apply (min_le_left _ _).trans
      have : (primeOrder v x : ℝ) ≤ primeOrder v (x-1) :=
        (mul_le_mul_iff_left₀ hσ).mp (by linarith)
      exact_mod_cast this
  · intro hne
    have hvx : v x ≠ v (-1) := by
      rw [map_neg_eq_map, map_one]
      intro he
      rw [he, Real.log_one, neg_zero] at hm
      exact hne (by exact_mod_cast (mul_eq_zero.mp hm.symm).resolve_right hσ.ne')
    have he := IsNonarchimedean.add_eq_max_of_ne (map_neg_eq_map v) v.add_le hvx
    rw [map_neg_eq_map, map_one, ← sub_eq_add_neg] at he
    have hl' := Real.log_nonneg (show 1 ≤ v (x-1) by rw [he]; exact le_max_right _ _)
    have : (primeOrder v (x-1) : ℝ) ≤ 0 := nonpos_of_mul_nonpos_left (by linarith) hσ
    exact_mod_cast this

def finite (v : FinitePlace K) {x : K} (hx : x ≠ 0) (hy : x-1 ≠ 0) : Place :=
  .finite (primeStep v) (primeOrder v x) (primeOrder v (x-1)) (primeStep_pos v)
    (order_shift v hx hy).1 (order_shift v hx hy).2

def infinite (v : InfinitePlace K) {x : K} (hx : x ≠ 0) (hy : x-1 ≠ 0) : Place :=
  .infinite (v x) (v (x-1)) (v.pos_iff.mpr hx) (v.pos_iff.mpr hy)
    (by simpa using! map_sub_le_add v.val x (x-1))
    (by simpa using! map_sub_le_add v.val x 1)

/-- The absolute degree is the normalization in all place averages. -/
def degree (K : Type*) [Field K] [NumberField K] : ℝ := Module.finrank ℚ K

theorem degree_pos : 0 < degree K := by
  unfold degree
  exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ K)

theorem one_le_degree : 1 ≤ degree K := by
  unfold degree
  exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ K)

abbrev Index (S : Finset (FinitePlace K)) := InfinitePlace K ⊕ ↥S

def weight (S : Finset (FinitePlace K)) : Index S → ℝ
  | .inl v => v.mult / degree K
  | .inr _ => 1 / degree K

def localLog (S : Finset (FinitePlace K)) (x : K) : Index S → ℝ
  | .inl v => -Real.log (v x)
  | .inr v => -Real.log (v.val x)

theorem mean_eq (S : Finset (FinitePlace K)) (f : Index S → ℝ) :
    mean (weight S) f = ((∑ v : InfinitePlace K, v.mult * f (.inl v)) +
      ∑ v : ↥S, f (.inr v)) / degree K := by
  rw [mean, Fintype.sum_sum_type]
  simp only [weight, div_mul_eq_mul_div, one_mul, ← Finset.sum_div, add_div]

def Supports (S : Finset (FinitePlace K)) (x : K) :=
  Function.mulSupport (fun v : FinitePlace K => v x) ⊆ (S : Set (FinitePlace K))

theorem logarithmic_product_formula {S : Finset (FinitePlace K)} {x : K}
    (hx : x ≠ 0) (hs : Supports S x) : mean (weight S) (localLog S x) = 0 := by
  have hp := NumberField.prod_abs_eq_one hx
  rw [finprod_eq_prod_of_mulSupport_subset _ hs] at hp
  have h := congrArg Real.log hp
  have hi (v : InfinitePlace K) (_ : v ∈ Finset.univ) : 0 < v x ^ v.mult :=
    pow_pos (v.pos_iff.mpr hx) _
  have hf (v : FinitePlace K) (_ : v ∈ S) : 0 < v x := v.pos_iff.mpr hx
  rw [Real.log_mul (Finset.prod_pos hi).ne' (Finset.prod_pos hf).ne',
    Real.log_prod (fun v hv => (hi v hv).ne'), Real.log_prod (fun v hv => (hf v hv).ne'),
    Real.log_one] at h
  simp only [Real.log_pow] at h
  rw [mean_eq]
  simp only [localLog, mul_neg, Finset.sum_neg_distrib, ← neg_add]
  rw [Finset.sum_coe_sort S (fun v => Real.log (v x)), h, neg_zero, zero_div]

/-- The finite places at which either x or x−1 fails to be a unit. -/
def support {x : K} (hx : x ≠ 0) (hy : x-1 ≠ 0) : Finset (FinitePlace K) :=
  Set.Finite.toFinset ((FinitePlace.hasFiniteMulSupport hx).union
    (FinitePlace.hasFiniteMulSupport hy))

def row (S : Finset (FinitePlace K)) {x : K} (hx : x ≠ 0) (hy : x-1 ≠ 0) :
    Index S → Place
  | .inl v => infinite v hx hy
  | .inr v => finite v.val hx hy

theorem row_L (S : Finset (FinitePlace K)) {x : K} (hx : x ≠ 0) (hy : x-1 ≠ 0)
    (i : Index S) : (row S hx hy i).L = localLog S x i := by
  cases i with
  | inl v => rfl
  | inr v => exact (primeOrder_log v.val hx).symm

theorem row_M (S : Finset (FinitePlace K)) {x : K} (hx : x ≠ 0) (hy : x-1 ≠ 0)
    (i : Index S) : (row S hx hy i).M = localLog S (x-1) i := by
  cases i with
  | inl v => rfl
  | inr v => exact (primeOrder_log v.val hy).symm

/-- Actual local data with both product formulae built in. -/
def places (S : Finset (FinitePlace K)) {x : K} (hx : x ≠ 0) (hy : x-1 ≠ 0)
    (hs : Supports S x) (hs' : Supports S (x-1)) : Places (Index S) where
  v := row S hx hy
  w := weight S
  nonneg i := by
    have hd := degree_pos (K := K)
    cases i <;> simp only [weight] <;> positivity
  normalized := by
    rw [mean_eq]
    simp only [row, finite, infinite, Place.arch, mul_one, Finset.sum_const_zero, add_zero,
      ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
    exact div_self degree_pos.ne'
  product := by simp only [row_L, logarithmic_product_formula hx hs]
  product_shift := by simp only [row_M, logarithmic_product_formula hy hs']

def canonical {x : K} (hx : x ≠ 0) (hy : x-1 ≠ 0) : Places (Index (support hx hy)) :=
  places _ hx hy (fun _ hv => (Set.Finite.mem_toFinset _).mpr (.inl hv))
    (fun _ hv => (Set.Finite.mem_toFinset _).mpr (.inr hv))

def height (x : K) := Height.logHeight₁ x / degree K

theorem places_h (S : Finset (FinitePlace K)) {x : K} (hx : x ≠ 0) (hy : x-1 ≠ 0)
    (hs : Supports S x) (hs' : Supports S (x-1)) :
    (places S hx hy hs hs').h = height x := by
  have ht : Function.support (fun v : FinitePlace K => Real.posLog (v x)) ⊆
      (S : Set (FinitePlace K)) := by
    intro v hv
    apply hs
    rw [Function.mem_support] at hv
    exact fun he => hv (by simp [show v x = 1 from he])
  have hlog (y : ℝ) : Real.posLog y = max (Real.log y) 0 := by
    rw [Real.posLog_def, Pi.sup_apply, Pi.zero_apply, max_comm]
  rw [height, NumberField.logHeight₁_eq, finsum_eq_sum_of_support_subset _ ht]
  simp only [Places.h, places, row_L, mean_eq, localLog, neg_neg, hlog,
    Finset.sum_coe_sort S (fun v => max (Real.log (v x)) 0)]


/-- Projective coordinates [z:b] bound the absolute logarithmic height,
without assuming the two integral coordinates to be coprime. -/
theorem height_fraction_le {z : 𝓞 K} {b : ℕ} (hb : 0 < b)
    (hz : ∀ v : InfinitePlace K, v (z : K) ≤ b) :
    height ((z : K)/b) ≤ Real.log b := by
  have hb' := hb.ne'
  have hv (i : Fin 2) : (![z, b] i : K) = ![(z : K), b] i := by fin_cases i <;> rfl
  have hI := absNorm_mul_finprod_finitePlace_eq_one (show ![z, b] ≠ 0 by simp [hb'])
  simp only [hv] at hI
  have hf : (∏ᶠ (v : FinitePlace K), ⨆ i, v (![(z : K), b] i)) ≤ 1 := by
    let N := Ideal.absNorm (Ideal.span (Set.range ![z, (b : 𝓞 K)]))
    have hN : N ≠ 0 := by
      intro he
      change (N : ℝ) * _ = 1 at hI
      simp [he] at hI
    exact (le_mul_of_one_le_left
      (finprod_nonneg (fun v : FinitePlace K => Real.iSup_nonneg_of_nonnegHomClass v
        ![(z : K), b])) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN : 1 ≤ (N : ℝ))).trans hI.le
  have ha (v : InfinitePlace K) : (⨆ i, v (![(z : K), b] i)) = (b : ℝ) := by
    refine le_antisymm (ciSup_le (fun i => ?_)) (Finite.le_ciSup_of_le 1 (by simp))
    fin_cases i
    · exact hz v
    · simp
  have hh : Height.mulHeight₁ ((z : K)/b) ≤ (b : ℝ) ^ (Module.finrank ℚ K) := by
    rw [Height.mulHeight₁_div_eq_mulHeight, NumberField.mulHeight_eq (by simp [hb'])]
    simp only [ha, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
    exact mul_le_of_le_one_right (by positivity) hf
  rw [height, div_le_iff₀ degree_pos, mul_comm, degree, Height.logHeight₁_eq_log_mulHeight₁,
    ← Real.log_pow]
  exact Real.log_le_log (Height.mulHeight₁_pos _) hh

def prescribed (x : K) (R : ℝ) (v : FinitePlace K) : ℤ :=
  finiteOrder R (primeOrder v x * primeStep v) (primeStep v) (primeOrder v (x-1)).toNat

def active (S : Finset (FinitePlace K)) (x : K) (R : ℝ) : Finset (FinitePlace K) :=
  S.filter (fun v => 0 < prescribed x R v)

def modulus (S : Finset (FinitePlace K)) (x : K) (R : ℝ) : Ideal (𝓞 K) :=
  orderModulus (active S x R) (fun v => (prescribed x R v.val).toNat)

/-- Restriction to positive orders is essential for the extra power of
each prime to contribute exactly the error term in the ideal norm. -/
theorem log_modulus (S : Finset (FinitePlace K)) {x : K} (hx : x ≠ 0) (hy : x-1 ≠ 0)
    (hs : Supports S x) (hs' : Supports S (x-1)) (R : ℝ) :
    Real.log (Ideal.absNorm (modulus S x R)) = degree K * (places S hx hy hs hs').A₀ R := by
  rw [modulus, log_orderModulus, Places.A₀]
  have hi (v : InfinitePlace K) : (infinite v hx hy).ideal R = 0 := rfl
  simp only [places, mean_eq, row, hi, mul_zero, Finset.sum_const_zero,
    zero_add, mul_div_cancel₀ _ degree_pos.ne']
  rw [Finset.sum_coe_sort (active S x R)
      (fun v => (((prescribed x R v).toNat : ℝ) + 1) * primeStep v),
    Finset.sum_coe_sort S (fun v => (finite v hx hy).ideal R), active, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  change (if 0 < prescribed x R v then _ else _) =
    (if 0 < prescribed x R v then ((prescribed x R v : ℝ)+1)*primeStep v else 0)
  split
  · rename_i h
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h.le]
  · rfl

theorem finite_realizes (S : Finset (FinitePlace K)) {x : K} (hx : x ≠ 0) (hy : x-1 ≠ 0)
    {R : ℝ} {u : K} (h : ∀ v : ↥(active S x R),
      -Real.log (v.val u) = ((prescribed x R v.val).toNat : ℝ) * primeStep v.val) (v : ↥S) :
    (finite v.val hx hy).realizes R (localLog S u (.inr v)) := by
  intro hv
  change 0 < prescribed x R v.val at hv
  have he := h ⟨v.val, Finset.mem_filter.mpr ⟨v.property, hv⟩⟩
  dsimp only at he
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hv.le] at he
  exact he

theorem modulus_ne_bot (S : Finset (FinitePlace K)) (x : K) (R : ℝ) :
    modulus S x R ≠ ⊥ := by
  apply Finset.prod_ne_zero_iff.mpr
  exact fun v _ => pow_ne_zero _ v.val.maximalIdeal.ne_bot

/-- The geometric input over K. The center is positive and the radius
applies to the moduli, as follows by the reverse triangle inequality
from covering in the trace metric. -/
def ArchimedeanCover (K : Type*) [Field K] [NumberField K] (δ : ℝ) : Prop :=
  ∀ I : Ideal (𝓞 K), I ≠ ⊥ → ∀ t : InfinitePlace K → ℝ, (∀ v, 0 ≤ t v) →
    ∀ a : 𝓞 K, ∀ y : ℝ, 0 < y → ∃ z : 𝓞 K, z-a ∈ I ∧ ∀ v : InfinitePlace K,
      |Real.exp (t v) * v (z : K) - y| ≤ Real.sqrt (degree K) *
        Real.exp (δ + Real.log (Ideal.absNorm I) / degree K +
          (∑ w : InfinitePlace K, w.mult * t w) / degree K)/2

theorem places_T₀ (S : Finset (FinitePlace K)) {x : K} (hx : x ≠ 0) (hy : x-1 ≠ 0)
    (hs : Supports S x) (hs' : Supports S (x-1)) (R : ℝ) :
    (places S hx hy hs hs').T₀ R =
      (∑ w : InfinitePlace K, w.mult * (infinite w hx hy).target R) / degree K := by
  have hf (v : FinitePlace K) : (finite v hx hy).target R = 0 := rfl
  simp only [Places.T₀, places, mean_eq, row, hf, Finset.sum_const_zero, add_zero]

/-- From archimedean covering alone to the full approximation statement.
The auxiliary element is bundled as a unit of K so the vanishing input
below need only concern nonzero parameters. -/
theorem approximation (S : Finset (FinitePlace K)) {x : K} (hx : x ≠ 0) (hy : x-1 ≠ 0)
    (hs : Supports S x) (hs' : Supports S (x-1)) {R : ℕ} (hr : 4 ≤ R)
    {δ : ℝ} (hδ : 0 ≤ δ) (cover : ArchimedeanCover K δ) :
    Nonempty ((places S hx hy hs hs').Approximation (fun u : Kˣ => height (u : K))
      (fun u => localLog S (u : K)) R denominatorConstant (degree K) δ) := by
  let D := places S hx hy hs hs'
  let M := δ + D.A₀ R + D.T₀ R
  have hr' : (4 : ℝ) ≤ R := by exact_mod_cast hr
  have hM : 0 ≤ M := add_nonneg (add_nonneg hδ (D.A₀_nonneg R)) (D.T₀_nonneg hr')
  have ht : 1 ≤ 16 * Real.sqrt (degree K) * Real.exp M := by
    have hd : 1 ≤ Real.sqrt (degree K) := by simpa using Real.sqrt_le_sqrt (one_le_degree (K := K))
    exact one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_exp_iff.mpr hM)
  obtain ⟨a, p, b, hp, hp', hb, hb', horders⟩ := exists_fraction_coset (active S x R)
    (fun v => (prescribed x R v.val).toNat) ht
  have hnorm : Real.log (Ideal.absNorm (modulus S x R)) = degree K * D.A₀ R :=
    log_modulus S hx hy hs hs' R
  have hb0 : (0 : ℝ) < b := by linarith only [ht, hb]
  have hb0' : 0 < b := by exact_mod_cast hb0
  obtain ⟨z, hz, hbox⟩ := cover _ (modulus_ne_bot S x R)
    (fun v => (infinite v hx hy).target R) (fun _ => (Place.target_bound _ hr').1)
    a (2*b/3) (by positivity)
  have hbox' (v : InfinitePlace K) :
      |Real.exp ((infinite v hx hy).target R) * v (z : K) - 2*b/3| ≤ (b : ℝ)/8 := by
    refine (hbox v).trans ?_
    rw [hnorm, mul_div_cancel_left₀ _ degree_pos.ne', ← places_T₀ S hx hy hs hs']
    change Real.sqrt (degree K) * Real.exp M / 2 ≤ (b : ℝ) / 8
    linarith only [hb, hb0]
  have hz' : (z : K) ≠ 0 := by
    obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace K))
    intro he
    have hh := (abs_le.mp (hbox' v)).1
    rw [he, map_zero, mul_zero] at hh
    linarith
  let u := Units.mk0 ((z : K)/b) (div_ne_zero hz' (by exact_mod_cast hb0'.ne'))
  refine ⟨⟨u, p, b, by exact_mod_cast hp.pos, hb0, ?_, hb', ?_, ?_, ?_⟩⟩
  · rw [← hnorm]
    exact hp'
  · apply height_fraction_le hb0'
    intro v
    have he := (abs_le.mp (hbox' v)).2
    have hv := Real.one_le_exp_iff.mpr (((infinite v hx hy).target_bound hr').1)
    linarith only [hb0, he, le_mul_of_one_le_left (v.pos_iff.mpr hz').le hv]
  · rintro (v|v) hv
    · exact (one_ne_zero hv).elim
    exact finite_realizes S hx hy (horders z hz) v
  · rintro (v|v) hv
    · refine ⟨v (z : K), ?_, hbox' v⟩
      change -Real.log (v ((z : K)/b)) = _
      rw [map_div₀, InfinitePlace.map_natCast]
    exact (zero_ne_one hv).elim

/-- In degree one the covering statement follows by rounding in an
arithmetic progression. No transference assertion is needed over ℚ. -/
theorem rational_cover : ArchimedeanCover ℚ 0 := by
  intro I hI t _ a y hy
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, a = (m : 𝓞 ℚ) :=
    ⟨Rat.ringOfIntegersEquiv a, Rat.ringOfIntegersEquiv.injective (by simp)⟩
  let v : InfinitePlace ℚ := default
  let n := Ideal.absNorm I
  let c := Real.exp (t v) * n
  let k := round ((y - Real.exp (t v) * m) / c)
  have hn : n ≠ 0 := by simpa only [n, Ne, Ideal.absNorm_eq_zero_iff] using hI
  have hn' : (0 : ℝ) < n := by positivity
  have hc : 0 < c := mul_pos (Real.exp_pos _) hn'
  refine ⟨((m + k * (n : ℤ) : ℤ) : 𝓞 ℚ), ?_, ?_⟩
  · rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, add_sub_cancel_left]
    exact I.mul_mem_left _ (Ideal.absNorm_mem I)
  intro w
  have hv : w = v := Subsingleton.elim _ _
  subst w
  have hm : v.mult = 1 := by
    simpa only [v, Fintype.sum_unique, Module.finrank_self] using
      (InfinitePlace.sum_mult_eq (K := ℚ))
  have hd : degree ℚ = 1 := by simp [degree]
  rw [hd, Real.sqrt_one, one_mul, zero_add, div_one, div_one, Fintype.sum_unique,
    show (default : InfinitePlace ℚ) = v from rfl, hm, Nat.cast_one, one_mul,
    Real.exp_add, Real.exp_log hn', RingOfIntegers.coe_eq_algebraMap, map_intCast,
    InfinitePlace.map_intCast, Int.norm_eq_abs, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    ← abs_of_pos (Real.exp_pos (t v)), ← abs_mul]
  refine (show |(|Real.exp (t v) * ((m:ℝ) + k*n)|) - y| ≤
      |Real.exp (t v) * ((m:ℝ) + k*n) - y| by
    simpa only [abs_of_pos hy] using
      abs_abs_sub_abs_le (Real.exp (t v) * ((m:ℝ) + k*n)) y).trans ?_
  have he : Real.exp (t v) * ((m:ℝ) + k*n) - y =
      - (c * ((y - Real.exp (t v) * m) / c - k)) := by
    rw [mul_sub, mul_div_cancel₀ _ hc.ne']
    dsimp only [c]
    ring
  rw [he, abs_neg, abs_mul, abs_of_pos hc]
  apply (mul_le_mul_of_nonneg_left (abs_sub_round _) hc.le).trans
  rw [abs_of_pos (Real.exp_pos _)]
  change c * (1 / 2) ≤ n * Real.exp (t v) / 2
  unfold c
  exact le_of_eq (by ring)

/-- All CRT, covering and height inputs to the asymmetric estimate are
unconditional when the ground field is ℚ. -/
theorem rational_approximation {x : ℚ} (hx : x ≠ 0) (hy : x-1 ≠ 0)
    {R : ℕ} (hr : 4 ≤ R) :
    Nonempty ((canonical hx hy).Approximation (fun u : ℚˣ => height (u : ℚ))
      (fun u => localLog (support hx hy) (u : ℚ)) R denominatorConstant (degree ℚ) 0) :=
  approximation (support hx hy) hx hy (fun _ hv => (Set.Finite.mem_toFinset _).mpr (.inl hv))
    (fun _ hv => (Set.Finite.mem_toFinset _).mpr (.inr hv)) hr le_rfl rational_cover

/-- The number-field estimate, conditional on archimedean covering and
the arithmetic transfer principle, with the latter tested only on Kˣ. -/
theorem asymmetric {x : K} (hx : x ≠ 0) (hy : x-1 ≠ 0) {R : ℕ} (hr : 4 ≤ R)
    {δ : ℝ} (hδ : 0 ≤ δ) (cover : ArchimedeanCover K δ)
    (vanish : ∀ u : Kˣ, (canonical hx hy).Vanishing R
      ((R : ℝ)^(32^18 : ℕ)*((1+Real.log (degree K))^(32^18 : ℕ)+δ))
      (height (u : K)) (localLog (support hx hy) (u : K))) :
    (canonical hx hy).E ≤ (40+18*(16+denominatorConstant)) *
      (height x/R + (R : ℝ)^3*(canonical hx hy).ρ +
        (R : ℝ)^(32^18 : ℕ)*((1+Real.log (degree K))^(32^18 : ℕ)+δ)) := by
  obtain ⟨a⟩ := approximation (support hx hy) hx hy
    (fun _ hv => (Set.Finite.mem_toFinset _).mpr (.inl hv))
    (fun _ hv => (Set.Finite.mem_toFinset _).mpr (.inr hv)) hr hδ cover
  have he : (canonical hx hy).h = height x := by
    unfold canonical
    apply places_h
  rw [← he]
  exact (canonical hx hy).asymmetric_of_approximation _ _ hr one_le_denominatorConstant
    one_le_degree hδ a vanish

end ArithmeticPlaces
end
end Schinzel.Witt
