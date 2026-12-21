/-
Copyright 2026 Anthropic, PBC. Released under Apache 2.0, see third_party/abc-lean/.
Selected definitions and elementary lemmas from lsernau/abc-lean, revision
6b1a33c1a32933e35fb9584b09ac00f74f4eea16. Imports, comments and section
boundaries have been adjusted. Sources in src are
Lib/Valuation/AbsoluteValue/Basic.lean, Lib/Height/Absolute.lean,
Lib/NumberField/{Discriminant/Basic,Order,House/Ball,Place/Basic,Place/Average}.lean
and New/WittVanishing/Atlas/{OrderWithModulus,Basic}.lean.
-/
module

public import Schinzel.WittAtlasData
public import Mathlib.NumberTheory.NumberField.House
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.RamificationInertia.Inertia

/-! # The arithmetic parameters in the affine Witt-vanishing theorem

This file supplies only the types and elementary identities used in the
specialization. In particular it does not postulate a vanishing theorem.
-/

@[expose] public section

open NumberField IsDedekindDomain Function Real Module Height

namespace AbsoluteValue

variable {K : Type*} [Field K] (w : AbsoluteValue K ℝ)

open Classical in
/-- The number `1` if `w` is archimedean, and `0` if not: the exponent with which constants enter
the triangle inequality, as in `|x + y| ≤ 2 ^ w.arch * max |x| |y|`. -/
noncomputable def arch : ℕ := if IsNonarchimedean w then 0 else 1

end AbsoluteValue

namespace IsDedekindDomain.HeightOneSpectrum

variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

/-- The residue characteristic of `v`: the prime number `p` below `v`. -/
noncomputable def p : ℕ := ringChar (𝓞 K ⧸ v.asIdeal)

theorem prime_p : v.p.Prime :=
  CharP.prime_ringChar (𝓞 K ⧸ v.asIdeal)

end IsDedekindDomain.HeightOneSpectrum

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

namespace Place

/-- The degree `[K_w : ℚ_p]` of the completion at `w` over the completion of `ℚ` below it. It is the
weight of `w` in the product formula and in heights. The local degrees of the places above a place
of `ℚ` add up to `[K : ℚ]`. It is defined without completions: as `mult` at an infinite place, and
as ramification index times inertia degree at a prime. -/
noncomputable def localDegree : Place K → ℕ
  | infinite v => v.mult
  | finite v => v.asIdeal.ramificationIdx (𝓞 ℚ) * v.asIdeal.inertiaDeg ℤ

/-- The step of the value group. At a prime above `p` with ramification index `e` it is
`(log p) / e = -log |π|` for a uniformiser `π`, the positive generator of the group of the
`log |x|`. At an infinite place it is zero. -/
noncomputable def valueGroupStep : Place K → ℝ
  | infinite _ => 0
  | finite v => log v.p / v.asIdeal.ramificationIdx (𝓞 ℚ)

theorem valueGroupStep_finite_pos (v : HeightOneSpectrum (𝓞 K)) : 0 < (finite v).valueGroupStep :=
  div_pos (log_pos (mod_cast v.prime_p.one_lt))
    (mod_cast v.asIdeal.ramificationIdx_pos _)

/-- The absolute value of a place, extending the usual real or `p`-adic absolute value of `ℚ`. At an
infinite place it is `|σ x|` for a complex embedding `σ`. At a prime above `p` with ramification
index `e` it is `p ^ (-ord x / e)` for `x ≠ 0`; for example `|1 + i| = 2 ^ (-1 / 2)` at the prime of
`ℚ(i)` above `2`. -/
noncomputable def absAtPlace : Place K → AbsoluteValue K ℝ
  | infinite v => v.val
  | finite v => v.adicAbv (b := ⟨exp (finite v).valueGroupStep, (exp_pos _).le⟩)
      (by exact_mod_cast one_lt_exp_iff.mpr (valueGroupStep_finite_pos v))

-- Keep the auxiliary proof names of the local implementation separate
-- from those in the upstream export, which uses a different import graph.
protected noncomputable def abs : Place K → AbsoluteValue K ℝ := absAtPlace

/-- The exponent `1` at infinite places and `0` at finite ones (`AbsoluteValue.arch`). -/
noncomputable abbrev arch (w : Place K) : ℕ := w.abs.arch

theorem localDegree_pos (w : Place K) : 0 < w.localDegree := by
  cases w with
  | infinite v => exact v.mult_pos
  | finite v => exact mul_pos (v.asIdeal.ramificationIdx_pos _) (v.asIdeal.inertiaDeg_pos ℤ)

end Place

/-- The average of `f` over the places of `K`: the sum of the `f w` with the weights
`[K_w : ℚ_p] / [K : ℚ]`, which add up to `1` above each place of `ℚ`. For `f w = log⁺ |x|_w` it is
the absolute logarithmic height of `x`. It has the junk value `0` unless `f` has finite support. -/
noncomputable def placeAverage (f : Place K → ℝ) : ℝ :=
  (∑ᶠ w, w.localDegree * f w) / finrank ℚ K

variable {b : HeightOneSpectrum (𝓞 K) → ℝ}

variable (b) in
/-- The local contribution of a place to the degree of the divisor `∑ b v · v`. At a prime `v` above
`p`, with ramification index `e`, it is `b v · (log p) / e`, and at infinity it is zero. For the
divisor of `x` it is `-log |x|_v` at the primes. -/
noncomputable def Place.divisorSize : Place K → ℝ
  | infinite _ => 0
  | finite v => b v * (finite v).valueGroupStep

noncomputable def logDegreeRootDiscr (K : Type*) [Field K] [NumberField K] : ℝ :=
  8 * (1 + log (finrank ℚ K)) + log (rootDiscr K)

variable (K) in

/-- The logarithm of the root discriminant is `log |D_K| / [K : ℚ]`. It is the normalised degree of
the different (`log_rootDiscr_eq_primeAverage` in `Lib.NumberField.Discriminant.Different`), and
classically it does not change in unramified extensions. -/
theorem log_rootDiscr : log (rootDiscr K) = log |(discr K : ℝ)| / finrank ℚ K := by
  rw [rootDiscr_def, log_rpow (by simpa using discr_ne_zero K), Int.cast_abs, inv_mul_eq_div]

/-- The absolute logarithmic Weil height of a point `x` of projective space over a field of
characteristic zero; for example `h(2 : 4 : 6) = log 3`. Take coordinates `y` of the point in a
number field `F`, and divide their height relative to `F` by `[F : ℚ]`. For a finite index type
all choices of `F` and `y` give the same value (`absLogHeight_mul_map_eq_div`), and the supremum
picks it. If there are none, the value is `0`. -/
@[irreducible] noncomputable def absLogHeight {K ι : Type*} [Field K] [CharZero K]
    (x : ι → K) : ℝ :=
  sSup {h | ∃ (F : IntermediateField ℚ K) (_ : NumberField F), ∃ c ≠ (0 : K), ∃ y : ι → F,
    (x = fun i ↦ c * y i) ∧ h = logHeight y / finrank ℚ F}

/-- The *affine absolute logarithmic height* of a point `x` of affine space: the height of the
projective point `(1 : x)`. It is `0` if a coordinate is transcendental. -/
noncomputable def affineAbsLogHeight {K ι : Type*} [Field K] [CharZero K] (x : ι → K) : ℝ :=
  absLogHeight fun o : Option ι ↦ o.elim 1 x

end NumberField

noncomputable section

namespace Subring

variable {F : Type} [Field F] [NumberField F] (Λ : Subring (𝓞 F))

/-- The elements of the subring `Λ` all of whose conjugates have absolute value at most `exp z`. -/
def logHouseBall (z : ℝ) : Set (𝓞 F) := {x ∈ Λ | house (x : F) ≤ Real.exp z}

end Subring

namespace WittVanishing

variable {ι δ : Type} (F : Type) [Field F] [NumberField F]

/-- A subring `R` of `𝓞 F` with a modulus `I = ∏ 𝔭 ^ exponent 𝔭` such that membership in `R` is
decided modulo `𝔭 ^ exponent 𝔭`, one prime at a time; so `I ⊆ R`. Examples are `𝓞 F` with `I = 1`,
and `ℤ[2 i]` in `ℤ[i]` with `I = (2) = (1 + i) ^ 2`. But `ℤ[3 i]` is none, as it misses residue
classes at the prime `3`. The coordinates of charts take their values near such a ring. -/
structure OrderWithModulus extends Subring (𝓞 F) where
  /-- The power of a prime in the modulus `I`; it need not be the least possible one. -/
  exponent : HeightOneSpectrum (𝓞 F) → ℕ
  /-- Only finitely many primes divide the modulus. -/
  finite : HasFiniteSupport exponent
  /-- An integer that is congruent to an element of `R` modulo each `𝔭 ^ exponent 𝔭` lies in `R`. -/
  mem_of_forall : ∀ z, (∀ v, ∃ y ∈ toSubring, z - y ∈ v.asIdeal ^ exponent v) → z ∈ toSubring
  /-- `R` meets all residue classes at the primes of the modulus, at all of them at once. So an
  integer is locally an element of `R` plus a multiple of the prime, which the charts for abc use
  (`Vojta.Abc.OrderApproximation`). -/
  exists_sub_mem : ∀ β : HeightOneSpectrum (𝓞 F) → 𝓞 F,
    ∃ y ∈ toSubring, ∀ v, exponent v ≠ 0 → y - β v ∈ v.asIdeal

variable {F}

namespace OrderWithModulus

variable (R : OrderWithModulus F)

/-- The size of the modulus `I` of `R`, which lies in the conductor but need not equal it: the
number `-log |I|_v` at a prime `v`, and zero at infinite places. Its mean over the places is
`log N(I) / [F : ℚ]`. -/
def modulusSize : Place F → ℝ := Place.divisorSize (R.exponent ·)

def IsNear (τ : ℝ) (z : F) : Place F → Prop
  | .infinite w => w z ≤ exp τ
  | .finite v =>
    ∃ y ∈ R.toSubring, (Place.finite v).abs (z - y) ≤ exp (-R.modulusSize (.finite v))

variable (F)

/-- The ring of integers, with the unit ideal as modulus. -/
abbrev fullOrder : OrderWithModulus F :=
  ⟨⊤, 0, hasFiniteSupport_zero, fun _ _ => trivial, fun _ ↦ ⟨0, trivial, by simp⟩⟩

-- As for `Place.abs`, isolate the local proof names.
def top : OrderWithModulus F := fullOrder F

end OrderWithModulus

namespace Atlas

open MvPolynomial

variable {R : OrderWithModulus F} {H g : ℝ}

variable (R H g) in
/-- The hypothesis of the Witt vanishing theorem at a point `x` of the atlas over `F`. The number
`H` bounds the heights and the weights. In each family the places choose charts in which `x` has
integral coordinates, in the sense of the subring `R` of `𝓞 F`, and the multipliers of these charts
have a large product: the mean of `log |λ(x)|_v` exceeds the weight bound `γ` by at least the real
number `g`, the *surplus*. -/
structure HasLargeMultipliers (𝒜 : Atlas (𝓞 F) ι δ) (x : ι ⊕ δ → F) : Prop where
  isPoint : 𝒜.IsPoint (algebraMap (𝓞 F) F) x
  /-- The bound for absolute logarithmic heights is for the coordinates, not for the inverses. -/
  height_le : ∀ l, absLogHeight₁ (x (.inl l)) ≤ H
  abs_coordWeight_le : ∀ j i, |(𝒜.chartFamily j).coordWeight i| ≤ H
  abs_γ_le : ∀ j, |(𝒜.chartFamily j).γ| ≤ H
  /-- Each place `v` has a chart of the family `ρ` whose coordinates are near `R`: congruent to
  elements of `R` modulo its modulus at a prime, at most `exp (τ i)` at infinity. Its multiplier
  `λ(x)` is not zero. The mean of `log |λ(x)|_v`, with the weights `[F_v : ℚ_v] / [F : ℚ]` of the
  product formula, is at least `γ + g`. -/
  exists_chart : ∀ j, let ρ := 𝒜.chartFamily j
    ∃ chart : Place F → ρ.ChartIndex,
      (∀ v i, R.IsNear (ρ.coordWeight i) (aeval x (ρ.coord (chart v) i)) v) ∧
      (∀ v, aeval x (ρ.multiplier (chart v)) ≠ 0) ∧
      ρ.γ + g ≤ placeAverage fun v ↦ Real.log (v.abs (aeval x (ρ.multiplier (chart v))))

end Atlas
end WittVanishing

end
