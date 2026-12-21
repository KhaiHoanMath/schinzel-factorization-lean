/-
Copyright 2026 Anthropic, PBC. Released under Apache 2.0, see third_party/abc-lean/.
Selected declarations from lsernau/abc-lean at
6b1a33c1a32933e35fb9584b09ac00f74f4eea16, with imports and commentary
shortened. Sources under src are Lib/Field/PrimeFieldClosure.lean,
Lib/WittJet/{Weight,Basic,Isobaric,Ball}.lean, Lib/Valuation/Ball.lean,
Lib/Elimination/{Polynomial/Combination,Ball}.lean,
Definitions/NumberField/Place.lean and
New/WittVanishing/Atlas/{Basic,BoundedValuation}.lean.
-/
module
public import Schinzel.WittCoordinates
public import Mathlib.RingTheory.Valuation.IsTrivialOn
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Finite.Valuation
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.NumberTheory.Height.NumberField

@[expose] public section

section
/-!
# The degree filtration and the vanishing-chain interface

Only the definitions and elementary identities of the upstream theorem
are needed here. No existence assertion for vanishing chains is assumed
by the definitions.
-/
notation "𝔽̄_[" p "]" => AlgebraicClosure (ZMod p)
namespace MvPolynomial
variable {σ M : Type*} (R : Type*) [CommSemiring R] [AddCommMonoid M] [PartialOrder M]
/-- The polynomials of weighted degree at most `c`: all their monomials have weight at most `c`, for
the weights `w` of the variables. -/
noncomputable def weightLE (w : σ → M) (c : M) : Submodule R (MvPolynomial σ R) :=
  restrictSupport R {a | Finsupp.weight w a ≤ c}

end MvPolynomial
open Real
open scoped NNReal

namespace Valuation

variable (K : Type*) {S : Type*} [CommRing K] [CommRing S] [Algebra K S] (v : Valuation S ℝ≥0)
  [v.IsTrivialOn K]

/-- The ball of logarithmic radius `c`: the submodule of elements of value at most `exp c`. -/
noncomputable def ball (c : ℝ) : Submodule K S where
  __ := v.leAddSubgroup ⟨exp c, exp_nonneg c⟩
  smul_mem' a y hy := by
    change v (a • y) ≤ exp c
    rw [Algebra.smul_def, map_mul, NNReal.coe_mul]
    exact (mul_le_of_le_one_left (v y).2 (IsTrivialOn.valuation_algebraMap_le_one v a)).trans hy

variable {K v} {c c' : ℝ} {a y : S}

theorem mem_ball : y ∈ v.ball K c ↔ v y ≤ exp c := Iff.rfl

end Valuation
namespace WittVector

variable {p : ℕ} [Fact p.Prime] {K A M : Type*} [CommRing K] [CommRing A] [Algebra K A]
  [AddCommMonoid M]

/-- The Witt vector `x` is isobaric of weight `c` in depth `n` for the family `𝒜`: its `j`-th
coordinate lies in `𝒜 (p ^ j • c)` for all `j < n`. An example is the Teichmüller vector of an
element of `𝒜 c`. If `𝒜 c` is the ball of radius `R = exp c` for a nonarchimedean absolute value,
the condition is `|xⱼ| ≤ R ^ (p ^ j)`. -/
def IsIsobaricBelow (𝒜 : M → Submodule K A) (n : ℕ) (c : M) (x : WittVector p A) : Prop :=
  ∀ j < n, x.coeff j ∈ 𝒜 (p ^ j • c)

end WittVector

open MvPolynomial
noncomputable section
namespace WittJet

variable {ι κ : Type*}

/-- The pairs `(l, j)` with `j < n`. The pair names the `j`-th coordinate of the `l`-th Witt
vector, of which the first `n` coordinates are considered. -/
abbrev WittIndex (ι : Type*) (n : ℕ) : Type _ := Σ _ : ι, Fin n

/-- The ring of jet polynomials: polynomials over `K` in the Witt coordinates `(l, j)`, `j < n`.
It is the coordinate ring of the power `Wₙ ^ ι` of the scheme of truncated Witt vectors. -/
abbrev JetRing (K : Type*) [CommSemiring K] (ι : Type*) (n : ℕ) : Type _ :=
  MvPolynomial (WittIndex ι n) K

/-- The weight `p ^ j • ω l` of the coordinate `(l, j)` when the `l`-th Witt vector has the weight
`ω l`. The polynomials that define Witt multiplication are homogeneous for such weights, and those
that define addition are so if the summands have the same weight. -/
def coordWeight {M : Type*} [AddCommMonoid M] (p : ℕ) (n : ℕ) (ω : ι → M) :
    WittIndex ι n → M :=
  fun v => p ^ (v.2 : ℕ) • ω v.1

/-- The jet polynomials of total weight at most `d`, that is, of weighted degree at most `d` when
the coordinate `(l, j)` has the weight `p ^ j`. -/
abbrev totalWeightLE (p : ℕ) (K : Type*) [CommSemiring K] (n : ℕ) (d : ℕ) :
    Submodule K (JetRing K ι n) :=
  weightLE K (coordWeight p n (1 : ι → ℕ)) d

variable (p : ℕ) (K : Type*) [CommRing K] (n : ℕ)
variable {p} in
/-- Evaluation of jet polynomials at a tuple `z` of Witt vectors over a `K`-algebra: the variable
`(l, j)` is sent to the `j`-th coordinate of `z l`. -/
def eval {S : Type*} [CommRing S] [Algebra K S] (z : ι → WittVector p S) :
    JetRing K ι n →ₐ[K] S :=
  aeval fun v => (z v.1).coeff v.2

end WittJet
namespace Valuation
variable {p : ℕ} [Fact p.Prime] (K : Type*) {S ι : Type*} [CommRing K] [CommRing S] [Algebra K S]
  (v : Valuation S ℝ≥0) [v.IsTrivialOn K]

/-- The Witt vector `x` has size at most `c` in depth `n`: for `j < n` its `j`-th coordinate has
value at most `exp (p ^ j * c)`. This is a logarithmic bound for a Gauss norm on Witt vectors; the
Teichmüller vector of `a` has size at most `c` if `v a ≤ exp c`. A common bound for two vectors is
one for their sum (`IsIsobaricBelow.add`), and bounds add up in products (`IsIsobaricBelow.mul`). -/
abbrev WittSizeLE (n : ℕ) (c : ℝ) (x : WittVector p S) : Prop := x.IsIsobaricBelow (v.ball K) n c

end Valuation
end
open MvPolynomial WittJet Valuation
open scoped NNReal

noncomputable section

namespace WittVanishing

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [Algebra 𝔽̄_[p] S]
  {η η' : Type} (n k : ℕ)

variable (S) in
/-- The map `σ : A → W(K)` of constants followed by `W(K) → W(S)`. -/
abbrev baseChange {A : Type} [CommRing A] (σ : A →+* WittVector p 𝔽̄_[p]) :
    A →+* WittVector p S :=
  (WittVector.map (algebraMap 𝔽̄_[p] S)).comp σ

/-! ### Functions of bounded degree -/

/-- The values at `x` of the polynomials of weight at most `k` in the first `n` Witt coordinates,
where the coordinate `j` has the weight `p ^ j`. -/
def valuesWeightLE (x : η → WittVector p S) (k : ℕ) : Submodule 𝔽̄_[p] S :=
  (totalWeightLE p 𝔽̄_[p] n k).map (eval 𝔽̄_[p] _ x).toLinearMap

/-- The functions of degree at most `k`: the values at `x` of the polynomials of weight at most
`k p ^ (n - 1)`, so that the last coordinates have degree one. -/
abbrev valuesDegreeLE (x : η → WittVector p S) : Submodule 𝔽̄_[p] S :=
  valuesWeightLE n x (k * p ^ (n - 1))

variable {n k} {k' : ℕ} {x : η → WittVector p S} {G : S}
/-- Every real valuation of an `𝔽̄_p`-algebra is trivial on `𝔽̄_p`. It is so on the finite field
`𝔽_p`, and an element of value other than `0, 1` is then transcendental over `𝔽_p`. -/
instance (v : Valuation S ℝ≥0) : v.IsTrivialOn 𝔽̄_[p] where
  eq_one a ha := by_contra fun ne ↦
    (v.comap (algebraMap 𝔽̄_[p] S)).transcendental_of_ne_one (ZMod p) a ha ne
      (Algebra.IsAlgebraic.isAlgebraic a)

variable (n) in
/-- A real valuation `v` of `S` with a number `h ≥ 0` such that the Witt coordinates of the point
`x` satisfy `log v ((x l).coeff j) ≤ h p ^ j` for `j < n`. It plays the role of a place of a
function field, or a point of the Berkovich space of `S`, with a bound for `log⁺ |x|`. Example:
`S = K[t]`, `x` the Teichmüller vector of `t`, `v G = exp (deg G)` and `h = 1`; or
`v G = exp (-ord₀ G)` and any `h ≥ 0`. -/
structure BoundedValuation (x : η → WittVector p S) where
  /-- The valuation. -/
  v : Valuation S ℝ≥0
  /-- A logarithmic bound for the first `n` Witt coordinates of each `x l`; comments call it `h`. -/
  bound : ℝ≥0
  /-- Each `x l` has size at most `bound`. -/
  le : ∀ l, v.WittSizeLE 𝔽̄_[p] n bound (x l)

namespace BoundedValuation

variable (V : BoundedValuation n x)

/-- Decay of order at least `k` at `V = (v, h)`: the `G` with `log v G ≤ -k h p ^ (n - 1)`, the
negative of the bound that every function of degree at most `k` obeys (`mem_ball`). So if `G`
decays to order `k`, then `v (G G') ≤ 1` for every `G'` of degree at most `k`, just as if `v G` were
zero. A larger `h` asks for more, and for `h = 0` decay is only `v G ≤ 1`.
For `v = exp (-ord₀)` on `K[t]`, `h = 1` and `n = 1` this is vanishing to order `k` at `0`. -/
abbrev decayGE (k : ℕ) : Submodule 𝔽̄_[p] S := V.v.ball 𝔽̄_[p] (-(k * V.bound) * p ^ (n - 1))

end BoundedValuation
end WittVanishing
end

open WittVector (ghostComponent)
noncomputable section
namespace WittVanishing

structure ChartFamily (A : Type) [CommRing A] (η : Type) where
  /-- The index sets of the charts and of the coordinates of a chart. -/
  (ChartIndex CoordIndex : Type)
  [fintypeChartIndex : Fintype ChartIndex]
  [fintypeCoordIndex : Fintype CoordIndex]
  /-- The coordinates `z` of a chart. -/
  coord : ChartIndex → CoordIndex → MvPolynomial η A
  /-- The weights `τ`: the logarithmic sizes allowed to the coordinates at infinite places, and
  their weights in weighted degrees. -/
  coordWeight : CoordIndex → ℝ
  /-- The multiplier `λ` of a chart. -/
  multiplier : ChartIndex → MvPolynomial η A
  /-- The bound for the `τ`-weighted degree of the polynomials in `z` with which `λ G` is compared.
  -/
  γ : ℝ

/-- Finitely many chart families on the open subset of affine `ι`-space where the polynomials
`den j` are invertible. Coordinates and multipliers are polynomials in the variables `ι` and in
variables `δ` for the inverses of the `den j`. -/
structure Atlas (A : Type) [CommRing A] (ι δ : Type) where
  /-- The index set of the chart families. -/
  J : Type
  [fintypeFamilyIndex : Fintype J]
  /-- The inverted polynomials. -/
  den : δ → MvPolynomial ι A
  /-- The families, in the variables and the inverses. -/
  chartFamily : J → ChartFamily A (ι ⊕ δ)

attribute [instance] ChartFamily.fintypeChartIndex ChartFamily.fintypeCoordIndex
  Atlas.fintypeFamilyIndex


variable {A : Type} [CommRing A] {η ι δ : Type} {n s k Y : ℕ}
namespace ChartFamily

variable (ρ : ChartFamily A η) {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
  [Algebra 𝔽̄_[p] S] (σ : A →+* WittVector p 𝔽̄_[p]) (x : η → WittVector p S)
  (v : Valuation S NNReal) (G : S)

variable (n k) in
def ClearsPoles : Prop :=
  ∀ chart : ρ.ChartIndex, ∀ α ≥ (0 : ℝ), ∀ r ≥ (0 : ℝ),
    (∀ i, v.WittSizeLE 𝔽̄_[p] n (α * ρ.coordWeight i + r)
      (eval₂ (baseChange S σ) x (ρ.coord chart i))) →
      ghostComponent (n - 1) (eval₂ (baseChange S σ) x (ρ.multiplier chart)) * G ∈
        v.ball 𝔽̄_[p] ((α * ρ.γ + k * r) * p ^ (n - 1))

end ChartFamily
namespace Atlas

variable (𝒜 : Atlas A ι δ)

/-- `x` lists the coordinates of a point and the inverses of the inverted polynomials at it; `σ`
maps the coefficients. -/
def IsPoint {B : Type*} [CommRing B] (σ : A →+* B) (x : ι ⊕ δ → B) : Prop :=
  ∀ j, eval₂ σ (x ∘ Sum.inl) (𝒜.den j) * x (Sum.inr j) = 1

variable (n s k) in
structure VanishingChain where
  /-- The characteristic. -/
  p : ℕ
  [prime : Fact p.Prime]
  /-- The ring of functions. -/
  S : Type
  [commRing : CommRing S]
  [algebra : Algebra 𝔽̄_[p] S]
  /-- The map of the coefficients of the atlas to Witt vectors over `𝔽̄_p`. -/
  σ : A →+* WittVector p 𝔽̄_[p]
  /-- The point, with the inverses of the inverted polynomials. -/
  x : ι ⊕ δ → WittVector p S
  isPoint : 𝒜.IsPoint (baseChange S σ) x
  /-- The sets of valuations with a bound on `x`; only `cleared` constrains them. -/
  T : ℕ → Set (BoundedValuation n x)
  /-- An `𝔽̄_p`-point of `S`: the common zero of the functions cleared on some `T a`, `a < s`. -/
  «π» : S →ₐ[𝔽̄_[p]] 𝔽̄_[p]
  /-- If `G` has degree at most `k` (`valuesDegreeLE`) and the family `j` clears its poles at every
  member of `T a`, then `G` decays to order `k` on `T (a + 1)`, and `π G = 0` if `a < s`. -/
  cleared : ∀ j a, ∀ G ∈ valuesDegreeLE n k x,
    (∀ V ∈ T a, (𝒜.chartFamily j).ClearsPoles n k σ x V.v G) →
      (∀ V ∈ T (a + 1), G ∈ V.decayGE k) ∧ (a < s → «π» G = 0)

attribute [instance] VanishingChain.prime VanishingChain.commRing VanishingChain.algebra

/-- The ring `S` has the point `π` over `𝔽̄_p`, so it has characteristic `p`. -/
instance (𝒯 : 𝒜.VanishingChain n s k) : CharP 𝒯.S 𝒯.p :=
  charP_of_injective_algebraMap (Function.LeftInverse.injective 𝒯.π.commutes) 𝒯.p

variable {𝒜} in
/-- Evaluation at the Witt vector point of the chain, for polynomials over `A` in the variables of
the atlas and the inverses. -/
abbrev VanishingChain.value (𝒯 : 𝒜.VanishingChain n s k) :
    MvPolynomial (ι ⊕ δ) A → WittVector 𝒯.p 𝒯.S :=
  eval₂ (baseChange 𝒯.S 𝒯.σ) 𝒯.x

end Atlas
variable (i : ι) (j : δ) (b : Bool) (e : ℤ)

variable (A) in
/-- The power `U ^ e`, `e ∈ ℤ`, where `U` is an inverted variable `u` if `b` is true and `1` if not,
as a monomial in the variables `i` for `u` and `j` for `u⁻¹`. Charts of the form `x = c + U ^ e w`,
with a centre `c` and a new coordinate `w`, and their multipliers are written with it. -/
def unitVarPow : MvPolynomial (ι ⊕ δ) A :=
  bif b then X (.inl i) ^ e.toNat * X (.inr j) ^ (-e).toNat else 1

variable {i j}

theorem eval₂_unitVarPow {B : Type} [CommRing B] (φ : A →+* B) {x : ι ⊕ δ → B} (u : Bˣ)
    (hi : x (.inl i) = u) (hj : x (.inr j) = u⁻¹.val) :
    eval₂ φ x (unitVarPow A i j b e) = ((bif b then u else 1) ^ e).val := by
  obtain ⟨m, rfl | rfl⟩ := e.eq_nat_or_neg <;> cases b <;> simp [unitVarPow, hi, hj, ← inv_pow]


end WittVanishing
end
end

section
open MvPolynomial Set
namespace Size

variable {R R' ι τ : Type*} [CommRing R] [CommRing R'] {S : Set R} {a b : R}

/-- `IsSignedMonomialSum S N d a` says that `a` is a sum of at most `N` terms (the length), each of
them `±1` times a product of at most `d` elements of `S` (the degree). For example `x y - 2` has
length `3` and degree `2` over `{x, y}`. As in Horner's scheme, such sums are built from integers by
adding and by multiplying with elements of `S`. -/
inductive IsSignedMonomialSum (S : Set R) : ℕ → ℕ → R → Prop
  | intCast {N d} (n : ℤ) : n.natAbs ≤ N → IsSignedMonomialSum S N d n
  | add {N N' d a b} : IsSignedMonomialSum S N d a → IsSignedMonomialSum S N' d b →
    IsSignedMonomialSum S (N + N') d (a + b)
  | mul_left {N d x a} : x ∈ S → IsSignedMonomialSum S N d a →
    IsSignedMonomialSum S N (d + 1) (x * a)

namespace IsSignedMonomialSum

variable {N N' d d' : ℕ}

theorem zero : IsSignedMonomialSum S N d 0 := by simpa using intCast 0 N.zero_le

theorem one : IsSignedMonomialSum S 1 d 1 := by simpa using intCast 1 le_rfl

theorem of_mem (ha : a ∈ S) : IsSignedMonomialSum S 1 1 a := by simpa using mul_left ha one

/-- A sum of length zero is zero. -/
theorem eq_zero (ha : IsSignedMonomialSum S N d a) (hN : N = 0) : a = 0 := by
  induction ha <;> simp_all

/-- In a product of two sums of signed monomials the lengths multiply and the degrees add. -/
theorem mul (ha : IsSignedMonomialSum S N d a) (hb : IsSignedMonomialSum S N' d' b) :
    IsSignedMonomialSum S (N * N') (d + d') (a * b) := by
  -- Take `a` apart, and then `b`, down to a product of two integers.
  induction ha with
  | intCast n hn =>
    induction hb with
    | intCast m hm => simpa using intCast (S := S) (n * m) (by grw [Int.natAbs_mul, hn, hm])
    | add _ _ ih ih' => simpa [mul_add] using ih.add ih'
    | mul_left hx _ ih => simpa [mul_left_comm, add_assoc] using mul_left hx ih
  | add _ _ ih ih' => simpa [add_mul] using ih.add ih'
  | mul_left hx _ ih => simpa [mul_assoc, add_right_comm] using mul_left hx ih

theorem mono (ha : IsSignedMonomialSum S N d a) (hN : N ≤ N') (hd : d ≤ d') :
    IsSignedMonomialSum S N' d' a := by
  -- Multiplying by `1` raises the degree, and adding `0` the length.
  obtain ⟨k, rfl⟩ := exists_add_of_le hN
  obtain ⟨e, rfl⟩ := exists_add_of_le hd
  simpa using (ha.mul one).add zero

theorem neg (ha : IsSignedMonomialSum S N d a) : IsSignedMonomialSum S N d (-a) := by
  simpa using ha.mul (intCast (d := 0) (-1) le_rfl)

theorem sub (ha : IsSignedMonomialSum S N d a) (hb : IsSignedMonomialSum S N' d b) :
    IsSignedMonomialSum S (N + N') d (a - b) :=
  sub_eq_add_neg a b ▸ ha.add hb.neg

end IsSignedMonomialSum
/-- The elements of size `g` over `S`: the sums of at most `2 ^ g` signed products of at most `g`
elements of `S`. They are the values at elements of `S` of the integer polynomials of size `g`
(`mem_smallPolyValues_range`). These sets increase with `g` and exhaust the subring generated by
`S`, like the balls of a word metric in a group. For empty `S` they are the integers of absolute
value at most `2 ^ g`. -/
def smallPolyValues (g : ℕ) (S : Set R) : Set R :=
  {a | IsSignedMonomialSum S (2 ^ g) g a}

/-- The polynomials of size `g` over `S` in the variables `τ`: those that arise from an integer
polynomial of size `g` by substituting these variables and constants from `S`. -/
noncomputable def smallPolysOver (g : ℕ) (S : Set R) (τ : Type*) : Set (MvPolynomial τ R) :=
  smallPolyValues g (C '' S ∪ range X)

end Size

namespace WittVanishing.Atlas
open Size
variable {A : Type} [CommRing A] {ι δ : Type} {Y : ℕ} (𝒜 : Atlas A ι δ)

open Fintype in
/-- The width: the numbers of inverted polynomials, variables and families, plus `2`, plus for each
chart two more than the number of its coordinates. When the charts are glued into one, for the case
of one denominator (`HasVanishing`), there are at most `width` variables (`Gluing.card_coord_le`).
It enters only the range of parameters (`WittVanishing.Range`): a bound for it is at most `Y`, and
it enters the lower bounds for `H`. -/
def width [Fintype ι] [Fintype δ] : ℕ :=
  card δ + card ι + card 𝒜.J + 2 +
    ∑ j, card (𝒜.chartFamily j).ChartIndex * (card (𝒜.chartFamily j).CoordIndex + 2)

variable (Y) in
/-- The polynomials of the atlas come from integer polynomials of degree at most `Y` and `ℓ¹`-norm
at most `2 ^ Y` by substituting variables and constants from `C` (`smallPolysOver`). -/
structure SizeLE (C : Set A) : Prop where
  den : ∀ j, 𝒜.den j ∈ smallPolysOver Y C ι
  coord : ∀ j f i, (𝒜.chartFamily j).coord f i ∈ smallPolysOver Y C (ι ⊕ δ)
  mult : ∀ j f, (𝒜.chartFamily j).multiplier f ∈ smallPolysOver Y C (ι ⊕ δ)

end WittVanishing.Atlas
end

section
open IsDedekindDomain

namespace NumberField

/-- A place of a number field: an infinite place or a nonzero prime of the ring of integers. -/
inductive Place (K : Type*) [Field K] [NumberField K]
  /-- A real or complex place. -/
  | infinite (v : InfinitePlace K)
  /-- A nonzero prime ideal of the ring of integers. -/
  | finite (v : HeightOneSpectrum (𝓞 K))

namespace Place

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- The normalised absolute value `‖x‖_w`: it is `|σ x|` at a real place, `|σ x| ^ 2` at a complex
place (`σ` an embedding of the place), and `N(𝔭) ^ (-ord_𝔭 x)` at a prime `𝔭`; it is `0` for
`x = 0`. If `w` is a place of `L` above `v`, then `‖x‖_w = ‖x‖_v ^ [L_w : K_v]` for `x` in `K`. -/
noncomputable def norm : Place K → K → ℝ
  | infinite v, x => v x ^ v.mult
  | finite v, x => FinitePlace.mk v x
end Place
end NumberField

end
