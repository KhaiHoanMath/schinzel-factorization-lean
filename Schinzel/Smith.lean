module

public import Schinzel.Laurent
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Exponent
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Algebra.Order.Group.PiLex

@[expose] public section

/-!
# The Smith invariant in Section 7.2

This file proves the finite group argument of Lemma 7.1. In Smith coordinates
the geometric input is an inclusion of scaled lattices. It bounds the exponent
of the character group, hence also the exponent of the group acting on the
components. The proof uses only the first two Smith coordinates.

The second proof passes directly through a component stabilizer. We deduce
the required scaled inclusion from a normalized Laurent factorization and
prove transitivity of the deck action by descent of invariant products.
The comparison theorem isolates the two orbit-fibre identifications as
hypotheses.
-/

namespace Schinzel.Smith

/-- In an additive cyclic group, two homomorphisms cannot exhibit the same
nonzero element on complementary coordinate axes. Divide the coefficients by
their gcd. Each of the two coprime quotients kills the common value. -/
theorem axes {G : Type*} [AddCommGroup G] {u v t : G} {a b : ℕ}
    (hu : a • u = t) (hv : a • v = 0)
    (ku : b • u = 0) (kv : b • v = t) : t = 0 := by
  obtain ⟨r, s, hrs, ha, hb⟩ := Nat.exists_coprime a b
  have he : r * b = s * a := by
    calc
      r * b = r * (s * Nat.gcd a b) := congrArg (r * ·) hb
      _ = s * (r * Nat.gcd a b) := Nat.mul_left_comm _ _ _
      _ = s * a := congrArg (s * ·) ha.symm
  have hr : r • t = 0 := by
    rw [← kv, smul_smul, he, mul_smul, hv, smul_zero]
  have hs : s • t = 0 := by
    rw [← hu, smul_smul, ← he, mul_smul, ku, smul_zero]
  have hd : addOrderOf t ∣ Nat.gcd r s := Nat.dvd_gcd
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hr) (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hs)
  rw [hrs.gcd_eq_one] at hd
  exact AddMonoid.addOrderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hd)

/-- For a finite abelian group of order `c` and exponent `q`, multiplication
by `c / q` has cyclic image. We retain the equality `q * r = c` to avoid
division in the application to scaled lattice coordinates. -/
theorem cyclic_image (A : Type*) [AddCommGroup A] [Finite A] :
    ∃ (w : A) (r : ℕ), AddMonoid.exponent A * r = Nat.card A ∧
      ∀ x : A, ∃ a : ℕ, a • w = r • x := by
  obtain ⟨w, hw⟩ := AddMonoid.exists_addOrderOf_eq_exponent
    (AddMonoid.ExponentExists.of_finite (G := A))
  let H := AddSubgroup.zmultiples w
  refine ⟨w, H.index, ?_, fun x ↦ ?_⟩
  · have hcard : Nat.card H = addOrderOf w := by
      let _ := Fintype.ofFinite A
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_zmultiples
    rw [← hw, ← hcard]
    exact H.card_mul_index
  · exact (AddSubmonoid.mem_multiples_iff _ _).mp
      (mem_multiples_iff_mem_zmultiples.mpr (H.nsmul_index_mem x))

/-- Arithmetic form of the exponent bound. Suppose that two coordinates
of the group take the values `(t, 0)` and `(0, t)` modulo `m`, where
`card A * t = m * d` holds over the integers. Then the exponent divides `d`.
In particular, `card A` need not divide `m`. -/
theorem exponent_dvd_of_axes {A : Type*} [AddCommGroup A] [Finite A]
    {m d : ℕ} (hm : m ≠ 0) {t : ℤ} (ht : (Nat.card A : ℤ) * t = (m : ℤ) * d)
    (p f : A →+ ZMod m) {x y : A}
    (hx : p x = (t : ZMod m)) (hx' : f x = 0)
    (hy : p y = 0) (hy' : f y = (t : ZMod m)) :
    AddMonoid.exponent A ∣ d := by
  obtain ⟨w, r, hr, h⟩ := cyclic_image A
  obtain ⟨a, ha⟩ := h x
  obtain ⟨b, hb⟩ := h y
  have hz : r • (t : ZMod m) = 0 := by
    apply axes (u := p w) (v := f w) (a := a) (b := b)
    · rw [← map_nsmul, ha, map_nsmul, hx]
    · rw [← map_nsmul, ha, map_nsmul, hx', smul_zero]
    · rw [← map_nsmul, hb, map_nsmul, hy, smul_zero]
    · rw [← map_nsmul, hb, map_nsmul, hy']
  have hm' : (m : ℤ) ∣ (r : ℤ) * t := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_mul, Int.cast_natCast, ← nsmul_eq_mul, hz]
  obtain ⟨k, hk⟩ := hm'
  apply Int.natCast_dvd_natCast.mp
  refine ⟨k, mul_left_cancel₀ (Nat.cast_ne_zero.mpr hm : (m : ℤ) ≠ 0) ?_⟩
  rw [← ht, ← hr, Nat.cast_mul, mul_assoc, hk, mul_left_comm]

/-- In Smith coordinates this is precisely the inclusion
`(m / card A) Δ ⊆ Λ`, with `A = Λ / mℤⁿ` and `Δ = ⨁ᵢ dᵢ ℤ`.
We use the integral equality before reducing modulo `m`, since reduction
would discard information about the scaling factor. -/
def ScaledSmithInclusion {ι : Type*} {m : ℕ} (A : AddSubgroup (ι → ZMod m))
    (d : ι → ℕ) : Prop :=
  ∀ v : ι → ℤ, (∀ i, (d i : ℤ) ∣ v i) →
    ∃ z : ι → ℤ, (fun i ↦ (z i : ZMod m)) ∈ A ∧
      ∀ i, (Nat.card A : ℤ) * z i = (m : ℤ) * v i

/-- The exponent bound of Lemma 7.1, given the scaled lattice inclusion.
Taking `i` and `j` to be the first and second Smith coordinates gives the
second invariant factor, independently of how many further coordinates occur. -/
theorem exponent_dvd_second {ι : Type*} {m : ℕ} [NeZero m]
    {A : AddSubgroup (ι → ZMod m)} [Finite A] {d : ι → ℕ}
    (h : ScaledSmithInclusion A d) {i j : ι} (hij : i ≠ j) (hd : d i ∣ d j) :
    AddMonoid.exponent A ∣ d j := by
  classical
  have hc : (Nat.card A : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have haxis (u v : ι) (huv : u ≠ v) (hud : d u ∣ d j) :
      ∃ (x : A) (t : ℤ), (Nat.card A : ℤ) * t = (m : ℤ) * d j ∧
        x.val u = (t : ZMod m) ∧ x.val v = 0 := by
    let a : ι → ℤ := fun l ↦ if l = u then (d j : ℤ) else 0
    have ha (l : ι) : (d l : ℤ) ∣ a l := by
      by_cases hl : l = u
      · subst l
        simpa [a] using Int.natCast_dvd_natCast.mpr hud
      · simp [a, hl]
    obtain ⟨z, hz, he⟩ := h a ha
    have hv : z v = 0 := by
      apply mul_left_cancel₀ hc
      rw [he]
      simp [a, huv.symm]
    refine ⟨⟨_, hz⟩, z u, ?_, rfl, ?_⟩
    · simpa [a] using he u
    · change (z v : ZMod m) = 0
      rw [hv, Int.cast_zero]
  obtain ⟨x, t, ht, hx, hx'⟩ := haxis i j hij hd
  obtain ⟨y, t', ht', hy', hy⟩ := haxis j i hij.symm (dvd_refl _)
  have hte : t' = t := mul_left_cancel₀ hc (ht'.trans ht.symm)
  subst t'
  let proj (k : ι) : A →+ ZMod m :=
    (Pi.evalAddMonoidHom (fun _ : ι ↦ ZMod m) k).comp A.subtype
  exact exponent_dvd_of_axes (NeZero.ne m) ht (proj i) (proj j)
    (x := x) (y := y) hx hx' hy hy'


section Stabilizer

open Matrix
open scoped Matrix

variable {n : ℕ}

/-- The integral form of the geometric input to Lemma 7.1. Here `D` is the
lattice of vertex differences and `H` is the inverse image in ℤⁿ of a
component stabilizer. The vector `z` is a scaled difference. -/
def ScaledAnnihilator (D : Submodule ℤ (Vec n)) (H : AddSubgroup (Vec n))
    (m : ℕ) : Prop :=
  ∀ v ∈ D, ∃ z : Vec n, (H.index : ℤ) • z = (m : ℤ) • v ∧
    ∀ u ∈ H, (m : ℤ) ∣ dotProduct z u

/-- Cancel the cover degree *over the integers* before reducing modulo the
number of components. This allows us to work directly with the deck quotient
instead of identifying it with its character group. -/
theorem ScaledAnnihilator.index_dvd {D : Submodule ℤ (Vec n)}
    {H : AddSubgroup (Vec n)} {m : ℕ} (h : ScaledAnnihilator D H m)
    (hm : m ≠ 0) {v : Vec n} (hv : v ∈ D) {u : Vec n} (hu : u ∈ H) :
    (H.index : ℤ) ∣ dotProduct v u := by
  obtain ⟨z, hz, hzu⟩ := h v hv
  obtain ⟨k, hk⟩ := hzu u hu
  refine ⟨k, mul_left_cancel₀ (Nat.cast_ne_zero.mpr hm : (m : ℤ) ≠ 0) ?_⟩
  calc
    (m : ℤ) * dotProduct v u = dotProduct ((m : ℤ) • v) u := (smul_dotProduct (m : ℤ) v u).symm
    _ = dotProduct ((H.index : ℤ) • z) u := by rw [hz]
    _ = (H.index : ℤ) * dotProduct z u := smul_dotProduct ..
    _ = (m : ℤ) * ((H.index : ℤ) * k) := by rw [hk, mul_left_comm]

/-- A scaled row of the Smith basis induces a character of the deck quotient,
written additively modulo the number of components. -/
private noncomputable def rowChar (H : AddSubgroup (Vec n)) (v : Vec n)
    (hv : ∀ u ∈ H, (H.index : ℤ) ∣ dotProduct v u) :
    (Vec n ⧸ H) →+ ZMod H.index :=
  QuotientAddGroup.lift H
    { toFun := fun u ↦ ((dotProduct v u : ℤ) : ZMod H.index)
      map_zero' := by simp
      map_add' := by intros; simp [dotProduct_add] }
    (fun u hu ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hv u hu))

/-- Two rows of a unimodular matrix, multiplied by the second Smith factor,
suffice to bound the exponent. We do not need the other rows or the order of
the entire deck group. -/
theorem exponent_dvd_of_rows {H : AddSubgroup (Vec n)} [Finite (Vec n ⧸ H)]
    (W : (Mat n)ˣ) {i j : Fin n} (hij : i ≠ j) {e : ℕ}
    (hi : ∀ u ∈ H, (H.index : ℤ) ∣ dotProduct ((e : ℤ) • W.val i) u)
    (hj : ∀ u ∈ H, (H.index : ℤ) ∣ dotProduct ((e : ℤ) • W.val j) u) :
    AddMonoid.exponent (Vec n ⧸ H) ∣ e := by
  let c := H.index
  let x (k : Fin n) : Vec n := (↑(W⁻¹) : Mat n) *ᵥ Pi.single k 1
  have hd (k l : Fin n) :
      dotProduct ((e : ℤ) • W.val k) (x l) = (e : ℤ) * ((Pi.single l 1 : Vec n) k) := by
    rw [smul_dotProduct]
    change (e : ℤ) * (W.val *ᵥ ((↑(W⁻¹) : Mat n) *ᵥ Pi.single l 1)) k = _
    rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  have hc : c ≠ 0 := (Nat.card_pos (α := Vec n ⧸ H)).ne'
  refine exponent_dvd_of_axes (A := Vec n ⧸ H) hc (t := e) rfl
    (rowChar H _ hi) (rowChar H _ hj)
    (x := QuotientAddGroup.mk' H (x i)) (y := QuotientAddGroup.mk' H (x j))
    ?_ ?_ ?_ ?_
  · change ((dotProduct ((e : ℤ) • W.val i) (x i) : ℤ) : ZMod c) = _
    rw [hd, Pi.single_eq_same, mul_one]
  · change ((dotProduct ((e : ℤ) • W.val j) (x i) : ℤ) : ZMod c) = 0
    rw [hd, Pi.single_eq_of_ne hij.symm, mul_zero, Int.cast_zero]
  · change ((dotProduct ((e : ℤ) • W.val i) (x j) : ℤ) : ZMod c) = 0
    rw [hd, Pi.single_eq_of_ne hij, mul_zero, Int.cast_zero]
  · change ((dotProduct ((e : ℤ) • W.val j) (x j) : ℤ) : ZMod c) = _
    rw [hd, Pi.single_eq_same, mul_one]

/-- The deck quotient form of Lemma 7.1. The hypotheses on `W` and `D` are
implied by the first two rows of a Smith normal form. -/
theorem ScaledAnnihilator.exponent_dvd {D : Submodule ℤ (Vec n)}
    {H : AddSubgroup (Vec n)} [Finite (Vec n ⧸ H)] {m : ℕ}
    (h : ScaledAnnihilator D H m) (hm : m ≠ 0)
    (W : (Mat n)ˣ) {i j : Fin n} (hij : i ≠ j) {d e : ℕ} (hde : d ∣ e)
    (hi : (d : ℤ) • W.val i ∈ D) (hj : (e : ℤ) • W.val j ∈ D) :
    AddMonoid.exponent (Vec n ⧸ H) ∣ e := by
  have hi' : (e : ℤ) • W.val i ∈ D := by
    obtain ⟨b, rfl⟩ := hde
    rw [Nat.cast_mul, mul_comm, mul_smul]
    exact D.smul_mem _ hi
  exact exponent_dvd_of_rows W hij
    (fun _ hu ↦ h.index_dvd hm hi' hu) (fun _ hu ↦ h.index_dvd hm hj hu)

/-- If the exponent of a deck quotient divides `e`, every element of
`eℤⁿ` belongs to the lifted stabilizer. -/
theorem multiples_le {H : AddSubgroup (Vec n)} {e : ℕ}
    (h : AddMonoid.exponent (Vec n ⧸ H) ∣ e) :
    (multiples n e).toAddSubgroup ≤ H := by
  rintro _ ⟨v, rfl⟩
  change (e : ℤ) • v ∈ H
  rw [natCast_zsmul]
  apply (QuotientAddGroup.eq_zero_iff _).mp
  change QuotientAddGroup.mk' H (e • v) = 0
  rw [map_nsmul]
  exact AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mp h _

end Stabilizer


section Action

variable {n d e : ℕ} {D : Submodule ℤ (Vec n)}

/-- Only two of the Smith rows are used. `W` is a unimodular change of
coordinates whose indicated rows belong to `D` after the specified scalings. -/
structure SmithRows (D : Submodule ℤ (Vec n)) (d e : ℕ) where
  W : (Mat n)ˣ
  i : Fin n
  j : Fin n
  distinct : i ≠ j
  divides : d ∣ e
  first : (d : ℤ) • W.val i ∈ D
  second : (e : ℤ) • W.val j ∈ D

variable {X : Type*} [AddAction (Vec n) X]

/-- The hypotheses on a single component suffice to see that it is fixed
by `eℤⁿ`. No transitivity assumption on the entire action is needed. -/
theorem SmithRows.fixes [Finite X] (s : SmithRows D d e) {x : X} {m : ℕ}
    (hm : m ≠ 0) (h : ScaledAnnihilator D (AddAction.stabilizer (Vec n) x) m) :
    (multiples n e).toAddSubgroup ≤ AddAction.stabilizer (Vec n) x := by
  let _ : Finite (Vec n ⧸ AddAction.stabilizer (Vec n) x) :=
    Finite.of_equiv _ (AddAction.orbitEquivQuotientStabilizer (Vec n) x)
  exact multiples_le (h.exponent_dvd hm s.W s.distinct s.divides s.first s.second)

/-- The orbit of `x` depends on `L` only through the image of `L` in the
quotient by the stabilizer. Here we use the special case of adjoining a
sublattice of the stabilizer. -/
theorem orbit_sup (L M : Submodule ℤ (Vec n)) (x : X)
    (h : M.toAddSubgroup ≤ AddAction.stabilizer (Vec n) x) :
    AddAction.orbit (L ⊔ M).toAddSubgroup x = AddAction.orbit L.toAddSubgroup x := by
  ext y
  rw [AddAction.mem_orbit_iff, AddAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨z, hz⟩, rfl⟩
    obtain ⟨l, hl, u, hu, rfl⟩ := Submodule.mem_sup.mp hz
    refine ⟨⟨l, hl⟩, ?_⟩
    change l +ᵥ x = (l + u) +ᵥ x
    rw [add_vadd, AddAction.mem_stabilizer_iff.mp (h hu)]
  · rintro ⟨⟨l, hl⟩, rfl⟩
    exact ⟨⟨l, Submodule.mem_sup_left hl⟩, rfl⟩

/-- The orbit comparison of §7.2, for a component of a finite deck action.
The equality holds even for sublattices of lower rank. -/
theorem SmithRows.orbit [Finite X] (s : SmithRows D d e) {x : X} {m : ℕ}
    (hm : m ≠ 0) (h : ScaledAnnihilator D (AddAction.stabilizer (Vec n) x) m)
    (L : Submodule ℤ (Vec n)) :
    AddAction.orbit (L ⊔ multiples n e).toAddSubgroup x =
      AddAction.orbit L.toAddSubgroup x :=
  orbit_sup _ _ _ (s.fixes hm h)

/-- Specialized comparison for the final step of Theorem A. Once
`Uℤⁿ = ℤa + eℤⁿ` and `Ub = a`, every lattice `L` containing `b` gives
the same orbit under `UL` as under `Uℤⁿ`. -/
theorem SmithRows.orbit_map [Finite X] (s : SmithRows D d e) {x : X} {m : ℕ}
    (hm : m ≠ 0) (h : ScaledAnnihilator D (AddAction.stabilizer (Vec n) x) m)
    {a b : Vec n} {U : Mat n} {L : Submodule ℤ (Vec n)}
    (hU : U.mulVecLin.range = lattice e a) (hab : U.mulVec b = a) (hb : b ∈ L) :
    AddAction.orbit U.mulVecLin.range.toAddSubgroup x =
      AddAction.orbit (L.map U.mulVecLin).toAddSubgroup x := by
  have hcomp := s.orbit hm h (L.map U.mulVecLin)
  rw [map_sup_multiples hU hab hb] at hcomp
  exact hcomp

/-- If two component maps are onto and their fibres are the two lattice
orbits, the comparison map is bijective. This formulation keeps track of
the actual map (rather than just equality of cardinalities). -/
theorem SmithRows.comparison_bijective [Finite X] (s : SmithRows D d e) {m : ℕ}
    (hm : m ≠ 0) (h : ∀ x : X, ScaledAnnihilator D (AddAction.stabilizer (Vec n) x) m)
    (L : Submodule ℤ (Vec n)) {Y Z : Type*} (p : X → Y) (q : X → Z) (f : Y → Z)
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (hf : ∀ x, f (p x) = q x)
    (hL : ∀ x y, p x = p y ↔ x ∈ AddAction.orbit L.toAddSubgroup y)
    (hLe : ∀ x y, q x = q y ↔ x ∈ AddAction.orbit (L ⊔ multiples n e).toAddSubgroup y) :
    Function.Bijective f := by
  constructor
  · intro y y' he
    obtain ⟨x, rfl⟩ := hp y
    obtain ⟨x', rfl⟩ := hp y'
    rw [hf, hf, hLe, s.orbit hm (h x') L, ← hL] at he
    exact he
  · intro z
    obtain ⟨x, rfl⟩ := hq z
    exact ⟨p x, hf x⟩

end Action


section Vertices

open AddMonoidAlgebra
open scoped Pointwise

variable {n : ℕ} {K : Type*} [Field K]

/-- An exponent exposed by an integral linear functional. -/
def Vertex (S : Finset (Vec n)) (a : Vec n) : Prop :=
  a ∈ S ∧ ∃ u : Vec n →+ ℤ, ∀ b ∈ S, b ≠ a → u b < u a

/-- The lattice generated by differences of exposed exponents. -/
def vertexLattice (S : Finset (Vec n)) : Submodule ℤ (Vec n) :=
  Submodule.span ℤ {v | ∃ a b, Vertex S a ∧ Vertex S b ∧ a - b = v}

/-- A tie-breaking order. First compare the values of the functional, then
compare exponents lexicographically. -/
private def refineWeight (u : Vec n →+ ℤ) : Vec n →+ Lex (Vec (n+1)) where
  toFun x := toLex (Fin.cons (α := fun _ ↦ ℤ) (u x) x)
  map_zero' := by
    apply ofLex.injective
    funext i
    cases i using Fin.cases <;> simp <;> rfl
  map_add' := by
    intro x y
    apply ofLex.injective
    funext i
    cases i using Fin.cases <;> simp <;> rfl

private theorem refineWeight_injective (u : Vec n →+ ℤ) :
    Function.Injective (refineWeight u) := by
  intro x y he
  funext i
  have h := congrFun (toLex.injective he) i.succ
  simpa using h

private theorem refineWeight_lt (u : Vec n →+ ℤ) {x y : Vec n} (h : u x < u y) :
    refineWeight u x < refineWeight u y := by
  refine ⟨0, ?_, ?_⟩
  · intro j hj
    exact False.elim ((Fin.not_lt_zero j) hj)
  · simpa [refineWeight] using h

private def Leading (w : Vec n →+ Lex (Vec (n+1))) (S : Finset (Vec n)) (x : Vec n) :
    Prop := x ∈ S ∧ ∀ y ∈ S, w y ≤ w x

/-- An exposed exponent survives multiplication, even when other coefficients
of the product cancel. -/
private theorem Leading.mul {w : Vec n →+ Lex (Vec (n+1))}
    (hw : Function.Injective w) {f g : AddMonoidAlgebra K (Vec n)} {x y : Vec n}
    (hx : Leading w f.coeff.support x) (hy : Leading w g.coeff.support y) :
    Leading w (f * g).coeff.support (x + y) := by
  constructor
  · have hu : UniqueAdd f.coeff.support g.coeff.support x y := by
      intro a b ha hb he
      have he' : w a + w b = w x + w y := by rw [← map_add, he, map_add]
      constructor
      · exact hw ((hx.2 a ha).eq_or_lt.resolve_right
          (fun hlt ↦ (add_lt_add_of_lt_of_le hlt (hy.2 b hb)).ne he'))
      · exact hw ((hy.2 b hb).eq_or_lt.resolve_right
          (fun hlt ↦ (add_lt_add_of_le_of_lt (hx.2 a ha) hlt).ne he'))
    rw [Finsupp.mem_support_iff, coeff_mul_add_of_uniqueAdd hu]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp hx.1) (Finsupp.mem_support_iff.mp hy.1)
  · intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset f g hz)
    rw [map_add, map_add]
    exact add_le_add (hx.2 a ha) (hy.2 b hb)

private theorem Leading.prod {w : Vec n →+ Lex (Vec (n+1))}
    (hw : Function.Injective w) {ι : Type*} (G : ι → AddMonoidAlgebra K (Vec n))
    {x : Vec n} (hx : ∀ i, Leading w (G i).coeff.support x) (s : Finset ι) :
    Leading w (∏ i ∈ s, G i).coeff.support (s.card • x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, support_coeff_one, Finset.card_empty, zero_smul]
    simp [Leading, Finset.mem_zero]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, succ_nsmul, add_comm]
    exact Leading.mul hw (hx i) ih

/-- A normalized factorization of a power pullback. All geometric factors
share the support `S`, and the product agrees with the pullback up to a
monomial shift and nonzero scalar. Only the resulting equality of supports
is required. -/
structure PowerProduct {ι : Type*} [Fintype ι] (m : ℕ)
    (F : AddMonoidAlgebra K (Vec n)) (G : ι → AddMonoidAlgebra K (Vec n))
    (S : Finset (Vec n)) (shift : Vec n) : Prop where
  nonempty : S.Nonempty
  common : ∀ i, (G i).coeff.support = S
  product : (∏ i, G i).coeff.support =
    F.coeff.support.image (fun x ↦ shift + m • x)

/-- The vertex scaling in Lemma 7.1 for a product with common support. -/
theorem PowerProduct.scale {ι : Type*} [Fintype ι] {m : ℕ}
    {F : AddMonoidAlgebra K (Vec n)} {G : ι → AddMonoidAlgebra K (Vec n)}
    {S : Finset (Vec n)} {shift : Vec n} (h : PowerProduct m F G S shift)
    (hm : m ≠ 0) {a : Vec n} (ha : Vertex F.coeff.support a) :
    ∃ z ∈ S, Fintype.card ι • z = shift + m • a := by
  obtain ⟨ha, u, hu⟩ := ha
  let w := refineWeight u
  obtain ⟨z, hz, hw⟩ := S.exists_max_image w h.nonempty
  have hlead (i : ι) : Leading w (G i).coeff.support z := by
    rw [h.common]
    exact ⟨hz, hw⟩
  have hprod := Leading.prod (refineWeight_injective u) G hlead Finset.univ
  rw [h.product, Finset.card_univ] at hprod
  refine ⟨z, hz, ?_⟩
  obtain ⟨b, hb, eb⟩ := Finset.mem_image.mp hprod.1
  have hle := hprod.2 _ (Finset.mem_image_of_mem (fun x ↦ shift + m • x) ha)
  rw [← eb] at hle ⊢
  by_cases hba : b = a
  · rw [hba]
  · have hlt := nsmul_lt_nsmul_right hm (refineWeight_lt u (hu b hb hba))
    rw [map_add, map_add, map_nsmul, map_nsmul] at hle
    exact False.elim ((add_lt_add_right hlt _).not_ge hle)



/-- In a normalized equation for a component, translation by a stabilizer
acts by a scalar. A primitive root is specified by its order in the unit
group. -/
def ScalarOn (g : AddMonoidAlgebra K (Vec n)) (ζ : Kˣ)
    (H : AddSubgroup (Vec n)) : Prop :=
  ∀ u ∈ H, ∃ c : K, ∀ z : Vec n,
    (↑(ζ ^ dotProduct z u) : K) * g.coeff z = c * g.coeff z

theorem ScalarOn.annihilates {g : AddMonoidAlgebra K (Vec n)} {ζ : Kˣ}
    {H : AddSubgroup (Vec n)} (h : ScalarOn g ζ H) {a b : Vec n}
    (ha : a ∈ g.coeff.support) (hb : b ∈ g.coeff.support) {u : Vec n} (hu : u ∈ H) :
    (orderOf ζ : ℤ) ∣ dotProduct (a - b) u := by
  obtain ⟨c, hc⟩ := h u hu
  have he : ζ ^ dotProduct b u = ζ ^ dotProduct a u := by
    apply Units.ext
    exact (mul_right_cancel₀ (Finsupp.mem_support_iff.mp hb) (hc b)).trans
      (mul_right_cancel₀ (Finsupp.mem_support_iff.mp ha) (hc a)).symm
  rw [sub_dotProduct]
  exact Int.modEq_iff_dvd.mp (zpow_eq_zpow_iff_modEq.mp he)

/-- From the product identity and scalar stabilizer action to the scaled
annihilator inclusion on the full vertex-difference lattice. The orbit size
`H.index` divides the number of factors because there can be several Galois
conjugate geometric factors on the base. -/
theorem PowerProduct.scaledAnnihilator {ι : Type*} [Fintype ι] {m : ℕ}
    {F : AddMonoidAlgebra K (Vec n)} {G : ι → AddMonoidAlgebra K (Vec n)}
    {S : Finset (Vec n)} {shift : Vec n} (h : PowerProduct m F G S shift)
    (hm : m ≠ 0) {ζ : Kˣ} (hζ : orderOf ζ = m)
    {H : AddSubgroup (Vec n)} (hc : H.index ∣ Fintype.card ι)
    {j : ι} (hH : ScalarOn (G j) ζ H) :
    ScaledAnnihilator (vertexLattice F.coeff.support) H m := by
  obtain ⟨r, hr⟩ := hc
  intro v hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨a, b, ha, hb, rfl⟩ := hv
    obtain ⟨x, hx, ex⟩ := h.scale hm ha
    obtain ⟨y, hy, ey⟩ := h.scale hm hb
    refine ⟨r • (x - y), ?_, ?_⟩
    · rw [natCast_zsmul, natCast_zsmul, smul_smul, ← hr, smul_sub, ex, ey,
        add_sub_add_left_eq_sub, smul_sub]
    · intro u hu
      rw [smul_dotProduct, nsmul_eq_mul]
      apply dvd_mul_of_dvd_right
      rw [← hζ]
      exact hH.annihilates (by rwa [h.common]) (by rwa [h.common]) hu
  | zero => exact ⟨0, by simp, fun _ _ ↦ by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨x, hx, hx'⟩ := ha
    obtain ⟨y, hy, hy'⟩ := hb
    refine ⟨x + y, by rw [smul_add, hx, hy, smul_add], ?_⟩
    intro u hu
    rw [add_dotProduct]
    exact dvd_add (hx' u hu) (hy' u hu)
  | smul c a _ ha =>
    obtain ⟨x, hx, hx'⟩ := ha
    refine ⟨c • x, by rw [smul_comm, hx, smul_comm], ?_⟩
    intro u hu
    rw [smul_dotProduct]
    exact dvd_mul_of_dvd_right (hx' u hu) c

/-- In the transitive deck action above a fixed base component, the stabilizer
index is the number of components in its orbit. -/
theorem stabilizer_index {X : Type*} [Fintype X] [AddAction (Vec n) X]
    [AddAction.IsPretransitive (Vec n) X] (x : X) :
    (AddAction.stabilizer (Vec n) x).index = Fintype.card X := by
  rw [AddSubgroup.index_eq_card,
      ← Nat.card_congr (AddAction.orbitEquivQuotientStabilizer (Vec n) x),
      AddAction.orbit_eq_univ, Nat.card_univ, Nat.card_eq_fintype_card]

/-- Power pullback presentation for one deck orbit `X` and finitely many
conjugates indexed by `σ`. We keep the hypothesis on normalized equations
explicit so that the geometric factorization step is separate. -/
structure ComponentPresentation {σ X : Type*} [Fintype σ] [Fintype X]
    [AddAction (Vec n) X] (m : ℕ) (F : AddMonoidAlgebra K (Vec n))
    (G : σ × X → AddMonoidAlgebra K (Vec n)) : Prop where
  product : ∃ S shift, PowerProduct m F G S shift
  stabilizers : ∃ (ζ : Kˣ) (k : σ), orderOf ζ = m ∧
    ∀ x : X, ScalarOn (G (k, x)) ζ (AddAction.stabilizer (Vec n) x)

variable {σ X : Type*} [Fintype σ] [Fintype X] [AddAction (Vec n) X]
  [AddAction.IsPretransitive (Vec n) X] {m : ℕ} {F : AddMonoidAlgebra K (Vec n)}
  {G : σ × X → AddMonoidAlgebra K (Vec n)}

theorem ComponentPresentation.scaledAnnihilator (h : ComponentPresentation m F G)
    (hm : m ≠ 0) (x : X) :
    ScaledAnnihilator (vertexLattice F.coeff.support) (AddAction.stabilizer (Vec n) x) m := by
  obtain ⟨S, shift, hp⟩ := h.product
  obtain ⟨ζ, k, hζ, hz⟩ := h.stabilizers
  refine hp.scaledAnnihilator hm hζ ?_ (hz x)
  rw [stabilizer_index, Fintype.card_prod]
  exact dvd_mul_left _ _

/-- From normalized equations to the orbit equality at the end of Lemma 7.1. -/
theorem ComponentPresentation.orbit (h : ComponentPresentation m F G)
    (hm : m ≠ 0) {d e : ℕ} (s : SmithRows (vertexLattice F.coeff.support) d e)
    (L : Submodule ℤ (Vec n)) (x : X) :
    AddAction.orbit (L ⊔ multiples n e).toAddSubgroup x =
      AddAction.orbit L.toAddSubgroup x :=
  s.orbit hm (h.scaledAnnihilator hm x) L



/-- The product condition can be checked using an ordinary Laurent
factorization, allowing any unit consisting of a monomial times a scalar. -/
theorem PowerProduct.of_pull {ι : Type*} [Fintype ι]
    {G' : ι → Laurent K n} {S : Finset (Vec n)} {shift : Vec n}
    (hm : m ≠ 0) {r : K} (hr : r ≠ 0)
    (hprod : (∏ i, G' i) = single shift r * pull ((m : ℤ) • (1 : Mat n)) F)
    (hne : S.Nonempty) (hs : ∀ i, (G' i).coeff.support = S) :
    PowerProduct m F G' S shift := by
  refine ⟨hne, hs, ?_⟩
  let U := (m : ℤ) • (1 : Mat n)
  have hU : U.det ≠ 0 := by
    unfold U
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ (Int.natCast_ne_zero.mpr hm)
  rw [hprod, support_coeff_single_mul_eq_image _ (fun y ↦ by simp [hr])
      (IsAddLeftRegular.all shift)]
  change (mapDomain U.vecMulLinear.toAddMonoidHom F).coeff.support.image _ = _
  rw [coeff_mapDomain, Finsupp.mapDomain_support_of_injective (exponent_injective hU),
    Finset.image_image]
  apply Finset.image_congr
  intro v _
  change shift + Matrix.vecMul v U = shift + m • v
  unfold U
  rw [Matrix.vecMul_smul, Matrix.vecMul_one, natCast_zsmul]

/-- Exact normalized deck equations over a field containing a primitive
`m`-th root. The factors above a conjugate are indexed in a common deck
orbit. Coefficients of conjugate equations have the same vanishing pattern.
The unit `c` permits different scalar normalizations of the factors. -/
theorem ComponentPresentation.of_deck [Nonempty X] (hm : m ≠ 0)
    {ζ : Kˣ} (hζ : orderOf ζ = m) (k : σ)
    {r : K} (hr : r ≠ 0) {shift : Vec n}
    (hprod : (∏ i, G i) = single shift r * pull ((m : ℤ) • (1 : Mat n)) F)
    (hne : ∀ x, G (k, x) ≠ 0)
    (hconj : ∀ l x z, (G (l, x)).coeff z = 0 ↔ (G (k, x)).coeff z = 0)
    (hdeck : ∀ (u : Vec n) (x : X), ∃ c : Kˣ, ∀ z : Vec n,
      (↑(ζ ^ dotProduct z u) : K) * (G (k, x)).coeff z =
      (c : K) * (G (k, u +ᵥ x)).coeff z) :
    ComponentPresentation m F G := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  constructor
  · refine ⟨(G (k, x₀)).coeff.support, shift, PowerProduct.of_pull hm hr hprod ?_ ?_⟩
    · rw [Finsupp.support_nonempty_iff, Ne, coeff_eq_zero]
      exact hne _
    · rintro ⟨l, x⟩
      obtain ⟨u, hu⟩ := AddAction.exists_vadd_eq (Vec n) x x₀
      obtain ⟨c, hc⟩ := hdeck u x
      ext z
      simp only [Finsupp.mem_support_iff, ne_eq, hconj]
      have e := congrArg (· = (0 : K)) (hc z)
      simpa [hu, zpow_ne_zero _ ζ.ne_zero] using not_congr (Iff.of_eq e)
  · refine ⟨ζ, k, hζ, ?_⟩
    intro x u hu
    obtain ⟨c, hc⟩ := hdeck u x
    rw [AddAction.mem_stabilizer_iff.mp hu] at hc
    exact ⟨c, hc⟩

/-- Under this presentation, the list in Theorem A preserves the orbit of
every component under every further cover compatible with the direction. -/
theorem ComponentPresentation.finite_list (h : ComponentPresentation m F G)
    (hm : m ≠ 0) {d e : ℕ} (s : SmithRows (vertexLattice F.coeff.support) d e) (he : 0 < e) :
    ∃ matrices : Finset (Mat n), (∀ U ∈ matrices, U.det ≠ 0) ∧
      ∀ a : Vec n, ∃ U ∈ matrices, U.mulVecLin.range = lattice e a ∧
        ∃ b : Vec n, U.mulVec b = a ∧ ∀ L : Submodule ℤ (Vec n), b ∈ L →
          ∀ x : X, AddAction.orbit U.mulVecLin.range.toAddSubgroup x =
            AddAction.orbit (L.map U.mulVecLin).toAddSubgroup x := by
  obtain ⟨matrices, hdet, ha⟩ := finite_isogenies (n := n) he
  refine ⟨matrices, hdet, fun a ↦ ?_⟩
  obtain ⟨U, hU, hL, b, hb⟩ := ha a
  exact ⟨U, hU, hL, b, hb, fun _ hl x ↦ s.orbit_map hm (h.scaledAnnihilator hm x) hL hb hl⟩

end Vertices



section Transitivity

open AddMonoidAlgebra

variable {K : Type*} [Field K] {n m : ℕ} {ζ : Kˣ} {u : Vec n}

/-- The coefficient rule for translating a Laurent polynomial by
`(ζ^(u₁), …, ζ^(uₙ))`. -/
def Twist (ζ : Kˣ) (u : Vec n) (P Q : Laurent K n) : Prop :=
  ∀ a, (↑(ζ ^ dotProduct a u) : K) * P.coeff a = Q.coeff a

theorem Twist.support {P Q : Laurent K n} (h : Twist ζ u P Q) :
    P.coeff.support = Q.coeff.support := by
  ext a
  rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, ← h]
  simp [zpow_ne_zero _ ζ.ne_zero]

theorem Twist.mul {P Q P' Q' : Laurent K n} (h : Twist ζ u P Q)
    (h' : Twist ζ u P' Q') : Twist ζ u (P * P') (Q * Q') := by
  intro a
  simp only [coeff_mul, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr h.support (fun v _ ↦ Finset.sum_congr h'.support (fun w _ ↦ ?_))
  by_cases hv : v + w = a
  · subst a
    rw [ite_eq_left rfl, ite_eq_left rfl, add_dotProduct, zpow_add, Units.val_mul, ← h v, ← h' w]
    ac_rfl
  · rw [ite_eq_right hv, ite_eq_right hv, mul_zero]

theorem Twist.prod {ι : Type*} {P Q : ι → Laurent K n}
    (h : ∀ i, Twist ζ u (P i) (Q i)) (s : Finset ι) :
    Twist ζ u (∏ i ∈ s, P i) (∏ i ∈ s, Q i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    intro a
    by_cases ha : a = 0
    · simp [ha]
    · have h0 : (1 : Laurent K n).coeff a = 0 := by
        rw [← Finsupp.notMem_support_iff, support_coeff_one]
        simpa only [Finset.mem_zero] using ha
      rw [h0, mul_zero]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i).mul ih

/-- A Laurent polynomial fixed by all deck translations descends to the
power map. This is a coefficient argument and uses no Galois descent theorem. -/
theorem pull_of_invariant (hm : m ≠ 0) (hζ : orderOf ζ = m) {P : Laurent K n}
    (h : ∀ u, Twist ζ u P P) :
    ∃ Q : Laurent K n, pull ((m : ℤ) • (1 : Mat n)) Q = P := by
  let U := (m : ℤ) • (1 : Mat n)
  have hU : U.det ≠ 0 := by
    unfold U
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ (Int.natCast_ne_zero.mpr hm)
  have hsub : (P.coeff.support : Set (Vec n)) ⊆ Set.range U.vecMulLinear.toAddMonoidHom := by
    intro v hv
    have hdiv (i : Fin n) : (m : ℤ) ∣ v i := by
      have he := h (Pi.single i 1) v
      rw [dotProduct_single_one] at he
      have he' : ζ ^ (0 : ℤ) = ζ ^ v i := by
        apply Units.ext
        apply mul_right_cancel₀ (Finsupp.mem_support_iff.mp hv)
        rw [he, zpow_zero, Units.val_one, one_mul]
      simpa only [hζ, sub_zero] using Int.modEq_iff_dvd.mp (zpow_eq_zpow_iff_modEq.mp he')
    choose w hw using hdiv
    refine ⟨w, ?_⟩
    change Matrix.vecMul w ((m : ℤ) • (1 : Mat n)) = v
    rw [Matrix.vecMul_smul, Matrix.vecMul_one]
    exact funext fun i ↦ (hw i).symm
  exact ⟨_, mapDomain_comapDomain hsub (exponent_injective hU)⟩

variable {X : Type*} [Fintype X] [AddAction (Vec n) X]

omit [Fintype X] in
/-- The product over any union of deck orbits descends. -/
theorem descend_product (hm : m ≠ 0) (hζ : orderOf ζ = m) {G : X → Laurent K n}
    (h : ∀ u : Vec n, ∀ x : X, Twist ζ u (G x) (G (u +ᵥ x)))
    (s : Finset X) (hs : ∀ (u : Vec n) (x : X), x ∈ s ↔ u +ᵥ x ∈ s) :
    ∃ Q : Laurent K n, pull ((m : ℤ) • (1 : Mat n)) Q = ∏ x ∈ s, G x := by
  apply pull_of_invariant hm hζ
  intro u
  have he : (∏ x ∈ s, G (u +ᵥ x)) = ∏ x ∈ s, G x :=
    Finset.prod_equiv (AddAction.toPerm u) (hs u) (fun _ _ ↦ rfl)
  have ht := Twist.prod (h u) s
  rw [he] at ht
  exact ht

/-- Deck transitivity above a geometrically irreducible factor. The factors
are normalized so deck translation acts without a scalar. In particular
this holds when each has constant term one. -/
theorem deck_transitive (hm : m ≠ 0) (hζ : orderOf ζ = m)
    {P : Laurent K n} (hp : Irreducible P) {G : X → Laurent K n}
    (hn : ∀ x, ¬IsUnit (G x))
    (hprod : pull ((m : ℤ) • (1 : Mat n)) P = ∏ x, G x)
    (h : ∀ u : Vec n, ∀ x : X, Twist ζ u (G x) (G (u +ᵥ x))) :
    AddAction.IsPretransitive (Vec n) X := by
  classical
  let U := (m : ℤ) • (1 : Mat n)
  have hU : U.det ≠ 0 := by
    unfold U
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ (Int.natCast_ne_zero.mpr hm)
  refine ⟨fun x y ↦ ?_⟩
  let s := (AddAction.orbit (Vec n) x).toFinset
  have hs (u : Vec n) (z : X) : z ∈ s ↔ u +ᵥ z ∈ s := by
    simp only [s, Set.mem_toFinset]
    refine ⟨AddAction.mem_orbit_of_mem_orbit u, fun hz ↦ ?_⟩
    simpa using AddAction.mem_orbit_of_mem_orbit (-u) hz
  obtain ⟨A, hA⟩ := descend_product hm hζ h s hs
  obtain ⟨B, hB⟩ := descend_product hm hζ h sᶜ (by
    intro u z
    simpa only [Finset.mem_compl] using not_congr (hs u z))
  have hp' : P = A * B := by
    apply pull_injective hU
    unfold U
    rw [map_mul, hA, hB, Finset.prod_mul_prod_compl, hprod]
  have hx : x ∈ s := Set.mem_toFinset.mpr (AddAction.mem_orbit_self x)
  have hy : y ∈ s := by
    by_contra hy
    rcases hp.isUnit_or_isUnit hp' with h1 | h2
    · apply hn x
      apply isUnit_of_dvd_unit (Finset.dvd_prod_of_mem G hx)
      rw [← hA]
      exact h1.map _
    · apply hn y
      apply isUnit_of_dvd_unit (Finset.dvd_prod_of_mem G (Finset.mem_compl.mpr hy))
      rw [← hB]
      exact h2.map _
  exact AddAction.mem_orbit_iff.mp (Set.mem_toFinset.mp hy)

end Transitivity


section Components

open AddMonoidAlgebra

variable {K : Type*} [Field K] {n m d e : ℕ} {σ X : Type*}
  [Fintype σ] [Fintype X] [Nonempty X] [AddAction (Vec n) X]

/-- Normalized geometric data on a common power cover in §7.2.
`F` is the base equation, `P` one geometric factor and `G (k, x)` the factors
above `P`. The first index of `G` runs through the conjugates of `P`. The
conjugate factors are indexed so that corresponding equations have the same
support. The deck action on the chosen fibre has the coefficient rule for
factors with constant term one.

Producing these data from an arbitrary irreducible Laurent polynomial over
a number field is separate from the results here. Transitivity, the scaling
of vertex differences and the exponent bound are *conclusions*. -/
structure DeckData (F P : Laurent K n) (G : σ × X → Laurent K n) (k : σ)
    (ζ : Kˣ) (m : ℕ) : Prop where
  positive : m ≠ 0
  primitive : orderOf ζ = m
  irreducible : Irreducible P
  nonunit : ∀ x, ¬IsUnit (G (k, x))
  fibre : pull ((m : ℤ) • (1 : Mat n)) P = ∏ x, G (k, x)
  total : ∃ (shift : Vec n) (r : K), r ≠ 0 ∧
    (∏ i, G i) = single shift r * pull ((m : ℤ) • (1 : Mat n)) F
  conjugate : ∀ l x z, (G (l, x)).coeff z = 0 ↔ (G (k, x)).coeff z = 0
  deck : ∀ u : Vec n, ∀ x : X, Twist ζ u (G (k, x)) (G (k, u +ᵥ x))

variable {F P : Laurent K n} {G : σ × X → Laurent K n} {k : σ} {ζ : Kˣ}

omit [Nonempty X] in
theorem DeckData.transitive (h : DeckData F P G k ζ m) :
    AddAction.IsPretransitive (Vec n) X :=
  deck_transitive h.positive h.primitive h.irreducible h.nonunit h.fibre h.deck

theorem DeckData.presentation (h : DeckData F P G k ζ m) :
    ComponentPresentation m F G := by
  let _ := h.transitive
  obtain ⟨shift, r, hr, hprod⟩ := h.total
  refine ComponentPresentation.of_deck h.positive h.primitive k hr hprod ?_ h.conjugate ?_
  · intro x hx
    have hU : ((m : ℤ) • (1 : Mat n)).det ≠ 0 := by
      rw [Matrix.det_smul, Matrix.det_one, mul_one]
      exact pow_ne_zero _ (Int.natCast_ne_zero.mpr h.positive)
    apply h.irreducible.ne_zero
    apply pull_injective hU
    rw [h.fibre, map_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ x) hx
  · intro u x
    exact ⟨1, fun z ↦ by rw [h.deck u x z, Units.val_one, one_mul]⟩

/-- A single list of isogenies works for every compatible further cover
in a normalized geometric presentation. No lower bound on the length of
a relation is used for this step. -/
theorem DeckData.finite_list (h : DeckData F P G k ζ m)
    (s : SmithRows (vertexLattice F.coeff.support) d e) (he : 0 < e) :
    ∃ matrices : Finset (Mat n), (∀ U ∈ matrices, U.det ≠ 0) ∧
      ∀ a : Vec n, ∃ U ∈ matrices, U.mulVecLin.range = lattice e a ∧
        ∃ b : Vec n, U.mulVec b = a ∧ ∀ L : Submodule ℤ (Vec n), b ∈ L →
          ∀ x : X, AddAction.orbit U.mulVecLin.range.toAddSubgroup x =
            AddAction.orbit (L.map U.mulVecLin).toAddSubgroup x := by
  let _ := h.transitive
  exact h.presentation.finite_list h.positive s he

/-- The comparison of the component maps on one fibre is bijective and
commutes with every action for which the two projections are equivariant.
For a Galois action on a single fibre one takes the stabilizer of the base
component. The identification of geometric fibres with the two indicated
orbit relations is an explicit hypothesis. -/
theorem DeckData.comparison (h : DeckData F P G k ζ m)
    (s : SmithRows (vertexLattice F.coeff.support) d e) (L : Submodule ℤ (Vec n))
    {Y Z : Type*} (p : X → Y) (q : X → Z) (f : Y → Z)
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (hf : ∀ x, f (p x) = q x)
    (hL : ∀ x y, p x = p y ↔ x ∈ AddAction.orbit L.toAddSubgroup y)
    (hLe : ∀ x y, q x = q y ↔ x ∈ AddAction.orbit (L ⊔ multiples n e).toAddSubgroup y)
    {Γ : Type*} [SMul Γ X] [SMul Γ Y] [SMul Γ Z]
    (ep : ∀ (g : Γ) (x : X), p (g • x) = g • p x)
    (eqv : ∀ (g : Γ) (x : X), q (g • x) = g • q x) :
    Function.Bijective f ∧ ∀ (g : Γ) (y : Y), f (g • y) = g • f y := by
  let _ := h.transitive
  refine ⟨s.comparison_bijective h.positive (h.presentation.scaledAnnihilator h.positive)
    L p q f hp hq hf hL hLe, ?_⟩
  intro g y
  obtain ⟨x, rfl⟩ := hp y
  rw [← ep, hf, hf, eqv]

end Components

end Schinzel.Smith
