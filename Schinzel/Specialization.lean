module

public import Schinzel.TorsionZeros
public import Schinzel.FactorCount
public import Schinzel.Reduced

@[expose] public section

/-! # From individual factors to the factorization in Theorem A -/

noncomputable section
namespace Schinzel
open Matrix LaurentPolynomial
variable {K : Type*} [Field K] {n : ℕ}

/-- The assertion holds off a finite union of proper rational hyperplanes. -/
def Outside (P : Vec n → Prop) := ∃ S : Finset (Vec n), ∀ a, Generic S a → P a

variable {p q : Vec n → Prop}

theorem Outside.mono (h : Outside p) (hp : ∀ a, p a → q a) : Outside q := by
  obtain ⟨S,hS⟩ := h
  exact ⟨S,fun a ha => hp a (hS a ha)⟩

theorem Outside.and (h : Outside p) (h' : Outside q) : Outside (fun a => p a ∧ q a) := by
  obtain ⟨S,hS⟩ := h
  obtain ⟨T,hT⟩ := h'
  refine ⟨S ∪ T, fun a ha => ⟨hS a ?_,hT a ?_⟩⟩
  · exact fun v hv => ha v (Finset.mem_union_left _ hv)
  · exact fun v hv => ha v (Finset.mem_union_right _ hv)

theorem Outside.all {ι : Type*} {s : Finset ι} {P : ι → Vec n → Prop}
    (h : ∀ i ∈ s, Outside (P i)) : Outside (fun a => ∀ i ∈ s, P i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | @insert i s _ ih =>
    exact ((h i (Finset.mem_insert_self ..)).and
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).mono (by simp)

theorem Outside.list {ι : Type*} {l : List ι} {P : ι → Vec n → Prop}
    (h : ∀ i ∈ l, Outside (P i)) : Outside (fun a => ∀ i ∈ l, P i a) := by
  classical
  simpa using Outside.all (P := P) (s := l.toFinset) (by simpa using h)

theorem Outside.descend {U : Mat n} (hU : U.det ≠ 0) (h : Outside p) :
    Outside (fun a => ∀ b, U.mulVec b = a → p b) := by
  obtain ⟨S,hS⟩ := h
  obtain ⟨T,hT⟩ := transfer_generic U hU S
  refine ⟨T, ?_⟩
  rintro _ ha b rfl
  exact hS b (hT b ha)

/-- A single list indexes both factorizations. The units need not be chosen. -/
structure Induces (F : Laurent K n) (a : Vec n) (U : Mat n) (b : Vec n)
    (l : List (Laurent K n)) : Prop where
  direction : U.mulVec b = a
  nonzero : spec a F ≠ 0
  source : Associated (pull U F) l.prod
  factors : ∀ J ∈ l, Irreducible J
  surviving : ∀ J ∈ l, spec b J ≠ 0 ∧ Irreducible (core (spec b J))
  distinct : l.Pairwise (fun J R => ¬Associated (core (spec b J)) (core (spec b R)))
  target : Associated (core (spec a F)) (l.map (fun J => core (spec b J))).prod

/-- Common-zero input over the algebraic closure of the coefficient field. -/
def CommonZeros (K : Type*) [Field K] (n : ℕ) : Prop :=
  ∀ J R : Laurent K n, Irreducible J → Irreducible R → ¬Associated J R →
    Outside (fun b => ∀ x : (AlgebraicClosure K)ˣ,
      eval₂ (algebraMap K (AlgebraicClosure K)) x (spec b J) = 0 →
      eval₂ (algebraMap K (AlgebraicClosure K)) x (spec b R) = 0 →
      ∃ k : ℕ, 0 < k ∧ x ^ k = 1)


theorem squarefree_list {l : List (Laurent K n)} (hs : Squarefree l.prod)
    (hi : ∀ J ∈ l, Irreducible J) :
    l.Pairwise (fun J R => ¬Associated J R) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    rw [List.prod_cons] at hs
    constructor
    · intro b hb he
      exact (hi a List.mem_cons_self).not_isUnit
        (hs a (mul_dvd_mul dvd_rfl (he.dvd.trans (List.dvd_prod hb))))
    · exact ih (hs.squarefree_of_dvd (dvd_mul_left _ _))
        fun J h => hi J (List.mem_cons_of_mem _ h)

/-- One common exceptional set for all the pairs in a finite factorization. -/
theorem separate_list (hc : CommonZeros K n) {l : List (Laurent K n)}
    (hi : ∀ J ∈ l, Irreducible J) (hd : l.Pairwise (fun J R => ¬Associated J R)) :
    Outside (fun b => l.Pairwise (fun J R =>
      IsCoprime (core (spec b J)) (core (spec b R)))) := by
  induction l with
  | nil => exact ⟨∅, fun _ _ => .nil⟩
  | cons J l ih =>
    obtain ⟨hj,hi'⟩ := List.forall_mem_cons.mp hi
    obtain ⟨separate,hd'⟩ := List.pairwise_cons.mp hd
    have h : Outside (fun b => ∀ R ∈ l, IsCoprime (core (spec b J)) (core (spec b R))) := by
      apply Outside.list
      intro R hr
      have hn : Outside (fun b => spec b J ≠ 0 ∧ spec b R ≠ 0) :=
        Outside.and ⟨collisionSet J,fun _ => spec_ne_zero hj.ne_zero⟩
          ⟨collisionSet R,fun _ => spec_ne_zero (hi' _ hr).ne_zero⟩
      exact (hn.and (hc J R hj (hi' R hr) (separate R hr))).mono
        fun _ H => ((isCore_core H.1.1).isCoprime_iff (isCore_core H.1.2)).mpr H.2
    exact (h.and (ih hi' hd')).mono fun _ H => List.pairwise_cons.mpr H


/-- §7.6 for one isogeny. Factors are chosen before the direction. -/
theorem fixed_isogeny_of_separation [CharZero K] {F : Laurent K n} {U : Mat n} {e : ℕ}
    (hf : Irreducible F) (hu : U.det ≠ 0) (hcount : CountComparison F e)
    (hsep : ∀ l : List (Laurent K n), (∀ J ∈ l, Irreducible J) →
      (∀ J ∈ l, J ∣ pull U F) → l.Pairwise (fun J R => ¬Associated J R) →
      Outside (fun b => (∀ J ∈ l, Irreducible (core (spec b J))) →
        l.Pairwise (fun J R => ¬Associated (core (spec b J)) (core (spec b R)))))
    (hline : ∀ J : Laurent K n, Irreducible J → J ∣ pull U F →
      Outside (fun b => StableAlong J b → Irreducible (core (spec b J)))) :
    ∃ l : List (Laurent K n), Outside fun a =>
      U.mulVecLin.range = lattice e a → ∀ b, U.mulVec b = a → Induces F a U b l := by
  obtain ⟨l,hi,ha⟩ := exists_factorization (pull_ne_zero hu hf.ne_zero)
  have d : ∀ J ∈ l, J ∣ pull U F :=
    fun _ hj => (List.dvd_prod hj).trans ha.symm.dvd
  have hs := (squarefree_pull hu hf).squarefree_of_dvd ha.symm.dvd
  have hsep := hsep l hi d (squarefree_list hs hi)
  have he : Outside (fun b => ∀ J ∈ l, spec b J ≠ 0 ∧
      (StableAlong J b → Irreducible (core (spec b J)))) := by
    apply Outside.list
    intro J hj
    exact Outside.and ⟨collisionSet J,fun _ => spec_ne_zero (hi _ hj).ne_zero⟩
      (hline J (hi _ hj) (d _ hj))
  have hn : Outside (fun a => spec a F ≠ 0) :=
    ⟨collisionSet F,fun _ => spec_ne_zero hf.ne_zero⟩
  refine ⟨l, (hn.and ((he.and hsep).descend hu)).mono ?_⟩
  intro a H hU b hb
  obtain ⟨hmem,hpair⟩ := H.2 b hb
  have hir (J) (hj : J ∈ l) : Irreducible (core (spec b J)) :=
    (hmem J hj).2 (stable_of_lattice hf.ne_zero hcount hu hU hb (hi J hj) (d J hj))
  refine ⟨hb,H.1,ha,hi,fun J hj => ⟨(hmem J hj).1, hir J hj⟩, ?_, ?_⟩
  · exact hpair hir
  · have hp := ha.map (spec b)
    rw [spec_pull, hb, map_list_prod] at hp
    exact core_prod l H.1 hp


theorem fixed_isogeny [CharZero K] {F : Laurent K n} {U : Mat n} {e : ℕ}
    (hf : Irreducible F) (hu : U.det ≠ 0) (hcount : CountComparison F e)
    (hz : CommonZeros K n)
    (hline : ∀ J : Laurent K n, Irreducible J → J ∣ pull U F →
      Outside (fun b => StableAlong J b → Irreducible (core (spec b J)))) :
    ∃ l : List (Laurent K n), Outside fun a =>
      U.mulVecLin.range = lattice e a → ∀ b, U.mulVec b = a → Induces F a U b l := by
  apply fixed_isogeny_of_separation hf hu hcount _ hline
  intro l hi _ hpair
  refine (separate_list hz hi hpair).mono ?_
  intro b hp hir
  exact List.Pairwise.imp_of_mem (fun {_ _} hj _ hc hass =>
    (hir _ hj).not_isUnit (hc.isUnit_of_dvd hass.dvd)) hp

/-- A finite set of integral isogenies with the prescribed image lattices.
The cutoff is uniform in the specialization direction. -/
def FiniteRule (F : Laurent K n) (e : ℕ) : Prop :=
  ∃ s : Finset (Mat n), (∀ U ∈ s, U.det ≠ 0) ∧
    ∃ N : ℕ, ∀ a : Vec n, NoShortRelation N a →
      ∃ U ∈ s, U.mulVecLin.range = lattice e a ∧ ∃ b l, Induces F a U b l

theorem finite_rule_of_fixed {F : Laurent K n} {e : ℕ} (he : 0 < e)
    (H : ∀ U : Mat n, U.det ≠ 0 → ∃ l : List (Laurent K n), Outside fun a =>
      U.mulVecLin.range = lattice e a → ∀ b, U.mulVec b = a → Induces F a U b l) :
    FiniteRule F e := by
  classical
  obtain ⟨s, hs, ha⟩ := finite_isogenies (n := n) he
  refine ⟨s, hs, (eventually_generic_iff _).mp ?_⟩
  have hall : Outside (fun a => ∀ U ∈ s, U.mulVecLin.range = lattice e a →
      ∀ b, U.mulVec b = a → ∃ l, Induces F a U b l) := by
    apply Outside.all
    intro U hu
    obtain ⟨l, h⟩ := H U (hs U hu)
    exact h.mono fun _ h' hlat b hb => ⟨l, h' hlat b hb⟩
  apply hall.mono
  intro a h
  obtain ⟨U, hu, hU, b, hb⟩ := ha a
  exact ⟨U, hu, hU, b, h U hu hU b hb⟩

theorem finite_rule_of_inputs [CharZero K] {F : Laurent K n} {e : ℕ}
    (hf : Irreducible F) (he : 0 < e) (hc : CountComparison F e)
    (hz : CommonZeros K n)
    (hl : ∀ U : Mat n, U.det ≠ 0 → ∀ J : Laurent K n, Irreducible J → J ∣ pull U F →
      Outside (fun b => StableAlong J b → Irreducible (core (spec b J)))) :
    FiniteRule F e := by
  exact finite_rule_of_fixed he fun U hu => fixed_isogeny hf hu hc hz (hl U hu)

end Schinzel

namespace Schinzel
variable {K : Type*} [Field K] {n : ℕ}

/-- For an irreducible equation, exclusion of torsion factors is equivalent
to exclusion of divisibility into any nonconstant character minus one. -/
def NonTorsion (F : Laurent K n) : Prop :=
  ∀ v : Vec n, v ≠ 0 → ¬ F ∣ AddMonoidAlgebra.single v 1 - 1

/-- The first conclusion of Theorem A, without a prescribed image lattice. -/
def FactorizationRule (F : Laurent K n) : Prop :=
  ∃ s : Finset (Mat n), (∀ U ∈ s, U.det ≠ 0) ∧
    ∃ N : ℕ, ∀ a : Vec n, NoShortRelation N a → ∃ U ∈ s, ∃ b l, Induces F a U b l

theorem FiniteRule.forget {F : Laurent K n} {e : ℕ} (h : FiniteRule F e) :
    FactorizationRule F := by
  obtain ⟨s, hs, N, ha⟩ := h
  refine ⟨s, hs, N, fun a h => ?_⟩
  obtain ⟨U, hU, -, h⟩ := ha a h
  exact ⟨U, hU, h⟩

end Schinzel
