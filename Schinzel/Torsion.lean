module

public import Schinzel.Laurent
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Localization.Ideal

@[expose] public section

/-!
# Removing roots of unity with their multiplicities

Over a field, a Laurent polynomial in one variable is supported on torsion
zeros precisely when it divides a product of the binomials T^m - 1, m > 0.
Repeated entries in the product are allowed. The relation `IsCore P C` avoids
choosing a normalization for the unit ambiguity in P°.
-/

noncomputable section
namespace Schinzel
open LaurentPolynomial
variable {K : Type*} [Field K]

/-- Localization at the powers of X preserves the principal ideal property. -/
theorem laurent_pid (K : Type*) [Field K] : IsPrincipalIdealRing (LaurentPolynomial K) := by
  constructor
  intro I
  obtain ⟨p, hp⟩ := Submodule.IsPrincipal.principal (I.under (Polynomial K))
  change I.under (Polynomial K) = Ideal.span {p} at hp
  refine ⟨algebraMap (Polynomial K) (LaurentPolynomial K) p, ?_⟩
  have hm := IsLocalization.map_under (Submonoid.powers (Polynomial.X : Polynomial K))
    (LaurentPolynomial K) I
  rw [hp, Ideal.map_span, Set.image_singleton] at hm
  exact hm.symm

def binom (j : ℕ) : LaurentPolynomial K := T (j+1 : ℕ) - 1

def TorsionOnly (P : LaurentPolynomial K) : Prop :=
  ∃ l : List ℕ, P ∣ (l.map binom).prod

def TorsionFreePart (P : LaurentPolynomial K) : Prop :=
  ∀ j, IsCoprime P (binom j)

structure IsCore (P C : LaurentPolynomial K) : Prop where
  free : TorsionFreePart C
  split : ∃ D, Associated P (C * D) ∧ TorsionOnly D

variable {P Q C E : LaurentPolynomial K}

theorem TorsionOnly.mul (h : TorsionOnly P) (k : TorsionOnly Q) : TorsionOnly (P * Q) := by
  obtain ⟨l,hl⟩ := h
  obtain ⟨r,hr⟩ := k
  exact ⟨l ++ r, by rw [List.map_append, List.prod_append]; exact mul_dvd_mul hl hr⟩

theorem TorsionFreePart.coprime (h : TorsionFreePart C) (ht : TorsionOnly P) :
    IsCoprime C P := by
  obtain ⟨l,hl⟩ := ht
  refine IsCoprime.of_isCoprime_of_dvd_right ?_ hl
  clear hl
  induction l with
  | nil => exact isCoprime_one_right
  | cons j l ih => rw [List.map_cons, List.prod_cons]; exact (h j).mul_right ih

theorem IsCore.dvd (h : IsCore P C) : C ∣ P := by
  obtain ⟨D,hd,_⟩ := h.split
  exact (dvd_mul_right _ D).trans hd.symm.dvd

theorem IsCore.greatest (h : IsCore P C) (hf : TorsionFreePart E) (hd : E ∣ P) : E ∣ C := by
  obtain ⟨D,he,ht⟩ := h.split
  exact (hf.coprime ht).dvd_of_dvd_mul_right (hd.trans he.dvd)

theorem IsCore.unique (h : IsCore P C) (h' : IsCore P E) : Associated C E :=
  dvd_dvd_iff_associated.mp ⟨h'.greatest h.free h.dvd, h.greatest h'.free h'.dvd⟩

theorem IsCore.transport (h : IsCore P C) (hQ : Associated Q P) : IsCore Q C := by
  obtain ⟨D,hd,ht⟩ := h.split
  exact ⟨h.free,D,hQ.trans hd,ht⟩

theorem IsCore.mul (h : IsCore P C) (h' : IsCore Q E) : IsCore (P * Q) (C * E) := by
  obtain ⟨D,hd,ht⟩ := h.split
  obtain ⟨D',hd',ht'⟩ := h'.split
  refine ⟨fun j => (h.free j).mul_left (h'.free j), D * D', ?_, ht.mul ht'⟩
  rw [mul_mul_mul_comm]
  exact hd.mul_mul hd'

theorem core_self (h : TorsionFreePart P) : IsCore P P :=
  ⟨h, 1, by rw [mul_one], [], dvd_refl _⟩

theorem core_one (ht : TorsionOnly P) : IsCore P 1 :=
  ⟨fun _ => isCoprime_one_left, P, by rw [one_mul], ht⟩

theorem exists_core (hp : P ≠ 0) : ∃ C, IsCore P C := by
  let _ := laurent_pid K
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hp rfl).elim
  | unit u hu => exact ⟨1, core_one ⟨[], hu.dvd⟩⟩
  | mul a i ha hi ih =>
    obtain ⟨Q,hQ⟩ := ih ha
    by_cases h : ∃ j, i ∣ binom j
    · obtain ⟨j,hj⟩ := h
      exact ⟨_, (core_one (P := i) ⟨[j], by simpa using hj⟩).mul hQ⟩
    · exact ⟨_, (core_self (P := i)
        (fun j => (hi.isCoprime_or_dvd _).resolve_right (fun hj => h ⟨j,hj⟩))).mul hQ⟩


/-- A representative of the non-torsion part, with value 0 at 0. -/
noncomputable def core (P : LaurentPolynomial K) : LaurentPolynomial K := by
  classical
  exact if h : P = 0 then 0 else Classical.choose (exists_core h)

theorem isCore_core (hp : P ≠ 0) : IsCore P (core P) := by
  unfold core
  rw [dite_eq_right hp]
  exact Classical.choose_spec (exists_core hp)

theorem IsCore.prod {ι : Type*} {p c : ι → LaurentPolynomial K} (l : List ι)
    (h : ∀ i ∈ l, IsCore (p i) (c i)) :
    IsCore (l.map p).prod (l.map c).prod := by
  induction l with
  | nil => exact core_self fun _ => isCoprime_one_left
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    exact (h a List.mem_cons_self).mul (ih fun i hi => h i (List.mem_cons_of_mem _ hi))

/-- Multiplicativity, including a possible overall Laurent unit. -/
theorem core_prod {ι : Type*} {p : ι → LaurentPolynomial K} (l : List ι)
    (hp : P ≠ 0) (h : Associated P (l.map p).prod) :
    Associated (core P) (l.map (fun i => core (p i))).prod := by
  apply (isCore_core hp).unique
  apply IsCore.transport _ h
  refine IsCore.prod l ?_
  intro i hi
  apply isCore_core
  intro hz
  have hd : p i ∣ (l.map p).prod := List.dvd_prod (List.mem_map_of_mem hi)
  rw [hz, zero_dvd_iff] at hd
  exact hp (h.eq_zero_iff.mpr hd)

end Schinzel
