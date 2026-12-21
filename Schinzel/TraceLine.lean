module

public import Schinzel.PrimitiveReciprocal
public import Schinzel.ReciprocalTrace

@[expose] public section

/-!
# The trace equation on a reciprocal line

Ordinarily a polynomial in T + 1/T can split after the substitution.
On the stable lines considered here, the reciprocal splitting theorem
prevents this additional factorization.
-/

noncomputable section
namespace Schinzel
open Polynomial NumberField
variable {K : Type*} [Field K] {P : LaurentPolynomial K} {f : K[X]}

theorem trace_irreducible_of_laurent (ha : Associated P (traceMap K f))
    (hp : Irreducible P) : Irreducible f := by
  have h := ha.irreducible hp
  refine ⟨fun hu => h.not_isUnit (hu.map _), ?_⟩
  intro g k he
  have hprod := congrArg (traceMap K) he
  rw [map_mul] at hprod
  exact (h.isUnit_or_isUnit hprod).imp traceMap_unit_iff.mp traceMap_unit_iff.mp

/-- A factor associated to a trace polynomial either is a unit or
accounts for the entire irreducible trace. -/
theorem trace_factor {A B : LaurentPolynomial K} (ha : Associated (A * B) (traceMap K f))
    (hf : Irreducible f) {g : K[X]} (hg : Associated A (traceMap K g)) :
    IsUnit A ∨ IsUnit B := by
  have hn : A * B ≠ 0 := ha.ne_zero_iff.mpr
    ((map_ne_zero_iff _ (traceMap_injective K)).mpr hf.ne_zero)
  by_cases hd : f ∣ g
  · right
    have hb : A * B ∣ A := ha.dvd.trans ((_root_.map_dvd (traceMap K) hd).trans hg.symm.dvd)
    apply isUnit_of_dvd_one
    apply (mul_dvd_mul_iff_left (left_ne_zero_of_mul hn)).mp
    rwa [mul_one]
  · left
    have hc := (hf.coprime_iff_not_dvd.mpr hd).map (traceMap K)
    exact hc.isUnit_of_dvd' ((dvd_mul_right A B).trans ha.dvd) hg.dvd

variable [CharZero K]

theorem laurent_iff_trace (ha : Associated P (traceMap K f)) (ht : TorsionFreePart P)
    (hs : ReciprocalSplit P) : Irreducible P ↔ Irreducible f := by
  refine ⟨trace_irreducible_of_laurent ha, fun hf => ?_⟩
  refine ⟨fun hu => hf.not_isUnit (traceMap_unit_iff.mp (ha.isUnit hu)), ?_⟩
  intro A B he
  have hfree (D : LaurentPolynomial K) (hd : D ∣ P) : TorsionFreePart D :=
    fun j => IsCoprime.of_isCoprime_of_dvd_left (ht j) hd
  rcases hs A B he with h | h
  · obtain ⟨g, hg⟩ := exists_trace_associate (hfree A ⟨B, he⟩) h
    rw [he] at ha
    exact trace_factor ha hf hg
  · obtain ⟨g, hg⟩ := exists_trace_associate (hfree B ⟨A, he.trans (mul_comm _ _)⟩) h
    rw [he, mul_comm] at ha
    exact (trace_factor ha hf hg).symm

variable {n : ℕ} {J : Laurent K n}

omit [CharZero K] in
private theorem reciprocal_specialization (he : Associated J (mirror J))
    {a : Vec n} (ha : spec a J ≠ 0) : Reciprocal (core (spec a J)) := by
  have h := he.map (spec a)
  rw [spec_mirror] at h
  exact (isCore_core ha).reciprocal_of_reciprocal ha h

section
variable {L : Type*} [Field L] [NumberField L] [IsTotallyReal L]

/-- The trace test is exact on generic stable reciprocal lines. -/
theorem trace_test (hn : 2 ≤ n) {F : Laurent L n} (hj : Irreducible F)
    (hr : FullRank F) (he : Associated F (mirror F)) :
    Outside (fun a => StableAlong F a →
      ∃ g : L[X], Associated (core (spec a F)) (traceMap L g) ∧
        (Irreducible (core (spec a F)) ↔ Irreducible g)) := by
  have hne : Outside (fun a => spec a F ≠ 0) :=
    ⟨collisionSet F, fun _ => spec_ne_zero hj.ne_zero⟩
  refine (hne.and (flipLines_real (by omega : 0 < n) F hj hr)).mono ?_
  rintro a ⟨ha, hs⟩ hst
  obtain ⟨g, hg⟩ := exists_trace_associate (isCore_core ha).free
    (reciprocal_specialization he ha)
  exact ⟨g, hg, laurent_iff_trace hg (isCore_core ha).free (hs hst)⟩

/-- Over a totally real number field the plane conjecture is precisely
the trace irreducibility problem on primitive stable reciprocal lines. -/
theorem theoremA_plane_iff_trace :
    TheoremA L 2 ↔ ∀ F : Laurent L 2, Irreducible F → FullRank F → Associated F (mirror F) →
      Outside (fun a => coordGcd a = 1 → StableAlong F a →
        ∃ g : L[X], Associated (core (spec a F)) (traceMap L g) ∧ Irreducible g) := by
  rw [theoremA_plane_iff_primitive_reciprocal]
  constructor
  · intro h F hj hr he
    refine ((h F hj hr he).and (trace_test le_rfl hj hr he)).mono ?_
    rintro a ⟨ha, ht⟩ hg hs
    obtain ⟨g, hfa, hi⟩ := ht hs
    exact ⟨g, hfa, hi.mp (ha hg hs)⟩
  intro h F hj hr he
  have hne : Outside (fun a => spec a F ≠ 0) :=
    ⟨collisionSet F, fun _ => spec_ne_zero hj.ne_zero⟩
  refine ((h F hj hr he).and (hne.and (flipLines_real (by decide : 0 < 2) F hj hr))).mono ?_
  rintro a ⟨ha, hne, hflip⟩ hg hs
  obtain ⟨g, hfa, hi⟩ := ha hg hs
  exact (laurent_iff_trace hfa (isCore_core hne).free (hflip hs)).mpr hi

end
end Schinzel
