module

public import Schinzel.CyclicIndependence
public import Schinzel.CoverDegree
public import Schinzel.CoverLaurentPull
public import Schinzel.EvaluationCompletion

@[expose] public section

/-!
# A square system for every cover of a line

Fix a divisor H of the specialization of F, where F divides the
ambient equation G. Only the Laurent irreducibility of the chosen cover is used.
For each positive q, a single choice of truncations works over every
extension field in which H has a complete list of distinct roots.
-/

namespace Schinzel
open Polynomial
universe v

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
  {F G : Polynomial (K[X])} {H : K[X]} {B L n d q : ℕ}

/-- Algebraic input in §4.2, before any height or discriminant estimates. -/
structure PlaneData (F G : Polynomial (K[X])) (H : K[X]) (B L n d : ℕ) : Prop where
  constant : F.coeff 0 ≠ 0
  factor : F ∣ G
  ambient : G ≠ 0
  degree : F.natDegree = n
  pos : 0 < n
  bound : ∀ j, (G.coeff j).natDegree ≤ L
  gap : L < B
  divisor : H ∣ planeSpecialize B F
  size : H.natDegree = d

/-- Only the current cover has to be irreducible. -/
structure CyclicData (F G : Polynomial (K[X])) (H : K[X]) (B L n d q : ℕ) : Prop
    extends PlaneData F G H B L n d where
  cover : Irreducible (bivariateLaurent (coverPoly (B%q) q F))

theorem PlaneData.of_stable (D : PlaneData F G H B L n d)
    (hs : StableAlong (bivariateLaurent F) ![(B : ℤ), 1]) (hq : 0 < q) :
    CyclicData F G H B L n d q :=
  ⟨D, hs.cyclic_cover_laurent hq (Nat.div_add_mod B q).symm⟩

def coverShifts (d n L q : ℕ) := d / (n*q) - 4*(L+q+1)

abbrev CoverIndices (d n L q : ℕ) := RowIndex n q (coverShifts d n L q)

abbrev Supplement (d n L q : ℕ) := Fin (d - Fintype.card (CoverIndices d n L q))

theorem card_coverIndices (d n L q : ℕ) :
    Fintype.card (CoverIndices d n L q) = n*q*coverShifts d n L q := by
  simp [CoverIndices, RowIndex, Nat.mul_assoc]

theorem card_supplement (d L : ℕ) (hn : 0 < n) (hq : 0 < q) :
    Fintype.card (Supplement d n L q) ≤ n*q*(4*(L+q+1)+1) := by
  rw [Fintype.card_fin, card_coverIndices]
  exact cover_supplement hn hq rfl

namespace CyclicData
variable (D : CyclicData F G H B L n d q)
include D

theorem inner : ∀ j, (F.coeff j).natDegree ≤ L :=
  innerDegree_of_dvd D.ambient D.factor D.bound

theorem specialized : planeSpecialize B G ≠ 0 :=
  planeSpecialize_ne_zero D.gap D.bound D.ambient

theorem ambient_dvd : H ∣ planeSpecialize B G :=
  D.divisor.trans (planeSpecialize_dvd B D.factor)

theorem size_le : d ≤ n*B + L := by
  have hf : F ≠ 0 := fun e => D.constant (by rw [e, coeff_zero])
  have hd := natDegree_le_of_dvd D.divisor (planeSpecialize_ne_zero D.gap D.inner hf)
  rw [planeSpecialize_natDegree D.gap D.inner hf, D.size, D.degree, Nat.mul_comm B n] at hd
  exact hd.trans (Nat.add_le_add_left (D.inner F.natDegree) _)

theorem shift_lt (hq : 0 < q) (i : CoverIndices d n L q) :
    i.2.2.val + i.2.1.val * (B/q) + L < B :=
  cover_shift D.pos hq (Nat.mod_lt B hq) (L := L) (d := d) rfl (Nat.div_add_mod B q).symm
    D.size_le i.2.1.isLt i.2.2.isLt

/-- The precise cut corresponding to a row on the cyclic cover. -/
theorem row_cut (hq : 0 < q) (i : CoverIndices d n L q) :
    cyclicTest (B%q) (B/q) G i =
      upperCut (planeSpecialize B G)
        (B * (G.natDegree - i.1.val) - (i.2.2.val + i.2.1.val * (B/q))) :=
  cyclicRow_cut (Nat.div_add_mod B q).symm D.bound
    (D.degree.symm.trans_le (natDegree_le_of_dvd D.factor D.ambient)) i (D.shift_lt hq i)

/-- Independence over the ground field before completing the system. -/
theorem no_relation (hq : 0 < q) (z : Fin d → E) (hz : Function.Injective z)
    (hnz : ∀ j, z j ≠ 0) (hr : ∀ j, H.eval₂ (algebraMap K E) (z j) = 0)
    (c : CoverIndices d n L q → K)
    (hrel : ∀ j, (∑ i, algebraMap K E (c i) *
      (cyclicTest (B%q) (B/q) G i).eval₂ (algebraMap K E) (z j)) = 0) :
    ∀ i, c i = 0 :=
  cyclic_test_relation D.degree D.pos hq (Nat.mod_lt B hq) rfl (Nat.div_add_mod B q).symm
    D.inner D.bound D.ambient D.factor D.constant
    D.cover z hz hnz
    (fun i => eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ D.divisor (hr i)) c hrel

/-- §4.2. All prescribed rows occur, and all rows, including the supplementary
ones, are upper truncations of the same ambient polynomial. Both the cuts
and their ordering are chosen before the embedding and the roots. -/
theorem matrix (hq : 0 < q) (z : Fin d → E) (hz : Function.Injective z)
    (hnz : ∀ j, z j ≠ 0) (hr : ∀ j, H.eval₂ (algebraMap K E) (z j) = 0) :
    ∃ (k : Fin d → ℕ) (e : Fin d ≃ CoverIndices d n L q ⊕ Supplement d n L q),
      (∀ i, upperCut (planeSpecialize B G) (k (e.symm (.inl i))) =
        cyclicTest (B%q) (B/q) G i) ∧
      (∀ i, ∃ l : Fin d, k (e.symm (.inr i)) = (planeSpecialize B G).natDegree - l.val) ∧
      ∀ (T : Type v) [Field T] (φ : K →+* T) (y : Fin d → T), Function.Injective y →
        (∀ j, H.eval₂ φ (y j) = 0) →
        (Matrix.of fun i j => (upperCut (planeSpecialize B G) (k i)).eval₂ φ (y j)).det ≠ 0 := by
  let P := planeSpecialize B G
  have hp : d ≤ P.natDegree := D.size.symm.trans_le (natDegree_le_of_dvd D.ambient_dvd D.specialized)
  obtain ⟨s, e, h⟩ := complete_evaluation_matrix.{v} H D.size z hz hr _
    (D.no_relation hq z hz hnz hr) P D.specialized hp
  let κ : CoverIndices d n L q → ℕ := fun i =>
    B * (G.natDegree - i.1.val) - (i.2.2.val + i.2.1.val * (B/q))
  let τ := fun i => P.natDegree - (s i).val
  let k := fun i => Sum.elim κ τ (e i)
  refine ⟨k, e, fun i => ?_, fun i => ⟨s i, ?_⟩, ?_⟩
  · simp only [k, e.apply_symm_apply, Sum.elim_inl]
    exact (D.row_cut hq i).symm
  · simp only [k, e.apply_symm_apply, Sum.elim_inr, τ, P]
  · intro T _ φ y hy hroot
    have eq (i : Fin d) : upperCut P (k i) =
        Sum.elim (cyclicTest (n := n) (h := coverShifts d n L q) (q := q) (B%q) (B/q) G)
          (fun l => upperCut P (P.natDegree - (s l).val)) (e i) := by
      unfold k
      cases e i with
      | inl j => exact (D.row_cut hq j).symm
      | inr j => rfl
    change (Matrix.of fun i j => (upperCut P (k i)).eval₂ φ (y j)).det ≠ 0
    simp_rw [eq]
    exact h T φ y hy hroot

end CyclicData
end Schinzel
