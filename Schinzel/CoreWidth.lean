module

public import Schinzel.BoxDivision
public import Schinzel.TorsionGalois
public import Schinzel.SparseRadical
public import Schinzel.RankOneLaurent

@[expose] public section

/-!
# The contribution of torsion factors on a line

The auxiliary equation for torsion zeros, raised to a fixed power, contains
every torsion divisor of a nonzero specialization, with all multiplicities.
The common-divisor bound therefore makes their degree arbitrarily small
relative to the length of the direction. For a full-rank equation, the
remaining degree still bounds that length up to a fixed factor.
-/

namespace Schinzel
open LaurentPolynomial
open scoped Polynomial

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {J : Laurent K n}

/-- The cutoff in the reciprocal degree fraction is linear. In particular,
we may let the fraction vary with the direction. -/
theorem torsion_degree_cutoff (hn : 2 ≤ n) (hj : Irreducible J) (hr : FullRank J) :
    ∃ A : ℕ, 0 < A ∧ ∀ D : ℕ, 0 < D → ∀ a : Vec n, NoShortRelation (A * D) a →
      ∀ p : K[X], p.coeff 0 ≠ 0 → p.toLaurent ∣ spec a J →
        TorsionOnly p.toLaurent → D * p.natDegree < radius a := by
  let _ := laurent_ufd K n
  obtain ⟨H, hH, haux⟩ := exists_torsion_detector hn hj hr
  let G := H ^ J.coeff.support.card
  have hnd : ¬ J ∣ G := fun hd ↦ hH (hj.prime.dvd_of_dvd_pow hd)
  obtain ⟨b, hb⟩ := exists_window J
  obtain ⟨c, hc⟩ := exists_window G
  let C := b + c + 1
  let R := 2 * C * n * 3 ^ (n - 1) * n
  have hC : 0 < C := Nat.succ_pos _
  have hJ : J ∈ window K n C := window_mono (by unfold C; omega : b ≤ C) hb
  have hG : G ∈ window K n C := window_mono (by unfold C; omega : c ≤ C) hc
  refine ⟨2 * C * (R + 1), Nat.mul_pos (by omega) (Nat.succ_pos _), ?_⟩
  intro D hD a ha p hp hd ht
  rw [Nat.mul_assoc (2 * C), Nat.mul_assoc 2, Nat.add_mul R, Nat.one_mul] at ha
  have hB : 2 * C * n * 3 ^ (n - 1) * (n * D) < R * D + D := by
    rw [← Nat.mul_assoc]
    exact Nat.lt_add_of_pos_right hD
  apply common_degree_lt (by omega) hj hnd hJ hG hC hD hB ha hp hd
  have hsep : Generic (collisionSet J) a := by
    intro u hu hne
    obtain ⟨v, hv, hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    apply ha _ hne
    intro i
    have hle : C ≤ C * (R * D + D) := Nat.le_mul_of_pos_right C (by omega)
    rw [Pi.sub_apply]
    exact (Int.natAbs_sub_le _ _).trans
      ((Nat.add_le_add (mem_window.mp hJ _ hv i) (mem_window.mp hJ _ hw i)).trans (by omega))
  unfold G
  rw [map_pow]
  apply dvd_trans _ (pow_dvd_pow _ (Nat.sub_le _ 1))
  apply spec_sparse_radical (spec_ne_zero hj.ne_zero hsep) hd
  intro x hx
  exact haux a x (eval₂_zero_of_dvd hd hx) (ht.root hx)

/-- Quantitative form of the width loss on a line in §7.3. It counts
every root with its multiplicity, including repeated torsion roots. -/
theorem torsion_degree_bound (hn : 2 ≤ n) (hj : Irreducible J) (hr : FullRank J) :
    ∃ A : ℕ, 0 < A ∧ ∀ N : ℕ, A ≤ N → ∀ a : Vec n, NoShortRelation N a →
      ∀ p : K[X], p.coeff 0 ≠ 0 → p.toLaurent ∣ spec a J →
        TorsionOnly p.toLaurent → N * p.natDegree < 2 * A * radius a := by
  obtain ⟨A, hA, h⟩ := torsion_degree_cutoff hn hj hr
  refine ⟨A, hA, fun N hN a ha p hp hd ht ↦ ?_⟩
  have hD := Nat.div_pos hN hA
  have ha' : NoShortRelation (A * (N / A)) a :=
    fun v hv hv' ↦ ha v hv fun i ↦ (hv' i).trans (Nat.mul_div_le N A)
  have hsmall := h _ hD a ha' p hp hd ht
  have hle : N ≤ 2 * A * (N / A) := by
    refine (Nat.lt_mul_div_succ N hA).le.trans ?_
    rw [Nat.mul_assoc 2, Nat.mul_left_comm 2 A]
    exact Nat.mul_le_mul_left _ (by omega)
  calc
    _ ≤ (2 * A * (N / A)) * p.natDegree := Nat.mul_le_mul_right _ hle
    _ < _ := by
      rw [Nat.mul_assoc (2 * A)]
      exact Nat.mul_lt_mul_of_pos_left hsmall (by omega)

/-- Every torsion divisor, after stripping off powers of X, has degree less
than the sup norm of the direction divided by any prescribed positive D,
outside a finite union of hyperplanes depending on D. -/
theorem outside_torsion_degree (hn : 2 ≤ n) (hj : Irreducible J) (hr : FullRank J)
    {D : ℕ} (hD : 0 < D) :
    Outside (fun a ↦ ∀ p : K[X], p.coeff 0 ≠ 0 → p.toLaurent ∣ spec a J →
      TorsionOnly p.toLaurent → D * p.natDegree < radius a) := by
  obtain ⟨A, _, h⟩ := torsion_degree_cutoff hn hj hr
  exact (eventually_generic_iff _).mpr ⟨A * D, h D hD⟩

omit [NumberField K] in
/-- Choose ordinary representatives for the core and the removed factor.
Their degrees add to the degree of any such representative of P. -/
private theorem ordinary_core_split {P : LaurentPolynomial K} {g : K[X]}
    (hg : g.coeff 0 ≠ 0) (ha : Associated P g.toLaurent) :
    ∃ f t : K[X], f.coeff 0 ≠ 0 ∧ t.coeff 0 ≠ 0 ∧
      Associated (core P) f.toLaurent ∧ TorsionOnly t.toLaurent ∧
      Associated P (f * t).toLaurent ∧ g.natDegree = f.natDegree + t.natDegree := by
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg
  have hp : P ≠ 0 := fun h ↦ Polynomial.toLaurent_ne_zero.mpr hg0 (ha.eq_zero_iff.mp h)
  obtain ⟨Q, hQ, htor⟩ := (isCore_core hp).split
  have hpq : core P * Q ≠ 0 := fun h ↦ hp (hQ.eq_zero_iff.mpr h)
  obtain ⟨f, i, hf, hfi⟩ := exists_ordinary_shift (left_ne_zero_of_mul hpq)
  obtain ⟨t, j, ht, htj⟩ := exists_ordinary_shift (right_ne_zero_of_mul hpq)
  have hfc : Associated (core P) f.toLaurent := by
    rw [hfi]
    exact associated_mul_unit_left _ _ (isUnit_T i)
  have htQ : Associated Q t.toLaurent := by
    rw [htj]
    exact associated_mul_unit_left _ _ (isUnit_T j)
  have hprod : Associated P (f * t).toLaurent := by
    rw [map_mul]
    exact hQ.trans (hfc.mul_mul htQ)
  refine ⟨f, t, hf, ht, hfc, ?_, hprod, ?_⟩
  · obtain ⟨l, hl⟩ := htor
    exact ⟨l, htQ.symm.dvd.trans hl⟩
  · have hf0 : f ≠ 0 := by rintro rfl; simp at hf
    have ht0 : t ≠ 0 := by rintro rfl; simp at ht
    have he := ha.symm.trans hprod
    have hft : (f * t).coeff 0 ≠ 0 := by
      change Polynomial.constantCoeff (f * t) ≠ 0
      rw [map_mul]
      exact mul_ne_zero hf ht
    rw [← Polynomial.natDegree_mul hf0 ht0]
    exact le_antisymm
      (Polynomial.natDegree_le_of_dvd ((RankOne.toLaurent_dvd_iff hg).mp he.dvd)
        (mul_ne_zero hf0 ht0))
      (Polynomial.natDegree_le_of_dvd ((RankOne.toLaurent_dvd_iff hft).mp he.symm.dvd) hg0)

/-- The removed degree can be made smaller than any fixed positive
fraction of the retained degree. The constant controlling the retained
degree is independent of the fraction. -/
theorem FullRank.core_width_ratio (hn : 2 ≤ n) (hj : Irreducible J) (hr : FullRank J) :
    ∃ D : ℕ, 0 < D ∧ ∀ R : ℕ, Outside (fun a ↦ ∃ f t : K[X],
      f.coeff 0 ≠ 0 ∧ t.coeff 0 ≠ 0 ∧
      Associated (core (spec a J)) f.toLaurent ∧ TorsionOnly t.toLaurent ∧
      Associated (spec a J) (f * t).toLaurent ∧
      R * t.natDegree < f.natDegree ∧ radius a ≤ D * f.natDegree) := by
  obtain ⟨D, hD, hw⟩ := hr.box_width (by omega)
  refine ⟨2 * D, by omega, fun R ↦ ?_⟩
  have hpos : 0 < D * (R + 2) := Nat.mul_pos hD (by omega)
  apply (hw.and (outside_torsion_degree hn hj hr hpos)).mono
  rintro a ⟨⟨g, hg, ha, hbound⟩, hsmall⟩
  obtain ⟨f, t, hf, ht, hcore, htor, hprod, hdeg⟩ := ordinary_core_split hg ha
  have hd : t.toLaurent ∣ spec a J := by
    apply dvd_trans _ hprod.symm.dvd
    rw [map_mul]
    exact dvd_mul_left _ _
  have hlt := hsmall t ht hd htor
  rw [hdeg] at hbound
  rw [Nat.mul_assoc] at hlt
  have h := Nat.lt_of_mul_lt_mul_left (hlt.trans_le hbound)
  rw [Nat.add_mul] at h
  have htf : t.natDegree ≤ f.natDegree := by omega
  refine ⟨f, t, hf, ht, hcore, htor, hprod, by omega, hbound.trans ?_⟩
  rw [Nat.mul_add, Nat.mul_assoc, two_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left D htf) _

/-- In the line case of §7.3 the degree remaining after deletion of
torsion factors still controls the size of the direction. -/
theorem FullRank.core_width (hn : 2 ≤ n) (hj : Irreducible J) (hr : FullRank J) :
    ∃ D : ℕ, 0 < D ∧ Outside (fun a ↦ ∃ f : K[X], f.coeff 0 ≠ 0 ∧
      Associated (core (spec a J)) f.toLaurent ∧ radius a ≤ D * f.natDegree) := by
  obtain ⟨D, hD, h⟩ := hr.core_width_ratio hn hj
  refine ⟨D, hD, (h 1).mono ?_⟩
  rintro a ⟨f, _, hf, _, hcore, _, _, _, hbound⟩
  exact ⟨f, hf, hcore, hbound⟩

end Schinzel
