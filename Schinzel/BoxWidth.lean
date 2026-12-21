module

public import Schinzel.BoxPigeonhole

@[expose] public section

/-!
# A lower bound for the width of a specialization

For a full-rank support, some fixed positive multiple of each coordinate
vector is a linear combination of differences of vertices. Thus the width
in direction `a` bounds its sup norm up to a constant depending only on
the support. Off the collision hyperplanes this width is exactly the
degree after removing a Laurent monomial. We only need the lower bound.
-/

namespace Schinzel

open Smith LaurentPolynomial

variable {K : Type*} [Field K] {n : ℕ} {F : Laurent K n}

/-- Every element of the vertex lattice has projection bounded by a
fixed multiple of the width, uniformly in the projecting map. -/
private theorem projection_bound {S : Finset (Vec n)} {x : Vec n}
    (hx : x ∈ vertexLattice S) :
    ∃ C : ℕ, ∀ (ℓ : Vec n →+ ℤ) (d : ℕ),
      (∀ v ∈ S, ∀ w ∈ S, (ℓ v - ℓ w).natAbs ≤ d) → (ℓ x).natAbs ≤ C * d := by
  unfold vertexLattice at hx
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨v, w, hv, hw, rfl⟩ := h
    refine ⟨1, fun ℓ d hd ↦ ?_⟩
    rw [map_sub, one_mul]
    exact hd v hv.1 w hw.1
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨C, hC⟩ := ihx
    obtain ⟨D, hD⟩ := ihy
    refine ⟨C + D, fun ℓ d hd ↦ ?_⟩
    rw [map_add, add_mul]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (hC ℓ d hd) (hD ℓ d hd))
  | smul k x _ ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨k.natAbs * C, fun ℓ d hd ↦ ?_⟩
    rw [map_zsmul, smul_eq_mul, Int.natAbs_mul, mul_assoc]
    exact Nat.mul_le_mul_left _ (hC ℓ d hd)

/-- The constant is chosen before the direction and the width bound. -/
theorem FullRank.radius_bound (hr : FullRank F) :
    ∃ D : ℕ, 0 < D ∧ ∀ (a : Vec n) (d : ℕ),
      (∀ v ∈ F.coeff.support, ∀ w ∈ F.coeff.support,
        (line a v - line a w).natAbs ≤ d) → radius a ≤ D * d := by
  let L := vertexLattice F.coeff.support
  let _ : Finite (Vec n ⧸ L.toAddSubgroup) :=
    L.finiteQuotientOfFreeOfRankEq (vertexLattice_rank hr)
  let k := L.toAddSubgroup.index
  have hk : 0 < k := Nat.card_pos (α := Vec n ⧸ L.toAddSubgroup)
  have hmem (i : Fin n) : (k : ℤ) • (Pi.single i 1 : Vec n) ∈ L := by
    rw [natCast_zsmul]
    exact L.toAddSubgroup.nsmul_index_mem _
  choose C hC using fun i ↦ projection_bound (hmem i)
  refine ⟨Finset.univ.sup C + 1, Nat.succ_pos _, fun a d hd ↦ ?_⟩
  apply Finset.sup_le
  intro i hi
  have h := hC i (line a) d hd
  rw [map_zsmul, smul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast,
    show line a (Pi.single i 1) = a i from (single_dotProduct a 1 i).trans (one_mul _)] at h
  exact (Nat.le_mul_of_pos_left _ hk).trans
    (h.trans (Nat.mul_le_mul_right d (Nat.le_succ_of_le (Finset.le_sup (f := C) hi))))

/-- Strip the lowest power from a nonzero univariate Laurent polynomial. -/
theorem exists_ordinary_shift {P : LaurentPolynomial K} (hP : P ≠ 0) :
    ∃ (f : Polynomial K) (z : ℤ), f.coeff 0 ≠ 0 ∧ P = f.toLaurent * T z := by
  induction P using LaurentPolynomial.induction_on_mul_T with
  | mul_T g m =>
    have hg : g ≠ 0 := by rintro rfl; simp at hP
    obtain ⟨f, hf⟩ : Polynomial.X ^ g.natTrailingDegree ∣ g :=
      Polynomial.X_pow_dvd_iff.mpr fun _ hd ↦
        Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
    refine ⟨f, (g.natTrailingDegree : ℤ) - m, ?_, ?_⟩
    · rw [← Polynomial.coeff_X_pow_mul f g.natTrailingDegree 0, zero_add, ← hf]
      exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr hg
    · conv => lhs; rw [hf, map_mul, Polynomial.toLaurent_X_pow]
      rw [mul_comm (T _), mul_assoc, T_sub]

private theorem mem_shift_interval {f : Polynomial K} {z x : ℤ}
    (hx : x ∈ (f.toLaurent * T z).coeff.support) :
    z ≤ x ∧ x ≤ (f.natDegree : ℤ) + z := by
  obtain ⟨i, hi, j, hj, rfl⟩ :=
    Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset _ _ hx)
  have hjz : j = z := by
    by_contra h
    simp [Finsupp.mem_support_iff, Ne.symm h] at hj
  subst j
  rw [support_coeff_toLaurent] at hi
  obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hi
  rw [Nat.castEmbedding_apply]
  have := Polynomial.le_natDegree_of_mem_supp k hk
  omega

/-- A collision-free specialization preserves the full projected support. -/
theorem spec_support_eq_image {a : Vec n} (ha : Generic (collisionSet F) a) :
    (spec a F).coeff.support = F.coeff.support.image (line a) :=
  Finsupp.mapDomain_support_of_injOn _ (support_separated F ha)

/-- Uniform degree bound for the ordinary representative of a specialization
outside a finite union of hyperplanes. -/
theorem FullRank.box_width (hn : 0 < n) (hr : FullRank F) :
    ∃ D : ℕ, 0 < D ∧ Outside (fun a ↦ ∃ f : Polynomial K, f.coeff 0 ≠ 0 ∧
      Associated (spec a F) f.toLaurent ∧ radius a ≤ D * f.natDegree) := by
  let ℓ : Vec n →+ ℤ := Pi.evalAddMonoidHom (fun _ ↦ ℤ) ⟨0, hn⟩
  have hℓ : ℓ ≠ 0 := fun he ↦ one_ne_zero (DFunLike.congr_fun he (fun _ ↦ 1))
  have hF : F ≠ 0 := by
    obtain ⟨v, hv, _⟩ := hr ℓ hℓ
    rintro rfl
    simp at hv
  obtain ⟨D, hD, hbound⟩ := hr.radius_bound
  refine ⟨D, hD, collisionSet F, fun a ha ↦ ?_⟩
  obtain ⟨f, z, hf, he⟩ := exists_ordinary_shift (spec_ne_zero hF ha)
  refine ⟨f, hf, ?_, hbound a f.natDegree ?_⟩
  · rw [he]
    exact (associated_mul_unit_right _ _ (isUnit_T _)).symm
  · have hmem (v : Vec n) (hv : v ∈ F.coeff.support) :
        line a v ∈ (f.toLaurent * T z).coeff.support := by
      rw [← he, spec_support_eq_image ha]
      exact Finset.mem_image_of_mem _ hv
    intro v hv w hw
    have hv' := mem_shift_interval (hmem v hv)
    have hw' := mem_shift_interval (hmem w hw)
    omega

end Schinzel
