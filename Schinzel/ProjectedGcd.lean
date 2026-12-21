module

public import Schinzel.TheoremA
public import Schinzel.TransferRelations

@[expose] public section

/-!
# The common divisor of projected exponent differences

The gcd of all projected differences divides the projection of every
element of the vertex lattice. The exponent of the lattice quotient
sends each coordinate vector into this lattice. Taking the gcd of the
resulting projected coordinates bounds the common divisor by the last
Smith invariant times the content of the direction. In rank two this
invariant is exactly the modulus in Theorem A.
-/

noncomputable section
namespace Schinzel
variable {n : ℕ}

namespace Smith

/-- For a full-rank lattice this is its last Smith invariant. -/
def lastInvariant (D : Submodule ℤ (Vec n)) : ℕ :=
  AddMonoid.exponent (Vec n ⧸ D.toAddSubgroup)

variable {D : Submodule ℤ (Vec n)}

theorem lastInvariant_smul_mem (D : Submodule ℤ (Vec n)) (v : Vec n) :
    (lastInvariant D : ℤ) • v ∈ D := by
  rw [natCast_zsmul]
  change lastInvariant D • v ∈ D.toAddSubgroup
  rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]
  exact AddMonoid.exponent_nsmul_eq_zero _

private theorem Diagonal.dvd_coord (s : Diagonal D) (i : Fin n) {x : Vec n} (hx : x ∈ D) :
    s.a i ∣ s.b.coord i x := by
  have h := congrArg D.subtype (s.c.sum_repr ⟨x,hx⟩)
  rw [map_sum] at h
  change s.a i ∣ s.b.coord i (D.subtype ⟨x,hx⟩)
  rw [← h,map_sum]
  apply Finset.dvd_sum
  intro j _
  rw [map_smul,map_smul,smul_eq_mul]
  apply dvd_mul_of_dvd_right
  change s.a i ∣ s.b.coord i (s.c j : Vec n)
  rw [s.diag,map_smul,smul_eq_mul]
  by_cases hj : j = i
  · subst j
    exact dvd_mul_right ..
  · simp [Module.Basis.coord_apply, hj]

/-- The least common multiple formula does not depend on the ordering
of the diagonal entries in the lattice presentation. -/
theorem Diagonal.last_eq_lcm (s : Diagonal D) :
    lastInvariant D = Finset.univ.lcm (fun i => (s.a i).natAbs) := by
  let e := Finset.univ.lcm (fun i => (s.a i).natAbs)
  apply Nat.dvd_antisymm
  · have hm (i : Fin n) : (e : ℤ) • s.b i ∈ D := by
      have hd : (s.a i).natAbs ∣ e := Finset.dvd_lcm (Finset.mem_univ i)
      obtain ⟨k,hk⟩ := Int.natAbs_dvd_natAbs.mp
        (show (s.a i).natAbs ∣ (e : ℤ).natAbs by rwa [Int.natAbs_natCast])
      rw [hk,mul_comm,mul_smul,← s.diag]
      exact D.smul_mem k (s.c i).property
    have hall (x : Vec n) : (e : ℤ) • x ∈ D := by
      rw [← s.b.sum_repr x, Finset.smul_sum]
      refine Submodule.sum_mem _ (fun i _ => ?_)
      rw [smul_comm]
      exact D.smul_mem _ (hm i)
    apply AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mpr
    intro x
    obtain ⟨v,rfl⟩ := QuotientAddGroup.mk'_surjective D.toAddSubgroup x
    change e • (QuotientAddGroup.mk v : Vec n ⧸ D.toAddSubgroup) = 0
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    change e • v ∈ D
    simpa only [natCast_zsmul] using hall v
  · refine Finset.lcm_dvd (fun i _ => ?_)
    have hd := s.dvd_coord i (lastInvariant_smul_mem D (s.b i))
    rw [map_smul,smul_eq_mul,Module.Basis.coord_apply,Module.Basis.repr_self,
      Finsupp.single_eq_same,mul_one] at hd
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd

theorem lastInvariant_pos (hd : Module.finrank ℤ D = Module.finrank ℤ (Vec n)) :
    0 < lastInvariant D := by
  obtain ⟨s⟩ := exists_diagonal hd
  rw [s.last_eq_lcm]
  exact Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun i _ => (s.positive i).ne'))

theorem lastInvariant_eq_second {D : Submodule ℤ (Vec 2)}
    (hd : Module.finrank ℤ D = Module.finrank ℤ (Vec 2)) :
    lastInvariant D = secondInvariant D hd := by
  obtain ⟨s⟩ := exists_diagonal hd
  rw [s.last_eq_lcm, ← s.second_eq_invariant hd]
  apply Nat.dvd_antisymm
  · apply s.dvd_second
    intro i j hij
    apply Finset.lcm_dvd
    intro k _
    by_cases h : k = i
    · subst k; exact Nat.dvd_lcm_left _ _
    have h' : k = j := by omega
    subst k
    exact Nat.dvd_lcm_right _ _
  · refine (s.second_dvd (show (0 : Fin 2) ≠ 1 by decide)).trans ?_
    exact Nat.lcm_dvd (Finset.dvd_lcm (Finset.mem_univ _))
      (Finset.dvd_lcm (Finset.mem_univ _))

end Smith

open Smith

/-- The common divisor of all projected differences, including those
between nonvertices. -/
def projectedGcd (S : Finset (Vec n)) (a : Vec n) : ℕ :=
  (S ×ˢ S).gcd fun p => (line a p.1 - line a p.2).natAbs

variable {S : Finset (Vec n)} {a : Vec n}

theorem projectedGcd_dvd_diff {v w : Vec n} (hv : v ∈ S) (hw : w ∈ S) :
    (projectedGcd S a : ℤ) ∣ line a v - line a w :=
  Int.natCast_dvd.mpr (Finset.gcd_dvd (b := (v,w)) (Finset.mem_product.mpr ⟨hv,hw⟩))

/-- Equivalently one may subtract the image of a single fixed exponent,
as in the normalization of a sparse univariate equation. -/
theorem projectedGcd_eq_gcd_at {w : Vec n} (hw : w ∈ S) (a : Vec n) :
    projectedGcd S a = S.gcd (fun v => (line a v - line a w).natAbs) := by
  apply Nat.dvd_antisymm
  · exact Finset.dvd_gcd fun _ hv => Int.natCast_dvd.mp (projectedGcd_dvd_diff hv hw)
  · let q := S.gcd (fun v => (line a v - line a w).natAbs)
    have hd (v : Vec n) (hv : v ∈ S) : (q : ℤ) ∣ line a v - line a w :=
      Int.natCast_dvd.mpr (Finset.gcd_dvd hv)
    apply Finset.dvd_gcd
    intro p hp
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hp
    have h := dvd_sub (hd p.1 h₁) (hd p.2 h₂)
    rw [sub_sub_sub_cancel_right] at h
    exact Int.natCast_dvd.mp h

theorem projectedGcd_dvd_vertex {v : Vec n} (hv : v ∈ vertexLattice S) :
    (projectedGcd S a : ℤ) ∣ line a v := by
  unfold vertexLattice at hv
  induction hv using Submodule.span_induction with
  | mem x h =>
    obtain ⟨v,w,hv,hw,rfl⟩ := h
    rw [map_sub]
    exact projectedGcd_dvd_diff hv.1 hw.1
  | zero => rw [map_zero]; exact dvd_zero _
  | add x y _ _ h k => rw [map_add]; exact dvd_add h k
  | smul k x _ h => rw [map_zsmul,smul_eq_mul]; exact dvd_mul_of_dvd_right h _

theorem coordGcd_dvd_projectedGcd (S : Finset (Vec n)) (a : Vec n) :
    coordGcd a ∣ projectedGcd S a := by
  have hd (v : Vec n) : (coordGcd a : ℤ) ∣ line a v := by
    change (coordGcd a : ℤ) ∣ ∑ i, v i * a i
    exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (coordGcd_dvd a i) _
  apply Finset.dvd_gcd
  intro p _
  exact Int.natCast_dvd.mp (dvd_sub (hd p.1) (hd p.2))

/-- For a primitive direction the content on the right is one. -/
theorem projectedGcd_dvd_last (S : Finset (Vec n)) (a : Vec n) :
    projectedGcd S a ∣ lastInvariant (vertexLattice S) * coordGcd a := by
  rw [← coordGcd_smul]
  apply Finset.dvd_gcd
  intro i _
  have hd := projectedGcd_dvd_vertex (a := a)
    (lastInvariant_smul_mem (vertexLattice S) (Pi.single i 1))
  rw [map_zsmul,show line a (Pi.single i 1) = a i from
    (single_dotProduct a 1 i).trans (one_mul _)] at hd
  exact Int.natCast_dvd.mp hd

variable {K : Type*} [Field K] {F : Laurent K n}

/-- The projection of a full-rank support on a primitive line has
positive gcd bounded by the last Smith invariant. -/
theorem FullRank.projectedGcd_bound (hr : FullRank F) (ha : coordGcd a = 1) :
    0 < projectedGcd F.coeff.support a ∧
      projectedGcd F.coeff.support a ∣ lastInvariant (vertexLattice F.coeff.support) := by
  have hd := projectedGcd_dvd_last F.coeff.support a
  rw [ha,mul_one] at hd
  exact ⟨Nat.pos_of_dvd_of_pos hd (lastInvariant_pos (vertexLattice_rank hr)),hd⟩

theorem projectedGcd_dvd_modulus {F : Laurent K 2} {a : Vec 2} (hr : FullRank F)
    (ha : coordGcd a = 1) : projectedGcd F.coeff.support a ∣ modulus hr := by
  rw [modulus,← lastInvariant_eq_second]
  exact (hr.projectedGcd_bound ha).2

end Schinzel
