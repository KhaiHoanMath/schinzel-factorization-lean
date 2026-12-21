module

public import Schinzel.SaturatedGcd

@[expose] public section

/-!
# The support lattice bound for projected differences

The exponent of the quotient by the full difference lattice can be
smaller than the corresponding exponent for the vertices alone.
It controls the content of the direction after saturation, whereas
the prescribed isogeny modulus still refers to the vertices.
-/

namespace Schinzel
open Smith
open scoped Matrix

variable {n : ℕ}

theorem Smith.lastInvariant_dvd_iff {D : Submodule ℤ (Vec n)} {e : ℕ} :
    lastInvariant D ∣ e ↔ ∀ v : Vec n, (e : ℤ) • v ∈ D := by
  refine ⟨fun h v => ?_, fun h => ?_⟩
  · obtain ⟨m,rfl⟩ := h
    rw [Nat.cast_mul,mul_comm,mul_smul]
    exact D.smul_mem _ (lastInvariant_smul_mem D v)
  · apply AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mpr
    intro x
    obtain ⟨v,rfl⟩ := QuotientAddGroup.mk'_surjective D.toAddSubgroup x
    change e • (QuotientAddGroup.mk v : Vec n ⧸ D.toAddSubgroup) = 0
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    change e • v ∈ D
    simpa only [natCast_zsmul] using h v

theorem Smith.lastInvariant_dvd_of_le {D L : Submodule ℤ (Vec n)} (h : L ≤ D) :
    lastInvariant D ∣ lastInvariant L :=
  lastInvariant_dvd_iff.mpr fun v => h (lastInvariant_smul_mem L v)

variable {K : Type*} [Field K] {F Q : Laurent K n} {a : Vec n}

theorem vertexLattice_le_supportDifferences (F : Laurent K n) :
    vertexLattice F.coeff.support ≤ supportDifferences F := by
  apply Submodule.span_le.mpr
  rintro _ ⟨v,w,hv,hw,rfl⟩
  exact Submodule.subset_span ⟨v,hv.1,w,hw.1,rfl⟩

theorem supportInvariant_dvd_vertexInvariant (F : Laurent K n) :
    lastInvariant (supportDifferences F) ∣ lastInvariant (vertexLattice F.coeff.support) :=
  lastInvariant_dvd_of_le (vertexLattice_le_supportDifferences F)

theorem FullRank.supportInvariant_pos (hr : FullRank F) :
    0 < lastInvariant (supportDifferences F) :=
  Nat.pos_of_dvd_of_pos (supportInvariant_dvd_vertexInvariant F)
    (lastInvariant_pos (vertexLattice_rank hr))

/-- The content of the projection is bounded by the exponent of the
support lattice quotient times the content of the direction. -/
theorem projectedGcd_dvd_supportInvariant (F : Laurent K n) (a : Vec n) :
    projectedGcd F.coeff.support a ∣ lastInvariant (supportDifferences F) * coordGcd a := by
  rw [← coordGcd_smul]
  apply Finset.dvd_gcd
  intro i _
  have hd := projectedGcd_dvd_support
    (lastInvariant_smul_mem (supportDifferences F) (Pi.single i 1)) a
  rw [map_zsmul,show line a (Pi.single i 1) = a i from
    (single_dotProduct a 1 i).trans (one_mul _)] at hd
  exact Int.natCast_dvd.mp hd

theorem FullRank.projectedGcd_support_bound (hr : FullRank F) (ha : coordGcd a = 1) :
    0 < projectedGcd F.coeff.support a ∧
      projectedGcd F.coeff.support a ∣ lastInvariant (supportDifferences F) := by
  have hd := projectedGcd_dvd_supportInvariant F a
  rw [ha,mul_one] at hd
  exact ⟨Nat.pos_of_dvd_of_pos hd hr.supportInvariant_pos,hd⟩

theorem SaturatedSupport.content_dvd {B : Mat n}
    (hq : SaturatedSupport Q) (hb : B.det ≠ 0) (he : Associated F (pull B Q))
    (ha : Schinzel.coordGcd a = 1) :
    Schinzel.coordGcd (B *ᵥ a) ∣ lastInvariant (supportDifferences F) := by
  rw [hq.coordGcd hb he]
  simpa only [ha,mul_one] using projectedGcd_dvd_supportInvariant F a

theorem saturatedSupport_iff_supportInvariant_eq_one (F : Laurent K n) :
    SaturatedSupport F ↔ lastInvariant (supportDifferences F) = 1 := by
  rw [saturatedSupport_iff,← Nat.dvd_one,lastInvariant_dvd_iff]
  simp only [Nat.cast_one,one_smul]
  exact ⟨fun h v => by rw [h]; trivial, fun h => top_unique fun v _ => h v⟩

end Schinzel
