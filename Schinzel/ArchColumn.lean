module

public import Schinzel.ArchNormalize

@[expose] public section

/-!
# Size bounds in a normalized dual basis
-/

namespace Schinzel.Arch
open Finset Matrix
open scoped Matrix

variable {m : ℕ} {B C : Mat (m+1)} {p : Fin (m+1)} {N : ℕ}

theorem column_bound (h : B*C = 1)
    (hb : (∏ j : Fin m, radius (B j.succ)) ≤ 2^(m*(m-1)/2)*N)
    (hp : (C p 0).natAbs = N) (hN : radius (C.col 0) = N) (hn : 0 < N)
    (hs : ∀ i : Fin m, (C p i.succ).natAbs ≤ N) (i : Fin m) :
    radius (C.col i.succ) ≤ minorConstant m + N := by
  apply Finset.sup_le
  intro k _
  have h₁ : (C p 0*C k i.succ-C k 0*C p i.succ).natAbs ≤ minorConstant m * N := by
    refine (Nat.le_mul_of_pos_right _ (row_pos h i.succ)).trans ?_
    refine (Intermediate.complement_bound h i p k).trans ?_
    rw [minorConstant,mul_assoc]
    exact Nat.mul_le_mul_left _ hb
  have hk : (C k 0).natAbs ≤ N := (inBox_radius (C.col 0) k).trans hN.le
  have h₂ : (C k 0*C p i.succ).natAbs ≤ N*N := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul hk (hs i)
  have h₃ := Int.natAbs_add_le (C p 0*C k i.succ-C k 0*C p i.succ) (C k 0*C p i.succ)
  rw [sub_add_cancel,Int.natAbs_mul,hp] at h₃
  apply Nat.le_of_mul_le_mul_left _ hn
  change N * (C k i.succ).natAbs ≤ _
  exact h₃.trans ((Nat.add_le_add h₁ h₂).trans_eq (by ring))

theorem dual_offset (hp : (C p 0).natAbs = N) (hN : 0 < N)
    (hs : ∀ i : Fin m, (C p i.succ).natAbs ≤ N) (B : Mat (m+1)) (i : Fin m) :
    ‖(dualChart B C p i).d‖ ≤ radius (B i.succ) := by
  simp only [dualChart,norm_neg,norm_div,norm_mul,cast_norm_natAbs,Complex.norm_natCast,hp]
  rw [div_le_iff₀ (Nat.cast_pos.mpr hN)]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hs i)) (Nat.cast_nonneg _)

/-- A reduced basis whose dual columns all have bounded size in the
same maximal coordinate of the line. -/
theorem normalized_basis {u : Vec (m+1)} (hu : coordGcd u = 1) (hN : 0 < radius u) :
    ∃ (B C : Mat (m+1)) (p : Fin (m+1)), B*C = 1 ∧ C.col 0 = u ∧
      (∏ j : Fin m, radius (B j.succ)) ≤ 2^(m*(m-1)/2)*radius u ∧
      (C p 0).natAbs = radius u ∧ ∀ i : Fin m, (C p i.succ).natAbs ≤ radius u := by
  obtain ⟨B,C,h,hc,hb,_⟩ := reduced_dual_basis hu
  obtain ⟨p,_,hp⟩ := Finset.exists_mem_eq_sup (s := Finset.univ)
    Finset.univ_nonempty (fun j => (u j).natAbs)
  have hp' : (C p 0).natAbs = radius u := by
    change (C.col 0 p).natAbs = _
    rw [hc]
    exact hp.symm
  obtain ⟨B',C',h',hc',hb',hs⟩ := normalize_columns h
    (show C p 0 ≠ 0 from fun he => by rw [he,Int.natAbs_zero] at hp'; omega)
  have hpc : C' p 0 = C p 0 := congrFun hc' p
  refine ⟨B',C',p,h',hc'.trans hc,?_,by rw [hpc,hp'],fun i => (hs i).trans hp'.le⟩
  simp_rw [hb']
  exact hb

end Schinzel.Arch
