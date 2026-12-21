module

public import Schinzel.ArchSpecialization
public import Schinzel.IntermediateDual

@[expose] public section

/-!
# The transverse coordinates of a dual lattice basis

Choose a coordinate p of maximum absolute value in the direction u.
Subtract from every dual column its component along u at p. Multiplying
by the length of the corresponding relation keeps all resulting
frequencies bounded by the complementary minor estimate.
-/

namespace Schinzel.Arch
open Finset Matrix
open scoped Matrix

variable {m : ℕ} {B C : Mat (m+1)} {p : Fin (m+1)}

noncomputable def dualChart (B C : Mat (m+1)) (p : Fin (m+1)) (i : Fin m) : Chart (Vec (m+1)) :=
  ⟨line (C.col i.succ),
    -((radius (B i.succ):ℂ) * C p i.succ / (C p 0:ℂ)),radius (B i.succ)⟩

theorem line_col (B C : Mat (m+1)) (i j : Fin (m+1)) :
    line (C.col j) (B i) = (B*C) i j := rfl

theorem dual_injective (h : B*C = 1) (p : Fin (m+1)) :
    Function.Injective (dualChart B C p) := by
  intro i j he
  have h' := congrArg (fun q => q.m (B i.succ)) he
  change line (C.col i.succ) (B i.succ) = line (C.col j.succ) (B i.succ) at h'
  rw [line_col,line_col,h,Matrix.one_apply_eq,Matrix.one_apply] at h'
  by_contra hne
  rw [ite_eq_right (fun he => hne (Fin.succ_injective _ he))] at h'
  exact one_ne_zero h'

theorem row_pos (h : B*C = 1) (i : Fin (m+1)) : 0 < radius (B i) := by
  by_contra! h0
  have he : B i = 0 := by
    funext j
    have hj := inBox_radius (B i) j
    change B i j = 0
    omega
  have hh := line_col B C i i
  rw [h,Matrix.one_apply_eq,he,map_zero] at hh
  exact zero_ne_one hh

theorem dual_coordinates (h : B*C = 1) (e v : Vec (m+1)) :
    line e v = ∑ j, line (C.col j) v * (B *ᵥ e) j := by
  have he : e = C *ᵥ (B *ᵥ e) := by rw [mulVec_mulVec,mul_eq_one_comm.mp h,one_mulVec]
  conv_lhs => rw [he]
  change v ⬝ᵥ (C *ᵥ (B *ᵥ e)) = _
  rw [dotProduct_mulVec]
  rfl

theorem dual_expansion (h : B*C = 1) (p : Fin (m+1)) (e v : Vec (m+1)) :
    line e v * C p 0 = line (C.col 0) v * e p +
      ∑ i : Fin m, (B *ᵥ e) i.succ *
        (line (C.col i.succ) v * C p 0 - line (C.col 0) v * C p i.succ) := by
  have he : e p = ∑ j, C p j * (B *ᵥ e) j := by
    change e p = (C *ᵥ (B *ᵥ e)) p
    rw [mulVec_mulVec,mul_eq_one_comm.mp h,one_mulVec]
  rw [dual_coordinates h,Fin.sum_univ_succ,he,Fin.sum_univ_succ]
  simp only [add_mul,mul_add,sum_mul,mul_sum]
  rw [show line (C.col 0) v * (B *ᵥ e) 0 * C p 0 =
      line (C.col 0) v * (C p 0 * (B *ᵥ e) 0) by ring,add_assoc,← sum_add_distrib]
  exact congrArg₂ (· + ·) rfl (sum_congr rfl fun i _ => by ring)

end Schinzel.Arch
