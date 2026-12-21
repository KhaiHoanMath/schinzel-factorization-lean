module

public import Schinzel.BinaryApprox
public import Schinzel.BinaryScale
public import Schinzel.BinaryPull
public import Schinzel.BinaryNormalize
public import Schinzel.BinaryLoss

@[expose] public section

/-!
# Plane models for primitive directions in rank two

A short rational approximation supplies the first column. Primitivity
prevents the second column from lying on the first. Thus every cyclic
cover of the resulting plane equation is obtained by a nonsingular
substitution whose lattice contains the original direction.
-/

namespace Schinzel
open Polynomial Real Filter

variable {K : Type*} [Field K] {J : Laurent K 2}

theorem binary_model (hj : Irreducible J) (hr : FullRank J) :
    ∃ C : ℕ, 1 ≤ C ∧ Outside (fun a => coordGcd a = 1 → StableAlong J a →
      ∃ (F : Polynomial (K[X])) (B L Q : ℕ),
        F.coeff 0 ≠ 0 ∧ ¬ Polynomial.C X ∣ F ∧ 0 < F.natDegree ∧
        (∀ i, (F.coeff i).natDegree ≤ L) ∧ F.natDegree * B ≤ C * radius a ∧
        log (radius a) ≤ 10000 * log Q ∧ PlaneRange F.natDegree B L Q ∧
        StableAlong (bivariateLaurent F) ![(B : ℤ),1] ∧
        Associated (spec a J) (toLaurent (planeSpecialize B F))) := by
  obtain ⟨C, hC, h⟩ := binary_pull_bounds hr
  have hc : 1 ≤ 4*C := by omega
  refine ⟨C, hC, (outside_radius (by decide : 2 ≤ 2) (binary_scale hc)).mono ?_⟩
  rintro a ⟨M, Q, hm, hn, hlog, hsize⟩ hg hs
  obtain ⟨V, B, hv, ha, _, h₁, hN, hB⟩ := binary_approx a hg hm hn
  have hm' : 0 < M := by omega
  have hb : 0 < B := by
    have := (show 0 < 16*M^3 by positivity).trans_le (hn.trans hN)
    exact Nat.pos_of_mul_pos_left this
  obtain ⟨L, hL, R⟩ := hsize B 1 hN hB (by decide) (Nat.mul_pos hc hm')
  have hb' : C*B ≤ L*M := (Nat.mul_le_mul_right _ (by omega : C ≤ 4*C)).trans hL
  obtain ⟨hr', hw⟩ := h a V B M L hv ha hB h₁ hm' hb'
  obtain ⟨F, he, h0, hx, hp, hdeg, hi⟩ := binary_normalize hr' (pull_ne_zero hv hj.ne_zero)
    (N := C * radius a / B) (L := L) (fun v hv w hw' =>
      ⟨(Nat.le_div_iff_mul_le hb).mpr (hw v hv w hw').1, (hw v hv w hw').2⟩)
  have hmul := (Nat.le_div_iff_mul_le hb).mp hdeg
  have hd : F.natDegree ≤ 4*C*M := by
    apply Nat.le_of_mul_le_mul_right _ hb
    refine hmul.trans ((Nat.mul_le_mul_left C hN).trans_eq ?_)
    ring
  obtain ⟨_, _, R'⟩ := hsize B F.natDegree hN hB hp hd
  exact ⟨F, B, L, Q, h0, hx, hp, hi, hmul, hlog,
    ⟨R.L_pos, R.gap, R.Q_min, R.log_min, R'.volume⟩, binary_pull_stable hv ha hs he⟩

end Schinzel
