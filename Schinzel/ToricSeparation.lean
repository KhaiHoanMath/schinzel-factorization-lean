module

public import Schinzel.ToricVertical
public import Schinzel.BoxDivision

@[expose] public section

/-!
# Separation of the horizontal factors

A nonvertical common factor would give a common divisor of large
degree after restricting to an arbitrarily steep graph. The box
estimate rules this out. This argument avoids discriminants in the
descent step and is uniform over the field of coefficients.
-/

namespace Schinzel.Toric

open Matrix LaurentPolynomial
open scoped Polynomial

variable {K : Type*} [Field K] {s D M C B : ℕ} {r d : Vec s} {P : Laurent K 2}

private theorem shift_bounds {f : K[X]} {z x : ℤ}
    (hx : x ∈ (f.toLaurent * T z).coeff.support) :
    z ≤ x ∧ x ≤ (f.natDegree : ℤ) + z := by
  obtain ⟨i,hi,j,hj,rfl⟩ := Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset _ _ hx)
  have hjz : j = z := by
    by_contra h
    simp [Finsupp.mem_support_iff, Ne.symm h] at hj
  subst j
  rw [support_coeff_toLaurent] at hi
  obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hi
  rw [Nat.castEmbedding_apply]
  have := Polynomial.le_natDegree_of_mem_supp k hk
  omega

private theorem graph_degree (hp : ¬ Vertical P)
    (hB : 2*(collisionSet P).sup radius < B) :
    ∃ f : K[X], f.coeff 0 ≠ 0 ∧ f.toLaurent ∣ spec ![(B:ℤ),1] P ∧ B ≤ 2*f.natDegree := by
  let a : Vec 2 := ![(B:ℤ),1]
  have hbound (x : Vec 2) (hx : x ∈ collisionSet P) :
      2*(x 1).natAbs < B := by
    exact (Nat.mul_le_mul_left _ ((inBox_radius x 1).trans (Finset.le_sup hx))).trans_lt hB
  have hgen : Generic (collisionSet P) a := by
    intro v hv hv' he
    simp [a,dotProduct,Fin.sum_univ_two] at he
    by_cases h0 : v 0 = 0
    · simp [h0] at he
      apply hv'
      ext i
      fin_cases i <;> simp [h0,he]
    have h₁ : B ≤ (v 0 * (B:ℤ)).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_left B (Int.natAbs_pos.mpr h0)
    have := hbound v hv
    omega
  obtain ⟨f,z,hf,he⟩ := exists_ordinary_shift
    (spec_ne_zero (P := P) (fun e => hp (e ▸ vertical_zero)) hgen)
  refine ⟨f,hf,by change f.toLaurent ∣ spec a P; rw [he]; exact dvd_mul_right _ _,?_⟩
  have hints (v : Vec 2) (hv : v ∈ P.coeff.support) :
      z ≤ line a v ∧ line a v ≤ (f.natDegree:ℤ) + z := by
    apply shift_bounds
    rw [← he,spec_support_eq_image hgen]
    exact Finset.mem_image_of_mem _ hv
  unfold Vertical at hp
  push Not at hp
  obtain ⟨v,hv,w,hw,hne⟩ := hp
  have hvw := hbound (v-w) (Finset.mem_biUnion.mpr ⟨v,hv,Finset.mem_image.mpr ⟨w,hw,rfl⟩⟩)
  have hlo : B ≤ ((v 0 - w 0) * (B:ℤ)).natAbs := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne))
  have hline : line a v - line a w = (v 0 - w 0) * (B:ℤ) + (v-w) 1 := by
    rw [← map_sub]
    simp [a,line,dotProduct,Fin.sum_univ_two]
  have := hints v hv
  have := hints w hw
  omega

private theorem long_graph (hr : NoShortRelation M r)
    (hB : s*M*radius r < B) : NoShortRelation M (r + (B:ℤ) • d) := by
  intro v hv hb he
  rw [dotProduct_add,dotProduct_smul,smul_eq_mul] at he
  have hn := hr v hv hb
  have ht : dotProduct v d ≠ 0 := by intro h; rw [h,mul_zero,add_zero] at he; contradiction
  have hlo : B ≤ ((B:ℤ)*dotProduct v d).natAbs := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr ht)
  rw [mul_assoc] at hB
  have hh := (dotProduct_bound hb (inBox_radius r)).trans_lt hB
  omega

/-- An explicit cutoff for projected coprimality away from the coefficient field. -/
def separationCutoff (s C D : ℕ) : ℕ :=
  2 * (C * (2 * C * s * 3^(s-1) * (s * (2*(D+1))) + 1))

theorem vertical_common {F G : Laurent K s} (hs : 0 < s)
    (hf : Irreducible F) (hg : ¬ F ∣ G)
    (hF : F ∈ window K s C) (hG : G ∈ window K s C)
    (hC : 0 < C) (hd : radius d ≤ D)
    (hr : NoShortRelation (separationCutoff s C D) r)
    (hp : P ∣ chartPull (planeColumns d r) F) (hp' : P ∣ chartPull (planeColumns d r) G) :
    Vertical P := by
  by_contra hv
  let M := separationCutoff s C D
  let B := 2*(collisionSet P).sup radius + s*M*radius r + radius r + 1
  obtain ⟨f,h0,hdiv,hdeg⟩ := graph_degree hv (B := B) (by unfold B; omega)
  have hx : f.toLaurent ∣ spec (r + (B:ℤ) • d) F := by
    have := hdiv.trans (_root_.map_dvd (spec ![(B:ℤ),1]) hp)
    rwa [spec_chartPull,planeColumns_direction] at this
  have hy : f.toLaurent ∣ spec (r + (B:ℤ) • d) G := by
    have := hdiv.trans (_root_.map_dvd (spec ![(B:ℤ),1]) hp')
    rwa [spec_chartPull,planeColumns_direction] at this
  have hlarge := long_graph (d := d) (B := B) hr (by change s*M*radius r < B; unfold B; omega)
  have hsmall := common_degree_lt hs hf hg hF hG hC (show 0 < 2*(D+1) by omega)
    (Nat.lt_succ_self _) hlarge h0 hx hy
  apply hsmall.not_ge
  apply Finset.sup_le
  intro i _
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  calc
    _ ≤ (r i).natAbs + ((B:ℤ)*d i).natAbs := Int.natAbs_add_le _ _
    _ ≤ B+B*D := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.add_le_add ((inBox_radius r i).trans (by unfold B; omega))
        (Nat.mul_le_mul_left _ ((inBox_radius _ i).trans hd))
    _ = B*(D+1) := by ring
    _ ≤ 2*f.natDegree*(D+1) := Nat.mul_le_mul_right _ hdeg
    _ = _ := by ring

end Schinzel.Toric
