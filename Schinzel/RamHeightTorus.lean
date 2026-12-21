module

public import Schinzel.RamHeightMonomial
public import Schinzel.RamHeightDet

@[expose] public section

/-!
# Critical centres on a Laurent plane

A unimodular change of variables places the exponent pairs in a
rectangle. Translating this rectangle multiplies all the Laurent terms
by the same monomial, preserving the three critical-point conditions.
-/

noncomputable section
namespace Schinzel.Critical
open Finset NumberField Module Real Height
open scoped Classical

variable {K ι : Type*} [Field K] {s : Finset ι} {a b : ι → ℤ} {c : ι → K}
  {T S : K} {B C : ℕ}

structure Centre (s : Finset ι) (a b : ι → ℤ) (c : ι → K) (T S : K) : Prop where
  nonzero_t : T ≠ 0
  nonzero_s : S ≠ 0
  on_curve : ∑ i ∈ s, c i * T ^ a i * S ^ b i = 0
  critical : ∑ i ∈ s, c i * T ^ a i * S ^ b i * (a i : K) = 0
  transverse : ∑ i ∈ s, c i * T ^ a i * S ^ b i * (b i : K) ≠ 0

structure Chart (s : Finset ι) (a b : ι → ℤ) (B C : ℕ) where
  p : ι → ℤ
  q : ι → ℤ
  u : ℤ
  v : ℤ
  w : ℤ
  z : ℤ
  det : u*z-v*w = 1 ∨ u*z-v*w = -1
  ha : ∀ i ∈ s, a i = u*p i+v*q i
  hb : ∀ i ∈ s, b i = w*p i+z*q i
  hp : ∀ i ∈ s, (p i).natAbs ≤ B
  hq : ∀ i ∈ s, (q i).natAbs ≤ C

namespace Chart
variable (D : Chart s a b B C)

def X (T S : K) := T ^ D.u * S ^ D.w
def Y (T S : K) := T ^ D.v * S ^ D.z
def P (i : ι) := (D.p i+B).toNat
def Q (i : ι) := (D.q i+C).toNat

theorem X_ne (ht : T ≠ 0) (hs : S ≠ 0) : D.X T S ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ ht) (zpow_ne_zero _ hs)

theorem Y_ne (ht : T ≠ 0) (hs : S ≠ 0) : D.Y T S ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ ht) (zpow_ne_zero _ hs)

theorem monomial (ht : T ≠ 0) (hs : S ≠ 0) (m n : ℤ) :
    D.X T S ^ m * D.Y T S ^ n =
      T ^ (D.u*m+D.v*n) * S ^ (D.w*m+D.z*n) := by
  rw [X,Y,mul_zpow,mul_zpow,zpow_add₀ ht,zpow_add₀ hs]
  simp only [zpow_mul]
  ring

theorem inv_X (ht : T ≠ 0) (hs : S ≠ 0) :
    D.X T S ^ (D.z * (D.u*D.z-D.v*D.w)) *
      D.Y T S ^ (-D.w * (D.u*D.z-D.v*D.w)) = T := by
  have hd : (D.u*D.z-D.v*D.w)^2 = 1 := by rcases D.det with h|h <;> rw [h] <;> norm_num
  rw [D.monomial ht hs,show D.u * (D.z * (D.u*D.z-D.v*D.w)) + D.v * (-D.w * (D.u*D.z-D.v*D.w)) = (D.u*D.z-D.v*D.w)^2 by ring,
    show D.w * (D.z * (D.u*D.z-D.v*D.w)) + D.z * (-D.w * (D.u*D.z-D.v*D.w)) = 0 by ring,hd,zpow_zero,zpow_one,mul_one]

theorem inv_Y (ht : T ≠ 0) (hs : S ≠ 0) :
    D.X T S ^ (-D.v * (D.u*D.z-D.v*D.w)) *
      D.Y T S ^ (D.u * (D.u*D.z-D.v*D.w)) = S := by
  have hd : (D.u*D.z-D.v*D.w)^2 = 1 := by rcases D.det with h|h <;> rw [h] <;> norm_num
  rw [D.monomial ht hs,show D.u * (-D.v * (D.u*D.z-D.v*D.w)) + D.v * (D.u * (D.u*D.z-D.v*D.w)) = 0 by ring,
    show D.w * (-D.v * (D.u*D.z-D.v*D.w)) + D.z * (D.u * (D.u*D.z-D.v*D.w)) = (D.u*D.z-D.v*D.w)^2 by ring,hd,zpow_zero,zpow_one,one_mul]

theorem P_cast (i : ι) (hi : i ∈ s) : (D.P i : ℤ) = D.p i+B :=
  Int.toNat_of_nonneg (by have h := D.hp i hi; omega)
theorem Q_cast (i : ι) (hi : i ∈ s) : (D.Q i : ℤ) = D.q i+C :=
  Int.toNat_of_nonneg (by have h := D.hq i hi; omega)
theorem P_le (i : ι) (hi : i ∈ s) : D.P i ≤ 2*B := by
  have h := D.hp i hi
  have e := D.P_cast i hi
  omega
theorem Q_le (i : ι) (hi : i ∈ s) : D.Q i ≤ 2*C := by
  have h := D.hq i hi
  have e := D.Q_cast i hi
  omega

theorem affine_a : AffineWeight s D.P D.Q a := by
  refine ⟨D.u,D.v,-D.u*B-D.v*C,fun i hi => ?_⟩
  rw [D.ha i hi,D.P_cast i hi,D.Q_cast i hi]
  ring

theorem affine_b : AffineWeight s D.P D.Q b := by
  refine ⟨D.w,D.z,-D.w*B-D.z*C,fun i hi => ?_⟩
  rw [D.hb i hi,D.P_cast i hi,D.Q_cast i hi]
  ring

theorem shifted (c : ι → K) (ht : T ≠ 0) (hs : S ≠ 0) (i : ι) (hi : i ∈ s) :
    term D.P D.Q c (D.X T S) (D.Y T S) i =
      D.X T S ^ B * D.Y T S ^ C * (c i * T ^ a i * S ^ b i) := by
  rw [term,← zpow_natCast,← zpow_natCast,D.P_cast i hi,D.Q_cast i hi,
    zpow_add₀ (D.X_ne ht hs),zpow_add₀ (D.Y_ne ht hs),zpow_natCast,zpow_natCast,
    D.ha i hi,D.hb i hi,mul_assoc (c i) (T ^ _),← D.monomial ht hs]
  ring

theorem point (h : Centre s a b c T S) : Point s D.P D.Q a b c (D.X T S) (D.Y T S) := by
  have hx := D.X_ne h.nonzero_t h.nonzero_s
  have hy := D.Y_ne h.nonzero_t h.nonzero_s
  let g := D.X T S ^ B * D.Y T S ^ C
  have hg : g ≠ 0 := mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)
  have he (d : ι → K) : ∑ i ∈ s, term D.P D.Q c (D.X T S) (D.Y T S) i * d i =
      g * ∑ i ∈ s, c i * T ^ a i * S ^ b i * d i := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [D.shifted c h.nonzero_t h.nonzero_s i hi,mul_assoc]
  refine ⟨hx,hy,?_,?_,?_⟩
  · simpa only [value,mul_one,h.on_curve,mul_zero] using he (fun _ => 1)
  · rw [he,h.critical,mul_zero]
  · rw [he]; exact mul_ne_zero hg h.transverse

theorem adjoin {F : Type*} [Field F] [Algebra F K] (ht : T ≠ 0) (hs : S ≠ 0)
    (h : IntermediateField.adjoin F {T,S} = ⊤) :
    IntermediateField.adjoin F {D.X T S,D.Y T S} = ⊤ := by
  obtain ⟨hx,hy⟩ := Set.pair_subset_iff.mp
    (IntermediateField.subset_adjoin F {D.X T S,D.Y T S})
  apply top_le_iff.mp
  rw [← h,IntermediateField.adjoin_le_iff,Set.pair_subset_iff]
  constructor
  · nth_rw 3 [← D.inv_X ht hs]
    exact mul_mem (zpow_mem hx _) (zpow_mem hy _)
  · nth_rw 3 [← D.inv_Y ht hs]
    exact mul_mem (zpow_mem hx _) (zpow_mem hy _)

theorem injOn : Set.InjOn (fun r : K × K => (D.X r.1 r.2,D.Y r.1 r.2))
    {r : K × K | Centre s a b c r.1 r.2} := by
  rintro ⟨x,y⟩ (h : Centre s a b c x y) ⟨x',y'⟩ (h' : Centre s a b c x' y')
    (he : (D.X x y,D.Y x y) = (D.X x' y',D.Y x' y'))
  obtain ⟨ex,ey⟩ := Prod.mk.inj he
  refine Prod.ext ?_ ?_
  · exact (D.inv_X h.nonzero_t h.nonzero_s).symm.trans (by
      rw [ex,ey,D.inv_X h'.nonzero_t h'.nonzero_s])
  · exact (D.inv_Y h.nonzero_t h.nonzero_s).symm.trans (by
      rw [ex,ey,D.inv_Y h'.nonzero_t h'.nonzero_s])

include D in
theorem finite_centres [CharZero K] (ha : Set.InjOn a s) (hc : ∀ i ∈ s, c i ≠ 0) :
    {r : K × K | Centre s a b c r.1 r.2}.Finite :=
  Set.Finite.of_injOn (fun _ h => D.point h) D.injOn
    (finite_points D.affine_a D.affine_b D.P_le D.Q_le ha hc)

include D in
theorem count [CharZero K] {α : Type*} [Fintype α] {t u : α → K}
    (ha : Set.InjOn a s) (hc : ∀ i ∈ s, c i ≠ 0)
    (hinj : Function.Injective (fun r => (t r,u r)))
    (h : ∀ r, Centre s a b c (t r) (u r)) :
    Fintype.card α ≤ (4*B+1)*(4*C+1) := by
  rw [show 4*B = 2*(2*B) by omega,show 4*C = 2*(2*C) by omega]
  exact card_bound D.affine_a D.affine_b D.P_le D.Q_le ha hc
    (X := fun r => D.X (t r) (u r)) (Y := fun r => D.Y (t r) (u r))
    (fun {r r'} e => hinj (D.injOn (h r) (h r') e)) (fun r => D.point (h r))

theorem discriminant [NumberField K] {d : ι → ℚ}
    (ha : Set.InjOn a s) (hc : ∀ i ∈ s, d i ≠ 0)
    (hgen : IntermediateField.adjoin ℚ {T,S} = ⊤)
    (h : Centre s a b (fun i => algebraMap ℚ K (d i)) T S) :
    finrank ℚ K ≤ (4*B+1)*(4*C+1) ∧
    log (rootDiscr K) ≤ 2 * log (finrank ℚ K) +
      8 * ((B:ℝ) * logHeight₁ (D.X T S) + (C:ℝ) * logHeight₁ (D.Y T S)) /
        (finrank ℚ K : ℝ) := by
  obtain ⟨hd,u,hi⟩ := residue_basis D.affine_a D.affine_b D.P_le D.Q_le ha hc
    (D.adjoin h.nonzero_t h.nonzero_s hgen) (D.point h)
  refine ⟨?_,?_⟩
  · rwa [show 4*B = 2*(2*B) by omega,show 4*C = 2*(2*C) by omega]
  have : NeZero (finrank ℚ K) := ⟨finrank_pos.ne'⟩
  refine (discr_le_height _ (Fintype.card_fin _) hi).trans ?_
  have ht := logHeight_monomials_le (D.X T S) (D.Y T S) u
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) (finrank ℚ K)))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
  push_cast
  ring

end Chart
end Schinzel.Critical
