module

public import Schinzel.ArchLift
public import Schinzel.RamHeightCritical

@[expose] public section

/-!
# Unimodular coordinates for the critical locus

After a change of torus coordinates and a monomial translation the
support lies in a rectangle. The determinant-one condition recovers
T and S from the two plane coordinates. The divided-difference count
then applies directly to the same marks used by the analytic proof.
-/

namespace Schinzel.Arch
open Finset

variable {ι : Type*} {s : Finset ι} {n : ι → ℤ} {q : Chart ι} {c : ι → ℂ}

structure Rectangle (s : Finset ι) (n : ι → ℤ) (q : Chart ι) where
  p : ι → ℕ
  r : ι → ℕ
  B : ℕ
  C : ℕ
  a : ℤ
  b : ℤ
  d : ℤ
  e : ℤ
  k : ℤ
  l : ℤ
  det : a*e-b*d = 1
  first : ∀ i ∈ s, n i = a*p i + b*r i + k
  second : ∀ i ∈ s, q.m i = d*p i + e*r i + l
  hor : ∀ i ∈ s, p i ≤ B
  vert : ∀ i ∈ s, r i ≤ C

namespace Rectangle
variable (P : Rectangle s n q)

noncomputable def X (R : Mark ι) : ℂ := R.T^P.a * R.S^P.d
noncomputable def Y (R : Mark ι) : ℂ := R.T^P.b * R.S^P.e
noncomputable def Z (R : Mark ι) : ℂ := R.T^P.k * R.S^P.l

theorem recover_T (R : Mark ι) (ht : R.T ≠ 0) (hs : R.S ≠ 0) :
    (P.X R)^P.e * (P.Y R)^(-P.d) = R.T := by
  rw [X,Y,mul_zpow,mul_zpow,← zpow_mul,← zpow_mul,← zpow_mul,← zpow_mul,
    mul_mul_mul_comm,← zpow_add₀ ht,← zpow_add₀ hs]
  rw [show P.a*P.e + P.b*(-P.d) = 1 by linear_combination P.det,
    show P.d*P.e + P.e*(-P.d) = 0 by ring,zpow_one,zpow_zero,mul_one]

theorem recover_S (R : Mark ι) (ht : R.T ≠ 0) (hs : R.S ≠ 0) :
    (P.X R)^(-P.b) * (P.Y R)^P.a = R.S := by
  rw [X,Y,mul_zpow,mul_zpow,← zpow_mul,← zpow_mul,← zpow_mul,← zpow_mul,
    mul_mul_mul_comm,← zpow_add₀ ht,← zpow_add₀ hs]
  rw [show P.a*(-P.b) + P.b*P.a = 0 by ring,
    show P.d*(-P.b) + P.e*P.a = 1 by linear_combination P.det,
    zpow_one,zpow_zero,one_mul]

theorem coeff (R : Mark ι) (ht : R.T ≠ 0) (hs : R.S ≠ 0) (hq : R.chart = q)
    (c : ι → ℂ) (i : ι) (hi : i ∈ s) :
    R.coeff n c i = P.Z R * Critical.term P.p P.r c (P.X R) (P.Y R) i := by
  rw [Mark.coeff,terms,hq,P.first i hi,P.second i hi,zpow_add₀ ht,zpow_add₀ ht,
    zpow_add₀ hs,zpow_add₀ hs,zpow_mul,zpow_mul,zpow_mul,zpow_mul]
  simp only [zpow_natCast,Z,Critical.term,X,Y,mul_pow]
  ring

theorem point (R : Mark ι) (hq : R.chart = q) (hc : R.Critical s n c) :
    Critical.Point s P.p P.r n q.m c (P.X R) (P.Y R) := by
  obtain ⟨ht,hs,hf,hx,hy⟩ := hc
  have hz : P.Z R ≠ 0 := mul_ne_zero (zpow_ne_zero _ ht) (zpow_ne_zero _ hs)
  refine ⟨mul_ne_zero (zpow_ne_zero _ ht) (zpow_ne_zero _ hs),
    mul_ne_zero (zpow_ne_zero _ ht) (zpow_ne_zero _ hs),?_,?_,?_⟩
  · apply mul_left_cancel₀ hz
    rw [mul_zero,← hf,Critical.value,mul_sum]
    exact sum_congr rfl fun i hi => (P.coeff R ht hs hq c i hi).symm
  · apply mul_left_cancel₀ hz
    rw [mul_zero,← hx,mul_sum]
    exact sum_congr rfl fun i hi => by rw [P.coeff R ht hs hq c i hi,mul_assoc]
  · intro he
    apply hy
    rw [Mark.transverse,hq,← mul_zero (P.Z R),← he,mul_sum]
    exact sum_congr rfl fun i hi => by rw [P.coeff R ht hs hq c i hi,mul_assoc]

end Rectangle
end Schinzel.Arch
