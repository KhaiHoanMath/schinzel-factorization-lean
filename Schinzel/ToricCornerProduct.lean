module

public import Schinzel.ToricCorner

@[expose] public section

/-!
# Products under the formal corner substitution

For each power j of 1+t the coefficient can occur only from degree
Bj onwards in y. Subtracting this lower bound in both factors turns
the ordinary convolution into the double convolution in y and z.
-/

namespace Schinzel.Toric
open Polynomial Finset

variable {L : Type*} [Field L] {B : ℕ} {τ υ : PowerSeries (L[X])}

private theorem shifted_convolution (i x y : ℕ) (f g : ℕ → L)
    (hf : ∀ n < x, f n = 0) (hg : ∀ n < y, g n = 0) :
    (∑ z ∈ antidiagonal (i+x+y), f z.1 * g z.2) =
      ∑ z ∈ antidiagonal i, f (z.1+x) * g (z.2+y) := by
  let u : ℕ × ℕ → ℕ × ℕ := fun z => (z.1+x,z.2+y)
  have hi : Function.Injective u := by
    intro a b h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact Prod.ext (Nat.add_right_cancel h₁) (Nat.add_right_cancel h₂)
  have hc : (antidiagonal i).image u ⊆ antidiagonal (i+x+y) := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    rw [mem_antidiagonal] at hw ⊢
    dsimp only [u]
    omega
  rw [← sum_subset hc, sum_image hi.injOn]
  intro z hz hn
  rcases lt_or_ge z.1 x with h|h
  · rw [hf _ h,zero_mul]
  rcases lt_or_ge z.2 y with h'|h'
  · rw [hg _ h',mul_zero]
  apply False.elim
  apply hn
  rw [mem_antidiagonal] at hz
  exact mem_image.mpr ⟨(z.1-x,z.2-y),mem_antidiagonal.mpr (by dsimp; omega),
    Prod.ext (Nat.sub_add_cancel h) (Nat.sub_add_cancel h')⟩
private theorem initial_zero (h : GraphGrowth B 0 τ) (j m : ℕ) (hm : m < B*j) :
    ((PowerSeries.coeff m τ).comp (X-1)).coeff j = 0 := by
  apply coeff_eq_zero_of_natDegree_lt
  rw [natDegree_comp,show (1:L[X]) = C 1 by simp,natDegree_X_sub_C,mul_one]
  by_contra! hle
  have hu := h m
  rw [mul_zero,add_zero] at hu
  exact hm.not_ge ((Nat.mul_le_mul_left B hle).trans hu)

theorem cornerCoeff_mul (h : GraphGrowth B 0 τ) (h' : GraphGrowth B 0 υ) (i j : ℕ) :
    cornerCoeff B (τ*υ) i j = ∑ p ∈ antidiagonal j, ∑ q ∈ antidiagonal i,
      cornerCoeff B τ q.1 p.1 * cornerCoeff B υ q.2 p.2 := by
  rw [cornerCoeff,PowerSeries.coeff_mul,Polynomial.sum_comp,finsetSum_coeff]
  simp only [mul_comp,coeff_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  have he : i+B*j = i+B*p.1+B*p.2 := by
    rw [← mem_antidiagonal.mp hp,mul_add,add_assoc]
  rw [he]
  exact shifted_convolution i (B*p.1) (B*p.2)
    (fun m => ((PowerSeries.coeff m τ).comp (X-1)).coeff p.1)
    (fun m => ((PowerSeries.coeff m υ).comp (X-1)).coeff p.2)
    (initial_zero h p.1) (initial_zero h' p.2)

theorem cornerCoeff_ext (hB : 0 < B) (h : GraphGrowth B 0 τ) (h' : GraphGrowth B 0 υ)
    (he : ∀ i j, cornerCoeff B τ i j = cornerCoeff B υ i j) : τ = υ := by
  exact (cornerSeries_cornerCoeff hB h).symm.trans
    ((congrArg (cornerSeries B) (funext fun i => funext (he i))).trans
      (cornerSeries_cornerCoeff hB h'))

end Schinzel.Toric
