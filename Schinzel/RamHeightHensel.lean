module

public import Schinzel.RamHeightBezoutLift

@[expose] public section

/-!
# Linear growth of the poles of a lifted factor

Write D for the resultant of the two central factors. The coefficient
of order r in either lifted factor becomes integral on multiplication
by D^(2r−1). For the quadratic terms the two exponents add up to
2r−2, and the linear Hensel step uses just one more D.
-/

noncomputable section
namespace Schinzel.Toric.Hensel
open Polynomial Finset

variable {K : Type*} [Field K] {R : Subring K}
  {F G : PowerSeries K[X]}

abbrev layer (F : PowerSeries K[X]) (n : ℕ) := PowerSeries.coeff n F

theorem coefficient_step (F G : PowerSeries K[X]) (n : ℕ) :
    layer F 0 * layer G (n+1) + layer G 0 * layer F (n+1) =
      layer (F*G) (n+1) - ∑ i ∈ range n, layer F (i+1) * layer G (n-i) := by
  unfold layer
  rw [PowerSeries.coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ',
    sum_range_succ]
  simp only [Nat.sub_self,Nat.sub_zero,Nat.succ_sub_succ_eq_sub]
  ring

abbrev divisor (F G : PowerSeries K[X]) :=
  (layer F 0).resultant (layer G 0)

theorem divisor_mem (hf : layer F 0 ∈ over R) (hg : layer G 0 ∈ over R)
    (hn : 0 < (layer F 0).natDegree) : C (divisor F G) ∈ over R := by
  obtain ⟨u,hu,v,hv,he⟩ := bezout hf hg hn
  exact he ▸ add_mem (mul_mem hf hu) (mul_mem hg hv)

theorem pole_growth
    (hp : ∀ r, layer (F*G) r ∈ over R)
    (hf : layer F 0 ∈ over R) (hg : layer G 0 ∈ over R)
    (hmf : (layer F 0).Monic) (hmg : (layer G 0).Monic)
    (hdf : ∀ n, (layer F (n+1)).natDegree < (layer F 0).natDegree)
    (hdg : ∀ n, (layer G (n+1)).natDegree < (layer G 0).natDegree) (r : ℕ) :
    C (divisor F G ^ (2*r-1)) * layer F r ∈ over R ∧
      C (divisor F G ^ (2*r-1)) * layer G r ∈ over R := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    cases r with
    | zero => simpa using And.intro hf hg
    | succ n =>
      have hD := divisor_mem hf hg ((Nat.zero_le _).trans_lt (hdf 0))
      let x := divisor F G ^ (2*n)
      have hx : C x ∈ over R := by unfold x; rw [map_pow]; exact pow_mem hD _
      have hs : C x * (∑ i ∈ range n, layer F (i+1) * layer G (n-i)) ∈ over R := by
        rw [Finset.mul_sum]
        refine (over R).sum_mem fun i hi => ?_
        have hi' := mem_range.mp hi
        have h₁ := (ih (i+1) (by omega)).1
        have h₂ := (ih (n-i) (by omega)).2
        convert mul_mem h₁ h₂ using 1
        rw [show x = divisor F G ^ (2*(i+1)-1) * divisor F G ^ (2*(n-i)-1) by
          unfold x; rw [← pow_add]; congr 1; omega, map_mul]
        ring
      have he : C x * (layer F 0 * layer G (n+1) + layer G 0 * layer F (n+1)) ∈ over R := by
        rw [coefficient_step,mul_sub]
        exact sub_mem (mul_mem hx (hp _)) hs
      have h := linear_step hf hg hmf hmg (hdf n) (hdg n) he
      rw [show 2*(n+1)-1 = 2*n+1 by omega,pow_succ',map_mul,mul_assoc,mul_assoc]
      exact h

end Schinzel.Toric.Hensel
