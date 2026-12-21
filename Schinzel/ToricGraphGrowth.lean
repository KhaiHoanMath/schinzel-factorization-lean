module

public import Schinzel.IntermediateGraphWord
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section

/-!
# Transfer of order from the graph to a corner

Write z = yᴮ(1+t). A regular local sheet at (0,0) has, in degree m
in y, a polynomial of degree at most m/B in t. If a polynomial of
t-degree N vanishes on this sheet to order R in t, its order in y
is consequently at least B(R−N).
-/

namespace Schinzel.Toric
open Polynomial

variable {L : Type*} [Field L] {B N R : ℕ} {u v : PowerSeries (L[X])}

/-- A uniform bound on the t-degrees of the coefficients of a series
in y, allowing an excess N from the auxiliary polynomial. -/
def GraphGrowth (B N : ℕ) (u : PowerSeries (L[X])) : Prop :=
  ∀ m, B*(PowerSeries.coeff m u).natDegree ≤ m+B*N

theorem GraphGrowth.sum {ι : Type*} (S : Finset ι) (f : ι → PowerSeries (L[X]))
    (h : ∀ i ∈ S, GraphGrowth B N (f i)) : GraphGrowth B N (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [GraphGrowth]
  | @insert i s hi ih =>
    intro m
    rw [Finset.sum_insert hi, map_add]
    have hv := ih (fun j hj => h j (Finset.mem_insert_of_mem hj)) m
    have hu := h i (Finset.mem_insert_self ..) m
    exact (Nat.mul_le_mul_left B (natDegree_add_le _ _)).trans
      (by
        rcases le_total (PowerSeries.coeff m (f i)).natDegree (PowerSeries.coeff m (∑ j ∈ s, f j)).natDegree with hle | hle
        · rw [max_eq_right hle]; exact hv
        · rw [max_eq_left hle]; exact hu)

theorem GraphGrowth.mul (hu : GraphGrowth B N u) (hv : GraphGrowth B 0 v) :
    GraphGrowth B N (u*v) := by
  intro m
  rw [PowerSeries.coeff_mul]
  have hsum {ι : Type} (S : Finset ι) (f : ι → L[X])
      (h : ∀ i ∈ S, B*(f i).natDegree ≤ m+B*N) :
      B*(∑ i ∈ S, f i).natDegree ≤ m+B*N := by
    by_cases hb : B = 0
    · simp [hb]
    rw [Nat.mul_comm,Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hb) |>.symm]
    apply natDegree_sum_le_of_forall_le
    intro i hi
    rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hb), Nat.mul_comm]
    exact h i hi
  refine hsum _ _ ?_
  intro ij hij
  have h := Finset.mem_antidiagonal.mp hij
  refine (Nat.mul_le_mul_left B natDegree_mul_le).trans ?_
  rw [Nat.mul_add]
  have hv' := hv ij.2
  simp only [Nat.mul_zero,Nat.add_zero] at hv'
  have hu' := hu ij.1
  omega

theorem GraphGrowth.pow (hu : GraphGrowth B 0 u) (n : ℕ) : GraphGrowth B 0 (u^n) := by
  induction n with
  | zero =>
    intro m
    rw [pow_zero, PowerSeries.coeff_one]
    split <;> simp
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hu

theorem GraphGrowth.transfer (h : GraphGrowth B N u)
    (ht : (PowerSeries.C (X : L[X]))^R ∣ u) :
    PowerSeries.X^(B*(R-N)) ∣ u := by
  obtain ⟨v,hv⟩ := ht
  apply PowerSeries.X_pow_dvd_iff.mpr
  intro m hm
  have hd : (X : L[X])^R ∣ PowerSeries.coeff m u := by
    rw [hv,← map_pow,PowerSeries.coeff_C_mul]
    exact dvd_mul_right _ _
  by_contra hn
  have hle := natDegree_le_of_dvd hd hn
  rw [natDegree_X_pow] at hle
  have hh := (Nat.mul_le_mul_left B hle).trans (h m)
  rw [Nat.mul_sub] at hm
  omega

end Schinzel.Toric
