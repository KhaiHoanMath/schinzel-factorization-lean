module

public import Schinzel.RamHeightRect

@[expose] public section

/-!
# Divided differences in the plane

The two divided differences give a polynomial expression for the change
of a sparse equation between two points, including along the diagonal.
The support and the coefficients are allowed to vary.
-/

noncomputable section
namespace Schinzel.Critical
open Finset
open scoped Classical

variable {K ι α : Type*} [Field K]

def term (p q : ι → ℕ) (c : ι → K) (x y : K) (i : ι) : K :=
  c i * x ^ p i * y ^ q i

def value (s : Finset ι) (p q : ι → ℕ) (c : ι → K) (x y : K) : K :=
  ∑ i ∈ s, term p q c x y i

def geom (x y : K) (n : ℕ) : K :=
  ∑ j ∈ range n, x ^ j * y ^ (n-1-j)

theorem geom_mul (x y : K) (n : ℕ) : geom x y n * (x-y) = x^n-y^n := geom_sum₂_mul _ _ _

theorem geom_diag (x : K) (n : ℕ) : geom x x n * x = x^n * n := by
  rw [geom,geom_sum₂_self]
  cases n with
  | zero => simp
  | succ n => rw [Nat.succ_sub_one,mul_assoc,← pow_succ,mul_comm]

def dx (s : Finset ι) (p q : ι → ℕ) (c : ι → K) (X Y : α → K) (r t : α) : K :=
  ∑ i ∈ s, c i * geom (X t) (X r) (p i) * Y t ^ q i

def dy (s : Finset ι) (p q : ι → ℕ) (c : ι → K) (X Y : α → K) (r t : α) : K :=
  ∑ i ∈ s, c i * X r ^ p i * geom (Y t) (Y r) (q i)

variable (s : Finset ι) (p q : ι → ℕ) (c : ι → K) (X Y : α → K) (r t : α)

theorem difference :
    dx s p q c X Y r t * (X t-X r) + dy s p q c X Y r t * (Y t-Y r) =
      value s p q c (X t) (Y t) - value s p q c (X r) (Y r) := by
  rw [dx,dy,sum_mul,sum_mul,← sum_add_distrib,value,value,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold term
  linear_combination c i * Y t ^ q i * geom_mul (X t) (X r) (p i) +
    c i * X r ^ p i * geom_mul (Y t) (Y r) (q i)

theorem dx_diag :
    dx s p q c X Y r r * X r = ∑ i ∈ s, term p q c (X r) (Y r) i * p i := by
  rw [dx,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  unfold term
  linear_combination c i * Y r ^ q i * geom_diag (X r) (p i)

theorem dy_diag :
    dy s p q c X Y r r * Y r = ∑ i ∈ s, term p q c (X r) (Y r) i * q i := by
  rw [dy,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  unfold term
  linear_combination c i * X r ^ p i * geom_diag (Y r) (q i)

variable {s p q} {B C : ℕ}
theorem dx_mem (hp : ∀ i ∈ s, p i ≤ B) (hq : ∀ i ∈ s, q i ≤ C) :
    dx s p q c X Y r ∈ rect B C X Y := by
  let f (i : ι) (j : ℕ) := (c i * X r ^ (p i-1-j)) • (fun t => X t^j * Y t^(q i))
  have he : dx s p q c X Y r = ∑ i ∈ s, ∑ j ∈ range (p i), f i j := by
    ext t
    rw [dx,Finset.sum_apply]
    apply sum_congr rfl
    intro i _
    rw [geom,mul_sum,sum_mul,Finset.sum_apply]
    apply sum_congr rfl
    intro j _
    simp only [f,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he]
  refine Submodule.sum_mem _ fun i hi => Submodule.sum_mem _ fun j hj => ?_
  exact Submodule.smul_mem _ _ (monomial_mem ((mem_range.mp hj).le.trans (hp i hi)) (hq i hi))

theorem dy_mem (hq : ∀ i ∈ s, q i ≤ C) :
    dy s p q c X Y r ∈ rect B C X Y := by
  let f (i : ι) (j : ℕ) :=
    (c i * X r ^ p i * Y r ^ (q i-1-j)) • (fun t => X t^0 * Y t^j)
  have he : dy s p q c X Y r = ∑ i ∈ s, ∑ j ∈ range (q i), f i j := by
    ext t
    rw [dy,Finset.sum_apply]
    apply sum_congr rfl
    intro i _
    rw [geom,mul_sum,Finset.sum_apply]
    apply sum_congr rfl
    intro j _
    simp only [f,Pi.smul_apply,smul_eq_mul,pow_zero]
    ring
  rw [he]
  refine Submodule.sum_mem _ fun i hi => Submodule.sum_mem _ fun j hj => ?_
  exact Submodule.smul_mem _ _ (monomial_mem (Nat.zero_le B) ((mem_range.mp hj).le.trans (hq i hi)))

/-- The two line weights are affine functions of the rectangular exponents.
The constant term allows arbitrary monomial translations of the support. -/
def AffineWeight (s : Finset ι) (p q : ι → ℕ) (a : ι → ℤ) : Prop :=
  ∃ u v w : ℤ, ∀ i ∈ s, a i = u * (p i:ℤ) + v * (q i:ℤ) + w

theorem expand_weight {a : ι → ℤ} {u v w : ℤ}
    (ha : ∀ i ∈ s, a i = u * (p i:ℤ) + v * (q i:ℤ) + w)
    (hz : value s p q c (X r) (Y r) = 0) :
    ∑ i ∈ s, term p q c (X r) (Y r) i * (a i:K) =
    (u:K) * dx s p q c X Y r r * X r + (v:K) * dy s p q c X Y r r * Y r := by
  rw [mul_assoc,mul_assoc (v:K),dx_diag,dy_diag]
  conv => rhs; rw [← add_zero (_ + _),← mul_zero (w:K),← hz,value,mul_sum,mul_sum,mul_sum,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [ha i hi]
  push_cast
  ring

end Schinzel.Critical
