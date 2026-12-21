module

public import Schinzel.RamHeightCoefficients

@[expose] public section

/-!
# A rectangular pencil for the critical coordinates

The columns are the monomial multiples of f, g and X - x^B, where
X is the pencil variable and x the first plane coordinate. We never
divide out common components. The two identities supplied by a
divided-difference determinant suffice.
-/

noncomputable section
namespace Schinzel.Critical.Pencil
open Polynomial Finset Matrix
open scoped Classical

abbrev Rows (B D : ℕ) := Indices (4*B) (4*D)
abbrev Cols (B D : ℕ) := Option Bool × Indices (2*B) (2*D)
abbrev Plane (K : Type*) := K × K → K

variable {K ι : Type*} [Field K] [Infinite K] {B D : ℕ} {f g : Plane K}

def shift (K : Type*) [Field K] (B : ℕ) : Plane K := fun r => r.1 ^ B

def eqCol (B D : ℕ) (f z : Plane K) : Rows B D → K[X] :=
  lift (4*B) (4*D) (z * f)

def varCol (B D : ℕ) (z : Plane K) : Rows B D → K[X] :=
  (X : K[X]) • lift (4*B) (4*D) z - lift (4*B) (4*D) (z * shift K B)

def column (B D : ℕ) (f g : Plane K) (j : Cols B D) : Rows B D → K[X] :=
  match j.1 with
  | none => varCol B D (mon K j.2)
  | some false => eqCol B D f (mon K j.2)
  | some true => eqCol B D g (mon K j.2)

def mat (B D : ℕ) (f g : Plane K) : Matrix (Rows B D) (Cols B D) K[X] :=
  Matrix.of fun i j => column B D f g j i

omit [Infinite K] in
theorem shift_mem : shift K B ∈ rect B D Prod.fst Prod.snd := by
  unfold shift
  simpa only [pow_zero,mul_one] using
    (monomial_mem (X := (Prod.fst : K × K → K)) (Y := Prod.snd) (le_refl B) (Nat.zero_le D))

omit [Infinite K] in
theorem mon_mem (j : Indices B D) : mon K j ∈ rect B D Prod.fst Prod.snd :=
  monomial_mem (Nat.le_of_lt_succ j.1.isLt) (Nat.le_of_lt_succ j.2.isLt)

omit [Infinite K] in
theorem shift_product {z : Plane K} (hz : z ∈ rect (2*B) (2*D) Prod.fst Prod.snd)
    (hf : f ∈ rect B D Prod.fst Prod.snd) :
    z * f ∈ rect (4*B) (4*D) Prod.fst Prod.snd := by
  rw [show 4*B = 2*(2*B) by omega, show 4*D = 2*(2*D) by omega]
  exact rect_mul hz (mono (by omega) (by omega) hf)

theorem eval_eqCol (r : K × K) (t : K) (j : Indices (2*B) (2*D))
    (hf : f ∈ rect B D Prod.fst Prod.snd) (hr : f r = 0) :
    ∑ i, row (4*B) (4*D) Prod.fst Prod.snd r i * eval t (eqCol B D f (mon K j) i) = 0 := by
  simp only [eqCol,lift,LinearMap.coe_mk,AddHom.coe_mk,eval_C]
  rw [← dotProduct,recover (shift_product (mon_mem j) hf),Pi.mul_apply,hr,mul_zero]

theorem eval_varCol (r : K × K) (j : Indices (2*B) (2*D)) :
    ∑ i, row (4*B) (4*D) Prod.fst Prod.snd r i *
      eval (r.1 ^ B) (varCol B D (mon K j) i) = 0 := by
  have hm : mon K j ∈ rect (4*B) (4*D) Prod.fst Prod.snd :=
    mono (by omega) (by omega) (mon_mem j)
  simp only [varCol,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,lift,LinearMap.coe_mk,
    AddHom.coe_mk,eval_sub,eval_mul,eval_X,eval_C,mul_sub,sum_sub_distrib]
  conv_lhs =>
    lhs
    enter [2,i]
    rw [mul_left_comm]
  rw [← mul_sum,← dotProduct,← dotProduct,recover hm,
    recover (shift_product (mon_mem j) shift_mem),Pi.mul_apply,shift,mul_comm,sub_self]

theorem annihilates (r : K × K)
    (hf : f ∈ rect B D Prod.fst Prod.snd) (hg : g ∈ rect B D Prod.fst Prod.snd)
    (hr : f r = 0) (hs : g r = 0) (j : Cols B D) :
    ∑ i, row (4*B) (4*D) Prod.fst Prod.snd r i * eval (r.1 ^ B) (mat B D f g i j) = 0 := by
  rcases j with ⟨_ | (_ | _),j⟩
  · exact eval_varCol _ _
  · exact eval_eqCol _ _ _ hf hr
  · exact eval_eqCol _ _ _ hg hs

theorem columns (f g : Plane K) {z : Plane K} (hz : z ∈ rect (2*B) (2*D) Prod.fst Prod.snd) :
    eqCol B D f z ∈ LinearMap.range (mat B D f g).mulVecLin ∧
    eqCol B D g z ∈ LinearMap.range (mat B D f g).mulVecLin ∧
    varCol B D z ∈ LinearMap.range (mat B D f g).mulVecLin := by
  let R := LinearMap.range (mat B D f g).mulVecLin
  have hc (j : Cols B D) : column B D f g j ∈ R := by
    rw [show R = _ from Matrix.range_mulVecLin _]
    exact Submodule.subset_span ⟨j,rfl⟩
  refine Submodule.span_induction (p := fun z _ =>
    eqCol B D f z ∈ R ∧ eqCol B D g z ∈ R ∧ varCol B D z ∈ R) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨j,rfl⟩
    exact ⟨hc (some false,j),hc (some true,j),hc (none,j)⟩
  · simp [eqCol,varCol]
  · intro x y _ _ hx hy
    refine ⟨?_,?_,?_⟩
    · simpa only [eqCol,add_mul,map_add] using R.add_mem hx.1 hy.1
    · simpa only [eqCol,add_mul,map_add] using R.add_mem hx.2.1 hy.2.1
    · unfold varCol
      rw [add_mul,map_add,map_add,smul_add,add_sub_add_comm]
      exact R.add_mem hx.2.2 hy.2.2
  · intro a z _ hz
    refine ⟨?_,?_,?_⟩
    · unfold eqCol
      rw [smul_mul_assoc,map_smul]
      exact R.smul_of_tower_mem a hz.1
    · unfold eqCol
      rw [smul_mul_assoc,map_smul]
      exact R.smul_of_tower_mem a hz.2.1
    · unfold varCol
      rw [smul_mul_assoc,map_smul,map_smul,smul_comm,← smul_sub]
      exact R.smul_of_tower_mem a hz.2.2

end Schinzel.Critical.Pencil
