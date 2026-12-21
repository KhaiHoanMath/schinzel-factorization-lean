module

public import Schinzel.RamHeightPencil

@[expose] public section

/-!
# The Bézoutian identity behind the pencil

For two equations f, g through r, let h be the determinant of their
divided differences from r. Then (x - xᵣ) h = f Δᵧg - g Δᵧf.
After multiplying by a geometric sum this expresses
(X - xᵣ^B) h in the column space over K[X] of the pencil.
-/

noncomputable section
namespace Schinzel.Critical.Pencil
open Polynomial Finset Matrix
open scoped Classical

variable {K ι : Type*} [Field K] {B D : ℕ}
  {s : Finset ι} {p q : ι → ℕ} {c d : ι → K}

def equation (s : Finset ι) (p q : ι → ℕ) (c : ι → K) : Plane K :=
  fun t => value s p q c t.1 t.2

def factor (s : Finset ι) (p q : ι → ℕ) (c : ι → K) (B : ℕ) (r : K × K) : Plane K :=
  dy s p q c Prod.fst Prod.snd r * (fun t => geom t.1 r.1 B)

theorem equation_mem (c : ι → K) (hp : ∀ i ∈ s, p i ≤ B) (hq : ∀ i ∈ s, q i ≤ D) :
    equation s p q c ∈ rect B D Prod.fst Prod.snd := by
  have he : equation s p q c = ∑ i ∈ s, c i • (fun r : K × K => r.1 ^ p i * r.2 ^ q i) := by
    ext r
    simp only [equation,value,term,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_assoc]
  rw [he]
  exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (monomial_mem (hp i hi) (hq i hi))

theorem factor_mem (c : ι → K) (r : K × K) (hq : ∀ i ∈ s, q i ≤ D) :
    factor s p q c B r ∈ rect (2*B) (2*D) Prod.fst Prod.snd := by
  apply rect_mul (dy_mem _ _ _ _ hq)
  have he : (fun t : K × K => geom t.1 r.1 B) =
      ∑ j ∈ range B, r.1 ^ (B-1-j) • (fun t : K × K => t.1^j * t.2^0) := by
    ext t
    simp only [geom,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,pow_zero,mul_one,mul_comm]
  rw [he]
  exact Submodule.sum_mem _ fun j hj =>
    Submodule.smul_mem _ _ (monomial_mem (mem_range.mp hj).le (Nat.zero_le D))

theorem identity (B : ℕ) (r : K × K)
    (hf : value s p q c r.1 r.2 = 0) (hg : value s p q d r.1 r.2 = 0) :
    let h := separator s p q c d Prod.fst Prod.snd r
    factor s p q d B r * equation s p q c - factor s p q c B r * equation s p q d =
      h * shift K B - (r.1 ^ B) • h := by
  intro h
  ext t
  have e := difference s p q c Prod.fst Prod.snd r t
  have e' := difference s p q d Prod.fst Prod.snd r t
  rw [hf,sub_zero] at e
  rw [hg,sub_zero] at e'
  simp only [factor,equation,h,separator,shift,Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,← e,← e']
  linear_combination
    (dx s p q c Prod.fst Prod.snd r t * dy s p q d Prod.fst Prod.snd r t -
      dy s p q c Prod.fst Prod.snd r t * dx s p q d Prod.fst Prod.snd r t) *
        geom_mul t.1 r.1 B

variable [Infinite K]
def pencil (B D : ℕ) (s : Finset ι) (p q : ι → ℕ) (c d : ι → K) :=
  mat B D (equation s p q c) (equation s p q d)

def H (B D : ℕ) (s : Finset ι) (p q : ι → ℕ) (c d : ι → K) (r : K × K) :=
  coeffs K (4*B) (4*D) (separator s p q c d Prod.fst Prod.snd r)

theorem certificate (hp : ∀ i ∈ s, p i ≤ B) (hq : ∀ i ∈ s, q i ≤ D)
    (r : K × K) (hf : value s p q c r.1 r.2 = 0) (hg : value s p q d r.1 r.2 = 0) :
    ∃ u : Cols B D → K[X], pencil B D s p q c d *ᵥ u =
      fun i => (X - C (r.1^B)) * C (H B D s p q c d r i) := by
  let R := LinearMap.range (pencil B D s p q c d).mulVecLin
  let f := equation s p q c
  let g := equation s p q d
  have e := identity B r hf hg
  let h := separator s p q c d Prod.fst Prod.snd r
  have hm : h ∈ rect (2*B) (2*D) Prod.fst Prod.snd := separator_mem hp hq
  have h₁ := (columns f g (factor_mem (p := p) (B := B) d r hq)).1
  have h₂ := (columns f g (factor_mem (p := p) (B := B) c r hq)).2.1
  have h₃ := (columns f g hm).2.2
  have h₄ := R.add_mem h₃ (R.sub_mem h₁ h₂)
  unfold eqCol f g varCol at h₄
  rw [← map_sub, e, map_sub, map_smul,sub_add_sub_cancel] at h₄
  change (fun i => (X - C (r.1^B)) * C (H B D s p q c d r i)) ∈ R
  convert h₄ using 1
  ext i : 1
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Polynomial.smul_eq_C_mul,sub_mul]
  rfl

end Schinzel.Critical.Pencil
