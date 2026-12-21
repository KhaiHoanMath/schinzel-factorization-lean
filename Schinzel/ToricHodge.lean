module

public import Schinzel.ToricDiscriminant

@[expose] public section

/-!
# The numerical intersection argument

We isolate the numerical part of the normal-surface argument. Pullback
to a resolution preserves the relevant intersection numbers. The Hodge
index hypothesis is imposed only on classes orthogonal to the ample
class H. The total pullback L of the graph is isotropic.
-/

namespace Schinzel.Toric

section Pairing

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
    {b : V →ₗ[ℚ] V →ₗ[ℚ] ℚ} {H L P : V} {B : ℕ}

private theorem nonpositive_on_perp (hs : ∀ x y, b x y = b y x)
    (hi : ∀ x, b x H = 0 → b x x ≤ 0) (hl : b L L = 0) (hh : b L H ≠ 0)
    {x : V} (hx : b x L = 0) : b x x ≤ 0 := by
  let t := b x H / b L H
  have he : b (x - t • L) H = 0 := by
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, div_mul_cancel₀ _ hh, sub_self]
  have hn := hi _ he
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
    hs L x,hx,hl,smul_zero,sub_zero] at hn
  exact hn

/-- The Eᵢ stand for the differences between d times one chosen sheet
of an exceptional class and its total pullback to the cover. The common
negative square is written as -a. -/
theorem exceptional_bound (hs : ∀ x y, b x y = b y x)
    (hi : ∀ x, b x H = 0 → b x x ≤ 0) (hl : b L L = 0) (hh : b L H ≠ 0)
    (hp : b P L = 0) (E : Fin B → V)
    (he : ∀ i, b (E i) L = 0)
    {a k : ℚ} (ha : 0 < a)
    (hee : ∀ i j, b (E i) (E j) = if i = j then -a else 0)
    (hep : ∀ i, b (E i) P = -k) :
    (B : ℚ)*k^2 ≤ a * (- b P P) := by
  let Y := ∑ i, E i
  have hy : b Y L = 0 := by simp [Y,map_sum,LinearMap.sum_apply,he]
  have hyy : b Y Y = -(B : ℚ)*a := by
    simp [Y,map_sum,LinearMap.sum_apply,hee]
  have hyp : b Y P = -(B : ℚ)*k := by
    simp [Y,map_sum,LinearMap.sum_apply,hep]
  have hz : b (a • P - k • Y) L = 0 := by
    simp [map_sub,map_smul,hp,hy]
  have h := nonpositive_on_perp hs hi hl hh hz
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    hs P Y,hyp,hyy] at h
  apply le_of_mul_le_mul_left _ ha
  linarith

end Pairing

end Schinzel.Toric
