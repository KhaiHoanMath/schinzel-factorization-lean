module

public import Schinzel.RamHeightResidue
public import Mathlib.NumberTheory.Height.NumberField

@[expose] public section

/-!
# Height of the coordinate vector of a monomial basis

Peel off one factor at a time. Each new tuple consists entirely of
entries chosen from the two coordinates of [x : 1] or [y : 1].
-/

namespace Schinzel.Critical
open Height
variable {K α : Type*} [Field K] [NumberField K] [Fintype α] {B C : ℕ}

theorem logHeight_powers_le (x : K) {p : α → ℕ} (hp : ∀ i, p i ≤ B) :
    logHeight (fun i => x ^ p i) ≤ (B:ℝ) * logHeight₁ x := by
  induction B generalizing p with
  | zero =>
    have he (i) : p i = 0 := Nat.eq_zero_of_le_zero (hp i)
    have h := logHeight_pow (fun _ : α => x) 0
    simpa only [he,pow_zero,Nat.cast_zero,zero_mul,← Pi.one_def] using h.le
  | succ B ih =>
    let f : α → Fin 2 := fun i => if p i = 0 then 1 else 0
    let q : α → ℕ := fun i => p i-1
    have hq (i) : q i ≤ B := Nat.sub_le_of_le_add (hp i)
    have he : (fun i => x ^ p i) = (fun i => x ^ q i) * (![x,1] ∘ f) := by
      ext i
      simp only [Pi.mul_apply,q,Function.comp_apply,f]
      cases p i with
      | zero => simp
      | succ n => simp [pow_succ]
    rw [he, Nat.cast_succ,add_mul,one_mul]
    exact (logHeight_mul_le _ _).trans
      (add_le_add (ih hq) ((logHeight_comp_le f ![x,1]).trans_eq (logHeight₁_eq_logHeight x).symm))

theorem logHeight_monomials_le (x y : K) (u : α → Indices B C) :
    logHeight (fun i => x ^ (u i).1.val * y ^ (u i).2.val) ≤
      (B:ℝ) * logHeight₁ x + (C:ℝ) * logHeight₁ y :=
  (logHeight_mul_le (fun i => x ^ (u i).1.val) (fun i => y ^ (u i).2.val)).trans
    (add_le_add (logHeight_powers_le x (fun i => Nat.le_of_lt_succ (u i).1.isLt))
      (logHeight_powers_le y (fun i => Nat.le_of_lt_succ (u i).2.isLt)))

end Schinzel.Critical
