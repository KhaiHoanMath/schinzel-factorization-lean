module

public import Schinzel.Laurent

@[expose] public section

/-! # Adjoining one Laurent variable -/

noncomputable section
namespace Schinzel
open AddMonoidAlgebra

variable {K : Type*} [Field K] {n : ℕ}

/-- Pad exponents with a zero in the first coordinate. -/
def pad (n : ℕ) : Vec n →+ Vec (n+1) where
  toFun v := Fin.cons 0 v
  map_zero' := by ext i; cases i using Fin.cases <;> simp
  map_add' v w := by ext i; cases i using Fin.cases <;> simp

@[simp] theorem pad_zero (v : Vec n) : pad n v 0 = 0 := by
  simp [pad]

@[simp] theorem pad_succ (v : Vec n) (i : Fin n) : pad n v i.succ = v i := by
  simp [pad]

theorem pad_injective (n : ℕ) : Function.Injective (pad n) := by
  intro x y h
  ext i
  simpa using congrFun h i.succ

/-- Extend by one unused variable. -/
def extend : Laurent K n →+* Laurent K (n+1) := mapDomainRingHom K (pad n)

@[simp] theorem extend_single (v : Vec n) (a : K) :
    extend (single v a) = single (pad n v) a := mapDomain_single

end Schinzel
