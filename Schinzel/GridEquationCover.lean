module

public import Schinzel.GridEquationRoot
public import Schinzel.GridConvolutionPhase

@[expose] public section

/-!
# Recovering the sheet character

Write B = qt + a. The logarithmic equation splits the b-th power of
α^t into the sheet character and a factor on the logged branch.
-/

noncomputable section
namespace Schinzel.Grid
open scoped Real
variable {B q : ℕ} [NeZero q] {k : ZMod B} {g : ℂ → ℂ} {z : ℂ}

def branchExponent (B : ℕ) (b : ZMod q) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  (b.val : ℂ) * (g z - ((B % q : ℕ) : ℂ) * (z * Complex.I)) / q

theorem GridEquation.cover_power (he : GridEquation k g z) (b : ZMod q) :
    ((fibreExp z) ^ (B / q)) ^ b.val =
      sheetCharacter b k * Complex.exp (branchExponent B b g z) := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hB : (B : ℂ) = (q : ℂ) * ((B / q : ℕ) : ℂ) + ((B % q : ℕ) : ℂ) := by
    exact_mod_cast (Nat.div_add_mod B q).symm
  have hs : sheetCharacter b k =
      Complex.exp (2 * π * Complex.I * ((b.val * k.val : ℕ) : ℂ) / q) := by
    rw [sheetCharacter, show b * (k.val : ZMod q) =
      ((b.val * k.val : ℕ) : ZMod q) by rw [Nat.cast_mul, ZMod.natCast_zmod_val]]
    exact ZMod.toCircle_natCast _
  have hg : g z = (B : ℂ) * (z * Complex.I) - k.val * (2 * π * Complex.I) :=
    eq_sub_of_add_eq he.symm
  rw [fibreExp, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, hs,
    ← Complex.exp_add, branchExponent, hg, hB, Nat.cast_mul]
  congr 1
  field_simp
  ring

end Schinzel.Grid
