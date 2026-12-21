module

public import Schinzel.UpperTruncation
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section

/-!
# Truncation coefficients modulo a polynomial

The d truncations of respective degrees 0 through d − 1 are already
reduced modulo H of degree d. Their leading coefficients are nonzero,
so the coefficient vectors are independent over the ground field.
-/

namespace Schinzel
open Matrix Polynomial

variable {K : Type*} [Field K] {d : ℕ}

theorem truncation_remainders (H : K[X]) (hd : H.natDegree = d)
    (P : K[X]) (hp : P ≠ 0) (hle : d ≤ P.natDegree) :
    LinearIndependent K (fun (i k : Fin d) =>
      (upperCut P (P.natDegree - i.val) % H).coeff k) := by
  let r (i : Fin d) := upperCut P (P.natDegree - i.val)
  have hdeg (i : Fin d) : (r i).natDegree = i.val := by
    dsimp only [r]
    rw [upperCut_natDegree, Nat.sub_sub_self (i.isLt.le.trans hle)]
  have hne (i : Fin d) : r i ≠ 0 := upperCut_ne_zero hp (Nat.sub_le ..)
  have hmod (i : Fin d) : (r i) % H = r i := by
    have hh : H ≠ 0 := ne_zero_of_natDegree_gt (hd.symm ▸ Nat.zero_lt_of_lt i.isLt)
    apply (Polynomial.mod_eq_self_iff hh).mpr
    rw [degree_eq_natDegree (hne i), degree_eq_natDegree hh, hdeg, hd]
    exact WithBot.coe_lt_coe.mpr i.isLt
  change LinearIndependent K (fun (i k : Fin d) => (r i % H).coeff k)
  simp_rw [hmod]
  let M := Matrix.of (fun (i j : Fin d) => (r j).coeff i)
  change LinearIndependent K M.col
  rw [Matrix.linearIndependent_col_iff, Matrix.nonsingular_iff_det_ne_zero]
  apply (matrixOfPolynomials_isUpperTriangular r (fun i => (hdeg i).le)).det_ne_zero_iff.mpr
  intro i
  change (r i).coeff i.val ≠ 0
  rw [← hdeg i, coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr (hne i)

end Schinzel
