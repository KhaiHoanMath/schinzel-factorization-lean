module

public import Schinzel.ToricLiftMap

@[expose] public section

/-!
# The monic single-column criterion suffices

The original Laurent equation is restricted along two columns.
The bounded column d is absorbed into the ordinary degree. Only the
other column r is subject to a lower bound on its relations.
-/

namespace Schinzel

open Polynomial Toric

namespace Toric

def fibreDegreeExp (n A : ℕ) : ℕ := (n+2)*(2*A+2)

private theorem fibre_bounds {n s D A : ℕ} {r : Vec s}
    (hs : s ≤ n) (hD : 2 ≤ D) (hr : NoShortRelation (D^fibreDegreeExp n A) r) :
    s*(D*D) ≤ D^(n+2) ∧ D ≤ D^(n+2) ∧
    NoShortRelation ((D^(n+2))^(2*A)) r ∧ NoShortRelation (2*D^(n+2)) r ∧
    NoShortRelation (2*D) r := by
  have hx := Nat.le_self_pow (show n+2 ≠ 0 by omega) D
  have hd : 0 < D := by omega
  have ht : 2 ≤ D^(n+2) := hD.trans hx
  have hshort (M : ℕ) (hm : M ≤ (D^(n+2))^(2*A+2)) : NoShortRelation M r := by
    rw [← pow_mul] at hm
    exact fun u hu hb => hr _ hu fun j => (hb j).trans hm
  have hh : 2*D^(n+2) ≤ (D^(n+2))^(2*A+2) := by
    refine (Nat.mul_le_mul_right _ ht).trans ?_
    rw [← pow_two]
    exact Nat.pow_le_pow_right (by positivity) (by omega)
  refine ⟨?_,hx,hshort _ (Nat.pow_le_pow_right (by positivity) (by omega)),
    hshort _ hh,hshort _ ((Nat.mul_le_mul_left 2 hx).trans hh)⟩
  rw [pow_add, pow_two]
  exact Nat.mul_le_mul_right _ (hs.trans (Nat.lt_pow_self hD).le)

end Toric

theorem MonicLineBertini.geometric {K : Type*} [Field K] {n A : ℕ}
    (h : MonicLineBertini K n A) : GeometricToricBertini K n (fibreDegreeExp n A) := by
  intro s D hs hs' hD F r d hf hi hw hd hd' hr
  obtain ⟨a,ha,hmin,h0,hpos⟩ := exists_fibre_origin hf hd
  obtain ⟨hsize,hwidth,h₁,h₂,h₃⟩ := fibre_bounds hs' hD hr
  have hspecial := h.nonmonic hs hs' (hD.trans hwidth) hpos
    ((fibrePolynomial_bound ha hw hd').trans hsize)
    (fun i => window_mono hwidth (fibrePolynomial_window ha hw i))
    (fibrePolynomial_powers hmin h0 hpos hi) h₁ h₂
  have h0' : ((fibrePolynomial F d a).map (lineField r)).coeff 0 ≠ 0 := by
    rw [coeff_map]
    exact lineField_nonzero h0 (fibrePolynomial_window ha hw _) h₃
  have hshift := (RankOne.toLaurent_irreducible_iff h0').mpr hspecial
  rw [← fibrePolynomial_line hmin, map_mul, map_mul] at hshift
  exact fibrePrime_of_irreducible ((irreducible_mul_isUnit
    (((monomial_unit (-a) (one_ne_zero (α := K))).map (chartPull (planeColumns d r))).map
      genericFibre)).mp hshift)

theorem MonicLineBertini.descend {K : Type*} [Field K] [CharZero K] {n A : ℕ}
    (h : MonicLineBertini (AlgebraicClosure K) n A) :
    ToricBertiniBound K n (descentExp n (fibreDegreeExp n A)) :=
  h.geometric.descend

end Schinzel
