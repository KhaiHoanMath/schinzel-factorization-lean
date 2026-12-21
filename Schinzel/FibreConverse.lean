module

public import Schinzel.BinaryNormalize

@[expose] public section

/-!
# Irreducibility after adjoining both inverse coordinates

Every Laurent polynomial can be cleared by a single monomial in the
ordinary polynomial ring. This gives the localization argument without
a choice of a second presentation for the Laurent ring.
-/

namespace Schinzel
open Polynomial
open scoped Matrix
variable {K : Type*} [Field K]

theorem bivariateLaurent_injective :
    Function.Injective (bivariateLaurent (K := K)) := by
  intro F G h
  ext i j
  rw [← bivariateLaurent_coeff, h, bivariateLaurent_coeff]

theorem bivariate_clear (P : Laurent K 2) :
    ∃ (A : Polynomial (K[X])) (M : ℕ),
      bivariateLaurent A = P * bivariateLaurent (C (X ^ M) * X ^ M) := by
  let M := P.coeff.support.sup (fun v => (v 0).natAbs + (v 1).natAbs)
  let a : Vec 2 := ![-(M:ℤ), -(M:ℤ)]
  have ha (v : Vec 2) (hv : v ∈ P.coeff.support) : a ≤ v := by
    have h : (v 0).natAbs + (v 1).natAbs ≤ M := Finset.le_sup
      (f := fun w : Vec 2 => (w 0).natAbs + (w 1).natAbs) hv
    intro i
    fin_cases i
    · change -(M:ℤ) ≤ v 0; omega
    · change -(M:ℤ) ≤ v 1; omega
  refine ⟨binaryShift P a, M, ?_⟩
  · rw [← one_mul ((X:K[X])^M), ← C_1, bivariateLaurent_monomial]
    conv => rhs; lhs; rw [← binaryShift_eq ha]
    have hz : a + ![(M:ℤ),(M:ℤ)] = 0 := by
      funext i
      fin_cases i <;> simp [a]
    rw [mul_assoc, AddMonoidAlgebra.single_mul_single, hz, mul_one]
    rw [show (AddMonoidAlgebra.single 0 1 : Laurent K 2) = 1 from rfl, mul_one]

theorem bivariate_denominator (P : Laurent K 2) :
    ∃ (A S : Polynomial (K[X])), IsUnit (bivariateLaurent S) ∧
      bivariateLaurent A = P * bivariateLaurent S := by
  obtain ⟨A,M,h⟩ := bivariate_clear P
  refine ⟨A, _, ?_, h⟩
  rw [← one_mul ((X:K[X])^M), ← C_1, bivariateLaurent_monomial]
  exact monomial_unit _ one_ne_zero

theorem irreducible_bivariateLaurent {F : Polynomial (K[X])}
    (hi : Irreducible F) (h0 : F.coeff 0 ≠ 0) (hd : 0 < F.natDegree) :
    Irreducible (bivariateLaurent F) := by
  have hne : bivariateLaurent F ≠ 0 :=
    (map_ne_zero_iff _ bivariateLaurent_injective).mpr hi.ne_zero
  refine ⟨fun hu => hd.ne' (bivariateLaurent_unit_degree h0 hu), ?_⟩
  intro A B h
  obtain ⟨a, s, hs, ha⟩ := bivariate_denominator A
  obtain ⟨b, t, ht, hb⟩ := bivariate_denominator B
  have he : F * (s*t) = a*b := by
    apply bivariateLaurent_injective
    rw [map_mul, map_mul, map_mul, ha, hb, h]
    ring
  have clear {P : Laurent K 2} {p u : Polynomial (K[X])}
      (hu : IsUnit (bivariateLaurent u)) (hp : bivariateLaurent p = P * bivariateLaurent u)
      (hdv : F ∣ p) : bivariateLaurent F ∣ P := by
    have hc := _root_.map_dvd bivariateLaurent hdv
    rw [hp] at hc
    exact hc.trans (Associated.dvd (associated_mul_unit_right _ _ hu).symm)
  rcases hi.prime.dvd_or_dvd (show F ∣ a*b from ⟨_, he.symm⟩) with hx | hx
  · right
    have hh := clear hs ha hx
    rw [h] at hh hne
    exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left (left_ne_zero_of_mul hne)).mp
      (by rw [mul_one]; exact hh))
  · left
    have hh := clear ht hb hx
    rw [h, mul_comm A] at hh hne
    exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left (left_ne_zero_of_mul hne)).mp
      (by rw [mul_one]; exact hh))

end Schinzel
