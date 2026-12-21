module

public import Schinzel.FibreWidth

@[expose] public section

/-!
# Plane equations cut out by two columns

First remove the two coordinate factors. Divisibility on the torus
then implies ordinary polynomial divisibility. All degree bounds come
from the original polynomial, before passage to a factor.
-/

namespace Schinzel
open Polynomial Matrix
open scoped Matrix
variable {K : Type*} [Field K] {n s : ℕ}

private theorem remove_power {M : Type*} [CommMonoidWithZero M] [IsCancelMulZero M]
    {x a b : M} (hp : Prime x) (ha : ¬ x ∣ a) (k : ℕ) (h : a ∣ x^k*b) : a ∣ b := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ', mul_assoc] at h
    exact ih ((hp.left_dvd_or_dvd_right_of_dvd_mul h).resolve_left ha)

theorem bivariateLaurent_dvd {F G : Polynomial (K[X])}
    (h0 : F.coeff 0 ≠ 0) (hx : ¬ C X ∣ F)
    (h : bivariateLaurent F ∣ bivariateLaurent G) : F ∣ G := by
  obtain ⟨P,hP⟩ := h
  obtain ⟨A,k,he⟩ := bivariate_clear P
  have hd : F ∣ (C (X:K[X]))^k * (X^k * G) := by
    refine ⟨A,bivariateLaurent_injective ?_⟩
    rw [← _root_.map_pow, map_mul, map_mul, map_mul, hP, he, map_mul]
    ring
  exact remove_power prime_X (fun h => h0 (X_dvd_iff.mp h)) k
    (remove_power (prime_C_iff.mpr prime_X) hx k hd)

theorem planeColumns_mul (V : Rect n s) (c r : Vec s) :
    V * planeColumns c r = planeColumns (V *ᵥ c) (V *ᵥ r) := by
  ext i j
  fin_cases j <;> rfl

theorem section_equations {P : Laurent K n} {V : Rect n s} {H : Laurent K s}
    {c r w : Vec s} {B Q : ℕ} (hQ : 1 ≤ Q) (hw : w = r + (B:ℤ) • c)
    (hn : spec (V *ᵥ w) P ≠ 0) (hd : H ∣ chartPull V P)
    (hc : core (spec (V *ᵥ w) P) ∣ spec w H)
    (hi : ∀ q : ℕ, 0 < q → q ≤ Q → Irreducible (genericFibre (chartPull
      (planeColumns ((q:ℤ) • c) (r + ((B%q:ℕ):ℤ) • c)) H))) :
    ∃ F G : Polynomial (K[X]),
      Associated (spec (V *ᵥ w) P) (planeSpecialize B G).toLaurent ∧
      core (spec (V *ᵥ w) P) ∣ (planeSpecialize B F).toLaurent ∧
      F.coeff 0 ≠ 0 ∧ F ∣ G ∧ G ≠ 0 ∧ 0 < F.natDegree ∧
      (∀ j, (G.coeff j).natDegree ≤ sectionConstant P * (radius (V *ᵥ r)+1)) ∧
      (∀ q, 0 < q → q ≤ Q → Irreducible
        ((coverPoly (B%q) q F).map (algebraMap K[X] (FractionRing K[X])))) ∧
      F.natDegree ≤ sectionConstant P * radius (V *ᵥ c) := by
  have hv : V *ᵥ w = V *ᵥ r + (B:ℤ) • (V *ᵥ c) := by
    rw [hw, mulVec_add, mulVec_smul]
  have hP : chartPull (planeColumns (V *ᵥ c) (V *ᵥ r)) P ≠ 0 := by
    intro h
    apply hn
    rw [hv, ← planeColumns_direction, ← spec_chartPull, h, map_zero]
  have hd' := _root_.map_dvd (chartPull (planeColumns c r)) hd
  rw [← chartPull_mul, planeColumns_mul] at hd'
  obtain ⟨G,heG,hG,_,hb,hl⟩ := section_preimage P _ _ hP
  obtain ⟨F,heF,hF,hx,_⟩ := section_preimage H _ _ (ne_zero_of_dvd_ne_zero hP hd')
  have hFG := bivariateLaurent_dvd hF hx (heF.dvd.trans (hd'.trans heG.symm.dvd))
  have hGn : G ≠ 0 := fun h => hG (by rw [h, coeff_zero])
  have hcov := fun q hq hq' =>
    irreducible_cover_of_columns hq hF heF (hi q hq hq')
  have hpos := ((hcov 1 (by decide) hQ).natDegree_pos).trans_le natDegree_map_le
  rw [coverPoly_natDegree, one_mul] at hpos
  refine ⟨F,G,?_,hc.trans ?_,hF,hFG,hGn,hpos,hl,hcov,(natDegree_le_of_dvd hFG hGn).trans hb⟩
  · rw [hv]
    exact (planeColumns_spec B heG).symm
  · rw [hw]
    exact (planeColumns_spec B heF).symm.dvd

end Schinzel
