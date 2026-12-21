module

public import Schinzel.MonomialLine
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Prime.Lemmas
public import Mathlib.Data.Nat.Prime.Int

@[expose] public section

/-!
# Surviving terms in a Laurent factorization

Proportionality of the coefficient vectors preserves the support. If both
integral factors have nonzero reduction modulo the prime, the product has
nonzero reduction too. The one surviving term of the product is then a
Laurent unit, so each factor reduces to a monomial.
-/

namespace Schinzel
open AddMonoidAlgebra

variable {n p : ℕ} {F A B : Laurent ℤ n}

theorem surviving_terms (h : MonomialAt F p)
    (ha : ∃ x, ¬ (p : ℤ) ∣ A.coeff x) (hb : ∃ x, ¬ (p : ℤ) ∣ B.coeff x)
    (he : ∀ x y, (A * B).coeff x * F.coeff y = (A * B).coeff y * F.coeff x) :
    (A * B).coeff.support = F.coeff.support ∧ MonomialAt (A * B) p ∧
    (∃ v ∈ A.coeff.support, ∀ u ∈ A.coeff.support, u ≠ v → (p : ℤ) ∣ A.coeff u) ∧
    (∃ v ∈ B.coeff.support, ∀ u ∈ B.coeff.support, u ≠ v → (p : ℤ) ∣ B.coeff u) := by
  let _ : Fact p.Prime := ⟨h.prime⟩
  have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp h.prime
  let ρ := mapRingHom (Vec n) (Int.castRingHom (ZMod p))
  have hc (P : Laurent ℤ n) (v : Vec n) :
      (ρ P).coeff v = 0 ↔ (p : ℤ) ∣ P.coeff v := by
    unfold ρ
    rw [coeff_mapRingHom]
    exact ZMod.intCast_zmod_eq_zero_iff_dvd _ _
  have hn (P : Laurent ℤ n) (hP : ∃ x, ¬ (p : ℤ) ∣ P.coeff x) : ρ P ≠ 0 := by
    obtain ⟨x, hx⟩ := hP
    intro hz
    exact hx ((hc P x).mp (by rw [hz, coeff_zero, Finsupp.zero_apply]))
  have hprod : ρ (A * B) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero (hn A ha) (hn B hb)
  obtain ⟨t, ht, hpt, hother⟩ := h.single
  have hd (v : Vec n) (hv : v ≠ t) : (p : ℤ) ∣ (A * B).coeff v := by
    have hF : (p : ℤ) ∣ F.coeff v := by
      by_cases hmem : v ∈ F.coeff.support
      · exact hother v hmem hv
      rw [Finsupp.notMem_support_iff.mp hmem]
      exact dvd_zero _
    have hdiv : (p : ℤ) ∣ (A * B).coeff v * F.coeff t := by
      rw [he]
      exact dvd_mul_of_dvd_right hF _
    exact (hp.dvd_or_dvd hdiv).resolve_right hpt
  have hm : ρ (A * B) = single t ((ρ (A * B)).coeff t) := by
    ext v
    by_cases hv : v = t
    · rw [hv, coeff_single, Finsupp.single_eq_same]
    rw [coeff_single, Finsupp.single_eq_of_ne hv]
    exact (hc _ _).mpr (hd v hv)
  have hr : (ρ (A * B)).coeff t ≠ 0 := fun hz =>
    hprod (hm.trans (by rw [hz, single_zero]))
  have hnt := (hc _ _).not.mp hr
  have hne : (A * B).coeff t ≠ 0 := fun hz => hnt (hz.symm ▸ dvd_zero _)
  have hsup : (A * B).coeff.support = F.coeff.support := by
    ext v
    rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff]
    have hv := he v t
    constructor
    · intro h1 h2
      rw [h2, mul_zero] at hv
      exact mul_ne_zero h1 (Finsupp.mem_support_iff.mp ht) hv
    · intro h1 h2
      rw [h2, zero_mul] at hv
      exact mul_ne_zero hne h1 hv.symm
  have hunit : IsUnit (ρ A * ρ B) := by
    rw [← map_mul, hm]
    exact monomial_unit t hr
  have hu (P : Laurent ℤ n) (hp' : IsUnit (ρ P)) :
      ∃ v ∈ P.coeff.support, ∀ u ∈ P.coeff.support, u ≠ v → (p : ℤ) ∣ P.coeff u := by
    obtain ⟨v, r, hr', hv⟩ := unit_single hp'
    refine ⟨v, ?_, ?_⟩
    · rw [Finsupp.mem_support_iff]
      intro hz
      have he' := (hc P v).mpr (hz.symm ▸ dvd_zero _)
      rw [hv, coeff_single, Finsupp.single_eq_same] at he'
      exact hr' he'
    · intro u _ hne'
      apply (hc P u).mp
      rw [hv, coeff_single, Finsupp.single_eq_of_ne hne']
  obtain ⟨hua, hub⟩ := IsUnit.mul_iff.mp hunit
  refine ⟨hsup, ⟨h.prime, ⟨t, hsup.symm ▸ ht, hnt, fun v _ => hd v⟩, ?_⟩, hu A hua, hu B hub⟩
  intro v hv hdiv
  rw [hsup] at hv
  apply h.vertices v hv
  apply hp.pow_dvd_of_dvd_mul_left 2 hnt
  rw [he]
  exact dvd_mul_of_dvd_left hdiv _

end Schinzel
