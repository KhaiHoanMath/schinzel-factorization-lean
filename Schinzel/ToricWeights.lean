module

public import Schinzel.ToricContacts
public import Schinzel.PowerRelations

@[expose] public section

/-!
# Total order of the discriminant at contacts

The discriminant is represented by an ordinary polynomial f after
discarding a monomial. For each repeated root of the specialized
reduced equation we count its full order in f.
-/

namespace Schinzel.Toric

open Polynomial

variable {K : Type*} [Field K] [CharZero K] {s D : ℕ}
    {Δ A : Laurent K s} {w : Vec s} {f : K[X]}

omit [CharZero K] in
theorem select_contacts
    (hd : f.toLaurent ∣ spec w Δ)
    (S : Finset Kˣ) (hc : ∀ x ∈ S, (X - C (x:K)).toLaurent ^ 2 ∣ spec w A) :
    ∃ p : K[X], p.natDegree = (∑ x ∈ S, f.rootMultiplicity (x:K)) ∧
      ContactFactor Δ A w p := by
  classical
  let g (x : Kˣ) := (X - C (x:K)) ^ f.rootMultiplicity (x:K)
  let p := ∏ x ∈ S, g x
  have hp : p ∣ f := by
    apply Finset.prod_dvd_of_coprime
    · intro x _ y _ hne
      exact (pairwise_coprime_X_sub_C (Units.val_injective (α := K)) hne).pow
    exact fun x _ => f.pow_rootMultiplicity_dvd _
  have hdeg : p.natDegree = ∑ x ∈ S, f.rootMultiplicity (x:K) := by
    rw [show p = _ from rfl, natDegree_prod_of_monic S g
      (fun x _ => (monic_X_sub_C (x:K)).pow _)]
    simp [g,natDegree_pow]
  refine ⟨p,hdeg,?_,(_root_.map_dvd toLaurent hp).trans hd,?_⟩
  · change constantCoeff p ≠ 0
    unfold p
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun x _ => by simp [g,coeff_zero_eq_eval_zero]
  intro t ht
  unfold p at ht
  rw [map_prod,map_prod,Finset.prod_eq_zero_iff] at ht
  obtain ⟨x,hx,hzero⟩ := ht
  unfold g at hzero
  rw [map_pow,map_pow] at hzero
  have hz := eq_zero_of_pow_eq_zero hzero
  have hsq' := hc _ hx
  exact ⟨eval₂_zero_of_dvd ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hsq') hz,
    eval₂_zero_of_dvd (dvd_spec_euler_of_sq_dvd hsq') hz⟩
theorem contact_weight_lt (hs : 0 < s) (hD : 2 ≤ D)
    (hΔ : Δ ≠ 0) (hwΔ : Δ ∈ window K s D)
    (ha : A ≠ 0) (hsq : Squarefree A) (hwa : A ∈ window K s D)
    (hr : NoShortRelation (D^(10*s+6)) w)
    (hd : f.toLaurent ∣ spec w Δ)
    (S : Finset Kˣ) (hc : ∀ x ∈ S, (X - C (x:K)).toLaurent ^ 2 ∣ spec w A) :
    D * (∑ x ∈ S, f.rootMultiplicity (x:K)) < radius w := by
  obtain ⟨p,hp,hcontact⟩ := select_contacts hd S hc
  rw [← hp]
  exact contact_degree_lt hs hD hΔ hwΔ ha hsq hwa hr hcontact

end Schinzel.Toric
