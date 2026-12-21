module

public import Schinzel.BoxDivision
public import Schinzel.RankDrop
public import Schinzel.RankOneLaurent
public import Schinzel.PowerCommon

@[expose] public section

/-!
# Coprimality on directions of polynomially bounded radius

The lower bound for a common nontorsion prime factor eventually exceeds
the radius of the direction. The two-equation estimate puts its degree
strictly below that radius. Only torsion factors can therefore remain
in the intersection.
-/

namespace Schinzel

open LaurentPolynomial
open scoped Polynomial

variable {K : Type*} [Field K] {n : ℕ} {F G : Laurent K n}

/-- Excluding common nontorsion ordinary irreducibles suffices after
removing the torsion part of the first Laurent polynomial. -/
theorem isCoprime_core_of_no_common {P Q : LaurentPolynomial K} (hP : P ≠ 0)
    (h : ∀ p : K[X], Irreducible p → p.coeff 0 ≠ 0 → RankOne.NonTorsion p →
      p.toLaurent ∣ P → ¬ p.toLaurent ∣ Q) :
    IsCoprime (core P) Q := by
  let _ := laurent_pid K
  have hc := isCore_core hP
  apply isCoprime_of_irreducible_dvd
  · rintro ⟨he, _⟩
    exact hP (zero_dvd_iff.mp (he ▸ hc.dvd))
  intro R hr hd hd'
  obtain ⟨p, hi, h0, ha⟩ := RankOne.ordinary_representative hr
  have ht : RankOne.NonTorsion p := by
    apply RankOne.ordinary_nontorsion ha
    rintro (_ | j) hj hdiv
    · omega
    · exact hr.not_isUnit (((hc.free j).of_isCoprime_of_dvd_left hd).isUnit_of_dvd hdiv)
  exact h p hi h0 ht (ha.symm.dvd.trans (hd.trans hc.dvd)) (ha.symm.dvd.trans hd')

private theorem power_pair_of_degree (hi : Irreducible F) (hg : ¬ F ∣ G) (k : ℕ)
    (hbig : ∃ N : ℕ, ∀ D : ℕ, N ≤ D → ∀ a : Vec n, NoShortRelation D a →
      ∀ p : K[X], Irreducible p → p.coeff 0 ≠ 0 → RankOne.NonTorsion p →
        p.toLaurent ∣ spec a F → p.toLaurent ∣ spec a G → D ^ k < p.natDegree) :
    ∃ N : ℕ, ∀ D : ℕ, N ≤ D → ∀ a : Vec n, NoShortRelation D a → radius a ≤ D ^ k →
      spec a F ≠ 0 ∧ IsCoprime (core (spec a F)) (spec a G) := by
  have hn : 0 < n := by
    by_contra! h
    obtain rfl := Nat.eq_zero_of_le_zero h
    exact not_irreducible_zero_dim F hi
  have hne : Outside (fun a => spec a F ≠ 0) :=
    ⟨collisionSet F, fun _ => spec_ne_zero hi.ne_zero⟩
  obtain ⟨M,hM⟩ := (eventually_generic_iff _).mp
    (hne.and (outside_common_degree hn hi hg Nat.one_pos))
  obtain ⟨N,hN⟩ := hbig
  refine ⟨max M N, ?_⟩
  intro D hD a ha hr
  obtain ⟨hF,hsmall⟩ := hM a (fun v hv hv' => ha v hv fun i =>
    (hv' i).trans ((le_max_left _ _).trans hD))
  refine ⟨hF, isCoprime_core_of_no_common hF ?_⟩
  intro p hp h0 ht hpF hpG
  have hlo := hN D ((le_max_right _ _).trans hD) a ha p hp h0 ht hpF hpG
  have hup := hsmall p h0 hpF hpG
  rw [one_mul] at hup
  exact hlo.not_ge (hup.le.trans hr)

variable [NumberField K]

/-- On directions of polynomially bounded radius, the first specialization
is coprime to the second after deleting its torsion factors. -/
theorem power_coprime (hi : Irreducible F) (hg : ¬ F ∣ G) (k : ℕ) :
    ∃ N : ℕ, ∀ D : ℕ, N ≤ D → ∀ a : Vec n, NoShortRelation D a → radius a ≤ D ^ k →
      IsCoprime (core (spec a F)) (spec a G) := by
  obtain ⟨N,hN⟩ := power_pair_of_degree hi hg k (power_common hi hg k)
  exact ⟨N, fun D hD a ha hr => (hN D hD a ha hr).2⟩

/-- Every common zero on the one-dimensional torus is a root of unity.
The second equation need not be irreducible. -/
theorem power_common_zeros (hi : Irreducible F) (hg : ¬ F ∣ G) (k : ℕ) :
    ∃ N : ℕ, ∀ D : ℕ, N ≤ D → ∀ a : Vec n, NoShortRelation D a → radius a ≤ D ^ k →
      ∀ x : (AlgebraicClosure K)ˣ,
        eval₂ (algebraMap K (AlgebraicClosure K)) x (spec a F) = 0 →
        eval₂ (algebraMap K (AlgebraicClosure K)) x (spec a G) = 0 →
        ∃ m : ℕ, 0 < m ∧ x ^ m = 1 := by
  obtain ⟨N,hN⟩ := power_pair_of_degree hi hg k (power_common hi hg k)
  refine ⟨N, ?_⟩
  intro D hD a ha hr x hx hy
  obtain ⟨hne,hc⟩ := hN D hD a ha hr
  by_contra ht
  exact laurent_isCoprime_iff.mp hc x
    (((isCore_core hne).eval₂_eq_zero_iff x).mpr ⟨hx,ht⟩) hy

/-- The conclusion of `CommonZeros` for two nonassociated irreducibles
on the indicated directions. -/
theorem power_commonZeros (hi : Irreducible F) (hj : Irreducible G)
    (hne : ¬ Associated F G) (k : ℕ) :
    ∃ N : ℕ, ∀ D : ℕ, N ≤ D → ∀ a : Vec n, NoShortRelation D a → radius a ≤ D ^ k →
      ∀ x : (AlgebraicClosure K)ˣ,
        eval₂ (algebraMap K (AlgebraicClosure K)) x (spec a F) = 0 →
        eval₂ (algebraMap K (AlgebraicClosure K)) x (spec a G) = 0 →
        ∃ m : ℕ, 0 < m ∧ x ^ m = 1 :=
  power_common_zeros hi (fun h => hne (hi.associated_of_dvd hj h)) k

end Schinzel
