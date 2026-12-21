module

public import Schinzel.PrimitiveReciprocal
public import Schinzel.PowerCommon

@[expose] public section

/-!
# The reciprocal argument on lines of polynomially bounded size

A reducible core on a stable line would have a reciprocal irreducible
divisor. This divisor would also divide the specialization of the
inverted equation. The degree bound for common factors then contradicts
the width of the first specialization.
-/

namespace Schinzel
open Polynomial
variable {K : Type*} [Field K] {n : ℕ} {J : Laurent K n} {a : Vec n}

/-- A Laurent shift of the specialization gives an upper bound on the
degree of every ordinary factor with nonzero constant coefficient. -/
theorem natDegree_le_spec_width (hne : spec a J ≠ 0) {p : K[X]} (hp : p.coeff 0 ≠ 0)
    (hd : p.toLaurent ∣ spec a J) :
    p.natDegree ≤ 2 * (n * J.coeff.support.sup radius) * radius a := by
  obtain ⟨f, z, hf, he⟩ := exists_ordinary_shift hne
  have hfa : Associated (spec a J) f.toLaurent := by
    rw [he]
    exact associated_mul_unit_left _ _ (LaurentPolynomial.isUnit_T _)
  have hd' := (RankOne.toLaurent_dvd_iff hp).mp (hd.trans hfa.dvd)
  have hfn : f ≠ 0 := by rintro rfl; simp at hf
  exact (natDegree_le_of_dvd hd' hfn).trans (shift_spec_bounds hf he).2

theorem common_factor_of_short_reciprocal (hne : spec a J ≠ 0)
    (hs : ShortReciprocal (core (spec a J))) :
    ∃ p : K[X], Irreducible p ∧ p.coeff 0 ≠ 0 ∧ RankOne.NonTorsion p ∧
      p.toLaurent ∣ spec a J ∧ p.toLaurent ∣ spec a (mirror J) := by
  obtain ⟨f, p, hf, ha, hp, hd, _, hr⟩ := hs
  have hp0 : p.coeff 0 ≠ 0 :=
    fun he => hf (X_dvd_iff.mp ((X_dvd_iff.mpr he).trans hd))
  have hcore := (map_dvd toLaurent hd).trans ha.symm.dvd
  have hdiv := hcore.trans (isCore_core hne).dvd
  refine ⟨p, hp, hp0, ?_, hdiv, ?_⟩
  · apply RankOne.ordinary_nontorsion (Associated.refl p.toLaurent)
    rintro (_ | j) hj
    · omega
    intro h
    exact (RankOne.toLaurent_irreducible hp hp0).not_isUnit
      (((isCore_core hne).free j).isUnit_of_dvd' hcore h)
  · rw [spec_mirror]
    exact hr.dvd.trans (map_dvd _ hdiv)

variable [NumberField K]

/-- A stable specialization of a nonreciprocal equation has irreducible
core when the size of the line is polynomially bounded in the length of
its shortest relation and the latter is sufficiently large. -/
theorem power_flip_lines (h : FlipLines K n) (hn : 2 ≤ n)
    (hi : Irreducible J) (hr : FullRank J) (he : ¬ Associated J (mirror J)) (k : ℕ) :
    ∃ N : ℕ, ∀ D : ℕ, N ≤ D → ∀ a : Vec n, NoShortRelation D a →
      radius a ≤ D ^ k → StableAlong J a → Irreducible (core (spec a J)) := by
  have hd : ¬ J ∣ mirror J := fun hdiv =>
    he (dvd_dvd_iff_associated.mp ⟨hdiv, hi.dvd_symm (irreducible_mirror hi) hdiv⟩)
  obtain ⟨M, hM⟩ := power_common hi hd (k + 1)
  have hne : Outside (fun a => spec a J ≠ 0) :=
    ⟨collisionSet J, fun _ => spec_ne_zero hi.ne_zero⟩
  obtain ⟨N, hN⟩ := (eventually_generic_iff _).mp (hne.and (h.short_criterion hn hi hr))
  let C := 2 * (n * J.coeff.support.sup radius)
  refine ⟨max C (max M N), fun D hD a ha hrad hst => ?_⟩
  obtain ⟨hC, hMD, hND⟩ := (show C ≤ D ∧ M ≤ D ∧ N ≤ D by simpa [max_le_iff] using hD)
  obtain ⟨hs, hc⟩ := hN a (fun v hv hv' => ha v hv fun i => (hv' i).trans hND)
  apply (hc hst).mpr
  intro hbad
  obtain ⟨p, hp, hp0, ht, hd, hd'⟩ := common_factor_of_short_reciprocal hs hbad
  apply (hM D hMD a ha p hp hp0 ht hd hd').not_ge
  rw [pow_succ, Nat.mul_comm]
  exact (natDegree_le_spec_width hs hp0 hd).trans (Nat.mul_le_mul hC hrad)

end Schinzel
