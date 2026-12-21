module

public import Schinzel.ReciprocalSplit
public import Schinzel.PartialReciprocal
public import Schinzel.RealFlip
public import Schinzel.ReciprocalPrime

@[expose] public section

/-!
# The reciprocal argument on stable lines

The support of a partial reciprocal has bounded cardinality over the
rationals. Its product with its own reciprocal lifts to a nonsingular
monomial pullback. Stability forces one side of the factorization to be
reciprocal. The common-zero input below is applied to the equation and
its inverse image under inversion.
-/

noncomputable section
namespace Schinzel
variable {K : Type*} [Field K] {n : ℕ} {F J : Laurent K n}

theorem flipLines_of_bound (hn : 0 < n)
    (h : ∀ F : Laurent K n, ∃ M : ℕ,
      Outside (fun a => ∀ A B : LaurentPolynomial K, spec a F = A * B →
        (A * RankOne.power (-1) B).coeff.support.card ≤ M)) : FlipLines K n := by
  intro J hj _
  obtain ⟨M,hM⟩ := h J
  have hne : Outside (fun a => spec a J ≠ 0) :=
    ⟨collisionSet J, fun _ => spec_ne_zero hj.ne_zero⟩
  refine (hne.and (hM.and (outside_partial hn J M))).mono ?_
  rintro a ⟨ha, hb, hc⟩ hs
  apply ReciprocalSplit.core _ ha
  apply reciprocalSplit_of_partial ha
  intro A B he
  exact hc hs _ (hb A B he) (by rw [he, flip_identity])

theorem flipLines_rat (hn : 0 < n) : FlipLines ℚ n :=
  flipLines_of_bound hn outside_flip_bound

theorem irreducible_mirror (h : Irreducible J) : Irreducible (mirror J) := by
  refine ⟨fun hu => h.not_isUnit (by simpa using hu.map mirror), ?_⟩
  intro P Q he
  have h' := congrArg mirror he
  rw [mirror_mirror, map_mul] at h'
  exact (h.isUnit_or_isUnit h').imp (fun hu => by simpa using hu.map mirror)
    (fun hu => by simpa using hu.map mirror)

/-- An equation and its reciprocal have no common irreducible pullback
factor when they are relatively prime. -/
theorem nonreciprocal_factor {U : Mat n} (hu : U.det ≠ 0)
    (hf : Irreducible F) (hne : ¬ Associated F (mirror F))
    (hj : Irreducible J) (hd : J ∣ pull U F) : ¬ Associated J (mirror J) := by
  let _ := laurent_ufd K n
  have hnd : ¬F ∣ mirror F := fun h => hne (dvd_dvd_iff_associated.mp
    ⟨h, hf.dvd_symm (irreducible_mirror hf) h⟩)
  intro h
  have hd' := h.dvd.trans (map_dvd mirror hd)
  rw [mirror_pull] at hd'
  have hn := pull_ne_zero hu hf.ne_zero
  obtain ⟨X, hx⟩ := hd
  have hh : pull U F ∣ X := pull_regular hu hf.prime hnd X (by
    rw [hx]; exact mul_dvd_mul hd' dvd_rfl)
  rw [hx] at hh hn
  exact hj.not_isUnit (isUnit_of_dvd_one ((mul_dvd_mul_iff_right
    (right_ne_zero_of_mul hn)).mp (by simpa using hh : J * X ∣ 1 * X)))

variable [NumberField K]

theorem flipLines_real [NumberField.IsTotallyReal K] (hn : 0 < n) : FlipLines K n :=
  flipLines_of_bound hn outside_flip_bound_real

/-- On a generic stable line, a common nontorsion zero with the inverted
equation is precisely the obstruction to irreducibility. -/
theorem FlipLines.criterion (h : FlipLines K n) (hn : 2 ≤ n)
    (hj : Irreducible J) (hr : FullRank J) (hne : ¬Associated J (mirror J)) :
    Outside (fun a => StableAlong J a →
      (Irreducible (core (spec a J)) ↔
        IsCoprime (core (spec a J)) (core (spec a (mirror J))))) := by
  have hz : Outside (fun a => spec a J ≠ 0) :=
    ⟨collisionSet J, fun _ => spec_ne_zero hj.ne_zero⟩
  refine ((hz.and (outside_core_nonunit hn hj hr)).and
    ((h J hj hr).and (outside_coprime_of_irreducible_core hn hj hr hne))).mono ?_
  rintro a ⟨⟨ha,hu⟩,hs,hc⟩ hst
  rw [spec_mirror]
  have he := core_power ha (show (-1 : ℤ) ≠ 0 by decide)
  exact ⟨fun hi => (hc hi).of_isCoprime_of_dvd_right he.dvd,
    fun h' => (hs hst).irreducible hu (h'.of_isCoprime_of_dvd_right he.symm.dvd)⟩

theorem FlipLines.nonreciprocal (h : FlipLines K n) (hn : 2 ≤ n) (hz : CommonZeros K n)
    (hj : Irreducible J) (hr : FullRank J) (hne : ¬Associated J (mirror J)) :
    Outside (fun a => StableAlong J a → Irreducible (core (spec a J))) := by
  have hi := irreducible_mirror hj
  have hJ : Outside (fun a => spec a J ≠ 0) :=
    ⟨collisionSet J, fun _ => spec_ne_zero hj.ne_zero⟩
  have hM : Outside (fun a => spec a (mirror J) ≠ 0) :=
    ⟨collisionSet (mirror J), fun _ => spec_ne_zero hi.ne_zero⟩
  refine ((hJ.and hM).and ((h.criterion hn hj hr hne).and
    (hz _ _ hj hi hne))).mono ?_
  rintro a ⟨⟨ha,hb⟩,hc,ht⟩ hs
  exact (hc hs).mpr (((isCore_core ha).isCoprime_iff (isCore_core hb)).mpr ht)

theorem FlipLines.finite_rule (h : FlipLines K n) (hn : 2 ≤ n) (hz : CommonZeros K n)
    (hf : Irreducible F) (hr : FullRank F) (hne : ¬Associated F (mirror F)) :
    FiniteRule F (modulus hr) := by
  apply finite_rule_of_inputs hf (Smith.uniform_list_second.{_,0,0} (F := F) hn hr).1
    (countComparison_second hf hr) hz
  intro U hu J hj hd
  exact h.nonreciprocal hn hz hj (fullRank_factor hu hf hr hj hd)
    (nonreciprocal_factor hu hf hne hj hd)

theorem conclusion_plane_of_rank_drop {P : Laurent K 2}
    (hp : Irreducible P) (ht : NonTorsion P) (hr : ¬FullRank P) : Conclusion P := by
  refine ⟨?_, fun _ h => (hr h).elim⟩
  obtain ⟨U, hu, Q, ha⟩ := rank_drop (n := 1) hp.ne_zero hr
  obtain ⟨hi, he⟩ := descend_hypotheses hu ha hp ht
  exact (finite_rule_one (irreducible_extend_iff.mp hi)
    (nonTorsion_of_extend he)).extend.change hu ha

/-- Theorem A, including the prescribed modulus, for all nonreciprocal
equations in two variables over a totally real number field. -/
theorem theoremA_plane_nonreciprocal [NumberField.IsTotallyReal K]
    {P : Laurent K 2} (hp : Irreducible P) (ht : NonTorsion P)
    (hne : ¬Associated P (mirror P)) : Conclusion P := by
  by_cases hr : FullRank P
  · have h := (flipLines_real (K := K) (n := 2) (by decide)).finite_rule
      le_rfl (commonZeros_plane K) hp hr hne
    exact ⟨h.forget, fun _ _ => h⟩
  · exact conclusion_plane_of_rank_drop hp ht hr

/-- For a totally real field the only remaining plane case is the
stable specialization of a reciprocal equation of full affine rank. -/
theorem theoremA_plane_iff_reciprocal [NumberField.IsTotallyReal K] :
    TheoremA K 2 ↔ ∀ P : Laurent K 2, Irreducible P → FullRank P →
      Associated P (mirror P) →
        Outside (fun a => StableAlong P a → Irreducible (core (spec a P))) := by
  refine ⟨fun h P hp hr _ => h.line le_rfl P hp hr, ?_⟩
  intro h
  apply theoremA_plane_of_line
  intro P hp hr
  by_cases he : Associated P (mirror P)
  · exact h P hp hr he
  · exact (flipLines_real (by decide)).nonreciprocal le_rfl (commonZeros_plane K) hp hr he

end Schinzel
