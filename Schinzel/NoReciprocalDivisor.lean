module

public import Schinzel.StableFactors
public import Schinzel.StableReciprocal

@[expose] public section

/-!
# Excluding proper reciprocal divisors before removing torsion

On each isogeny the specialized cores divide the original specialization.
If one of the cores splits, the partial reversal theorem supplies a
reciprocal proper divisor of that original specialization.
-/

noncomputable section
namespace Schinzel
variable {K : Type*} [Field K] {n : ℕ} {F : Laurent K n}

/-- Both factors in a proper splitting must be nonreciprocal. -/
def NoReciprocalDivisor (P : LaurentPolynomial K) : Prop :=
  ∀ A B, P = A * B → Reciprocal A → IsUnit A ∨ IsUnit B

theorem NoReciprocalDivisor.irreducible_of_split {P Q : LaurentPolynomial K}
    (h : NoReciprocalDivisor P) (hd : Q ∣ P) (hu : ¬IsUnit Q)
    (hs : ReciprocalSplit Q) : Irreducible Q := by
  obtain ⟨D, hD⟩ := hd
  refine ⟨hu, ?_⟩
  intro A B he
  rw [he, mul_assoc] at hD
  rcases hs A B he with hA | hB
  · exact (h _ _ hD hA).imp_right fun hb => isUnit_of_dvd_unit (dvd_mul_right ..) hb
  · rw [mul_left_comm] at hD
    exact ((h _ _ hD hB).imp_right fun ha => isUnit_of_dvd_unit (dvd_mul_right ..) ha).symm

variable [NumberField K]

theorem finite_rule_of_no_reciprocal_divisor
    (hn : 2 ≤ n) (hf : Irreducible F) (hr : FullRank F) (hflip : FlipLines K n)
    (hp : Outside (fun a => NoReciprocalDivisor (spec a F))) :
    FiniteRule F (modulus hr) := by
  apply finite_rule_of_fixed (Smith.uniform_list_second.{_,0,0} (F := F) hn hr).1
  intro U hU
  obtain ⟨l, hl⟩ := stable_factors_at_isogeny hn hf hr hU
  have hrev : Outside (fun b => ∀ J ∈ l, Irreducible J → FullRank J →
      StableAlong J b → ReciprocalSplit (core (spec b J))) := by
    apply Outside.list
    intro J _
    by_cases hJ : Irreducible J ∧ FullRank J
    · exact (hflip J hJ.1 hJ.2).mono fun _ h _ _ => h
    exact ⟨∅, fun _ _ hi hr' => (hJ ⟨hi, hr'⟩).elim⟩
  refine ⟨l, ((hl.and hp).and (hrev.descend hU)).mono ?_⟩
  rintro a ⟨⟨ha, hP⟩, hu⟩ hL b hb
  have ht := ha hL b hb
  apply ht.induces_iff.mpr
  intro J hj
  obtain ⟨hji, hjr, hjs⟩ := ht.factors J hj
  refine hP.irreducible_of_split ?_ (ht.surviving J hj).2 (hu b hb J hj hji hjr hjs)
  exact (List.dvd_prod (List.mem_map_of_mem (f := fun J => core (spec b J)) hj)).trans
    (ht.target.symm.dvd.trans (isCore_core ht.nonzero).dvd)

end Schinzel
