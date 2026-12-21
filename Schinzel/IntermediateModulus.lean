module

public import Schinzel.IntermediateHeight
public import Schinzel.SupportExponent

@[expose] public section

/-!
# The isogeny modulus is polynomial in the coordinate widths

Replace the rows of a nonzero scalar matrix, one at a time, by
generators of the vertex lattice, preserving nonsingularity. Its
determinant is then divisible by the last Smith invariant, hence
by the second invariant used in Theorem A.
-/

namespace Schinzel
open Matrix Smith
open scoped Matrix

variable {n A : ℕ}

/-- The Leibniz bound, in the same norm as the intermediate frame. -/
lemma entryBound.det {M : Mat n} (h : entryBound A M) : M.det.natAbs ≤ n.factorial * A^n := by
  rw [Matrix.det_apply']
  apply (Int.natAbs_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin n), A^n := by
      apply Finset.sum_le_sum
      intro σ _
      rw [Int.natAbs_mul,Int.cast_id,Int.units_natAbs,one_mul,Int.natAbs_prod]
      calc
        _ ≤ ∏ _ : Fin n, A := Finset.prod_le_prod fun i _ => h (σ i) i
        _ = _ := by simp
    _ = _ := by simp [Fintype.card_perm]

namespace Intermediate

lemma exchange_row {M : Mat n} (hm : M.det ≠ 0) (i : Fin n) {S : Set (Vec n)}
    (hi : M i ∈ Submodule.span ℤ S) :
    ∃ v ∈ S, (M.updateRow i v).det ≠ 0 := by
  by_contra! h
  have hzero : ∀ v ∈ Submodule.span ℤ S, (M.updateRow i v).det = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv => exact h v hv
    | zero => simpa using M.det_updateRow_smul i 0 0
    | add _ _ _ _ hx hy => rw [det_updateRow_add,hx,hy,add_zero]
    | smul _ _ _ hx => rw [det_updateRow_smul,hx,mul_zero]
  exact hm (by simpa using hzero _ hi)

lemma independent_generators {S : Set (Vec n)}
    (h : Module.finrank ℤ (Submodule.span ℤ S) = Module.finrank ℤ (Vec n)) :
    ∃ M : Mat n, M.det ≠ 0 ∧ ∀ i, M i ∈ S := by
  let D := Submodule.span ℤ S
  have aux (s : Finset (Fin n)) :
      ∃ M : Mat n, M.det ≠ 0 ∧ (∀ i, M i ∈ D) ∧ ∀ i ∈ s, M i ∈ S := by
    induction s using Finset.induction_on with
    | empty =>
      let d := lastInvariant D
      have hd : 0 < d := lastInvariant_pos h
      refine ⟨(d : ℤ) • 1,?_,fun i => lastInvariant_smul_mem D ((1 : Mat n) i),by simp⟩
      rw [Matrix.det_smul,Matrix.det_one,mul_one]
      exact pow_ne_zero _ (Int.natCast_ne_zero.mpr hd.ne')
    | @insert i s _ ih =>
      obtain ⟨M,hm,hD,hs⟩ := ih
      obtain ⟨v,hv,he⟩ := exchange_row hm i (hD i)
      refine ⟨M.updateRow i v,he,?_,?_⟩
      · intro j
        by_cases hj : j = i
        · rw [hj,updateRow_self]
          exact Submodule.subset_span hv
        rw [updateRow_ne hj]
        exact hD _
      intro j hj
      by_cases heq : j = i
      · rwa [heq,updateRow_self]
      rw [updateRow_ne heq]
      exact hs _ ((Finset.mem_insert.mp hj).resolve_left heq)
  obtain ⟨M,hm,_,hs⟩ := aux Finset.univ
  exact ⟨M,hm,fun i => hs _ (Finset.mem_univ i)⟩

lemma det_dvd_bound {D : Submodule ℤ (Vec n)} {M : Mat n} (h : ∀ i, M i ∈ D) :
    lastInvariant D ∣ M.det.natAbs := by
  apply lastInvariant_dvd_iff.mpr
  intro v
  have hz : ∀ w : Vec n, w ᵥ* M ∈ D := by
    intro w
    have he : w ᵥ* M = ∑ i, w i • M i := by
      funext j
      simp [vecMul,dotProduct,Finset.sum_apply]
    rw [he]
    exact D.sum_mem fun i _ => D.smul_mem _ (h i)
  have hf := hz (v ᵥ* M.adjugate)
  rw [vecMul_vecMul,adjugate_mul,vecMul_smul,vecMul_one] at hf
  rw [Int.natCast_natAbs]
  rcases le_total 0 M.det with h|h
  · rwa [abs_of_nonneg h]
  rw [abs_of_nonpos h,neg_smul]
  exact D.neg_mem hf

lemma lastInvariant_bound {S : Set (Vec n)}
    (h : Module.finrank ℤ (Submodule.span ℤ S) = Module.finrank ℤ (Vec n))
    (hs : ∀ v ∈ S, inBox A v) : lastInvariant (Submodule.span ℤ S) ≤ n.factorial * A^n := by
  obtain ⟨M,hm,hM⟩ := independent_generators h
  have hd : lastInvariant (Submodule.span ℤ S) ∣ M.det.natAbs :=
    det_dvd_bound fun i => Submodule.subset_span (hM i)
  have he : entryBound A M := fun i => hs _ (hM i)
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hm) hd).trans he.det

lemma second_dvd_last {D : Submodule ℤ (Vec n)} (hn : 2 ≤ n)
    (h : Module.finrank ℤ D = Module.finrank ℤ (Vec n)) :
    secondInvariant D h ∣ lastInvariant D := by
  obtain ⟨s⟩ := exists_diagonal h
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ :=
    fun he => Nat.zero_ne_one (Fin.mk.inj he)
  rw [← s.second_eq_invariant h,s.last_eq_lcm]
  exact (s.second_dvd hne).trans (Nat.lcm_dvd (Finset.dvd_lcm (Finset.mem_univ _))
    (Finset.dvd_lcm (Finset.mem_univ _)))

end Intermediate

variable {K : Type*} [Field K] {F : Laurent K n}

/-- The support may be translated arbitrarily. Only differences of
exponents enter the bound on the second Smith invariant. -/
theorem modulus_bound (hn : 2 ≤ n) (hr : FullRank F)
    (h : ∀ v ∈ F.coeff.support, ∀ w ∈ F.coeff.support, inBox A (v-w)) :
    modulus hr ≤ n.factorial * A^n := by
  have hf := vertexLattice_rank hr
  refine (Nat.le_of_dvd (lastInvariant_pos hf) (Intermediate.second_dvd_last hn hf)).trans ?_
  apply Intermediate.lastInvariant_bound hf
  rintro _ ⟨v,w,hv,hw,rfl⟩
  exact h _ hv.1 _ hw.1

end Schinzel
