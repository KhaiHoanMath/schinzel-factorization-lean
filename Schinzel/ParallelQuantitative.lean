module

public import Schinzel.Laurent
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

@[expose] public section

/-!
# A linear threshold for parallel gaps

If the coordinates of the support differences have absolute value at
most R, two gaps of size at most g give an integral relation of size
at most 2 R g. A direction without such a short relation therefore
forces all small gaps to come from one cyclic subgroup.
-/

namespace Schinzel
variable {n : ℕ}

/-- When the linear form is nonzero on d, it embeds the lattice on
the rational line through d into the additive group of integers. -/
private theorem quantitative_line_generator {a d : Vec n} (hd : line a d ≠ 0) :
    ∃ u : Vec n, u ≠ 0 ∧ ∀ e : Vec n, line a d • e = line a e • d →
      ∃ k : ℤ, e = k • u := by
  let H : AddSubgroup (Vec n) := {
    carrier := {e | line a d • e = line a e • d}
    zero_mem' := by simp
    add_mem' := by
      intro x y hx hy
      simp only [Set.mem_ofPred_eq] at hx hy ⊢
      rw [smul_add, map_add, add_smul, hx, hy]
    neg_mem' := by
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx ⊢
      rw [smul_neg, map_neg, neg_smul, hx] }
  have hc : IsAddCyclic H := by
    apply isAddCyclic_of_injective ((line a).comp H.subtype)
    intro x y he
    change line a x.val = line a y.val at he
    apply Subtype.ext
    apply smul_right_injective (Vec n) hd
    exact x.property.trans ((congrArg (fun k : ℤ => k • d) he).trans y.property.symm)
  obtain ⟨u, hu⟩ := H.isAddCyclic_iff_exists_zmultiples_eq.mp hc
  have hall (e : Vec n) (he : e ∈ H) : ∃ k : ℤ, e = k • u := by
    rw [← hu, AddSubgroup.mem_zmultiples_iff] at he
    exact he.imp fun _ h => h.symm
  refine ⟨u, ?_, hall⟩
  obtain ⟨k, hk⟩ := hall d rfl
  intro h
  exact hd (by rw [hk, h, smul_zero, map_zero])

/-- Every nonzero short vector is parallel to a fixed one. The same
constant works for all choices of the gap threshold. -/
private theorem quantitative_short_vectors (hn : 0 < n) (D : Finset (Vec n)) :
    ∃ C : ℕ, 0 < C ∧ ∀ (g : ℕ) (a : Vec n), NoShortRelation (C * (g + 1)) a →
      ∃ u : Vec n, u ≠ 0 ∧ ∀ d ∈ D, (line a d).natAbs ≤ g → ∃ k : ℤ, d = k • u := by
  let norm (v : Vec n) := Finset.univ.sup fun i => (v i).natAbs
  let R := D.sup norm
  have hR (v) (hv : v ∈ D) (i : Fin n) : (v i).natAbs ≤ R :=
    (Finset.le_sup (f := fun j => (v j).natAbs) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := norm) hv)
  refine ⟨2 * R + 1, Nat.succ_pos _, ?_⟩
  intro g a ha
  by_cases h : ∃ d ∈ D, (line a d).natAbs ≤ g ∧ d ≠ 0
  · obtain ⟨d, hd, hsmall, hne⟩ := h
    have hval : line a d ≠ 0 := by
      apply ha d hne
      intro i
      refine (hR d hd i).trans ?_
      rw [Nat.mul_succ]
      omega
    obtain ⟨u, hu, gen⟩ := quantitative_line_generator hval
    refine ⟨u, hu, fun e he hes => gen e ?_⟩
    by_contra hne'
    apply ha (line a d • e - line a e • d) (sub_ne_zero.mpr hne') ?_
    · change line a (line a d • e - line a e • d) = 0
      rw [map_sub, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul,
        Int.cast_id, Int.cast_id, mul_comm, sub_self]
    · intro i
      rw [Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      refine (Int.natAbs_sub_le _ _).trans ?_
      rw [Int.natAbs_mul, Int.natAbs_mul]
      refine (Nat.add_le_add (Nat.mul_le_mul hsmall (hR e he i))
        (Nat.mul_le_mul hes (hR d hd i))).trans ?_
      rw [← two_mul, Nat.mul_comm g R, ← Nat.mul_assoc]
      exact Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
  · refine ⟨fun _ => 1, ?_, fun d hd hs => ⟨0, ?_⟩⟩
    · intro he
      exact one_ne_zero (α := ℤ) (congrFun he ⟨0, hn⟩)
    · rw [zero_smul]
      exact Classical.byContradiction fun hne => h ⟨d, hd, hs, hne⟩

/-- Gaps up to g are parallel once all nonzero relations have size
greater than C(g+1), with C depending only on the support. -/
theorem quantitative_parallel_gaps (hn : 0 < n) (S : Finset (Vec n)) :
    ∃ C : ℕ, 0 < C ∧ ∀ (g : ℕ) (a : Vec n), NoShortRelation (C * (g + 1)) a →
      ∃ u : Vec n, u ≠ 0 ∧ ∀ v ∈ S, ∀ w ∈ S,
        (line a w - line a v).natAbs ≤ g → ∃ k : ℤ, w - v = k • u := by
  obtain ⟨C, hC, h⟩ := quantitative_short_vectors hn (Finset.image₂ (· - ·) S S)
  refine ⟨C, hC, fun g a ha => ?_⟩
  obtain ⟨u, hu, hall⟩ := h g a ha
  refine ⟨u, hu, fun v hv w hw hs => hall _ (Finset.mem_image₂.mpr ⟨w, hw, v, hv, rfl⟩) ?_⟩
  rwa [map_sub]

end Schinzel
