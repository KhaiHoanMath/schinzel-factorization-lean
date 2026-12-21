module

public import Schinzel.Specialization
public import Mathlib.Data.Int.Interval
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

@[expose] public section

/-!
# Parallel short gaps

Two bounded gaps determine a relation whose coefficients are the gaps
themselves. Excluding finitely many hyperplanes forces the relation to
hold already on the exponent vectors. The integral points on the resulting
line form a cyclic group.
-/

namespace Schinzel
variable {n : ℕ}

/-- When the linear form is nonzero on d, it embeds the lattice on
the rational line through d into the additive group of integers. -/
private theorem generator_of_line {a d : Vec n} (hd : line a d ≠ 0) :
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

/-- For a fixed finite collection of exponent vectors, all those with
bounded image under a generic linear form lie in a common cyclic group. -/
theorem outside_short_vectors (hn : 0 < n) (D : Finset (Vec n)) (M : ℕ) :
    Outside (fun a => ∃ u : Vec n, u ≠ 0 ∧ ∀ d ∈ D, (line a d).natAbs ≤ M →
      ∃ k : ℤ, d = k • u) := by
  let I := Finset.Icc (-(M : ℤ)) (M : ℤ)
  let B := Finset.image₂ (fun k : ℤ => fun d : Vec n => k • d) I D
  refine ⟨D ∪ Finset.image₂ (· - ·) B B, ?_⟩
  intro a ha
  by_cases h : ∃ d ∈ D, (line a d).natAbs ≤ M ∧ d ≠ 0
  · obtain ⟨d, hd, hsmall, hne⟩ := h
    have hval : line a d ≠ 0 := ha d (Finset.mem_union_left _ hd) hne
    obtain ⟨u, hu, gen⟩ := generator_of_line hval
    refine ⟨u, hu, fun e he hes => gen e ?_⟩
    have hI (x : Vec n) (hx : (line a x).natAbs ≤ M) : line a x ∈ I := by
      apply Finset.mem_Icc.mpr
      omega
    by_contra hne'
    have h₁ : line a d • e ∈ B := Finset.mem_image₂.mpr ⟨_, hI _ hsmall, _, he, rfl⟩
    have h₂ : line a e • d ∈ B := Finset.mem_image₂.mpr ⟨_, hI _ hes, _, hd, rfl⟩
    apply ha _ (Finset.mem_union_right _ (Finset.mem_image₂.mpr ⟨_, h₁, _, h₂, rfl⟩))
      (sub_ne_zero.mpr hne')
    change line a (line a d • e - line a e • d) = 0
    rw [map_sub, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, Int.cast_id, Int.cast_id, mul_comm, sub_self]
  · refine ⟨fun _ => 1, ?_, fun d hd hs => ⟨0, ?_⟩⟩
    · intro he
      exact one_ne_zero (α := ℤ) (congrFun he ⟨0, hn⟩)
    · rw [zero_smul]
      exact Classical.byContradiction fun hne => h ⟨d, hd, hs, hne⟩

theorem outside_parallel_gaps (hn : 0 < n) (s : Finset (Vec n)) (M : ℕ) :
    Outside (fun a => ∃ u : Vec n, u ≠ 0 ∧ ∀ v ∈ s, ∀ w ∈ s,
      (line a v - line a w).natAbs ≤ M → ∃ k : ℤ, v - w = k • u) := by
  apply (outside_short_vectors hn (Finset.image₂ (· - ·) s s) M).mono
  rintro a ⟨u, hu, hall⟩
  refine ⟨u, hu, fun v hv w hw h => hall _ (Finset.mem_image₂.mpr ⟨v, hv, w, hw, rfl⟩) ?_⟩
  rwa [map_sub]

end Schinzel
