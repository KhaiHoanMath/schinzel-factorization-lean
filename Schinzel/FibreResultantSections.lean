module

public import Schinzel.FibreResultantPuncture
public import Schinzel.FibreCountSimple

@[expose] public section

/-!
# Counting and matching holomorphic branches

One can start a branch at every simple nonzero root in the only
exceptional fibre of a convex domain. To combine two convex domains,
match their labels over a regular point of the overlap. The analytic
identity theorem propagates the match to the full overlap. The two
deficits add because both sets of labels belong to the same n roots.
-/

namespace Schinzel
open Polynomial Set Filter
open scoped Topology Classical

/-- A family of m distinct nonvanishing holomorphic branches. -/
def FibreSections (F : Polynomial (ℂ[X])) (φ : ℂ → ℂ) (U : Set ℂ) (m : ℕ) : Prop :=
  ∃ w : Fin m → ℂ → ℂ, (∀ i, AnalyticOnNhd ℂ (w i) U) ∧
    (∀ t ∈ U, Function.Injective (fun i => w i t)) ∧
    ∀ i t, t ∈ U → w i t ≠ 0 ∧ fibreEval F (φ t, w i t) = 0

variable {F : Polynomial (ℂ[X])} {U V : Set ℂ} {φ : ℂ → ℂ} {a : ℂ} {m k : ℕ}

theorem fibre_sections_regular (ho : IsOpen U) (hc : Convex ℝ U) (hne : U.Nonempty)
    (hd : 0 < F.natDegree) (ha : AnalyticOnNhd ℂ φ U)
    (hs : ∀ t ∈ U, (fibreExceptional F).eval (φ t) ≠ 0) :
    FibreSections F φ U F.natDegree := by
  obtain ⟨z, hz, hr⟩ := fibre_convex_branches ho hc hne hd ha hs
  exact ⟨z, hz, fun t ht => (hr t ht).2.1, fun i t ht =>
    ⟨(hr t ht).1 i, ((hr t ht).2.2 _).mpr ⟨i,rfl⟩⟩⟩

theorem fibre_sections_one (ho : IsOpen U) (hc : Convex ℝ U) (ha : a ∈ U)
    (hd : 0 < F.natDegree) (hf : AnalyticOnNhd ℂ φ U)
    (hs : ∀ t ∈ U, t ≠ a → (fibreExceptional F).eval (φ t) ≠ 0)
    (hne : F.map (evalRingHom (φ a)) ≠ 0) :
    ∃ m, m + fibreLoss F.natDegree (F.map (evalRingHom (φ a))) = F.natDegree ∧
      FibreSections F φ U m := by
  let f := F.map (evalRingHom (φ a))
  let s := f.roots.toFinset.filter fun y => y ≠ 0 ∧ f.derivative.eval y ≠ 0
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let y : Fin s.card → ℂ := fun i => (e i).val
  have hi : Function.Injective y := Subtype.val_injective.comp e.injective
  have hy (i) : fibreEval F (φ a, y i) = 0 ∧ y i ≠ 0 ∧ f.derivative.eval (y i) ≠ 0 := by
    obtain ⟨h, h'⟩ := Finset.mem_filter.mp (e i).property
    exact ⟨(mem_roots hne).mp (Multiset.mem_toFinset.mp h), h'⟩
  choose z hz hzA hr using fun i => fibre_lift_puncture ho hc ha hd hf hs (hy i).1
    (hy i).2.1 (hy i).2.2
  refine ⟨s.card, ?_, z, hzA, ?_, hr⟩
  · rw [Nat.add_comm]
    exact fibreLoss_add_simple_card hne natDegree_map_le
  intro t ht i j he
  by_cases h : t = a
  · subst t
    exact hi ((hz i).symm.trans (he.trans (hz j)))
  have heq := fibre_branch_unique ho hc.isPreconnected hf (hzA i) (hzA j)
    (fun u hu => (hr i u hu).2) (fun u hu => (hr j u hu).2) ht he
    (fibre_regular_root hd (hs t ht h) (y := z i t) (hr i t ht).2).2
  exact hi ((hz i).symm.trans ((heq ha).trans (hz j)))

private theorem common_labels {y : Fin m → ℂ} {z : Fin k → ℂ} {s : Finset ℂ}
    (hy : Function.Injective y) (hz : Function.Injective z)
    (hy' : ∀ i, y i ∈ s) (hz' : ∀ j, z j ∈ s) :
    ∃ r, m + k ≤ r + s.card ∧ ∃ (p : Fin r → Fin m) (q : Fin r → Fin k),
      Function.Injective p ∧ Function.Injective q ∧ ∀ i, y (p i) = z (q i) := by
  let A := Finset.univ.image y
  let B := Finset.univ.image z
  have hn : (A ∪ B).card ≤ s.card := by
    apply Finset.card_le_card
    intro t ht
    rcases Finset.mem_union.mp ht with h | h
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact hy' i
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact hz' i
  have ha : A.card = m := (Finset.card_image_of_injective _ hy).trans (Fintype.card_fin _)
  have hb : B.card = k := (Finset.card_image_of_injective _ hz).trans (Fintype.card_fin _)
  refine ⟨(A ∩ B).card, ?_, ?_⟩
  · rw [← ha, ← hb, ← Finset.card_inter_add_card_union]
    exact Nat.add_le_add_left hn _
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe (A ∩ B))).symm
  choose p _ hp using fun i => Finset.mem_image.mp (Finset.mem_inter.mp (e i).property).1
  choose q _ hq using fun i => Finset.mem_image.mp (Finset.mem_inter.mp (e i).property).2
  refine ⟨p, q, ?_, ?_, fun i => (hp i).trans (hq i).symm⟩
  · exact fun i j h => e.injective (Subtype.ext ((hp i).symm.trans
      ((congrArg y h).trans (hp j))))
  · exact fun i j h => e.injective (Subtype.ext ((hq i).symm.trans
      ((congrArg z h).trans (hq j))))

/-- Match at one regular point. The resulting deficit is no larger
than the sum of the deficits on the two pieces. -/
theorem FibreSections.union (hU : FibreSections F φ U m) (hV : FibreSections F φ V k)
    (ho : IsOpen U) (ho' : IsOpen V) (hc : IsPreconnected (U ∩ V))
    (ha : a ∈ U ∩ V) (hd : 0 < F.natDegree) (hf : AnalyticOnNhd ℂ φ (U ∩ V))
    (hreg : (fibreExceptional F).eval (φ a) ≠ 0) :
    ∃ r, m + k ≤ r + F.natDegree ∧ FibreSections F φ (U ∪ V) r := by
  obtain ⟨u, hu, hi, hr⟩ := hU
  obtain ⟨v, hv, hj, hs⟩ := hV
  let f := F.map (evalRingHom (φ a))
  have hn : f ≠ 0 := ne_zero_of_natDegree_gt (hd.trans_eq (fibre_regular_degree hd hreg).symm)
  have hb (y) (hy : fibreEval F (φ a, y) = 0) : y ∈ f.roots.toFinset :=
    Multiset.mem_toFinset.mpr ((mem_roots hn).mpr hy)
  obtain ⟨r, hbound, p, q, hp, hq, he⟩ := common_labels (hi a ha.1) (hj a ha.2)
    (fun i => hb _ (hr i a ha.1).2) (fun j => hb _ (hs j a ha.2).2)
  have hagree (i) : EqOn (u (p i)) (v (q i)) (U ∩ V) :=
    fibre_branch_unique (ho.inter ho') hc hf ((hu _).mono inter_subset_left)
      ((hv _).mono inter_subset_right) (fun t ht => (hr _ t ht.1).2)
      (fun t ht => (hs _ t ht.2).2) ha (he i)
      (fibre_regular_root hd hreg (y := u (p i) a) (hr _ a ha.1).2).2
  let w (i : Fin r) (t : ℂ) := if t ∈ U then u (p i) t else v (q i) t
  have hwu (i) : EqOn (w i) (u (p i)) U := fun _ ht => ite_eq_left ht
  have hwv (i) : EqOn (w i) (v (q i)) V := by
    intro t ht
    by_cases ht' : t ∈ U
    · exact (hwu i ht').trans (hagree i ⟨ht', ht⟩)
    · exact ite_eq_right ht'
  refine ⟨r, hbound.trans_eq (congrArg (r + ·) (fibre_regular_card hd hreg)),
    w, ?_, ?_, ?_⟩
  · rintro i t (ht | ht)
    · exact (hu _ t ht).congr ((ho.eventually_mem ht).mono fun _ h => (hwu i h).symm)
    · exact (hv _ t ht).congr ((ho'.eventually_mem ht).mono fun _ h => (hwv i h).symm)
  · rintro t (ht | ht) i j h
    · exact hp (hi _ ht (((hwu i ht).symm.trans h).trans (hwu j ht)))
    · exact hq (hj _ ht (((hwv i ht).symm.trans h).trans (hwv j ht)))
  · rintro i t (ht | ht)
    · rw [hwu i ht]; exact hr _ _ ht
    · rw [hwv i ht]; exact hs _ _ ht

end Schinzel
