module

public import Schinzel.FibreResultantSections

@[expose] public section

/-!
# Holomorphic branches on a convex domain with finitely many bad fibres

Separate two exceptional points by parallel lines. The lines can
be chosen so that the open strip between them contains no exceptional
point. The two overlapping pieces are convex, each has fewer exceptional
points, and their intersection contains a regular point. Induction and
matching on this intersection give an additive bound for the deficit.
-/

namespace Schinzel
open Set Polynomial
open scoped Classical

variable {F : Polynomial (ℂ[X])} {φ : ℂ → ℂ} {U : Set ℂ}

/-- Two overlapping open convex pieces with fewer marked points on
each side and no marked point in the overlap. -/
private theorem fibre_domain_split {S : Finset ℂ} (ho : IsOpen U) (hc : Convex ℝ U)
    (hs : ∀ t ∈ S, t ∈ U) (hn : 1 < S.card) :
    ∃ V W : Set ℂ, V ∪ W = U ∧ IsOpen V ∧ IsOpen W ∧ Convex ℝ V ∧ Convex ℝ W ∧
      (V ∩ W).Nonempty ∧ (S.filter (· ∈ V)) ⊂ S ∧ (S.filter (· ∈ W)) ⊂ S ∧
      ∀ t ∈ S, t ∈ W ↔ t ∉ V := by
  obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp hn
  obtain ⟨L, hL⟩ := fibre_separate_points hne.symm
  let T := S.filter fun t => L a < L t
  have hbT : b ∈ T := Finset.mem_filter.mpr ⟨hb,hL⟩
  let B := T.image L
  have hB : B.Nonempty := ⟨L b, Finset.mem_image_of_mem _ hbT⟩
  let r := B.min' hB
  have hr : L a < r := by
    obtain ⟨t, ht, he⟩ := Finset.mem_image.mp (B.min'_mem hB)
    exact (Finset.mem_filter.mp ht).2.trans_eq he
  have hgap (t : ℂ) (ht : t ∈ S) (hlt : L a < L t) : r ≤ L t :=
    B.min'_le _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ht,hlt⟩))
  let V := U ∩ {t | L t < r}
  let W := U ∩ {t | L a < L t}
  have hv : IsOpen V := ho.inter (isOpen_lt L.continuous continuous_const)
  have hw : IsOpen W := ho.inter (isOpen_lt continuous_const L.continuous)
  have hu : V ∪ W = U := by
    ext t
    refine ⟨fun ht => ht.elim (fun h => h.1) (fun h => h.1), fun ht => ?_⟩
    rcases lt_or_ge (L t) r with h | h
    · exact Or.inl ⟨ht,h⟩
    · exact Or.inr ⟨ht,hr.trans_le h⟩
  have he (t : ℂ) (ht : t ∈ S) : t ∈ W ↔ t ∉ V := by
    refine ⟨fun hw hv => (hgap t ht hw.2).not_gt hv.2, fun h => ⟨hs t ht, ?_⟩⟩
    exact hr.trans_le (le_of_not_gt fun h' => h ⟨hs t ht,h'⟩)
  have haV : a ∈ V := ⟨hs a ha, hr⟩
  have hbW : b ∈ W := ⟨hs b hb, hL⟩
  refine ⟨V, W, hu, hv, hw, hc.inter (convex_halfSpace_lt L.toLinearMap.isLinear _),
    hc.inter (convex_halfSpace_gt L.toLinearMap.isLinear _), ?_,
    (@Finset.filter_ssubset ℂ (· ∈ V) (fun _ => Classical.propDecidable _) S).mpr
      ⟨b, hb, (he b hb).mp hbW⟩,
    (@Finset.filter_ssubset ℂ (· ∈ W) (fun _ => Classical.propDecidable _) S).mpr
      ⟨a, ha, fun h => (he a ha).mp h haV⟩, he⟩
  obtain ⟨t, _, ht⟩ := hc.isPreconnected V W hv hw hu.ge
    ⟨a, hs a ha, haV⟩ ⟨b, hs b hb, hbW⟩
  exact ⟨t, ht⟩

/-- At most the sum of the individual fibre losses must be discarded
to obtain distinct nowhere-zero holomorphic branches on a convex domain. -/
theorem fibre_sections_finite (S : Finset ℂ) (hd : 0 < F.natDegree)
    (ho : IsOpen U) (hc : Convex ℝ U) (hne : U.Nonempty) (hf : AnalyticOnNhd ℂ φ U)
    (hS : ∀ t ∈ S, t ∈ U)
    (hreg : ∀ t ∈ U, t ∉ S → (fibreExceptional F).eval (φ t) ≠ 0)
    (hpoly : ∀ t ∈ S, F.map (evalRingHom (φ t)) ≠ 0) :
    ∃ m, F.natDegree ≤ m + ∑ t ∈ S, fibreLoss F.natDegree (F.map (evalRingHom (φ t))) ∧
      FibreSections F φ U m := by
  induction S using Finset.strongInductionOn generalizing U with
  | _ S ih =>
    by_cases h0 : S = ∅
    · subst S
      exact ⟨F.natDegree, by simp, fibre_sections_regular ho hc hne hd hf
        (fun t ht => hreg t ht (Finset.notMem_empty _))⟩
    by_cases h1 : S.card = 1
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      obtain ⟨m, hm, hw⟩ := fibre_sections_one ho hc (hS a (by simp)) hd hf
        (fun t ht h => hreg t ht (by simpa)) (hpoly a (by simp))
      exact ⟨m, by simpa using hm.symm.le, hw⟩
    have hn : 1 < S.card := by have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0); omega
    obtain ⟨V, W, he, hv, hw, hcv, hcw, ⟨a, ha⟩, hl, hr, hsep⟩ := fibre_domain_split ho hc hS hn
    have hvU : V ⊆ U := he ▸ subset_union_left
    have hwU : W ⊆ U := he ▸ subset_union_right
    obtain ⟨m, hm, hu⟩ := ih _ hl hv hcv ⟨a,ha.1⟩ (hf.mono hvU)
      (fun _ h => (Finset.mem_filter.mp h).2)
      (fun t ht hs => hreg t (hvU ht) (fun h => hs (Finset.mem_filter.mpr ⟨h,ht⟩)))
      (fun _ h => hpoly _ (Finset.mem_filter.mp h).1)
    obtain ⟨k, hk, hv'⟩ := ih _ hr hw hcw ⟨a,ha.2⟩ (hf.mono hwU)
      (fun _ h => (Finset.mem_filter.mp h).2)
      (fun t ht hs => hreg t (hwU ht) (fun h => hs (Finset.mem_filter.mpr ⟨h,ht⟩)))
      (fun _ h => hpoly _ (Finset.mem_filter.mp h).1)
    have haS : a ∉ S := fun h => (hsep a h).mp ha.2 ha.1
    obtain ⟨r, hrk, hsec⟩ := hu.union hv' hv hw (hcv.inter hcw).isPreconnected ha hd
      (hf.mono (inter_subset_left.trans hvU)) (hreg a (hvU ha.1) haS)
    rw [he] at hsec
    refine ⟨r, ?_, hsec⟩
    have hfilter : S.filter (· ∈ W) = S.filter (· ∉ V) :=
      Finset.filter_congr fun t ht => hsep t ht
    rw [hfilter] at hk
    rw [← Finset.sum_filter_add_sum_filter_not S (· ∈ V)]
    omega

end Schinzel
