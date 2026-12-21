module

public import Schinzel.FibreResultantGermLift
public import Mathlib.Analysis.Convex.Topology

@[expose] public section

/-!
# Continuation when one fibre is exceptional

No assertion on monodromy is needed here. Intersect the parameter
domain with open half-planes bounded by lines through the exceptional
point a. Each such piece is convex and regular, so its branch is
determined by a simple germ at a. Two pieces that meet have an
overlap meeting every neighbourhood of a. The identity theorem
therefore gives compatibility on the entire overlap.
-/

namespace Schinzel
open Set Filter Metric
open scoped Topology

variable {F : Polynomial (Polynomial ℂ)} {U D : Set ℂ} {a t : ℂ} {φ g : ℂ → ℂ}

theorem fibre_separate_points (hne : t ≠ a) : ∃ L : ℂ →L[ℝ] ℝ, L a < L t := by
  rcases lt_trichotomy a.re t.re with h | h | h
  · exact ⟨Complex.reCLM, h⟩
  · rcases lt_trichotomy a.im t.im with k | k | k
    · exact ⟨Complex.imCLM, k⟩
    · exact (hne (Complex.ext h k).symm).elim
    · exact ⟨-Complex.imCLM, neg_lt_neg k⟩
  · exact ⟨-Complex.reCLM, neg_lt_neg h⟩

private theorem puncture_piece (ho : IsOpen U) (hc : Convex ℝ U)
    (ha : a ∈ U) (ht : t ∈ U) (hne : t ≠ a) :
    ∃ V : Set ℂ, t ∈ V ∧ V ⊆ U ∧ a ∉ V ∧ IsOpen V ∧ Convex ℝ V ∧
      ∀ z ∈ V, openSegment ℝ a z ⊆ V := by
  obtain ⟨L, hL⟩ := fibre_separate_points hne
  refine ⟨U ∩ {z | L a < L z}, ⟨ht, hL⟩, inter_subset_left,
    fun h => lt_irrefl (L a) h.2, ho.inter (isOpen_lt continuous_const L.continuous),
    hc.inter (convex_halfSpace_gt L.toLinearMap.isLinear _), ?_⟩
  intro z hz u hu
  refine ⟨hc.openSegment_subset ha hz.1 hu, ?_⟩
  rcases hu with ⟨b, c, _, hc', hbc, rfl⟩
  change L a < L (b • a + c • z)
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  calc
    L a = b * L a + c * L a := by rw [← add_mul, hbc, one_mul]
    _ < _ := add_lt_add_right (mul_lt_mul_of_pos_left (show L a < L z from hz.2) hc') _

private theorem meet_germ (ho : IsOpen D) (ha : a ∈ D) (t : ℂ) :
    ∃ z ∈ D, z ∈ openSegment ℝ a t := by
  have h : a ∈ closure (openSegment ℝ a t) :=
    segment_subset_closure_openSegment (left_mem_segment ..)
  obtain ⟨z, hz, hz'⟩ := (mem_closure_iff_nhds.mp h) D (ho.mem_nhds ha)
  exact ⟨z, hz, hz'⟩

private theorem glue_puncture (hD : IsOpen D) (haD : a ∈ D) (ha : a ∈ U)
    (h : ∀ t : U, ∃ (V : Set ℂ) (v : ℂ → ℂ), t.val ∈ V ∧ V ⊆ U ∧ IsOpen V ∧
      Convex ℝ V ∧ (∀ z ∈ V, openSegment ℝ a z ⊆ V) ∧ AnalyticOnNhd ℂ v V ∧
      EqOn v g (V ∩ D) ∧ ∀ z ∈ V, v z ≠ 0 ∧ fibreEval F (φ z, v z) = 0) :
    ∃ w : ℂ → ℂ, w a = g a ∧ AnalyticOnNhd ℂ w U ∧
      ∀ z ∈ U, w z ≠ 0 ∧ fibreEval F (φ z, w z) = 0 := by
  classical
  choose V v ht hsub ho hc hrad hv he hr using h
  have compat (i j : U) : EqOn (v i) (v j) (V i ∩ V j) := by
    intro z hz
    obtain ⟨p, hp, hp'⟩ := meet_germ hD haD z
    have hi := hrad i z hz.1 hp'
    have hj := hrad j z hz.2 hp'
    have heq : v i =ᶠ[𝓝 p] v j := by
      filter_upwards [(ho i).mem_nhds hi, (ho j).mem_nhds hj, hD.mem_nhds hp] with u hu hu' huD
      exact (he i ⟨hu,huD⟩).trans (he j ⟨hu',huD⟩).symm
    exact ((hv i).mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
      ((hv j).mono inter_subset_right) ((hc i).inter (hc j)).isPreconnected ⟨hi,hj⟩ heq hz
  let w (z : ℂ) := if h : z ∈ U then v ⟨z,h⟩ z else 0
  have hw (z : ℂ) (hz : z ∈ U) : w z = v ⟨z,hz⟩ z := dite_eq_left hz
  refine ⟨w, (hw _ ha).trans (he _ ⟨ht _, haD⟩), ?_, ?_⟩
  · intro z hz
    let i : U := ⟨z,hz⟩
    apply (hv i z (ht i)).congr
    filter_upwards [(ho i).mem_nhds (ht i)] with u hu
    rw [hw _ (hsub i hu)]
    exact compat i _ ⟨hu, ht _⟩
  · intro z hz
    rw [hw z hz]
    exact hr _ _ (ht _)

/-- Continue one simple nonzero germ through a convex domain where only
the initial fibre may be singular. -/
theorem fibre_lift_puncture (ho : IsOpen U) (hc : Convex ℝ U) (ha : a ∈ U)
    (hd : 0 < F.natDegree) (hf : AnalyticOnNhd ℂ φ U)
    (hs : ∀ t ∈ U, t ≠ a → (fibreExceptional F).eval (φ t) ≠ 0)
    {y : ℂ} (hy : fibreEval F (φ a, y) = 0) (hy0 : y ≠ 0)
    (hder : (F.map (Polynomial.evalRingHom (φ a))).derivative.eval y ≠ 0) :
    ∃ w : ℂ → ℂ, w a = y ∧ AnalyticOnNhd ℂ w U ∧
      ∀ z ∈ U, w z ≠ 0 ∧ fibreEval F (φ z, w z) = 0 := by
  let b := fibreGerm hy hder
  let v := b.branch ∘ φ
  have he : v a = y := b.at_base
  have hv : AnalyticAt ℂ v a := b.analytic.comp (hf a ha)
  have hevent : ∀ᶠ z in 𝓝 a, z ∈ U ∧ AnalyticAt ℂ v z ∧
      v z ≠ 0 ∧ fibreEval F (φ z, v z) = 0 := by
    exact (ho.eventually_mem ha).and (hv.eventually_analyticAt.and
      ((hv.continuousAt.eventually_ne (he.trans_ne hy0)).and
        ((hf a ha).continuousAt.tendsto.eventually b.root)))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hevent
  let D := ball a r
  have hD : IsOpen D := isOpen_ball
  have haD : a ∈ D := mem_ball_self hr
  have hDc : Convex ℝ D := convex_ball _ _
  have hDU : D ⊆ U := fun _ hz => (hball hz).1
  have hA : AnalyticOnNhd ℂ v D := fun _ hz => (hball hz).2.1
  have hR (z : ℂ) (hz : z ∈ D) : v z ≠ 0 ∧ fibreEval F (φ z, v z) = 0 :=
    (hball hz).2.2
  suffices ∃ w : ℂ → ℂ, w a = v a ∧ AnalyticOnNhd ℂ w U ∧
      ∀ z ∈ U, w z ≠ 0 ∧ fibreEval F (φ z, w z) = 0 by
    simpa only [he] using this
  apply glue_puncture hD haD ha
  intro t
  by_cases hta : t.val = a
  · exact ⟨D, v, hta ▸ haD, hDU, hD, hDc, fun _ hz => hDc.openSegment_subset haD hz,
      hA, fun _ _ => rfl, hR⟩
  obtain ⟨V, ht, hvU, hna, hvo, hvc, hrad⟩ := puncture_piece ho hc ha t.property hta
  obtain ⟨z, hzD, hz'⟩ := meet_germ hD haD t.val
  have hzV := hrad _ ht hz'
  have hreg (u : ℂ) (hu : u ∈ V) : (fibreExceptional F).eval (φ u) ≠ 0 :=
    hs u (hvU hu) (fun e => hna (e ▸ hu))
  let := hvc.contractibleSpace ⟨z,hzV⟩
  let := hvo.locallyPathConnectedSpace
  obtain ⟨w, hw, hwA, hwR⟩ := fibre_lift_analytic hvo hd (hf.mono hvU) hreg hzV (hR z hzD).2
  refine ⟨V, w, ht, hvU, hvo, hvc, hrad, hwA, ?_, hwR⟩
  exact fibre_branch_unique (hvo.inter hD) (hvc.inter hDc).isPreconnected
    (hf.mono (inter_subset_left.trans hvU)) (hwA.mono inter_subset_left)
    (hA.mono inter_subset_right) (fun u hu => (hwR u hu.1).2) (fun u hu => (hR u hu.2).2)
    ⟨hzV,hzD⟩ hw (fibre_regular_root hd (hreg z hzV) (y := w z) (hwR z hzV).2).2

end Schinzel
