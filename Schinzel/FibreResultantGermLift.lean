module

public import Schinzel.FibreResultantGermFamily
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section

/-!
# Continuation above regular values

Over a simply connected parameter domain avoiding the exceptional
fibres, every initial root continues uniquely. The lift is holomorphic
because each of its germs agrees with the corresponding implicit function.
-/

namespace Schinzel
open Filter
open scoped Topology

variable {F : Polynomial (Polynomial ℂ)}

/-- Topological continuation, including continuation along a path. -/
theorem fibre_lift_continuous {A : Type*} [TopologicalSpace A]
    [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
    (hd : 0 < F.natDegree) (f : C(A, ℂ))
    (hs : ∀ a, (fibreExceptional F).eval (f a) ≠ 0) (a₀ : A) (y : ℂ)
    (hy : fibreEval F (f a₀, y) = 0) :
    ∃! w : C(A, ℂ), w a₀ = y ∧ ∀ a, fibreEval F (f a, w a) = 0 := by
  let S := {p | fibreEval F p = 0}
  let e : S := ⟨(f a₀, y), hy⟩
  obtain ⟨L, ⟨hbase, hproj⟩, huniq⟩ :=
    (fibre_covering hd).existsUnique_continuousMap_lifts f (a₀ := a₀) (e₀ := e) rfl hs
  let w : C(A, ℂ) := ⟨fun a => (L a).val.2, (continuous_subtype_val.comp L.continuous).snd⟩
  refine ⟨w, ⟨?_, ?_⟩, ?_⟩
  · exact congrArg (fun p : S => p.val.2) hbase
  · intro a
    have he : (L a).val.1 = f a := congrFun hproj a
    rw [← he]
    exact (L a).property
  · rintro v ⟨hv, hr⟩
    let M : C(A, S) := ⟨fun a => ⟨(f a, v a), hr a⟩,
      (f.continuous.prodMk v.continuous).subtype_mk _⟩
    have he : M = L := huniq M ⟨Subtype.ext (Prod.ext rfl hv), rfl⟩
    exact ContinuousMap.ext fun a =>
      congrArg (fun p : S => p.val.2) (DFunLike.congr_fun he a)

/-- Any continuous solution through simple points is analytic. -/
theorem fibre_analytic_of_continuous {U : Set ℂ} {f w : ℂ → ℂ}
    (hU : IsOpen U) (hd : 0 < F.natDegree) (ha : AnalyticOnNhd ℂ f U)
    (hs : ∀ t ∈ U, (fibreExceptional F).eval (f t) ≠ 0) (hw : ContinuousOn w U)
    (hr : ∀ t ∈ U, fibreEval F (f t, w t) = 0) : AnalyticOnNhd ℂ w U := by
  intro t ht
  let g := fibreGerm (hr t ht) (fibre_regular_root hd (hs t ht) (y := w t) (hr t ht)).2
  have hc : ContinuousAt (fun z => (f z, w z)) t :=
    (ha t ht).continuousAt.prodMk (hw.continuousAt (hU.mem_nhds ht))
  apply (g.analytic.comp (ha t ht)).congr
  filter_upwards [hc.tendsto.eventually g.graph, hU.mem_nhds ht] with z hz hzU
  exact hz.mp (hr z hzU)

/-- Holomorphic continuation across a simply connected domain of
regular values, for instance a disc in the logarithmic coordinate. -/
theorem fibre_lift_analytic {U : Set ℂ} [SimplyConnectedSpace U] [LocallyPathConnectedSpace U]
    (hU : IsOpen U) (hd : 0 < F.natDegree) {f : ℂ → ℂ} (ha : AnalyticOnNhd ℂ f U)
    (hs : ∀ t ∈ U, (fibreExceptional F).eval (f t) ≠ 0)
    {t₀ y : ℂ} (ht : t₀ ∈ U) (hy : fibreEval F (f t₀, y) = 0) :
    ∃ w : ℂ → ℂ, w t₀ = y ∧ AnalyticOnNhd ℂ w U ∧
      ∀ t ∈ U, w t ≠ 0 ∧ fibreEval F (f t, w t) = 0 := by
  let φ : C(U, ℂ) := ⟨fun t => f t, ha.continuousOn.domRestrict⟩
  obtain ⟨v, ⟨hv, hroot⟩, _⟩ := fibre_lift_continuous hd φ
    (fun t => hs _ t.property) ⟨t₀, ht⟩ y hy
  classical
  let w : ℂ → ℂ := fun t => if h : t ∈ U then v ⟨t,h⟩ else 0
  have he (t : ℂ) (ht : t ∈ U) : w t = v ⟨t,ht⟩ := dite_eq_left ht
  have hc : ContinuousOn w U := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact v.continuous.congr fun t => (he _ t.property).symm
  have hr (t : ℂ) (ht : t ∈ U) : fibreEval F (f t, w t) = 0 := by
    rw [he t ht]
    exact hroot ⟨t,ht⟩
  exact ⟨w, (he t₀ ht).trans hv, fibre_analytic_of_continuous hU hd ha hs hc hr,
    fun t ht => ⟨(fibre_regular_root hd (hs t ht) (y := w t) (hr t ht)).1, hr t ht⟩⟩

variable {x y : ℂ}

/-- Along any approach to the point, every solution tending to y
eventually coincides with the chosen branch. -/
theorem FibreGerm.eventually_branch {A : Type*} {l : Filter A} (g : FibreGerm F x y)
    {φ v : A → ℂ} (hx : Tendsto φ l (𝓝 x)) (hy : Tendsto v l (𝓝 y))
    (hr : ∀ᶠ t in l, fibreEval F (φ t, v t) = 0) :
    g.branch ∘ φ =ᶠ[l] v := by
  filter_upwards [(hx.prodMk_nhds hy).eventually g.graph, hr] with t ht h
  exact ht.mp h

open scoped Classical in
/-- A branch approaching a simple finite root on a punctured disc
extends analytically over the puncture. -/
theorem FibreGerm.analytic_update {φ v : ℂ → ℂ} {a : ℂ} (g : FibreGerm F (φ a) y)
    (ha : AnalyticAt ℂ φ a) (hy : Tendsto v (𝓝[≠] a) (𝓝 y))
    (hr : ∀ᶠ t in 𝓝[≠] a, fibreEval F (φ t, v t) = 0) :
    AnalyticAt ℂ (Function.update v a y) a := by
  have he := g.eventually_branch (ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hy hr
  apply (g.analytic.comp ha).congr
  filter_upwards [eventually_nhdsWithin_iff.mp he] with t ht
  by_cases h : t = a
  · subst t
    rw [Function.update_self]
    exact g.at_base
  rw [Function.update_of_ne h]
  exact ht h

variable {U : Set ℂ} {φ v w : ℂ → ℂ}

/-- Two analytic solutions on a connected domain agreeing at one
simple point agree throughout the domain. -/
theorem fibre_branch_unique (ho : IsOpen U) (hc : IsPreconnected U)
    (ha : AnalyticOnNhd ℂ φ U) (hv : AnalyticOnNhd ℂ v U) (hw : AnalyticOnNhd ℂ w U)
    (hrv : ∀ t ∈ U, fibreEval F (φ t, v t) = 0)
    (hrw : ∀ t ∈ U, fibreEval F (φ t, w t) = 0)
    {t : ℂ} (ht : t ∈ U) (he : v t = w t)
    (hd : (F.map (Polynomial.evalRingHom (φ t))).derivative.eval (v t) ≠ 0) :
    Set.EqOn v w U := by
  let g := fibreGerm (hrv t ht) hd
  have hf := (ha t ht).continuousAt.tendsto
  have h₁ := g.eventually_branch hf (hv t ht).continuousAt.tendsto
    (Filter.Eventually.mono (ho.mem_nhds ht) hrv)
  have h₂ := g.eventually_branch hf (show Tendsto w (𝓝 t) (𝓝 (v t)) from
    by rw [he]; exact (hw t ht).continuousAt.tendsto) (Filter.Eventually.mono (ho.mem_nhds ht) hrw)
  exact hv.eqOn_of_preconnected_of_eventuallyEq hw hc ht (h₁.symm.trans h₂)

/-- A convex region avoiding the exceptional values carries all
branches, simultaneously labelled and nonvanishing on the region. -/
theorem fibre_convex_branches (ho : IsOpen U) (hc : Convex ℝ U) (hne : U.Nonempty)
    (hd : 0 < F.natDegree) (ha : AnalyticOnNhd ℂ φ U)
    (hs : ∀ t ∈ U, (fibreExceptional F).eval (φ t) ≠ 0) :
    ∃ z : Fin F.natDegree → ℂ → ℂ, (∀ i, AnalyticOnNhd ℂ (z i) U) ∧
      ∀ t ∈ U, (∀ i, z i t ≠ 0) ∧ Function.Injective (fun i => z i t) ∧
        ∀ y, fibreEval F (φ t,y) = 0 ↔ ∃ i, z i t = y := by
  let := hc.contractibleSpace hne
  let := ho.locallyPathConnectedSpace
  obtain ⟨a, haU⟩ := hne
  obtain ⟨y, hi, hy⟩ := fibre_label_regular_roots hd (hs a haU)
  choose z hz hza hr using fun i => fibre_lift_analytic ho hd ha hs haU (hy i)
  refine ⟨z, hza, fun t ht => ?_⟩
  have hzt (i) := (hr i t ht).2
  have hinj : Function.Injective (fun i => z i t) := by
    intro i j he
    have heq := fibre_branch_unique ho hc.isPreconnected ha (hza i) (hza j)
      (fun u hu => (hr i u hu).2) (fun u hu => (hr j u hu).2) ht he
      (fibre_regular_root hd (hs t ht) (y := z i t) (hzt i)).2
    exact hi ((hz i).symm.trans ((heq haU).trans (hz j)))
  exact ⟨fun i => (hr i t ht).1, hinj, fibre_regular_roots_exhaust hd (hs t ht) hinj hzt⟩

end Schinzel
