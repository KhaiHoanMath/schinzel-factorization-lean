module

public import Schinzel.GridEquationPatch
public import Schinzel.GridEquationCover
public import Schinzel.FibrePatchPairs
public import Schinzel.CoverRootHeightExtension

@[expose] public section

/-!
# Indexing the roots of the power specialization

A pair consists of a label and a grid index. Assignments remember the
patch and the logarithmic coordinate, so the very same assignment can
be used on every cyclic cover. Equality of roots determines first the
patch, then the label, and finally the grid index.
-/

namespace Schinzel.Grid
open Polynomial Metric
open scoped Real

variable {B J K n : ℕ} {b : ℕ → ℕ} {F : Polynomial (ℂ[X])}
  {d e η R r w M : ℝ} {g : Fin J × Fin K → Fin n → ℂ → ℂ}
  {S : Finset (Fin n × ZMod B)} {p : S → Fin J × Fin K} {t : S → ℂ}

/-- The same logarithm is used for every grid index of a fixed patch
and label. The final angle estimate is stated in turns. -/
structure GridAssignment (F : Polynomial (ℂ[X])) (b : ℕ → ℕ) (d e η R : ℝ)
    (g : Fin J × Fin K → Fin n → ℂ → ℂ) (S : Finset (Fin n × ZMod B))
    (p : S → Fin J × Fin K) (t : S → ℂ) : Prop where
  present : ∀ a : S, a.val.1.val < n - b (p a).1.val
  interior : ∀ a : S, gridAngle a.val.2 ∈ patchInterior d e η (p a)
  near : ∀ a : S, t a ∈ closedBall (gridAngle a.val.2 : ℂ) R
  equation : ∀ a : S, GridEquation a.val.2 (g (p a) a.val.1) (t a)
  root : ∀ a : S, (planeSpecialize B F).IsRoot (fibreExp (t a))
  angular : ∀ a : S, |(t a).re / (2 * π) - a.val.2.val / (B : ℝ)| ≤ 1 / B
  injective : Function.Injective (fun a => fibreExp (t a))

theorem GridAssignment.eval₂ {E : Type*} [Field E] {F₀ : Polynomial (E[X])}
    {σ : E →+* ℂ} (h : GridAssignment (F₀.map (mapRingHom σ)) b d e η R g S p t) (a : S) :
    (planeSpecialize B F₀).eval₂ σ (fibreExp (t a)) = 0 := by
  let : Algebra E ℂ := σ.toAlgebra
  have hh := h.root a
  rw [IsRoot.def, show planeSpecialize B (F₀.map (mapRingHom σ)) =
    (planeSpecialize B F₀).map σ from planeSpecialize_map ℂ B F₀, eval_map] at hh
  exact hh

variable [NeZero B]

theorem PatchLogs.grid_roots_injective (hlog : PatchLogs F b d e r w M g)
    (he : 0 < e) (hde : K * e = d) (hj : J * d = 2 * π)
    (hR : 0 ≤ R) (hη : R < 4*η) (hr : e / 2 + R ≤ r)
    (hp : ∀ a : S, a.val.1.val < n - b (p a).1.val)
    (hk : ∀ a : S, gridAngle a.val.2 ∈ patchInterior d e η (p a))
    (ht : ∀ a : S, t a ∈ closedBall (gridAngle a.val.2 : ℂ) R)
    (hEq : ∀ a : S, GridEquation a.val.2 (g (p a) a.val.1) (t a)) :
    Function.Injective (fun a => fibreExp (t a)) := by
  have hw (a : S) := gridDisc_in_patch hη (hk a) (ht a)
  have hs (a : S) := patchWindow_subset he hde hj (p a) (hw a)
  intro a a' ha
  have hu : t a = t a' := fibreExp_inj_strip (hs a) (hs a') ha
  have hv : p a = p a' := by
    by_contra hne
    have h := hw a'
    rw [← hu] at h
    exact Set.disjoint_left.mp (patchWindow_disjoint he hde hne) (hw a) h
  have ha' := hp a'
  have he' := hEq a'
  rw [← hv] at ha'
  rw [← hu, ← hv] at he'
  have hdisc := gridDisc_subset hr (by linarith : 0 ≤ η) (hk a) (ht a)
  have hi : a.val.1 = a'.val.1 :=
    hlog.distinct _ _ hdisc (hp a) ha' ((hEq a).exponential.symm.trans he'.exponential)
  rw [← hi] at he'
  exact Subtype.ext (Prod.ext hi ((hEq a).index_eq he'))

/-- Simultaneously solve the grid equations on the chosen pairs. -/
theorem PatchLogs.assign (hlog : PatchLogs F b d e r w M g)
    (he : 0 < e) (hde : K * e = d) (hj : J * d = 2 * π)
    (hR : 0 ≤ R) (hη : R < 4*η) (hr : e / 2 + R ≤ r)
    (hder : 4*M/w < B) (hsize : M + π + 1 ≤ B * R)
    (S : Finset (Fin n × ZMod B))
    (hS : S ⊆ patchGridPairs B J K n b d e η) :
    ∃ (p : S → Fin J × Fin K) (t : S → ℂ), GridAssignment F b d e η R g S p t := by
  choose p hp hk using fun a : S => mem_patchGridPairs.mp (hS a.property)
  have hb (a : S) (z) (hz : z ∈ closedBall (gridAngle a.val.2 : ℂ) R) :=
    hlog.bounds _ _ (gridDisc_subset hr (by linarith : 0 ≤ η) (hk a) hz) _ (hp a)
  have hex (a : S) := gridEquation_unique a.val.2 (g (p a) a.val.1) hR hder
    (fun z hz => (hb a z hz).1) (fun z hz => (hb a z hz).2.1)
    (fun z hz => (hb a z hz).2.2.1.trans hsize)
  choose t ht heq using fun a => (hex a).exists
  refine ⟨p, t, hp, hk, ht, heq, ?_, ?_,
    hlog.grid_roots_injective he hde hj hR hη hr hp hk ht heq⟩
  · exact fun a => (heq a).root (hb a _ (ht a)).2.2.2.2
  · exact fun a => (heq a).angle_turns (hb a _ (ht a)).2.2.2.1

/-- An assignment on all pairs retained by the endpoint and
branch exclusions. It is chosen before the cyclic cover order. -/
theorem assign_patch_grid (B : ℕ) [NeZero B] (he : 0 < e) (hde : K * e = d)
    (hj : J * d = 2 * π) (hd : d ≤ 2*w) (hw : 0 < w) (hM : 0 < M)
    (hr : r ≤ w) (hsmall : 4*M*r ≤ w) (hR : 0 ≤ R) (hη : R < 4*η)
    (hc : e / 2 + R ≤ r) (hder : 4*M/w < B) (hsize : M + π + 1 ≤ B * R)
    (hsec : ∀ i < J, BoundedFibreSections F (fibreDiscCenter d i) w M (n - b i)) :
    ∃ (g : Fin J × Fin K → Fin n → ℂ → ℂ)
      (p : ↥(patchGridPairs B J K n b d e η) → Fin J × Fin K)
      (t : ↥(patchGridPairs B J K n b d e η) → ℂ),
      PatchLogs F b d e r w M g ∧
      GridAssignment F b d e η R g (patchGridPairs B J K n b d e η) p t := by
  obtain ⟨g, hg⟩ := exists_patchLogs he hde hd hw hM hr hsmall hsec
  obtain ⟨p,t,ht⟩ := hg.assign he hde hj hR hη hc hder hsize _ (Finset.Subset.refl _)
  exact ⟨g,p,t,hg,ht⟩

end Schinzel.Grid
