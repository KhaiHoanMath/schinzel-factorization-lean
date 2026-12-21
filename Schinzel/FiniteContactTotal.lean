module

public import Schinzel.FiniteContactConjugates

@[expose] public section

/-!
# The finite estimate up to the costs of distinct critical values

All local inequalities are summed here. The contribution from the
root itself is kept separate from the remaining sum over critical
points, in the normalization of the common splitting field.
-/

noncomputable section
namespace Schinzel.FiniteContact
open Finset NumberField Real Module
open scoped Classical

variable {K L ι κ β : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  {s : Finset ι} {a e : ι → ℤ} {b : β → ι → ℤ} {q : ℕ}

abbrev closureMap (L : Type) [Field L] := algebraMap L (AlgebraicClosure L)

/-- Each record at a place is justified by an actual assigned
conjugate. A second assignment to the same critical point at that
place adds no record. -/
structure Costs [Fintype κ] (s : Finset ι) (a : ι → ℤ) (b : β → ι → ℤ) (C : ι → L) (X : κ → L) where
  places : Finset (FinitePlace L)
  valuation : FinitePlace L → AbsoluteValue (AlgebraicClosure L) ℝ
  nonarch : ∀ w, IsNonarchimedean (valuation w)
  extendsPlace : ∀ w y, valuation w (closureMap L y) = w y
  records : FinitePlace L → Finset (Record β (AlgebraicClosure L))
  valid : ∀ w ∈ places, ∀ r ∈ records w, Occurs (valuation w) s a b
    (fun i => closureMap L (C i)) univ (fun i => closureMap L (X i)) r

variable [Fintype κ] {C : ι → L} {X : κ → L}

def Costs.total (D : Costs s a b C X) : ℝ :=
  ∑ w ∈ D.places, ∑ r ∈ D.records w,
    charge (D.valuation w) s a b (fun i => closureMap L (C i)) (sizes (D.valuation w) s a) r

/-- The local inequalities in a common extension, summed over
all the embeddings of the root field. -/
theorem assemble [Nonempty β] (φ : κ → K →+* L)
    (hcard : Fintype.card κ = finrank ℚ K) {c : ι → K} {x : K}
    (hcoeff : ∀ i z, φ i (c z) = C z) (hinj : Function.Injective (fun i => φ i x))
    (he : q = (s ×ˢ s).gcd (fun p => (a p.1 - a p.2).natAbs)) (hq : 0 < q)
    (hsep : Set.InjOn a s) (hc : ∀ i ∈ s, C i ≠ 0)
    (hint : ∀ w : FinitePlace L, ∀ i ∈ s, w (C i) ≤ 1)
    (hspan : e ∈ Submodule.span ℤ (Set.range b))
    (hx : x ≠ 0) (hr : MinimalSum (values a c x) s)
    (ha : response s a c x ≠ 0) (hd : slope s e (values a c x) ≠ 0)
    (S : Finset (FinitePlace K)) (hn : ∀ w ∈ S, NoSimple w (response s a c x)) :
    ∃ D : Costs s a b C (fun i => φ i x),
      (finrank ℚ L:ℝ) * (∑ w ∈ S, loss w.val (response s a c x)) ≤
        3 * s.card * ((finrank ℚ L:ℝ) * ∑ w ∈ S, rootCost w.val s a e c x q) +
        s.card * D.total := by
  obtain ⟨U,I,hover,hsum⟩ := spread φ hcard S
  choose v hv hext using fun w : FinitePlace L => exists_gauss_extension w
  have hres (i : κ) : response s a C (φ i x) = φ i (response s a c x) := by
    rw [← response_map]
    simp only [hcoeff]
  have hsl (i : κ) : slope s e (values a C (φ i x)) = φ i (slope s e (values a c x)) := by
    rw [← slope_map]
    have hval := funext (values_map (φ i) a c x)
    simp only [hcoeff] at hval
    rw [hval]
  have hmin (i : κ) : MinimalSum (values a C (φ i x)) s := by
    simpa only [hcoeff] using minimal_map hr (φ i)
  have hno (w : FinitePlace L) (hw : w ∈ U) (i : κ) (hi : i ∈ I w) :
      NoSimple w (response s a C (φ i x)) := by
    obtain ⟨w',hw',d,h⟩ := hover w hw i hi
    rw [hres]
    exact h.no_equation (hn w' hw')
  have hlocal (w : FinitePlace L) (hw : w ∈ U) := conjugates_at w (closureMap L) (v w)
    (hv w) (hext w) he hq hsep hc (hint w) hspan (I w)
    (fun i _ => (map_ne_zero_iff _ (φ i).injective).mpr hx) hinj.injOn
    (fun i _ => hmin i) (fun i _ => (hres i).trans_ne
      ((map_ne_zero_iff _ (φ i).injective).mpr ha)) (fun i _ => (hsl i).trans_ne
        ((map_ne_zero_iff _ (φ i).injective).mpr hd)) (hno w hw)
  choose! T ht hb using hlocal
  let D : Costs s a b C (fun i => φ i x) := {
    places := U
    valuation := v
    nonarch := hv
    extendsPlace := hext
    records := T
    valid := by
      intro w hw r hr
      obtain ⟨⟨i,_,hass⟩,ho,hot⟩ := ht w hw r hr
      exact ⟨⟨i,mem_univ i,hass⟩,ho,hot⟩ }
  have hleft := hsum (fun w => loss w.val (response s a c x))
    (fun w i => loss w.val (response s a C (φ i x))) (by
      intro i w _ v d h
      rw [hres,h.loss_eq])
  have hright := hsum (fun w => rootCost w.val s a e c x q)
    (fun w i => rootCost w.val s a e C (φ i x) q) (by
      intro i w _ v d h
      simpa only [hcoeff] using h.rootCost_eq s a e c x q)
  have hs := sum_le_sum hb
  rw [sum_add_distrib,← mul_sum,← mul_sum,hleft,hright] at hs
  exact ⟨D,hs⟩

end Schinzel.FiniteContact
