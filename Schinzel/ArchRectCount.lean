module

public import Schinzel.ArchRectangle

@[expose] public section

/-!
# Counting the marks chart by chart
-/

namespace Schinzel.Arch
open Finset

variable {ι : Type*} {s : Finset ι} {n : ι → ℤ} {q : Chart ι} {c : ι → ℂ}
variable {V : Finset (Mark ι)} {U : Finset (Chart ι)} {cap : Chart ι → ℝ}

def Rectangle.area (P : Rectangle s n q) : ℕ := (4*P.B+1)*(4*P.C+1)

theorem Rectangle.count (P : Rectangle s n q) (hn : Set.InjOn n s) (hc : ∀ i ∈ s, c i ≠ 0)
    (hv : ∀ R ∈ V, R.chart = q ∧ R.Critical s n c) : V.card ≤ P.area := by
  let T (R : ↥V) := R.val.T
  let S (R : ↥V) := R.val.S
  have hi : Function.Injective (fun R : ↥V => (T R,S R)) := by
    intro R R' he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    have hq : R.val.chart = R'.val.chart := (hv R R.2).1.trans (hv R' R'.2).1.symm
    apply Subtype.ext
    obtain ⟨⟨_,_,_⟩,_⟩ := R
    obtain ⟨⟨_,_,_⟩,_⟩ := R'
    dsimp only [T,S] at hq h₁ h₂ ⊢
    rw [hq,h₁,h₂]
  have h := P.chart.count (t := T) (u := S) hn hc hi
    (fun R => Mark.centre (hv R R.2).2 (hv R R.2).1)
  simpa only [Fintype.card_coe,Rectangle.area] using h

theorem count_weighted (hn : Set.InjOn n s) (hc : ∀ i ∈ s, c i ≠ 0)
    (hv : ∀ R ∈ V, R.chart ∈ U ∧ R.Critical s n c)
    (hr : ∀ q ∈ U, ∃ P : Rectangle s n q, (P.area:ℝ) ≤ cap q)
    (w : Chart ι → ℝ) (hw : ∀ q ∈ U, 0 ≤ w q) :
    ∑ R ∈ V, w R.chart ≤ ∑ q ∈ U, cap q * w q := by
  classical
  rw [← sum_fiberwise_of_maps_to (show ∀ R ∈ V, R.chart ∈ U from fun R hR => (hv R hR).1)]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨P,hP⟩ := hr q hq
  have hcard := P.count (V := V.filter (fun R => R.chart = q)) hn hc (fun R hR =>
    ⟨(mem_filter.mp hR).2,(hv R (mem_filter.mp hR).1).2⟩)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hcard).trans hP) (hw q hq))
  rw [← nsmul_eq_mul,← sum_const]
  exact le_of_eq (sum_congr rfl fun R hR => congrArg w (mem_filter.mp hR).2)

end Schinzel.Arch
