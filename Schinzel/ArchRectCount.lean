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

def Rectangle.area (P : Rectangle s n q) : ℕ := (2*P.B+1)*(2*P.C+1)

theorem Rectangle.count (P : Rectangle s n q) (hn : Set.InjOn n s) (hc : ∀ i ∈ s, c i ≠ 0)
    (hv : ∀ R ∈ V, R.chart = q ∧ R.Critical s n c) : V.card ≤ P.area := by
  let X (R : ↥V) := P.X R
  let Y (R : ↥V) := P.Y R
  have hi : Function.Injective (fun R : ↥V => (X R,Y R)) := by
    intro R R' he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    obtain ⟨hq,ht,hs,_⟩ := hv R R.2
    obtain ⟨hq',ht',hs',_⟩ := hv R' R'.2
    change P.X R = P.X R' at h₁
    change P.Y R = P.Y R' at h₂
    have ht'' : R.val.T = R'.val.T := by
      rw [← P.recover_T R ht hs,← P.recover_T R' ht' hs',h₁,h₂]
    have hs'' : R.val.S = R'.val.S := by
      rw [← P.recover_S R ht hs,← P.recover_S R' ht' hs',h₁,h₂]
    have hq'' : R.val.chart = R'.val.chart := hq.trans hq'.symm
    apply Subtype.ext
    obtain ⟨⟨_,_,_⟩,_⟩ := R
    obtain ⟨⟨_,_,_⟩,_⟩ := R'
    dsimp only at hq'' ht'' hs'' ⊢
    rw [hq'',ht'',hs'']
  have h := Critical.card_bound (X := X) (Y := Y) ⟨P.a,P.b,P.k,P.first⟩
    ⟨P.d,P.e,P.l,P.second⟩ P.hor P.vert hn hc hi
    (fun R => P.point _ (hv R R.2).1 (hv R R.2).2)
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
