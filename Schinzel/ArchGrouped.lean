module

public import Schinzel.ArchFine

@[expose] public section

/-!
# Summing the assignments over distinct roots
-/

namespace Schinzel.Arch
open Real Finset

variable {ι κ : Type*} {s : Finset ι} {n : ι → ℤ} {c : ι → ℂ}
variable {N C H D : ℝ} {x : κ → ℂ} {A : κ → ℝ} {u : Finset κ} {V : Finset (Mark ι)}

noncomputable def coarseCost (V : Finset (Mark ι)) (t : ℕ) (C D : ℝ) : ℝ :=
  ∑ R ∈ V, (2*(‖R.chart.ℓ‖*exp (-D))+1) * zeroBound t C

theorem grouped_count (hd : Direction s n c N C H) (hD : 0 ≤ D) (hx : Set.InjOn x u)
    (hr : ∀ k ∈ u, RootData s n c N C H (A k) (x k) V)
    (he : ∀ k ∈ u, allowance s.card (A k) D < loss s n c N (x k)) :
    (u.card:ℝ) ≤ coarseCost V s.card C D := by
  classical
  have hex (k : κ) (hk : k ∈ u) :
      ∃ (R : Mark ι) (z w : ℂ), R ∈ V ∧ Assigned s n c N C H (A k) D (x k) z w R := by
    obtain ⟨R,hR,z,w,ha⟩ := (hr k hk).assign hd hD (he k hk)
    exact ⟨R,z,w,hR,ha⟩
  let _ : Nonempty (Mark ι) := ⟨⟨⟨0,0,0⟩,0,0⟩⟩
  choose! r z w h using hex
  have hm : Set.MapsTo r u V := fun k hk => (h k hk).1
  rw [card_eq_sum_card_fiberwise hm,Nat.cast_sum,coarseCost]
  refine sum_le_sum fun R hR => ?_
  rcases (u.filter (fun k => r k = R)).eq_empty_or_nonempty with hu|⟨i,hi⟩
  · rw [hu,card_empty,Nat.cast_zero]
    exact mul_nonneg (by positivity) (zeroBound_nonneg _ hd.pos)
  obtain ⟨hi',rfl⟩ := mem_filter.mp hi
  have hi := (h i hi').2
  refine coarse_group (z := z) (w := w) hd.pos hd.frequencies hd.inj hd.nonzero
    (hx.mono (filter_subset _ _)) hi.critical.1 hi.width (fun k hk => ?_)
  obtain ⟨hk,hki⟩ := mem_filter.mp hk
  have ha := (h k hk).2
  rw [hki] at ha
  obtain ⟨hz,hw⟩ := ha.coarse hd (hr k hk).budget hD
  exact ⟨hz,hw,ha.lift,(hr k hk).root⟩
theorem grouped_loss (hd : Direction s n c N C H) (hx : Set.InjOn x u)
    (hr : ∀ k ∈ u, RootData s n c N C H (A k) (x k) V)
    (he : ∀ k ∈ u, allowance s.card (A k) (10*H) < loss s n c N (x k)) :
    ∑ k ∈ u, (loss s n c N (x k) - allowance s.card (A k) (10*H)) ≤
      s.card * ∑ R ∈ V, R.cost s n c H := by
  classical
  have hex (k : κ) (hk : k ∈ u) :
      ∃ (R : Mark ι) (ζ : ℂ), R ∈ V ∧ R.Critical s n c ∧ R.Near s n c ∧
        ζ ≠ 0 ∧ ‖ζ‖ ≤ exp (-(2*H)) ∧ x k = R.T * Complex.exp ζ ∧
        loss s n c N (x k) - allowance s.card (A k) (10*H) ≤
          s.card*log (exp (-(2*H))/‖ζ‖) := by
    obtain ⟨R,hR,ζ,hc,hn,hζ,hz,hx,hb⟩ := (hr k hk).fine hd (he k hk)
    exact ⟨R,ζ,hR,hc,hn,hζ,hz,hx,by linarith only [hb]⟩
  let _ : Nonempty (Mark ι) := ⟨⟨⟨0,0,0⟩,0,0⟩⟩
  choose! r ζ h using hex
  have hm : ∀ k ∈ u, r k ∈ V := fun k hk => (h k hk).1
  rw [← sum_fiberwise_of_maps_to hm,mul_sum]
  refine sum_le_sum fun R hR => ?_
  rcases (u.filter (fun k => r k = R)).eq_empty_or_nonempty with hu|⟨i,hi⟩
  · rw [hu,sum_empty]
    exact mul_nonneg (Nat.cast_nonneg _) (R.cost_nonneg _ _ _ (zero_le_one.trans hd.height))
  obtain ⟨hi',rfl⟩ := mem_filter.mp hi
  obtain ⟨_,hc,hn,_⟩ := h i hi'
  have hgroup := Mark.group_loss hd.height hd.exponents hd.distinct hd.nonzero hc hn
    (hx.mono (filter_subset (fun k => r k = r i) u)) (ζ := ζ) (fun k hk => by
      obtain ⟨hk,hki⟩ := mem_filter.mp hk
      obtain ⟨_,_,_,hζ,hz,he,_⟩ := h k hk
      rw [hki] at he
      exact ⟨hζ,hz,he,(hr k hk).root⟩)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hgroup (Nat.cast_nonneg _))
  rw [mul_sum]
  exact sum_le_sum fun k hk => (h k (mem_filter.mp hk).1).2.2.2.2.2.2

end Schinzel.Arch
