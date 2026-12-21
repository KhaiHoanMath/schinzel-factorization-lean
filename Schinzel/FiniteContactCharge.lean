module

public import Schinzel.FiniteContactExcess

@[expose] public section

/-!
# A single group in the critical-point field

Sum the unit failures, and count the logarithmic contact at most
twice in the excess. No factor for the number of assigned roots enters.
-/

noncomputable section
namespace Schinzel.FiniteContact
open Finset NumberField Real Schinzel.Witt Schinzel.Witt.ArithmeticPlaces
open scoped Classical

variable {K ι : Type} [Field K] [NumberField K]
  {s : Finset ι} {a b : ι → ℤ} {c : ι → K} {t u : K}

theorem other_contact (S : Finset (FinitePlace K)) (ht : t ≠ 0) (hu : u ≠ 0)
    (hv : ∀ w ∈ S, w u = 1) {k l : ℤ} (hk : k ≠ 0)
    (m : ℕ) {A J : K} (ha : A ≠ 0) (hj : J ≠ 0)
    (ho : ∀ w ∈ S, ∀ p : ℕ, p.Prime → m ≤ p → w (p:K) < 1 → w t = 1 →
      w J = 1 → w A = 1 → w (u-1) ≠ w (p:K)) :
    (∑ w ∈ S, loss w.val (u-1)) / degree K + 2 * archContact u ≤
      2 * (height (u-1) - numeratorRadical (u-1)) +
        (2 * height (m.factorial:K) + 2 * height (t^k * u^l) +
          2 * height A + 2 * height J + logRootDiscr K) := by
  let B := S.filter fun w => primeOrder w (u-1) = 1
  have h := contactWeight_le hu S B (fun _ hw he => mem_filter.mpr ⟨hw,he⟩)
  have hl (w : FinitePlace K) : loss w.val (u-1) = max ((primeOrder w (u-1) : ℝ) * primeStep w) 0 := by
    by_cases he : u-1 = 0
    · simp [he,loss,primeOrder]
    rw [loss,← FinitePlace.coe_apply,primeOrder_log w he,max_comm]
  simp only [hl]
  apply h.trans
  apply add_le_add_right
  have hs := sum_le_sum (s := B) fun w hw => step_bad w ht (hv w (mem_filter.mp hw).1)
    (l := l) hk m ha hj (ho w (mem_filter.mp hw).1) (mem_filter.mp hw).2
  simp only [sum_add_distrib] at hs
  apply (div_le_div_of_nonneg_right hs degree_pos.le).trans
  simp only [add_div]
  exact add_le_add (add_le_add (add_le_add (add_le_add (penalty_height B _)
    (penalty_height B _)) (penalty_height B _)) (penalty_height B _))
    (div_le_div_of_nonneg_right (sum_different B) degree_pos.le)

theorem sizes_height {β : Type} (i : β) (S : Finset (FinitePlace K))
    (hv : ∀ w ∈ S, w u = 1) :
    (∑ w ∈ S, sizes w.val s a i t u) / degree K ≤
      ∑ z ∈ s, height (t ^ a z * u ^ b z) := by
  unfold sizes
  rw [sum_comm,sum_div]
  refine sum_le_sum fun z _ => ?_
  have he (w : FinitePlace K) (hw : w ∈ S) :
      loss w.val ((t ^ a z)⁻¹) = loss w.val ((t ^ a z * u ^ b z)⁻¹) := by
    rw [loss,loss,map_inv₀,map_inv₀,map_mul,map_zpow₀ _ u,← FinitePlace.coe_apply _ u,
      hv w hw,one_zpow,mul_one]
  rw [sum_congr rfl he]
  exact (finite_log_le_height S _).trans_eq (by rw [height,height,Height.logHeight₁_inv])

theorem charge_le_budget {β : Type} {d : β → ι → ℤ} {r : Record β K}
    (S : Finset (FinitePlace K)) (hsep : Set.InjOn a s)
    (hc : Critical.Centre s a (d r.index) c r.t r.u)
    (hj : Order s a (d r.index) c r.t r.u r.j)
    (hv : ∀ w ∈ S, w r.u = 1)
    (ho : ∀ w ∈ S, Other w.val s a (d r.index) c r.t r.u r.j) :
    (∑ w ∈ S, charge w.val s a d c (sizes w.val s a) r) / degree K + 2 * archContact r.u ≤
      centreBudget s a (d r.index) c r.t r.u r.j := by
  have hex : ∃ i ∈ s, a i ≠ 0 := by
    by_contra! hn
    obtain ⟨i,hi,j,hj',hne⟩ := one_lt_card.mp (show 1 < s.card from
      lt_trans (lt_of_lt_of_le (by decide) hj.lower) hj.upper)
    exact hne (hsep hi hj' ((hn i hi).trans (hn j hj').symm))
  obtain ⟨i,hi,hi'⟩ := hex
  have hp := other_contact S hc.nonzero_t hc.nonzero_s hv (l := d r.index i) hi' s.card
    (A := transverse s a (d r.index) c r.t r.u)
    (J := FiniteJet.jet s a (weight a (d r.index) c r.t r.u) r.j)
    hc.transverse hj.leading ho
  have hb := sizes_height (b := d r.index) (s := s) (a := a) (t := r.t) r.index S hv
  have hiμ := single_le_sum (s := s) (f := fun z => height (r.t ^ a z * r.u ^ d r.index z))
    (fun z _ => div_nonneg (Height.zero_le_logHeight₁ _) degree_pos.le) hi
  have ha := finite_log_le_height S (transverse s a (d r.index) c r.t r.u)
  have hl := finite_log_le_height S (FiniteJet.jet s a (weight a (d r.index) c r.t r.u) r.j)
  unfold centreBudget
  simp only [charge,pointCost,sum_add_distrib,add_div]
  simp only [loss,← FinitePlace.coe_apply] at hp ⊢
  linarith only [hb,hp,hiμ,ha,hl]

end Schinzel.FiniteContact
