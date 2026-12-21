module

public import Schinzel.FiniteContactMany
public import Schinzel.ArchSpecialization

@[expose] public section

/-!
# The cost at a root and the short direction

A single short integral direction suffices for controlling the
transverse slope locally. In an integral span at least one generator
has slope as large as that of the short direction. All local costs
can therefore be summed using the heights of a fixed list.
-/

noncomputable section
namespace Schinzel.FiniteContact

open Finset NumberField Real Module

variable {K ι : Type*} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
  {s : Finset ι} {a b e : ι → ℤ} {c : ι → K} {x : K} {q : ℕ}

include hv in
theorem select_direction {T : Set (ι → ℤ)} (he : e ∈ Submodule.span ℤ T)
    {w : ι → K} (hne : slope s e w ≠ 0) :
    ∃ b ∈ T, v (slope s e w) ≤ v (slope s b w) := by
  by_contra! h
  suffices ∀ l ∈ Submodule.span ℤ T, v (slope s l w) < v (slope s e w) from
    lt_irrefl _ (this e he)
  intro l hl
  induction hl using Submodule.span_induction with
  | mem t ht => exact h t ht
  | zero => simpa [slope] using v.pos hne
  | add u z _ _ hu hz =>
    have hsum : slope s (u+z) w = slope s u w + slope s z w := by
      simp only [slope,Pi.add_apply,Int.cast_add,mul_add,sum_add_distrib]
    rw [hsum]
    exact (hv _ _).trans_lt (max_lt hu hz)
  | smul r u _ hu =>
    have he' : slope s (r • u) w = (r:K) * slope s u w := by
      rw [slope,slope,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply,smul_eq_mul,Int.cast_mul,mul_left_comm]
    rw [he',map_mul]
    exact (mul_le_of_le_one_left (v.nonneg _) (FiniteJet.integral_int hv r)).trans_lt hu

def loss (v : AbsoluteValue K ℝ) (x : K) : ℝ := max 0 (-log (v x))

theorem loss_nonneg (v : AbsoluteValue K ℝ) (x : K) : 0 ≤ loss v x := le_max_left ..

/-- The selected short direction e is independent of the place. -/
def rootCost (v : AbsoluteValue K ℝ) (s : Finset ι) (a e : ι → ℤ) (c : ι → K)
    (x : K) (q : ℕ) :=
  loss v (q:K) + loss v (s.card.factorial:K) +
  (∑ I ∈ s.powerset, loss v (∑ i ∈ I, values a c x i)) +
  ((∑ i ∈ s, loss v ((x^a i)⁻¹)) + loss v (slope s e (values a c x)))

theorem rootCost_allowance
    (hne : slope s e (values a c x) ≠ 0)
    (hle : v (slope s e (values a c x)) ≤ v (slope s b (values a c x))) :
    Allowance v s a b c x q (rootCost v s a e c x q) := by
  have hg := loss_nonneg v (q:K)
  have hf := loss_nonneg v (s.card.factorial:K)
  have hs : 0 ≤ ∑ I ∈ s.powerset, loss v (∑ i ∈ I, values a c x i) :=
    sum_nonneg fun _ _ => loss_nonneg ..
  have hx : 0 ≤ ∑ i ∈ s, loss v ((x^a i)⁻¹) := sum_nonneg fun _ _ => loss_nonneg ..
  have hd := loss_nonneg v (slope s e (values a c x))
  unfold rootCost
  refine ⟨by linarith, (le_max_right 0 _).trans ?_,(le_max_right 0 _).trans ?_,?_,?_⟩
  · exact le_add_of_le_of_nonneg
      (le_add_of_le_of_nonneg (le_add_of_nonneg_right hf) hs) (add_nonneg hx hd)
  · exact le_add_of_le_of_nonneg
      (le_add_of_le_of_nonneg (le_add_of_nonneg_left hg) hs) (add_nonneg hx hd)
  · intro I _ hi
    have hsingle : loss v (∑ i ∈ I, values a c x i) ≤
        ∑ I ∈ s.powerset, loss v (∑ i ∈ I, values a c x i) :=
      single_le_sum (f := fun J => loss v (∑ i ∈ J, values a c x i))
        (fun _ _ => loss_nonneg ..) (mem_powerset.mpr hi.1)
    exact (le_max_right ..).trans (hsingle.trans (le_add_of_le_of_nonneg
      (le_add_of_nonneg_left (add_nonneg hg hf)) (add_nonneg hx hd)))
  · intro i hi
    have hx' : loss v ((x^a i)⁻¹) ≤ ∑ i ∈ s, loss v ((x^a i)⁻¹) :=
      single_le_sum (f := fun j => loss v ((x^a j)⁻¹)) (fun _ _ => loss_nonneg ..) hi
    have hlog := neg_le_neg (Real.log_le_log (v.pos hne) hle)
    rw [sub_eq_add_neg]
    apply le_add_of_nonneg_of_le (add_nonneg (add_nonneg hg hf) hs)
    apply add_le_add _ (hlog.trans (le_max_right ..))
    apply le_trans _ hx'
    rw [loss,map_inv₀,log_inv,neg_neg]
    exact le_max_right ..
variable [NumberField K]

theorem sum_loss (S : Finset (FinitePlace K)) (y : K) :
    ∑ w ∈ S, loss w.val y ≤ (finrank ℚ K:ℝ) * pointHeight y := by
  classical
  by_cases hy : y = 0
  · simp [hy,loss,pointHeight]
  let U := S ∪ (FinitePlace.hasFiniteMulSupport (inv_ne_zero hy)).toFinset
  have hU : Function.support (fun w : FinitePlace K => log⁺ (w y⁻¹)) ⊆ (U : Set _) := by
    intro w hw
    refine mem_union.mpr (.inr ((Set.Finite.mem_toFinset _).mpr ?_))
    intro h
    exact hw (by simp [show w y⁻¹ = 1 from h])
  have hl (w : FinitePlace K) : log⁺ (w y⁻¹) = loss w.val y := by
    rw [posLog_def,Pi.sup_apply,Pi.zero_apply,FinitePlace.coe_apply,map_inv₀,log_inv,loss]
  rw [pointHeight,mul_div_cancel₀ _ (by exact_mod_cast finrank_pos.ne'),
    ← Height.logHeight₁_inv,NumberField.logHeight₁_eq,finsum_eq_sum_of_support_subset _ hU]
  apply le_add_of_nonneg_of_le
    (sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) posLog_nonneg)
  simp only [hl]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left fun _ _ _ => loss_nonneg ..

theorem sum_family_loss {α : Type*} (S : Finset (FinitePlace K)) (U : Finset α) (f : α → K) :
    ∑ w ∈ S, ∑ i ∈ U, loss w.val (f i) ≤
      (finrank ℚ K:ℝ) * ∑ i ∈ U, pointHeight (f i) := by
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun i _ => sum_loss S _

/-- Absolute global cost of the finite-place list. -/
def rootMass (s : Finset ι) (a e : ι → ℤ) (c : ι → K) (x : K) (q : ℕ) :=
  pointHeight (q:K) + pointHeight (s.card.factorial:K) +
  (∑ I ∈ s.powerset, pointHeight (∑ i ∈ I, values a c x i)) +
  ((∑ i ∈ s, pointHeight ((x^a i)⁻¹)) + pointHeight (slope s e (values a c x)))

theorem sum_rootCost (S : Finset (FinitePlace K))
    (s : Finset ι) (a e : ι → ℤ) (c : ι → K) (x : K) (q : ℕ) :
    ∑ w ∈ S, rootCost w.val s a e c x q ≤
      (finrank ℚ K:ℝ) * rootMass s a e c x q := by
  simp only [rootMass,rootCost,sum_add_distrib,mul_add]
  exact add_le_add
    (add_le_add (add_le_add (sum_loss _ _) (sum_loss _ _))
      (sum_family_loss S s.powerset (fun I => ∑ i ∈ I, values a c x i)))
    (add_le_add (sum_family_loss S s (fun i => (x ^ a i)⁻¹)) (sum_loss _ _))

end Schinzel.FiniteContact
