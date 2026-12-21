module

public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Local estimates across an exponent gap

Divide the upper block by a monomial of exponent anywhere in the gap.
At a place where the variable has absolute value at most one, every
remaining exponent in the upper block is nonnegative. At other places
use the negative of the lower block, whose exponents are nonpositive.
The same bound therefore applies at both ends of the gap.
-/

namespace Schinzel

theorem gap_local {ι E : Type*} [Field E] {s t : Finset ι} {c : ι → E} {l : ι → ℤ}
    {b : ℤ} {g : ℕ} {x : Eˣ} {y : E}
    (hs : ∀ i ∈ s, b + g ≤ l i) (ht : ∀ i ∈ t, l i ≤ b)
    (h : (∑ i ∈ s, c i * (x : E) ^ l i) + (∑ i ∈ t, c i * (x : E) ^ l i) = 0)
    (hy : y = (∑ i ∈ s, c i * (x : E) ^ l i) * (x : E) ^ (-(b + (g : ℤ))))
    (v : AbsoluteValue E ℝ) {B : ℝ} (hb : 0 ≤ B)
    (hv : ((∑ i ∈ s, v (c i)) ≤ B ∧ (∑ i ∈ t, v (c i)) ≤ B) ∨
      (IsNonarchimedean v ∧ (∀ i ∈ s, v (c i) ≤ B) ∧ ∀ i ∈ t, v (c i) ≤ B)) :
    v y ≤ B ∧ v ((x : E) ^ g * y) ≤ B := by
  have block (r : Finset ι) (k : ℤ)
      (hpow : ∀ i ∈ r, v (x : E) ^ (l i + -k) ≤ 1)
      (hr : (∑ i ∈ r, v (c i)) ≤ B ∨ (IsNonarchimedean v ∧ ∀ i ∈ r, v (c i) ≤ B)) :
      v ((∑ i ∈ r, c i * (x : E) ^ l i) * (x : E) ^ (-k)) ≤ B := by
    let f (i : ι) := c i * (x : E) ^ l i * (x : E) ^ (-k)
    have hf (i : ι) (hi : i ∈ r) : v (f i) ≤ v (c i) := by
      dsimp only [f]
      rw [mul_assoc, ← zpow_add₀ x.ne_zero, map_mul, map_zpow₀]
      exact mul_le_of_le_one_right (v.nonneg _) (hpow i hi)
    rw [Finset.sum_mul]
    rcases hr with hsum | ⟨hna, hc⟩
    · exact (v.sum_le r f).trans ((Finset.sum_le_sum hf).trans hsum)
    rcases r.eq_empty_or_nonempty with he | he
    · rw [he, Finset.sum_empty, map_zero]
      exact hb
    exact (hna.apply_sum_le_sup (g := f) he).trans
      (Finset.sup'_le _ _ fun i hi => (hf i hi).trans (hc i hi))
  have bound (k : ℤ) (hk : b ≤ k) (hk' : k ≤ b + g) :
      v ((∑ i ∈ s, c i * (x : E) ^ l i) * (x : E) ^ (-k)) ≤ B := by
    rcases le_total (v (x : E)) 1 with hx | hx
    · apply block s k _ (hv.imp And.left (fun h' => ⟨h'.1, h'.2.1⟩))
      intro i hi
      exact zpow_le_one₀ (v.pos x.ne_zero) hx (sub_nonneg.mpr (hk'.trans (hs i hi)))
    rw [eq_neg_of_add_eq_zero_left h, neg_mul, v.map_neg]
    apply block t k _ (hv.imp And.right (fun h' => ⟨h'.1, h'.2.2⟩))
    intro i hi
    exact zpow_le_one_of_nonpos₀ hx (sub_nonpos.mpr ((ht i hi).trans hk))
  have hbg : b ≤ b + (g : ℤ) := le_add_of_nonneg_right (Int.natCast_nonneg _)
  rw [hy]
  refine ⟨bound _ hbg le_rfl, ?_⟩
  rw [mul_left_comm, ← zpow_natCast, ← zpow_add₀ x.ne_zero,
    show (g : ℤ) + -(b + g) = -b by omega]
  exact bound _ le_rfl hbg

end Schinzel
