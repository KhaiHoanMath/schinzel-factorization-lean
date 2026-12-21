module

public import Schinzel.FiniteJetGcd
public import Schinzel.FiniteContactTorus

@[expose] public section

/-!
# Choosing a single critical point

A single assignment per root suffices. Choose the radius from the
ratio of the derivative at the origin to the lower bound detected by
the jet. This loses at most the cardinality of the support in the
nonsimple case.
-/

noncomputable section
namespace Schinzel.FiniteContact
open Finset FiniteJet Real

variable {K ι : Type*} [Field K] {s : Finset ι} {a b : ι → ℤ} {w : ι → K}
  {m n : ℤ} {k q : ℕ} {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)

private theorem radius_of_ratio {L D : ℝ} (hL : 0 < L) (h : L < D) (hk : 0 < k) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ D * ρ^k = L ∧ L < D * ρ^(k-1) := by
  have hD := hL.trans h
  have hp := div_pos hL hD
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  let ρ := exp (log (L/D) / k)
  have hr : 0 < ρ := exp_pos _
  have hr' : ρ < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (log_neg hp ((div_lt_one hD).mpr h)) hk')
  have he : D * ρ^k = L := by
    unfold ρ
    rw [← Real.exp_nat_mul,mul_div_cancel₀ _ hk'.ne',exp_log hp,mul_div_cancel₀ _ hD.ne']
  refine ⟨ρ,hr,hr',he,?_⟩
  rw [← he]
  exact mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ hr hr' (by omega)) hD

theorem slope_scale (s : Finset ι) (a : ι → ℤ) (w : ι → K) (r : K) :
    slope s a (fun i => r*w i) = r * slope s a w := by
  simp only [slope,mul_sum,mul_assoc]

theorem jet_scale (s : Finset ι) (a : ι → ℤ) (w : ι → K) (r : K) (k : ℕ) :
    jet s a (fun i => r*w i) k = r * jet s a w k := by
  simp only [jet,mul_sum,mul_assoc]

theorem shifted_gcd (hm : ∀ i ∈ s, m ≤ a i)
    (he : q = (s ×ˢ s).gcd (fun p => (a p.1 - a p.2).natAbs)) :
    q = (s ×ˢ s).gcd (fun p =>
      ((shifted a m p.1:ℤ) - (shifted a m p.2:ℤ)).natAbs) := by
  rw [he]
  refine gcd_congr rfl fun p hp => ?_
  obtain ⟨hi,hj⟩ := mem_product.mp hp
  rw [shifted,shifted,Int.toNat_of_nonneg (sub_nonneg.mpr (hm _ hi)),
    Int.toNat_of_nonneg (sub_nonneg.mpr (hm _ hj)),sub_sub_sub_cancel_right]

include hv
/-- Explicit dichotomy for any chosen common normalization r. The
quantity J bounds |q|^(t−1) times every nonempty proper subsum from
below. It can vary with the root and place. -/
theorem local_alternative [IsAlgClosed K] [CharZero K]
    (he : q = (s ×ˢ s).gcd (fun p => (a p.1 - a p.2).natAbs)) (hq : 0 < q)
    (hzero : ∑ i ∈ s, w i = 0)
    (hproper : ∀ I : Finset ι, I.Nonempty → I ⊂ s → ∑ i ∈ I, w i ≠ 0)
    {r : K} (hr : r ≠ 0) (hw : ∀ i ∈ s, v (r*w i) ≤ 1)
    (ha : slope s a w ≠ 0) (hb : slope s b w ≠ 0)
    {J : ℝ} (hsub : ∀ I : Finset ι, I.Nonempty → I ⊂ s →
      J ≤ v (q:K)^(s.card-1) * v (∑ i ∈ I, w i)) :
    ∃ k : ℕ, 0 < k ∧ k < s.card ∧
      let D := (v (r * slope s b w)^2)^(k-1) * J * v (k.factorial:K)
      D ≤ v (slope s a w) ∨
        ∃ (ρ : ℝ) (z u : K), 0 < ρ ∧ ρ < 1 ∧ D * ρ^k = v (slope s a w) ∧
          CriticalPair v s a b (fun i => r*w i) z u ρ := by
  have hs : s.Nonempty := by
    by_contra! h
    simp [slope,h] at ha
  obtain ⟨l,_,hm⟩ := exists_min_image s a hs
  obtain ⟨l',_,hn⟩ := exists_min_image s b hs
  let d := fun i => (shifted a (a l) i:ℤ)
  obtain ⟨I,hI,hI',k,hk,hk',_,hjet⟩ := exists_jet hv (a := d)
    (shifted_gcd hm he) hq hzero hproper
  refine ⟨k,hk,hk',?_⟩
  let D := (v (r * slope s b w)^2)^(k-1) * J * v (k.factorial:K)
  by_cases h : D ≤ v (slope s a w)
  · exact Or.inl h
  obtain ⟨ρ,hρ,hρ',hρk,hl⟩ := radius_of_ratio (v.pos ha) (lt_of_not_ge h) hk
  right
  have hsm : v (slope s a (fun i => r*w i)) <
      (v (slope s b (fun i => r*w i))^2)^(k-1) *
        v (jet s d (fun i => r*w i) k) * v (k.factorial:K) * ρ^(k-1) := by
    rw [slope_scale,slope_scale,jet_scale,map_mul,map_mul v r (jet s d w k)]
    refine (mul_lt_mul_of_pos_left hl (v.pos hr)).trans_le ?_
    unfold D
    rw [← mul_assoc,← mul_assoc,mul_left_comm (v r)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((hsub I hI hI').trans hjet)
        (v.nonneg _)) (pow_nonneg (sq_nonneg _) _)) (v.nonneg _)) (pow_nonneg hρ.le _)
  have hz : ∑ i ∈ s, r*w i = 0 := by rw [← mul_sum,hzero,mul_zero]
  have hnz : slope s b (fun i => r*w i) ≠ 0 := by
    rw [slope_scale]; exact mul_ne_zero hr hb
  obtain ⟨z,u,hpair⟩ := nearby_shifted hv hm hn hw hz hnz hk hρ hρ' hsm
  exact ⟨ρ,z,u,hρ,hρ',hρk,hpair⟩

end Schinzel.FiniteContact
