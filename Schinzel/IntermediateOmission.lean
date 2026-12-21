module

public import Schinzel.IntermediateDirections
public import Schinzel.ArchCutoff

@[expose] public section

/-!
# Reduction of the finite loss to the retained dual columns

At a logarithmic cutoff, the auxiliary direction costs at most a
constant times log log N. The remaining estimate concerns only
critical points on the two-dimensional tori from omitted relations.
-/

namespace Schinzel.FiniteContact
open Matrix Arch Real Filter Module
open scoped Matrix

variable {n : ℕ} {F : Laurent ℚ (n+1)} {D : ℝ} {B C : Mat (n+1)} {a : Vec (n+1)}

structure OmissionBasis (a : Vec (n+1)) (B C : Mat (n+1)) : Prop where
  inv : B*C = 1
  first : C.col 0 = a
  lengths : (∏ j : Fin n, radius (B j.succ)) ≤ 2^(n*(n-1)/2)*radius a
  pivot : ∃ p : Fin (n+1), (C p 0).natAbs = radius a ∧
    ∀ i : Fin n, (C p i.succ).natAbs ≤ radius a

theorem OmissionBasis.exists (ha : coordGcd a = 1) (hn : 0 < radius a) :
    ∃ B C, OmissionBasis a B C := by
  obtain ⟨B,C,p,h,hc,hb,hp,hs⟩ := normalized_basis ha hn
  exact ⟨B,C,h,hc,hb,p,hp,hs⟩

theorem OmissionBasis.column (h : OmissionBasis a B C) (i : Fin n) :
    radius (C.col i.succ) ≤ minorConstant n + radius a := by
  obtain ⟨p,hp,hs⟩ := h.pivot
  have hn : 0 < radius a := by
    rw [← h.first]
    exact Intermediate.radius_pos_of_ne_zero (Intermediate.col_ne_zero
      (Intermediate.split_injective h.inv) _)
  exact column_bound h.inv h.lengths hp (by rw [h.first]) hn hs i

def OmissionCosts (F : Laurent ℚ (n+1)) (D : ℝ) : Prop :=
  ∃ (d : ℕ) (H : ℝ), 0 < H ∧ Outside (fun a => coordGcd a = 1 →
    ∀ B C, OmissionBasis a B C →
      ∀ (L : Type) [Field L] [NumberField L] (pb : PowerBasis ℚ L) (x : Lˣ),
        (x:L) = pb.gen → (∀ k : ℕ, 0 < k → x^k ≠ 1) → RamHeight.Regular F a x D →
        ∀ P : FieldCosts F a (activeColumns B C (cutoff (radius a) d)) x,
          P.amount ≤ H * (finrank ℚ L:ℝ) * log (log (radius a)))

private theorem exponent_cost {e : Vec (n+1)} {L : ℕ} {E : ℝ}
    (he : radius e ≤ shortLimit n L) (hE : 0 ≤ E)
    (hb : lineSize F * shortLimit n L < exp E) :
    ∀ i ∈ F.coeff.support, log⁺ ‖line e i‖ ≤ E := by
  intro i hi
  have h : ‖(line e i:ℂ)‖ ≤ exp E := by
    rw [exponent_norm]
    exact (exponent_bound e i hi).trans ((mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr he) (lineSize_nonneg F)).trans hb.le)
  rw [posLog_eq_log_max_one (norm_nonneg _)]
  apply (log_le_iff_le_exp (lt_max_of_lt_left zero_lt_one)).mpr
  exact max_le (one_le_exp_iff.mpr hE)
    (by simpa only [Complex.norm_intCast,Int.norm_eq_abs] using h)

private theorem eventual_scales (F : Laurent ℚ (n+1)) (D : ℝ) (d : ℕ) :
    ∀ᶠ N : ℕ in atTop, 0 < N ∧ 1 ≤ log (log N) ∧ fixedCost F D ≤ log (log N) ∧
      lineSize F * shortLimit n (cutoff N d) < exp ((↑(d*n+1:ℕ):ℝ) * log (log N)) := by
  have ht : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun N : ℕ => log (log N)) atTop atTop := tendsto_log_atTop.comp ht
  filter_upwards [eventually_gt_atTop 0,hl.eventually (eventually_ge_atTop 1),
    hl.eventually (eventually_ge_atTop (fixedCost F D)),
    eventually_short n d (lineSize_nonneg F) le_rfl] with N hn he hf hs
  exact ⟨hn,he,hf,hs⟩

theorem OmissionCosts.uniformCosts (h : OmissionCosts F D) (hn : 1 ≤ n) :
    UniformCosts F D := by
  obtain ⟨d,H,hH,hcost⟩ := h
  let K : ℝ := (d*n+1:ℕ)
  have hk : 0 < K := by unfold K; positivity
  refine ⟨max H (1+F.coeff.support.card*K), hH.trans_le (le_max_left _ _),
    (hcost.and (outside_radius (show 2 ≤ n+1 by omega) (eventual_scales F D d))).mono ?_⟩
  rintro a ⟨ha,hn',he,hf,hs⟩ hcop
  have hl := zero_le_one.trans he
  obtain ⟨B,C,hb⟩ := OmissionBasis.exists hcop hn'
  obtain ⟨e,hspan,hne,hlen⟩ := exists_short_active hb.inv (cutoff (radius a) d)
  refine ⟨n,_,e,K*log (log (radius a)),hspan,hne,exponent_cost hlen
    (mul_nonneg hk.le hl) hs,?_,?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hl)
    rw [add_mul,one_mul,mul_assoc]
    exact add_le_add_left hf _
  intro L _ _ pb x hx ht hr P
  exact (ha hcop B C hb L pb x hx ht hr P).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)) hl)

end Schinzel.FiniteContact
