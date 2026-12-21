module

public import Schinzel.IntermediateIndexCost
public import Schinzel.IntermediateBudget
public import Schinzel.RamHeightOrbit

@[expose] public section

/-!
# From orbit descent to the finite-place loss

For each retained relation the centre budget, summed over all field
embeddings, is bounded by a constant times the radius divided by
the cube of its logarithm. The degree estimate for the regular root
pays for that quotient. There are at most as many indices as variables.
-/

namespace Schinzel.FiniteContact
open Real Matrix Arch Filter Module Witt.LineAtlas
open scoped Matrix

variable {n : ℕ} {F : Laurent ℚ (n+1)} {D R : ℝ}
    {a b v : Vec (n+1)} {B C : Mat (n+1)}

/-- Only the comparison at a single index is used here. -/
def IndexedDescent (F : Laurent ℚ (n+1)) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {a : Vec (n+1)} {β : Type}
    {b : β → Vec (n+1)} {x : Kˣ} (P : FieldCosts F a b x) (i : β)
    {X Y : ℕ} {U : Critical.Chart F.coeff.support (line a) (line (b i)) X Y} {A : ℝ},
    ChartBudget U F.coeff A → Set.InjOn (line a) F.coeff.support → P.part i ≤ A

variable (P : ∀ (L : Type) [Field L] [NumberField L], RangePredicate L)
    (hP : ∀ (L : Type) [Field L] [NumberField L], RangeTop (P L))
    (hW : ∀ (L : Type) [Field L] [NumberField L], AffineTheorem (P L))

include hP hW in
theorem OmissionChart.chartBudget (U : OmissionChart F a b v R)
    (hR : 1 ≤ R) (hl : cutoff (radius a) costCutoff ≤ radius v)
    (ha : Set.InjOn (line a) F.coeff.support) :
    ChartBudget U.D F.coeff (centreFactor F R * radius a / (log (radius a))^3) := by
  intro α L _ _ _ E _ _ t u e j hi hg h hj
  have hq : 0 < log (radius a) := lt_of_lt_of_le (by norm_num) U.hlog
  apply (le_div_iff₀ (pow_pos hq 3)).mpr
  exact U.total_budget hR hl e ha hi hg h hj
    (fun r => P (E r)) (fun r => hP (E r)) (fun r => hW (E r))

variable {K : Type} [Field K] [NumberField K] {x : Kˣ}

include hP hW in
theorem IndexedDescent.part_le (h : IndexedDescent F) (hR : 1 ≤ R)
    (ha : Set.InjOn (line a) F.coeff.support)
    (hb : OmissionBasis a B C)
    (hu : ∀ j : Fin n, Nonempty (OmissionChart F a (C.col j.succ) (B j.succ) R))
    (hreg : RamHeight.Regular F a x D) (hd : 0 < D)
    (T : FieldCosts F a (activeColumns B C (cutoff (radius a) costCutoff)) x)
    (i : Fin (n+1)) :
    T.part i ≤ centreFactor F R * D * finrank ℚ K := by
  have hc := centreFactor_pos F hR
  by_cases hi : T.part i = 0
  · rw [hi]
    positivity
  obtain ⟨j,hj,rfl,he⟩ := T.active hb.first hi
  obtain ⟨U⟩ := hu j
  let V : OmissionChart F a (activeColumns B C (cutoff (radius a) costCutoff) j.succ)
      (B j.succ) R := he.symm ▸ U
  have hq : 0 < log (radius a) := lt_of_lt_of_le (by norm_num) U.hlog
  have hbound := V.chartBudget P hP hW hR (Finset.mem_filter.mp hj).2 ha
  refine (h K T _ hbound ha).trans ((div_le_iff₀ (pow_pos hq 3)).mpr ?_)
  exact (mul_le_mul_of_nonneg_left hreg.degree_lower hc.le).trans_eq (by ring)

include hP hW in
theorem IndexedDescent.omissionCosts (h : IndexedDescent F) (hn : 1 ≤ n)
    (hd : 0 < D) : OmissionCosts F D := by
  obtain ⟨R,hR,hcharts⟩ := omission_charts F
  have hr : 1 ≤ R := by linarith
  have hc := centreFactor_pos F hr
  have ht : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun N : ℕ => log (log N)) atTop atTop := tendsto_log_atTop.comp ht
  have hp := outside_radius (show 2 ≤ n+1 by omega)
    (hcharts.and (hl.eventually (eventually_ge_atTop 1)))
  have hs : Outside (fun a => Set.InjOn (line a) F.coeff.support) :=
    ⟨collisionSet F,fun _ => support_separated F⟩
  let H := ((n+1:ℕ):ℝ) * (centreFactor F R * D)
  have hH : 0 < H := by unfold H; positivity
  refine ⟨costCutoff,H,hH,(hs.and hp).mono ?_⟩
  rintro a ⟨ha,hu,hll⟩ _ B C hb L _ _ _ x _ _ hreg T
  rw [FieldCosts.amount_eq]
  refine le_trans (Finset.sum_le_sum fun i _ =>
    h.part_le P hP hW hr ha hb (hu hb rfl) hreg hd T i) ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
  exact le_mul_of_one_le_right (mul_nonneg hH.le (Nat.cast_nonneg _)) hll

include hP hW in
theorem IndexedDescent.uniformCosts (h : IndexedDescent F) (hn : 1 ≤ n)
    (hd : 0 < D) : UniformCosts F D :=
  (h.omissionCosts P hP hW hn hd).uniformCosts hn

end Schinzel.FiniteContact
