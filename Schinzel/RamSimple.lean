module

public import Schinzel.RamHeight
public import Schinzel.UnitObstruction

@[expose] public section

/-!
# A reduction of the unrestricted common-zero problem to small reciprocal units

For two independent Laurent equations, the degree of a common root is
small relative to the exponent spans of the minimal vanishing blocks.
The product formula bounds the product of each span and the logarithmic
height. Consequently the *unnormalized* height of a common root tends to
zero. In particular, its absolute minimal polynomial must be reciprocal
and both the root and its inverse must be integral.
-/

noncomputable section
namespace Schinzel.RamHeight
open LaurentPolynomial Real Module AddMonoidAlgebra
open scoped Polynomial Classical
universe v
variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {F G : Laurent K n}

private theorem span_of_height (F : Laurent K n) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℕ, ∀ (L : Type v) [Field L] [NumberField L] [Algebra K L]
      (pb : PowerBasis K L) (x : Lˣ), (x : L) = pb.gen →
      ε ≤ Height.logHeight₁ (x : L) →
      ∀ (a : Vec n) (p : K[X]) [Fact (Irreducible p)] (hp : p.coeff 0 ≠ 0),
      p = minpoly K (x:L) → ∀ s ⊆ F.coeff.support, MinimalSum (blockTerms F a p hp) s →
      ∀ i ∈ s, ∀ j ∈ s, (line a (j - i)).natAbs ≤ C * p.natDegree := by
  obtain ⟨B, hb, hgap⟩ := minimal_gap_height.{v} F.coeff.support (fun i => F.coeff i)
  obtain ⟨C, hC⟩ := exists_nat_gt ((finrank ℚ K : ℝ) * log B / ε)
  rw [div_lt_iff₀ he] at hC
  refine ⟨C, ?_⟩
  intro L _ _ _ pb x hx hheight a p _ hp hmin s hs hm i hmem j hj
  have hroot : Polynomial.eval₂ (algebraMap K L) (x:L) p = 0 :=
    by rw [hmin, ← Polynomial.aeval_def, minpoly.aeval]
  let φ := AdjoinRoot.lift (algebraMap K L) (x:L) hroot
  have hφ : φ (rootUnit p hp : AdjoinRoot p) = x := AdjoinRoot.lift_root hroot
  have hsum (t : Finset (Vec n)) :
      φ (∑ v ∈ t, blockTerms F a p hp v) =
        ∑ v ∈ t, algebraMap K L (F.coeff v) * (x:L) ^ line a v := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [blockTerms, map_mul, map_zpow₀, hφ]
    rw [show φ (algebraMap K (AdjoinRoot p) (F.coeff v)) = _ from AdjoinRoot.lift_of hroot]
  have hm' : MinimalSum (fun v => algebraMap K L (F.coeff v) * (x:L) ^ line a v) s := by
    refine ⟨hm.1, by rw [← hsum, hm.2.1, map_zero], ?_⟩
    intro t ht hne
    rw [← hsum]
    exact (map_ne_zero_iff φ φ.injective).mpr (hm.2.2 t ht hne)
  have hh := hgap L (algebraMap K L) x (line a) s hs hm' j hj i hmem
  have hlog := log_le_log (pow_pos (lt_of_lt_of_le zero_lt_one (Height.one_le_mulHeight₁ _)) _) hh
  have hdim : finrank K L = p.natDegree := by rw [hmin, hx, pb.natDegree_minpoly, pb.finrank]
  rw [log_pow, log_pow, ← Height.logHeight₁_eq_log_mulHeight₁,
    ← finrank_mul_finrank ℚ K L, hdim, Nat.cast_mul] at hlog
  rw [map_sub]
  suffices (((line a j - line a i).natAbs : ℕ) : ℝ) ≤ C * (p.natDegree : ℝ) by exact_mod_cast this
  apply (mul_le_mul_iff_left₀ he).mp
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hheight (Nat.cast_nonneg (line a j - line a i).natAbs)
    _ ≤ _ := hlog
    _ = (finrank ℚ K * log B) * p.natDegree := by ring
    _ ≤ C * ε * p.natDegree := by gcongr
    _ = _ := by ring

/-- Uniform over the common roots, in every dimension. -/
theorem outside_common_height (hi : Irreducible F) (hg : ¬ F ∣ G)
    {ε : ℝ} (he : 0 < ε) :
    Outside (fun a => ∀ (L : Type v) [Field L] [NumberField L] [Algebra K L]
      (pb : PowerBasis K L) (x : Lˣ), (x : L) = pb.gen →
      eval₂ (algebraMap K L) x (spec a F) = 0 →
      eval₂ (algebraMap K L) x (spec a G) = 0 → Height.logHeight₁ (x:L) < ε) := by
  obtain ⟨A, ha, h⟩ := chart_common hi hg
  obtain ⟨B, hB⟩ := span_of_height.{v} F he
  obtain ⟨C, hC⟩ := span_of_height.{v} G he
  let D := A * (B + C) + 1
  refine (eventually_generic_iff _).mpr ⟨A * D, ?_⟩
  intro a hrel L _ _ _ pb x hx hf' hg'
  by_contra! hε
  let p := minpoly K (x:L)
  have hint : IsIntegral K (x : L) := hx.symm ▸ pb.isIntegral_gen
  let _ : Fact (Irreducible p) := ⟨minpoly.irreducible hint⟩
  have hp : p.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint x.ne_zero
  have hlt := h a D ((B + C) * p.natDegree) (Nat.succ_pos _) hrel p hp
    (laurent_minpoly_dvd_iff.mpr hf') (laurent_minpoly_dvd_iff.mpr hg')
  apply (not_lt_of_ge (show A * ((B + C) * p.natDegree) ≤ D * p.natDegree by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)))
  apply hlt
  intro H hH s hs hm i hmem j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hH
  rcases hH with rfl | rfl
  · exact (hB L pb x hx hε a p hp rfl s hs hm i hmem j hj).trans
      (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
  · exact (hC L pb x hx hε a p hp rfl s hs hm i hmem j hj).trans
      (Nat.mul_le_mul_right _ (Nat.le_add_left ..))

theorem small_unit_of_logHeight {L : Type*} [Field L] [NumberField L] {x : Lˣ}
    {δ : ℝ} (hδ : 1 < δ) (ht : ∀ k : ℕ, 0 < k → x^k ≠ 1)
    (hh : Height.logHeight₁ (x:L) < log (min δ (11/10))) :
    SmallReciprocalUnit (x:L) δ := by
  rw [Height.logHeight₁_eq_log_mulHeight₁,
    log_lt_log_iff (lt_of_lt_of_le zero_lt_one (Height.one_le_mulHeight₁ _))
      (lt_min (by linarith) (by norm_num)), lt_min_iff] at hh
  have h1 : IsIntegral ℤ (x:L) := by
    by_contra hn
    linarith [two_le_mulHeight_of_not_integral hn, hh.2]
  have h2 : IsIntegral ℤ (x:L)⁻¹ := by
    by_contra hn
    have hu := two_le_mulHeight_of_not_integral hn
    rw [Height.mulHeight₁_inv] at hu
    linarith [hh.2]
  have hm := mahler_le_mulHeight (x:L)
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ h1, Polynomial.map_map,
    ← IsScalarTower.algebraMap_eq] at hm
  refine ⟨x.ne_zero, ?_, h1, h2, ?_, hm.trans_lt hh.1⟩
  · intro u w huv
    by_contra heq
    have hpow : x ^ ((u:ℤ) - w) = 1 := by
      rw [zpow_sub, zpow_natCast, zpow_natCast, Units.ext (show (x^u).val = (x^w).val from huv),
        mul_inv_cancel]
    exact ht _ (Int.natAbs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast heq)))
      (pow_natAbs_eq_one.mpr hpow)
  · by_contra hn
    have h := integral_unit_nonreciprocal_mahler x.ne_zero h1 h2 hn
    have hlt := pow_lt_pow_left₀ (hm.trans_lt hh.2) (Polynomial.mahlerMeasure_nonneg _)
      (by decide : (2:ℕ) ≠ 0)
    linarith

/-- The only possible exceptions are reciprocal algebraic units of arbitrarily
small measure. This applies to *common roots*, independently of the factorization
or the simplicity of either equation. -/
theorem outside_common_small_unit (hi : Irreducible F) (hg : ¬ F ∣ G)
    {δ : ℝ} (hδ : 1 < δ) :
    Outside (fun a => ∀ (L : Type v) [Field L] [NumberField L] [Algebra K L]
      (pb : PowerBasis K L) (x : Lˣ), (x : L) = pb.gen →
      (∀ k : ℕ, 0 < k → x^k ≠ 1) →
      eval₂ (algebraMap K L) x (spec a F) = 0 →
      eval₂ (algebraMap K L) x (spec a G) = 0 → SmallReciprocalUnit (x:L) δ) := by
  have he : 0 < log (min δ (11/10)) := log_pos (lt_min hδ (by norm_num))
  refine (outside_common_height.{v} hi hg he).mono ?_
  intro a h L _ _ _ pb x hx ht hf hg'
  have hh := h L pb x hx hf hg'
  exact small_unit_of_logHeight hδ ht hh

/-- The only possible exceptions to all of §3.1 in arbitrary rank are small
reciprocal units. For the other roots the lower bound on the degree is
linear, with no logarithm. The coefficient in the §3.1 estimates is
independent of the cutoff δ. -/
theorem outside_regular_or_small (hn : 2 ≤ n) (hi : Irreducible F) (hr : FullRank F) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 1 < δ → ∃ D : ℕ, 0 < D ∧
    Outside (fun a => ∀ (L : Type v) [Field L] [NumberField L] [Algebra K L]
      (pb : PowerBasis K L) (x : Lˣ), (x : L) = pb.gen →
      (∀ k : ℕ, 0 < k → x^k ≠ 1) →
      eval₂ (algebraMap K L) x (spec a F) = 0 →
      SmallReciprocalUnit (x:L) δ ∨
        Regular F a x C ∧ radius a ≤ D * finrank K L) := by
  obtain ⟨C, hc, hC⟩ := regular_of_relation.{v} hn hi hr
  refine ⟨C, hc, ?_⟩
  intro δ hδ
  let ε := log (min δ (11/10))
  have he : 0 < ε := log_pos (lt_min hδ (by norm_num))
  let T := F.coeff.support.powerset.filter fun t => t ⊂ F.coeff.support ∧ t.Nonempty
  have hsub : Outside (fun a => ∀ t ∈ T,
      ∀ (L : Type v) [Field L] [NumberField L] [Algebra K L]
      (pb : PowerBasis K L) (x : Lˣ), (x : L) = pb.gen →
      eval₂ (algebraMap K L) x (spec a F) = 0 →
      eval₂ (algebraMap K L) x (spec a (∑ v ∈ t, single v (F.coeff v))) = 0 →
      Height.logHeight₁ (x:L) < ε) := by
    apply Outside.all
    intro t ht
    obtain ⟨_, ht', htne⟩ := Finset.mem_filter.mp ht
    exact outside_common_height hi (not_dvd_proper_subsum hi.ne_zero ht' htne) he
  obtain ⟨H, hH, hh⟩ := height_of_minimal.{v} hr
  obtain ⟨D, hD⟩ := exists_nat_gt (H * finrank ℚ K / ε)
  have hd : 0 < D := by exact_mod_cast (show (0:ℝ) < D by exact lt_of_le_of_lt (by positivity) hD)
  rw [div_lt_iff₀ he] at hD
  obtain ⟨b, hb⟩ := exists_window F
  let U := b + 1
  have hU : 0 < U := Nat.succ_pos _
  let B := 2 * U * n * 3 ^ (n - 1) * (n * D) + 1
  have ha : Outside (fun a : Vec n => NoShortRelation 4 a ∧ NoShortRelation (2 * (U * B)) a) :=
    (eventually_generic_iff _).mpr ⟨4 + 2 * (U * B), fun a ha =>
      ⟨fun v hv h => ha _ hv fun i => (h i).trans (Nat.le_add_right ..),
       fun v hv h => ha _ hv fun i => (h i).trans (Nat.le_add_left ..)⟩⟩
  have hs : Outside (fun a => spec a F ≠ 0) :=
    ⟨collisionSet F, fun _ => spec_ne_zero hi.ne_zero⟩
  refine ⟨D, hd, ((ha.and hs).and hsub).mono ?_⟩
  rintro a ⟨⟨⟨ha₀, ha'⟩, hspec⟩, hsub'⟩ L _ _ _ pb x hx ht hf
  by_cases h : Height.logHeight₁ (x:L) < ε
  · exact .inl (small_unit_of_logHeight hδ ht h)
  have hm : MinimalSum (fun v => algebraMap K L (F.coeff v) * (x:L) ^ line a v)
      F.coeff.support := by
    refine ⟨Finsupp.support_nonempty_iff.mpr (coeff_eq_zero.not.mpr hi.ne_zero),
      (eval₂_spec_sum _ _ _ _).symm.trans hf, ?_⟩
    intro t ht' hne hz
    apply h
    apply hsub' t (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ht'.1, ht', hne⟩) L pb x hx hf
    rw [map_sum, map_sum]
    refine (Finset.sum_congr rfl (fun v _ => ?_)).trans hz
    rw [spec_single, single_eq_C_mul_T, eval₂_C_mul_T, Units.val_zpow_eq_zpow_val]
    rfl
  have hrad : radius a ≤ D * finrank K L := by
    have hh' := hh L x a hm
    rw [← mul_div_assoc, div_le_iff₀ (by exact_mod_cast Module.finrank_pos),
      ← finrank_mul_finrank ℚ K L, Nat.cast_mul, ← mul_assoc] at hh'
    have hh'' := hh'.trans (mul_le_mul_of_nonneg_right hD.le (Nat.cast_nonneg _))
    rw [mul_right_comm (D:ℝ)] at hh''
    have hu := (mul_le_mul_of_nonneg_left (le_of_not_gt h)
      (Nat.cast_nonneg (α := ℝ) (radius a))).trans hh''
    exact_mod_cast (mul_le_mul_iff_left₀ he).mp hu
  refine .inr ⟨hC a ha₀ hspec L pb x hx ht hf ?_, hrad⟩
  intro G hs hg
  suffices F ∣ G by
    obtain ⟨Q, rfl⟩ := this
    obtain ⟨c, rfl⟩ := scalar_of_support_subset hi.ne_zero hs
    exact ⟨c, rfl⟩
  by_contra hd'
  have hF : F ∈ window K n U := window_mono (Nat.le_succ _) hb
  have hG : G ∈ window K n U := mem_window.mpr fun v hv => mem_window.mp hF v (hs hv)
  have hint : IsIntegral K (x : L) := hx.symm ▸ pb.isIntegral_gen
  have hlt := common_degree_lt (by omega) hi hd' hF hG hU hd (Nat.lt_succ_self _) ha'
    (minpoly.coeff_zero_ne_zero hint x.ne_zero) (laurent_minpoly_dvd_iff.mpr hf)
    (laurent_minpoly_dvd_iff.mpr hg)
  rw [hx, pb.natDegree_minpoly, ← pb.finrank] at hlt
  exact hlt.not_ge hrad

end Schinzel.RamHeight
