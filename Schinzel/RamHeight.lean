module

public import Schinzel.CoreRegularity
public import Schinzel.PowerFlip
public import Schinzel.BinaryLoss
public import Schinzel.LogRegularity

@[expose] public section

/-!
# Heights and simplicity at a root in a number field

We pass from divisibility by the minimal polynomial to a root in a chosen
power basis. All estimates are uniform in the root and in its field. In the
degree estimate the integer parameter in the Dobrowolski bound can be
taken to be the ceiling of twice the logarithm of the radius.
-/

noncomputable section
namespace Schinzel
open LaurentPolynomial Real Module AddMonoidAlgebra
open scoped Polynomial Classical
universe v

variable {K : Type*} [Field K] {n : ℕ} {F : Laurent K n} {a : Vec n}
  {E : Type v} [Field E] [Algebra K E] {x : Eˣ}

/-- The ideal of Laurent polynomials vanishing at a nonzero algebraic element. -/
theorem laurent_minpoly_dvd_iff {P : LaurentPolynomial K} :
    Polynomial.toLaurent (minpoly K (x : E)) ∣ P ↔
      eval₂ (algebraMap K E) x P = 0 := by
  constructor
  · rintro ⟨Q, rfl⟩
    rw [map_mul, eval₂_toLaurent, ← Polynomial.aeval_def, minpoly.aeval, zero_mul]
  · intro hz
    obtain ⟨j, q, he⟩ := LaurentPolynomial.exists_T_pow P
    have hm := congrArg (eval₂ (algebraMap K E) x) he
    rw [map_mul, hz, zero_mul, eval₂_toLaurent, ← Polynomial.aeval_def] at hm
    have hd := map_dvd Polynomial.toLaurent (minpoly.dvd K (x : E) hm)
    rw [he] at hd
    exact hd.trans (associated_mul_unit_left _ _ (isUnit_T _)).dvd

theorem nonTorsion_minpoly_of_unit (K : Type*) [Field K] [Algebra K E]
    (ht : ∀ k : ℕ, 0 < k → x ^ k ≠ 1) :
    RankOne.NonTorsion (minpoly K (x : E)) := by
  intro k hk hd
  have hz := map_dvd (Polynomial.aeval (x : E)) hd
  rw [minpoly.aeval, zero_dvd_iff, map_sub, map_pow, Polynomial.aeval_X,
    map_one, sub_eq_zero] at hz
  exact ht k hk (Units.ext (by simpa using hz))

namespace RamHeight

/-- Linear independence after deleting any one of the monomials. -/
def Rigid (F : Laurent K n) (a : Vec n) (x : Eˣ) : Prop :=
  ∀ G : Laurent K n, G.coeff.support ⊆ F.coeff.support →
    eval₂ (algebraMap K E) x (spec a G) = 0 → ∃ c : K, G = F * single 0 c

theorem Rigid.minimal (h : Rigid F a x) (hf : F ≠ 0)
    (hz : eval₂ (algebraMap K E) x (spec a F) = 0) :
    MinimalSum (fun v => algebraMap K E (F.coeff v) * (x : E) ^ line a v)
      F.coeff.support := by
  rw [eval₂_spec_sum] at hz
  refine ⟨Finsupp.support_nonempty_iff.mpr ?_, hz, ?_⟩
  · intro e
    apply hf
    ext i
    rw [e, coeff_zero]
  intro t ht hne he
  apply not_dvd_proper_subsum hf ht hne
  suffices ∃ c : K, ∑ v ∈ t, single v (F.coeff v) = F * single 0 c by
    obtain ⟨c, hc⟩ := this
    exact ⟨_, hc⟩
  apply h
  · intro v hv
    apply ht.1
    by_contra hn
    apply (Finsupp.mem_support_iff.mp hv)
    rw [coeff_sum, Finsupp.finsetSum_apply]
    simp [coeff_single, Finsupp.single_apply, hn]
  · rw [map_sum, map_sum]
    refine (Finset.sum_congr rfl (fun v _ => ?_)).trans he
    rw [spec_single, single_eq_C_mul_T, eval₂_C_mul_T, Units.val_zpow_eq_zpow_val]
    rfl

theorem Rigid.euler_ne_zero [CharZero K] (h : Rigid F a x) (hf : F ≠ 0)
    (hr : FullRank F) {l : Vec n →+ ℤ} (hl : l ≠ 0) :
    eval₂ (algebraMap K E) x (spec a (euler l F)) ≠ 0 := by
  intro hz
  have hs : (euler l F).coeff.support ⊆ F.coeff.support := by
    intro v hv
    rw [Finsupp.mem_support_iff, euler_coeff] at hv
    exact Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hv)
  obtain ⟨c, he⟩ := h _ hs hz
  exact hr.not_dvd_euler hf hl ⟨_, he⟩

/-- An elementary way to remove the auxiliary integer in the degree estimate.
When d > N no height estimate is needed. -/
theorem log_cube {N d C : ℕ} (hN : 4 ≤ N) (hC : 1 ≤ C)
    (h : ∀ m : ℕ, 0 < m → d ≤ m^m → N ≤ C * d * m^3) :
    (N : ℝ) ≤ (27 * C) * d * (log N)^3 := by
  have hn : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 1 ≤ log N :=
    Real.le_log_iff_exp_le (by linarith) |>.mpr (by linarith [Real.exp_one_lt_d9])
  have hc : (1 : ℝ) ≤ C := by exact_mod_cast hC
  by_cases hd : d ≤ N
  · let m := ⌈2 * log N⌉₊
    have hlo : 2 * log N ≤ (m : ℝ) := Nat.le_ceil _
    have hm : 2 ≤ m := by exact_mod_cast (show (2:ℝ) ≤ m by linarith)
    have hup : (m : ℝ) ≤ 3 * log N :=
      by have hlt : (m : ℝ) < 2 * log N + 1 := Nat.ceil_lt_add_one (by linarith)
         linarith
    have hpow : N ≤ m^m := by
      have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
      have hlogm := Real.log_le_log (by norm_num : (0:ℝ) < 2) hm'
      have he : log N ≤ log ((m:ℝ)^m) := by
        rw [log_pow]
        nlinarith [Real.log_two_gt_d9]
      exact_mod_cast (log_le_log_iff (by linarith) (pow_pos (by linarith) _)).mp he
    calc
      _ ≤ (C : ℝ) * d * (m:ℝ)^3 := by exact_mod_cast h m (by omega) (hd.trans hpow)
      _ ≤ (C : ℝ) * d * (3 * log N)^3 := by gcongr
      _ = _ := by ring
  · have hd' : (N : ℝ) ≤ d := by exact_mod_cast le_of_not_ge hd
    calc
      _ = 1 * (N:ℝ) * 1^3 := by ring
      _ ≤ _ := by gcongr; linarith

variable [NumberField K]

/-- The height of a root scaled by the full radius, with field-independent
normalization. A common zero theorem is unnecessary once the sum is minimal. -/
theorem height_of_minimal (hr : FullRank F) :
    ∃ H : ℝ, 0 ≤ H ∧
      ∀ (L : Type v) [Field L] [NumberField L] [Algebra K L] (z : Lˣ) (a : Vec n),
        MinimalSum (fun i => algebraMap K L (F.coeff i) * (z : L) ^ line a i)
          F.coeff.support →
        (radius a : ℝ) * (Height.logHeight₁ (z:L) / finrank ℚ L) ≤ H := by
  obtain ⟨B, hb, hgap⟩ := minimal_gap_height.{v} F.coeff.support (fun i => F.coeff i)
  obtain ⟨M, _, hrad⟩ := hr.radius_bound
  refine ⟨log (B ^ M), log_nonneg (one_le_pow₀ hb), ?_⟩
  intro L _ _ _ z a hm
  let f := fun w : Vec n × Vec n => (line a w.1 - line a w.2).natAbs
  obtain ⟨⟨i, j⟩, hij, hmax⟩ := Finset.exists_max_image _ f (hm.1.product hm.1)
  obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
  have hrad' := hrad a (f (i, j)) fun u hu w hw =>
    hmax (u, w) (Finset.mem_product.mpr ⟨hu, hw⟩)
  have h := hgap L (algebraMap K L) z (line a) _ (Finset.Subset.refl _) hm i hi j hj
  have he : Height.mulHeight₁ (z:L) ^ radius a ≤ (B ^ M) ^ finrank ℚ L := by
    apply (pow_le_pow_right₀ (Height.one_le_mulHeight₁ _) hrad').trans
    rw [Nat.mul_comm, pow_mul, ← pow_mul B, Nat.mul_comm M, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h M
  have hh := log_le_log (pow_pos (lt_of_lt_of_le zero_lt_one (Height.one_le_mulHeight₁ _)) _) he
  rw [log_pow, log_pow] at hh
  rw [← mul_div_assoc, div_le_iff₀ (by exact_mod_cast Module.finrank_pos),
    Height.logHeight₁_eq_log_mulHeight₁, mul_comm (log _)]
  exact hh

/-- The four conclusions in §3.1. We keep the degree over the coefficient
field, and take the height over ℚ. -/
structure Regular (F : Laurent K n) (a : Vec n) (x : Eˣ) [NumberField E] (C : ℝ) : Prop where
  minimal : MinimalSum (fun v => algebraMap K E (F.coeff v) * (x : E) ^ line a v)
    F.coeff.support
  height : (radius a : ℝ) * (Height.logHeight₁ (x : E) / finrank ℚ E) ≤ C
  degree_lower : (radius a : ℝ) ≤ C * finrank K E * (log (radius a))^3
  degree_upper : (finrank K E : ℝ) ≤ C * radius a
  rigid : Rigid F a x
  simple : eval₂ (algebraMap K E) x (spec a (euler (line a) F)) ≠ 0

/-- It suffices to know the support relation at the one factor in question. -/
theorem regular_of_relation (hn : 2 ≤ n) (hi : Irreducible F) (hr : FullRank F) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : Vec n), NoShortRelation 4 a → spec a F ≠ 0 →
      ∀ (L : Type v) [Field L] [NumberField L] [Algebra K L] (pb : PowerBasis K L) (z : Lˣ),
      (z : L) = pb.gen → (∀ k : ℕ, 0 < k → z ^ k ≠ 1) →
      eval₂ (algebraMap K L) z (spec a F) = 0 →
      Rigid F a z → Regular F a z C := by
  obtain ⟨H, hH, hheight⟩ := height_of_minimal.{v} hr
  obtain ⟨D, hD, hdeg⟩ := degree_of_minimal hr
  let U := 2 * (n * F.coeff.support.sup radius)
  let C : ℝ := H + 27 * D + U
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro a ha hspec L _ _ _ pb z hz ht hroot hrig
  have hm := hrig.minimal hi.ne_zero hroot
  have hl : line a ≠ 0 := by
    intro he
    have ho : (fun _ : Fin n => (1 : ℤ)) ≠ 0 :=
      fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)
    exact ha _ ho (fun _ => by decide) (DFunLike.congr_fun he _)
  refine ⟨hm, (hheight L z a hm).trans (by unfold C; linarith [Nat.cast_nonneg (α := ℝ) U]),
    ?_, ?_, hrig, hrig.euler_ne_zero hi.ne_zero hr hl⟩
  all_goals
    let p := minpoly K (z : L)
    have hin : IsIntegral K (z : L) := hz.symm ▸ pb.isIntegral_gen
    have hp : p.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hin z.ne_zero
    have hd : p.toLaurent ∣ spec a F := laurent_minpoly_dvd_iff.mpr hroot
    have hdim : finrank K L = p.natDegree := by
      unfold p
      rw [hz, pb.natDegree_minpoly, pb.finrank]
    rw [hdim]
  · let _ : Fact (Irreducible p) := ⟨minpoly.irreducible hin⟩
    have hrp : Rigid F a (rootUnit p hp) := by
      intro G hG he
      exact hrig G hG (laurent_minpoly_dvd_iff.mp ((lineEvalPoly_eq_zero_iff hp).mp he))
    have hmp := hrp.minimal hi.ne_zero (lineEvalPoly_eq_zero_of_dvd hp hd)
    have hN := (ha.lt_radius hn (by decide)).le
    have hh := log_cube hN hD (hdeg a p hp (nonTorsion_minpoly_of_unit K ht) hmp)
    have hlog : 0 ≤ log (radius a) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ radius a))
    refine hh.trans ?_
    gcongr
    unfold C
    linarith [Nat.cast_nonneg (α := ℝ) U]
  · have hu : (p.natDegree : ℝ) ≤ U * (radius a : ℝ) := by
      exact_mod_cast natDegree_le_spec_width hspec hp hd
    refine hu.trans ?_
    gcongr
    unfold C
    linarith

/-- At every root of a generic specialization, provided the common-zero
theorem is available in the dimension of the given equation. -/
theorem outside_regular (hz : CommonZeros K n) (hn : 2 ≤ n) (hi : Irreducible F)
    (hr : FullRank F) :
    ∃ C : ℝ, 0 < C ∧ Outside (fun a : Vec n =>
      ∀ (L : Type v) [Field L] [NumberField L] [Algebra K L] (pb : PowerBasis K L) (z : Lˣ),
      (z : L) = pb.gen → (∀ k : ℕ, 0 < k → z ^ k ≠ 1) →
      eval₂ (algebraMap K L) z (spec a F) = 0 → Regular F a z C) := by
  have hs : Outside (fun a => spec a F ≠ 0) :=
    ⟨collisionSet F, fun _ => spec_ne_zero hi.ne_zero⟩
  have ha : Outside (fun a : Vec n => NoShortRelation 4 a) :=
    (eventually_generic_iff _).mpr ⟨4, fun _ h => h⟩
  obtain ⟨C, hc, hC⟩ := regular_of_relation.{v} hn hi hr
  refine ⟨C, hc, ((ha.and hs).and (outside_support_rigidity hz hi)).mono ?_⟩
  rintro a ⟨⟨hrel, hspec⟩, hrig⟩ L _ _ _ pb z hgen ht hroot
  apply hC a hrel hspec L pb z hgen ht hroot
  have hint : IsIntegral K (z : L) := hgen.symm ▸ pb.isIntegral_gen
  let _ : Fact (Irreducible (minpoly K (z : L))) := ⟨minpoly.irreducible hint⟩
  intro G hs he
  exact hrig _ (minpoly.coeff_zero_ne_zero hint z.ne_zero)
    (nonTorsion_minpoly_of_unit K ht) (laurent_minpoly_dvd_iff.mpr hroot)
    G hs (laurent_minpoly_dvd_iff.mpr he)

/-- Unconditional in dimensions two and three, with no bound on the radius
in terms of the shortest relation. -/
theorem outside_regular_le_three (hn : 2 ≤ n) (h₃ : n ≤ 3)
    (hi : Irreducible F) (hr : FullRank F) :
    ∃ C : ℝ, 0 < C ∧ Outside (fun a : Vec n =>
      ∀ (L : Type v) [Field L] [NumberField L] [Algebra K L] (pb : PowerBasis K L) (z : Lˣ),
      (z : L) = pb.gen → (∀ k : ℕ, 0 < k → z ^ k ≠ 1) →
      eval₂ (algebraMap K L) z (spec a F) = 0 → Regular F a z C) :=
  outside_regular (commonZeros_two_or_three K hn h₃) hn hi hr

/-- Unconditional in all dimensions up to a bound on the degree, allowing
arbitrary radii. The threshold on relations depends only on F and m. -/
theorem regular_log_degree (hn : 2 ≤ n) (hi : Irreducible F) (hr : FullRank F) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ 0 < B ∧ ∀ m : ℕ, 0 < m →
      ∀ a : Vec n, NoShortRelation (B * m^3) a →
      ∀ (L : Type v) [Field L] [NumberField L] [Algebra K L] (pb : PowerBasis K L) (z : Lˣ),
      (z : L) = pb.gen → (∀ k : ℕ, 0 < k → z ^ k ≠ 1) →
      eval₂ (algebraMap K L) z (spec a F) = 0 →
      finrank K L ≤ m^m → Regular F a z C := by
  obtain ⟨M, hM⟩ := exists_window F
  obtain ⟨B, _, hB⟩ := log_relations hn hi hr M
  obtain ⟨C, hc, hC⟩ := regular_of_relation.{v} hn hi hr
  have hs : Outside (fun a => spec a F ≠ 0) :=
    ⟨collisionSet F, fun _ => spec_ne_zero hi.ne_zero⟩
  obtain ⟨D, hD⟩ := (eventually_generic_iff _).mp hs
  refine ⟨C, B + D + 4, hc, by omega, ?_⟩
  intro m hm a ha L _ _ _ pb z hgen ht hroot hd
  have shrink (d : ℕ) (h : d ≤ B + D + 4) : NoShortRelation d a := by
    intro v hv h'
    exact ha v hv fun i => (h' i).trans
      (h.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hm)))
  apply hC a (shrink 4 (by omega)) (hD a (shrink D (by omega))) L pb z hgen ht hroot
  have hint : IsIntegral K (z : L) := hgen.symm ▸ pb.isIntegral_gen
  have hdeg : (minpoly K (z:L)).natDegree ≤ m^m := by
    rw [hgen, pb.natDegree_minpoly, ← pb.finrank]
    exact hd
  have hrel : NoShortRelation (B * m^3) a :=
    fun v hv h => ha v hv fun i => (h i).trans (Nat.mul_le_mul_right _ (by omega))
  intro G hs he
  have hG : G ∈ window K n M := mem_window.mpr fun v hv => mem_window.mp hM v (hs hv)
  obtain ⟨Q, rfl⟩ := hB m hm a hrel _ (minpoly.irreducible hint)
    (minpoly.coeff_zero_ne_zero hint z.ne_zero) (nonTorsion_minpoly_of_unit K ht)
    (laurent_minpoly_dvd_iff.mpr hroot) hdeg G hG (laurent_minpoly_dvd_iff.mpr he)
  obtain ⟨c, rfl⟩ := scalar_of_support_subset hi.ne_zero hs
  exact ⟨c, rfl⟩

end RamHeight
end Schinzel
