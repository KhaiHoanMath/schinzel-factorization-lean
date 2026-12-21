module

public import Schinzel.CoverRootHeight
public import Schinzel.FibreMahlerMean
public import Schinzel.InfiniteDeterminant

@[expose] public section

/-!
# The local cost of all the roots of a matrix pencil

At infinity evaluate the pencil on the unit circle and apply Hadamard's
inequality before taking the mean. At a finite place use the multiplicative
Gauss norm. Both arguments count roots with multiplicity, including any
proper submultiset. A single leading coefficient pays for the whole list.
-/

noncomputable section
namespace Schinzel

open Polynomial NumberField Real

variable {K ι α : Type*} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι] [Fintype α]

omit [NumberField K] in
private theorem root_list_log_bound (v : AbsoluteValue K ℝ) (g : K[X] →* ℝ)
    (hle : ∀ q, v q.leadingCoeff ≤ g q)
    (hx : ∀ x, g (X - C x) = max 1 (v x))
    (t : α → K) {p : K[X]} (hp : p ≠ 0)
    (hd : (∏ i, (X - C (t i))) ∣ p) :
    log (v p.leadingCoeff) + ∑ i, posLog (v (t i)) ≤ log (g p) := by
  let q := ∏ i, (X - C (t i))
  have hq : q.Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hq' : g q = ∏ i, max 1 (v (t i)) := by
    simp only [q, map_prod, hx]
  have ht : ∀ i : α, 0 < max 1 (v (t i)) := fun i ↦
    zero_lt_one.trans_le (le_max_left _ _)
  have hprod := Finset.prod_pos (s := Finset.univ) fun i _ ↦ ht i
  have hpos := v.pos (leadingCoeff_ne_zero.mpr hp)
  have h : v p.leadingCoeff * (∏ i, max 1 (v (t i))) ≤ g p := by
    obtain ⟨r, hr⟩ := hd
    change p = q * r at hr
    rw [hr, leadingCoeff_mul, hq.leadingCoeff, one_mul, map_mul, hq', mul_comm]
    exact mul_le_mul_of_nonneg_left (hle r) hprod.le
  have hlog := log_le_log (mul_pos hpos hprod) h
  rw [log_mul hpos.ne' hprod.ne', log_prod (fun i _ ↦ (ht i).ne')] at hlog
  simpa only [posLog_eq_log_max_one (v.nonneg _)] using hlog

theorem pencil_gauss_le (P : Matrix ι ι K[X]) (v : FinitePlace K) {b : ℝ}
    (h : ∀ i j k, v ((P i j).coeff k) ≤ b) :
    gauss v P.det ≤ b ^ Fintype.card ι := by
  let g : K[X] →* ℝ := {
    toFun := gauss v
    map_one' := gauss_one v
    map_mul' := gauss_mul v }
  have hna : IsNonarchimedean (gauss v) := isNonarchimedean_gaussNorm v.val v.add_le zero_le_one
  have hsgn (σ : Equiv.Perm ι) : g (↑(↑(Equiv.Perm.sign σ) : ℤ)) = 1 := by
    rw [← map_intCast (C : K →+* K[X])]
    change gauss v (C _) = 1
    rw [gauss_C]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ|hσ <;>
      simp [hσ, FinitePlace.coe_apply]
  rw [Matrix.det_apply']
  refine (hna.apply_sum_le_sup Finset.univ_nonempty).trans (Finset.sup'_le _ _ ?_)
  intro σ _
  change g _ ≤ _
  rw [map_mul, hsgn, one_mul, map_prod]
  have he : b ^ Fintype.card ι = ∏ _ : ι, b := by simp
  rw [he]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ gauss_nonneg v _)
    (fun i _ ↦ gauss_le_of_forall v _ (h _ _))

theorem pencil_finite_log_bound (P : Matrix ι ι K[X]) (t : α → K) (v : FinitePlace K)
    {b : ℝ} (h : ∀ i j k, v ((P i j).coeff k) ≤ b)
    (hp : P.det ≠ 0) (hd : (∏ i, (X - C (t i))) ∣ P.det) :
    log (v P.det.leadingCoeff) + ∑ i, posLog (v (t i)) ≤ (Fintype.card ι : ℝ) * log b := by
  let g : K[X] →* ℝ := {
    toFun := gauss v
    map_one' := gauss_one v
    map_mul' := gauss_mul v }
  refine (root_list_log_bound v.val g (le_gauss_leadingCoeff v)
    (gaussNorm_X_sub_C v.val) t hp hd).trans ?_
  rw [← log_pow]
  exact log_le_log (gauss_pos v hp) (pencil_gauss_le P v h)

omit [NumberField K] in
private theorem pencil_unit_circle_bound (P : Matrix ι ι K[X]) (w : InfinitePlace K)
    {a : ℝ} (ha : 1 ≤ a) (hdeg : ∀ i j, (P i j).natDegree ≤ 1)
    (h : ∀ i j k, w ((P i j).coeff k) ≤ a)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(P.det.map w.embedding).eval z‖ ≤
      (((Fintype.card ι : ℝ) + 1) * (2*a)) ^ Fintype.card ι := by
  have ha' : 0 < a := zero_lt_one.trans_le ha
  let f := eval₂RingHom w.embedding z
  have he (i j : ι) : ‖f (P i j)‖ ≤ 2*a := by
    change ‖eval₂ _ _ _‖ ≤ _
    rw [eval₂_eq_sum_range' _ (show (P i j).natDegree < 2 from Nat.lt_succ_of_le (hdeg i j))]
    refine (norm_sum_le _ _).trans ?_
    have hh (k : ℕ) (_ : k ∈ Finset.range 2) :
        ‖w.embedding ((P i j).coeff k) * z^k‖ ≤ a := by
      rw [norm_mul, norm_pow, hz, one_pow, mul_one, InfinitePlace.norm_embedding_eq]
      exact h i j k
    simpa using Finset.sum_le_sum hh
  rw [eval_map]
  change ‖f P.det‖ ≤ _
  rw [RingHom.map_det]
  refine (infinite_det_bound (f.mapMatrix P) (by positivity : 0 < 2*a) he).trans ?_
  apply pow_le_pow_left₀ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [sqrt_le_iff]
  exact ⟨by positivity, by nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]⟩

omit [NumberField K] in
theorem pencil_infinite_log_bound (P : Matrix ι ι K[X]) (t : α → K) (w : InfinitePlace K)
    {a : ℝ} (ha : 1 ≤ a) (hdeg : ∀ i j, (P i j).natDegree ≤ 1)
    (h : ∀ i j k, w ((P i j).coeff k) ≤ a)
    (hp : P.det ≠ 0) (hd : (∏ i, (X - C (t i))) ∣ P.det) :
    log (w P.det.leadingCoeff) + ∑ i, posLog (w (t i)) ≤
      (Fintype.card ι : ℝ) * (log ((Fintype.card ι : ℝ)+1) + log 2 + log a) := by
  let g : K[X] →* ℝ := {
    toFun := fun q ↦ (q.map w.embedding).mahlerMeasure
    map_one' := by simp
    map_mul' := fun p q ↦ by rw [Polynomial.map_mul, mahlerMeasure_mul] }
  have hle (q : K[X]) : w q.leadingCoeff ≤ g q := by
    have hh := leadingCoeff_le_mahlerMeasure (q.map w.embedding)
    rw [leadingCoeff_map_of_injective w.embedding.injective, InfinitePlace.norm_embedding_eq] at hh
    exact hh
  have hx (x : K) : g (X - C x) = max 1 (w x) := by
    change ((X - C x).map w.embedding).mahlerMeasure = _
    rw [Polynomial.map_sub, map_X, map_C, mahlerMeasure_X_sub_C, InfinitePlace.norm_embedding_eq]
  refine (root_list_log_bound w.val g hle hx t hp hd).trans ?_
  change log (P.det.map w.embedding).mahlerMeasure ≤ _
  rw [← logMahlerMeasure_eq_log_MahlerMeasure, logMahlerMeasure_def]
  apply circleAverage_mono_on_of_le_circle (circleIntegrable_log_polynomial _ _)
  intro z hz
  have hz' : ‖z‖ = 1 := by simpa [Metric.mem_sphere] using hz
  have ha' : 0 < a := zero_lt_one.trans_le ha
  by_cases he : (P.det.map w.embedding).eval z = 0
  · rw [he, norm_zero, log_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg
      (add_nonneg (log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _)))
        (log_nonneg (by norm_num))) (log_nonneg ha))
  refine (log_le_log (norm_pos_iff.mpr he) (pencil_unit_circle_bound P w ha hdeg h hz')).trans_eq ?_
  rw [log_pow, log_mul (by positivity) (by positivity), log_mul (by norm_num) ha'.ne', add_assoc]

end Schinzel
