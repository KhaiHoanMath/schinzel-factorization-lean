module

public import Schinzel.GridHarmonic

@[expose] public section

/-!
# From cover estimates to the degree of a factor

We use exactly the frequencies b ⌊B/q⌋ + j, with counting multiplicity.
The lower endpoint j ≥ B/Q² suffices and is stronger than the lower
endpoint of the estimate from the covers. The exceptional frequencies
have a near return at some denominator t with t⁴ ≤ Q.
-/

noncomputable section

open Finset Filter Asymptotics

namespace Schinzel.Grid

variable {B n Q : ℕ} [NeZero B]

/-- Positive frequencies retained from the q-th cover. -/
def window (B Q q : ℕ) : Finset ℕ :=
  (Icc 1 B).filter fun j ↦ B ≤ Q^2 * j ∧ 2 * q * j ≤ B

/-- Summing over b and j, count the weight at a single residue in Z/BZ. -/
def weight (Q q : ℕ) (l : ZMod B) : ℝ :=
  ∑ b ∈ range q, ∑ j ∈ window B Q q,
    if l = ((b * (B / q) + j : ℕ) : ZMod B) then (1 : ℝ) / (q * (j : ℝ)) else 0

omit [NeZero B] in
theorem weight_nonneg (Q q : ℕ) (l : ZMod B) : 0 ≤ weight Q q l := by
  apply sum_nonneg
  intro b _
  apply sum_nonneg
  intro j _
  split <;> positivity

theorem weight_charges (Q : ℕ) (l : ZMod B) :
    Charges B Q l.val (fun q ↦ weight Q q l) where
  nonneg q := weight_nonneg Q q l
  at_hit q hq _ b j hj := by
    have hj' : j ≤ B :=
      (Nat.le_mul_of_pos_left _ (show 0 < 2 * q by omega)).trans hj.high
    have hjw : j ∈ window B Q q := mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hj.positive, hj'⟩, hj.low, hj.high⟩
    unfold weight
    refine le_trans ?_ (single_le_sum ?_ (mem_range.mpr hj.residue))
    · refine le_trans ?_ (single_le_sum ?_ hjw)
      · rw [← hj.frequency, ZMod.natCast_zmod_val, ite_eq_left rfl]
      · intro j' _
        split <;> positivity
    · intro b' _
      apply sum_nonneg
      intro j' _
      split <;> positivity

/-- Squared Fourier mass at a fixed frequency, summed over all labels. -/
def power (I : Fin n → Finset (ZMod B)) (l : ZMod B) : ℝ :=
  ∑ i, ‖coeff (I i) l‖ ^ 2

theorem power_nonneg (I : Fin n → Finset (ZMod B)) (l : ZMod B) : 0 ≤ power I l :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The left side of the weighted estimate on the indicated subrange. -/
def minor (I : Fin n → Finset (ZMod B)) (Q q : ℕ) : ℝ :=
  ∑ b ∈ range q, ∑ j ∈ window B Q q,
    power I ((b * (B / q) + j : ℕ) : ZMod B) / (q * (j : ℝ))

/-- Each pair (b,j) contributes to exactly one frequency. -/
theorem sum_weight_mul_power (I : Fin n → Finset (ZMod B)) (Q q : ℕ) :
    ∑ l : ZMod B, weight Q q l * power I l = minor I Q q := by
  unfold weight minor
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp [ite_mul, div_eq_mul_inv, mul_comm]

open scoped Classical in
/-- Exceptional mass excludes the zero frequency. -/
def exceptional (I : Fin n → Finset (ZMod B)) (Q : ℕ) : ℝ :=
  ∑ l ∈ univ.erase (0 : ZMod B), if SmallDen B Q l.val then power I l else 0

/-- The harmonic amplification step, before a uniform estimate for the
individual covers is inserted. -/
theorem harmonic_gain (I : Fin n → Finset (ZMod B))
    (hQ : 0 < Q) (hsize : Q ^ 3 ≤ B) :
    gain B Q * (energy I - exceptional I Q) ≤
      ∑ x ∈ range Q, minor I Q (x + 1) := by
  classical
  have hp : ∀ l : ZMod B, 0 ≤ ∑ x ∈ range Q, weight Q (x + 1) l * power I l :=
    fun l ↦ sum_nonneg fun x _ ↦ mul_nonneg (weight_nonneg Q (x+1) l) (power_nonneg I l)
  have he : energy I = ∑ l ∈ univ.erase (0 : ZMod B), power I l := sum_comm
  rw [he, exceptional, ← sum_sub_distrib, mul_sum]
  calc
    _ ≤ ∑ l ∈ univ.erase (0 : ZMod B), ∑ x ∈ range Q, weight Q (x + 1) l * power I l := by
      apply sum_le_sum
      intro l _
      split_ifs with h
      · rw [sub_self, mul_zero]
        exact hp l
      · rw [sub_zero, ← sum_mul]
        exact mul_le_mul_of_nonneg_right (gain_le (NeZero.pos B) hQ hsize l.val_lt h
          (weight_charges Q l)) (power_nonneg I l)
    _ ≤ ∑ l : ZMod B, ∑ x ∈ range Q, weight Q (x + 1) l * power I l :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun l _ _ ↦ hp l
    _ = _ := by rw [sum_comm]; simp_rw [sum_weight_mul_power]

/-- An explicit bound for the nonzero Fourier energy. The only analytic
inputs here are the exceptional mass and a bound on each weighted sum. -/
theorem energy_le_of_covers (I : Fin n → Finset (ZMod B))
    (hQ : 0 < Q) (hsize : Q ^ 3 ≤ B) (hlog : 8 * Real.log 4 < Real.log Q)
    {Δ : ℝ} (hminor : ∀ q, 0 < q → q ≤ Q → minor I Q q ≤ Δ) :
    energy I ≤ exceptional I Q + 16 * B * Δ / (Real.log Q - 8 * Real.log 4) := by
  have h := harmonic_gain I hQ hsize
  have hu : gain B Q * (energy I - exceptional I Q) ≤ Q * Δ := by
    refine h.trans ?_
    calc
      _ ≤ ∑ _x ∈ range Q, Δ := sum_le_sum fun x hx ↦
        hminor (x + 1) (Nat.succ_pos x) (mem_range.mp hx)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  have hb : 0 < (B : ℝ) := by exact_mod_cast NeZero.pos B
  have hg : 0 < gain B Q := by
    unfold gain
    exact mul_pos (by positivity) (sub_pos.mpr hlog)
  rw [← sub_le_iff_le_add', ← mul_le_mul_iff_right₀ hg]
  refine hu.trans (le_of_eq ?_)
  have hgap := sub_pos.mpr hlog
  unfold gain
  field_simp

/-- The small denominators themselves, with no repetitions. -/
def smallOrders (Q : ℕ) : Finset ℕ :=
  (Icc 1 Q).filter fun t ↦ t^4 ≤ Q

theorem mem_smallOrders {t : ℕ} : t ∈ smallOrders Q ↔ 0 < t ∧ t^4 ≤ Q := by
  simp only [smallOrders, mem_filter, mem_Icc]
  constructor
  · exact fun h ↦ ⟨h.1.1, h.2⟩
  · rintro ⟨ht, ht'⟩
    have hlt : t ≤ t^4 := Nat.le_self_pow (by decide) _
    exact ⟨⟨ht, hlt.trans ht'⟩, ht'⟩

theorem smallOrders_card (Q : ℕ) : (smallOrders Q).card ^ 4 ≤ Q := by
  by_cases h : (smallOrders Q).Nonempty
  · let m := (smallOrders Q).max' h
    have hm := mem_smallOrders.mp (max'_mem _ h)
    have hs : smallOrders Q ⊆ Icc 1 m := by
      intro x hx
      exact mem_Icc.mpr ⟨(mem_smallOrders.mp hx).1, le_max' _ x hx⟩
    have hc : (smallOrders Q).card ≤ m := by
      simpa using card_le_card hs
    exact (Nat.pow_le_pow_left hc 4).trans hm.2
  · simp [not_nonempty_iff_eq_empty.mp h]

theorem smallOrders_log (hQ : 0 < Q) :
    ((smallOrders Q).card : ℝ) * Real.log Q ≤ 2 * Q := by
  have hQ' : 0 < (Q : ℝ) := by positivity
  have ht : ((smallOrders Q).card : ℝ) ≤ Real.sqrt Q := by
    apply Real.le_sqrt_of_sq_le
    have h : (smallOrders Q).card ^ 2 ≤ (smallOrders Q).card ^ 4 := by
      exact (Nat.le_self_pow (show 2 ≠ 0 by decide) ((smallOrders Q).card ^ 2)).trans
        (le_of_eq (by ring))
    exact_mod_cast h.trans (smallOrders_card Q)
  have hl : Real.log Q ≤ 2 * Real.sqrt Q := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hQ')
    rw [Real.log_sqrt hQ'.le] at h
    linarith
  calc
    _ ≤ ((smallOrders Q).card : ℝ) * (2 * Real.sqrt Q) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ ≤ Real.sqrt Q * (2 * Real.sqrt Q) := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = _ := by rw [← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc, ← sq, Real.sq_sqrt hQ'.le]

open scoped Classical in
/-- Mass in the small-denominator estimate for the individual denominator t. -/
def nearMass (I : Fin n → Finset (ZMod B)) (Q t : ℕ) : ℝ :=
  ∑ l ∈ univ.erase (0 : ZMod B),
    if ∃ a : ℕ, a * B * Q ≤ l.val * t * Q + B ∧ l.val * t * Q ≤ a * B * Q + B
    then power I l else 0

theorem exceptional_le_sum (I : Fin n → Finset (ZMod B)) (Q : ℕ) :
    exceptional I Q ≤ ∑ t ∈ smallOrders Q, nearMass I Q t := by
  classical
  unfold exceptional nearMass
  rw [sum_comm]
  apply sum_le_sum
  intro l _
  have hp := power_nonneg I l
  split_ifs with h
  · obtain ⟨t, ht, ht', hh⟩ := h
    refine le_trans ?_ (single_le_sum ?_ (mem_smallOrders.mpr ⟨ht, ht'⟩))
    · rw [ite_eq_left hh]
    · intro i _
      split <;> positivity
  · apply sum_nonneg
    intro i _
    split <;> positivity

/-- Three finite estimates required from the geometry of the covers.
Constants in those estimates can be absorbed into E and Δ. -/
structure CoverEstimates (I : Fin n → Finset (ZMod B)) (Q : ℕ) (d E Δ : ℝ) : Prop where
  delta_nonneg : 0 ≤ Δ
  counts : discrepancy I d ≤ E
  major : ∀ t ∈ smallOrders Q, nearMass I Q t ≤ B * E + B * Δ / Q
  minor_bound : ∀ q, 0 < q → q ≤ Q → minor I Q q ≤ Δ

/-- A quantitative bound obtained by summing both ranges of denominators. -/
theorem CoverEstimates.energy_bound {I : Fin n → Finset (ZMod B)} {d E Δ : ℝ}
    (h : CoverEstimates I Q d E Δ) (hQ : 0 < Q) (hsize : Q ^ 3 ≤ B)
    (hlog : 16 * Real.log 4 ≤ Real.log Q) :
    energy I ≤ B * ((smallOrders Q).card * E + 34 * Δ / Real.log Q) := by
  have hd := h.delta_nonneg
  have h₄ : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have h₁ : 0 < Real.log Q := by linarith
  have h₂ : 0 < Real.log Q - 8 * Real.log 4 := by linarith
  have h₃ : 8 * Real.log 4 < Real.log Q := by linarith
  have hmaj : exceptional I Q ≤ (smallOrders Q).card * (B * E + B * Δ / Q) := by
    refine (exceptional_le_sum I Q).trans ?_
    have hsum := sum_le_sum h.major
    simpa only [sum_const, nsmul_eq_mul] using hsum
  have hlarge : 16 * (B : ℝ) * Δ / (Real.log Q - 8 * Real.log 4) ≤
      32 * B * Δ / Real.log Q := by
    rw [div_le_div_iff₀ h₂ h₁]
    linarith only [mul_le_mul_of_nonneg_left hlog (show 0 ≤ (B : ℝ) * Δ by positivity)]
  have hsmall : (smallOrders Q).card * ((B : ℝ) * Δ / Q) ≤ 2 * B * Δ / Real.log Q := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) h₁]
    linarith only [mul_le_mul_of_nonneg_right (smallOrders_log hQ)
      (show 0 ≤ (B : ℝ) * Δ by positivity)]
  refine (energy_le_of_covers I hQ hsize h₃ h.minor_bound).trans ?_
  rw [mul_add] at hmaj
  calc
    _ ≤ (smallOrders Q).card * ((B : ℝ) * E) + 2 * B * Δ / Real.log Q +
        32 * B * Δ / Real.log Q := add_le_add (hmaj.trans (add_le_add_right hsmall _)) hlarge
    _ = _ := by ring

variable [NeZero n]

/-- A finite degree estimate with all dependence on B,n,Q made explicit. -/
theorem CoverEstimates.degree {I : Fin n → Finset (ZMod B)} {d E Δ ε : ℝ}
    (h : CoverEstimates I Q d E Δ) (hQ : 0 < Q) (hsize : Q ^ 3 ≤ B)
    (hlog : 16 * Real.log 4 ≤ Real.log Q) (hd : 0 < d)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1/70)
    (hE : (smallOrders Q).card * E ≤ ε * d)
    (hΔ : Δ ≤ ε * (d * Real.log Q)) :
    |d - (n : ℝ) * B| ≤ 70 * ε * ((n : ℝ) * B) := by
  have hE' : 0 ≤ E := le_trans (show 0 ≤ discrepancy I d from
    sum_nonneg fun _ _ ↦ abs_nonneg _) h.counts
  have hs : (1 : ℝ) ≤ (smallOrders Q).card := by
    have hs' : (smallOrders Q).Nonempty :=
      ⟨1, mem_smallOrders.mpr ⟨by decide, by simpa using (show 1 ≤ Q by omega)⟩⟩
    exact_mod_cast card_pos.mpr hs'
  have hc : discrepancy I d ≤ (35 * ε) * d := by
    have hh := h.counts.trans ((le_mul_of_one_le_left hE' hs).trans hE)
    linarith only [hh, mul_nonneg hε hd.le]
  have hlog' : 0 < Real.log Q := by
    linarith [Real.log_pos (show (1 : ℝ) < 4 by norm_num)]
  have he : energy I ≤ 35 * ε * (d * B) := by
    refine (h.energy_bound hQ hsize hlog).trans ?_
    have hfrac : 34 * Δ / Real.log Q ≤ 34 * (ε * d) := by
      rw [div_le_iff₀ hlog']
      linarith only [hΔ]
    refine (mul_le_mul_of_nonneg_left (add_le_add hE hfrac)
      (Nat.cast_nonneg B)).trans (le_of_eq ?_)
    ring
  refine (degree_bound I hd (by positivity) (by linarith) hc he).trans (le_of_eq ?_)
  ring

/-- The degree conclusion of Theorem 4.1 from the three cover estimates.
All parameters and the row sets may vary. The loss E is allowed provided
the number of small denominators times E is little-o of the degree. -/
theorem degree_via_covers {α : Type*} {f : Filter α} (n B Q : α → ℕ)
    [∀ a, NeZero (n a)] [∀ a, NeZero (B a)]
    (I : ∀ a, Fin (n a) → Finset (ZMod (B a))) (d E Δ : α → ℝ)
    (hd : ∀ᶠ a in f, 0 < d a)
    (hQ : Tendsto Q f atTop)
    (hsize : ∀ᶠ a in f, Q a ^ 3 ≤ B a)
    (hc : ∀ᶠ a in f, CoverEstimates (I a) (Q a) (d a) (E a) (Δ a))
    (hE : (fun a ↦ (smallOrders (Q a)).card * E a) =o[f] d)
    (hΔ : Δ =o[f] (fun a ↦ d a * Real.log (Q a))) :
    d ~[f] (fun a ↦ (n a : ℝ) * B a) := by
  have ht : Tendsto (fun a ↦ Real.log (Q a)) f atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hQ)
  refine IsLittleO.of_bound fun ε hε ↦ ?_
  let δ : ℝ := min (ε / 70) (1 / 70)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [hd, hsize, hc, hQ.eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_ge_atTop (16 * Real.log 4)),
    hE.bound hδ, hΔ.bound hδ] with a ha hs he hq hlog hsmall hbig
  have hlog' : 0 < Real.log (Q a) := by
    linarith [Real.log_pos (show (1 : ℝ) < 4 by norm_num)]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha] at hsmall
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (mul_pos ha hlog')] at hbig
  rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (show (0 : ℝ) ≤ n a * (B a : ℝ) by positivity)]
  refine (he.degree hq hs hlog ha hδ.le (min_le_right _ _)
    ((le_abs_self _).trans hsmall) ((le_abs_self _).trans hbig)).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith [show δ ≤ ε / 70 from min_le_left _ _])
    (by positivity)

/-- Exclusion of the smaller factor in a putative splitting. It is enough
that the ambient degree has the upper bound nB + L with L ≤ nB/2.
The two explicit loss ratios are deliberately conservative. -/
theorem CoverEstimates.excludes_smaller_factor {I : Fin n → Finset (ZMod B)}
    {d E Δ L : ℝ} (h : CoverEstimates I Q d E Δ)
    (hQ : 0 < Q) (hsize : Q ^ 3 ≤ B) (hlog : 16 * Real.log 4 ≤ Real.log Q)
    (hd : 0 < d) (hL : 2 * L ≤ (n : ℝ) * B)
    (hE : (smallOrders Q).card * E ≤ d / 350)
    (hΔ : Δ ≤ d * Real.log Q / 350) :
    (n : ℝ) * B + L < 2 * d := by
  have hdeg := h.degree hQ hsize hlog hd
    (show 0 ≤ (1 : ℝ) / 350 by norm_num) (by norm_num) (by linarith) (by linarith)
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hb : 0 < (B : ℝ) := by exact_mod_cast NeZero.pos B
  linarith only [(abs_le.mp hdeg).1, hL, mul_pos hn hb]

end Schinzel.Grid
