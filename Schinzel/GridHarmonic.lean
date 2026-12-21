module

public import Schinzel.Grid
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# Why the cyclic covers produce a logarithm

The harmonic-sum argument at the end of Section 4. Frequencies and
denominators are natural numbers. The approximation inequalities are
written without division, so the choice of the integer frequency on
each cover can be checked by arithmetic alone.
-/

open Finset

noncomputable section

namespace Schinzel.Grid

variable {B Q m a l q : ℕ}

/-- An approximation a/m to l/B with error at most 1/(m Q). -/
structure Approximation (B Q l a m : ℕ) : Prop where
  num_lt : a < m
  den_le : m ≤ Q
  coprime : Nat.Coprime a m
  lower : a * B * Q ≤ l * m * Q + B
  upper : l * m * Q ≤ a * B * Q + B

/-- A frequency l = b ⌊B/q⌋ + j in the range of the minor-arc estimate.
The cutoff j ≥ B/Q² is stronger than the cutoff used in the paper. -/
structure Hit (B Q l q b j : ℕ) : Prop where
  residue : b < q
  positive : 0 < j
  frequency : l = b * (B / q) + j
  low : B ≤ Q^2 * j
  high : 2 * q * j ≤ B

private theorem shrink {x y : ℕ} (hq : 0 < q) (hq' : q ≤ Q)
    (h : x * Q ≤ y * Q + B) : x * q ≤ y * q + B := by
  apply Nat.le_of_mul_le_mul_left _ (hq.trans_le hq')
  linarith only [Nat.mul_le_mul_right q h, Nat.mul_le_mul_left B hq']

/-- For a residue v strictly inside the first quarter, the corresponding
cover hits l with weight at least m/(2Bv). No divisibility of B by q
is needed. -/
theorem hit_of_residue (hB : 0 < B) (hsize : Q ^ 3 ≤ B)
    (approx : Approximation B Q l a m) (hq : 0 < q) (hq' : q ≤ Q)
    {v : ℕ} (hv : v = q * a % m) (hv₁ : 4 ≤ v) (hv₂ : 4 * v ≤ m) :
    ∃ b j, Hit B Q l q b j ∧ q * j * m ≤ 2 * B * v := by
  let b := q * a / m
  have hm : 0 < m := by omega
  have hb : b < q := (Nat.div_lt_iff_lt_mul hm).mpr
    (Nat.mul_lt_mul_of_pos_left approx.num_lt hq)
  have hres : m * b + v = q * a := by rw [hv]; exact Nat.div_add_mod _ _
  have hsize' : q ^ 2 * m ≤ B := by
    refine le_trans ?_ hsize
    rw [pow_succ]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hq' 2) approx.den_le
  have hrem : m * b * (B % q) ≤ B := by
    refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left m hb.le) (Nat.mod_lt B hq).le) ?_
    simpa only [sq, mul_assoc, mul_comm, mul_left_comm] using hsize'
  have hleft : q * (b * (B / q)) * m + 3 * B ≤ q * l * m := by
    linarith only [shrink hq hq' approx.lower, congrArg (· * B) hres,
      Nat.mul_le_mul_left (m * b) (Nat.mul_div_le B q), Nat.mul_le_mul_right B hv₁]
  have hright : q * l * m ≤ q * (b * (B / q)) * m + (v + 2) * B := by
    linarith only [shrink hq hq' approx.upper, congrArg (· * B) hres,
      congrArg (m * b * ·) (Nat.div_add_mod B q), hrem]
  have hlt : b * (B / q) < l := by
    by_contra! he
    linarith only [Nat.mul_le_mul_right m (Nat.mul_le_mul_left q he), hleft, hB]
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hlt.le
  have hj' : 0 < j := by omega
  have lo : 3 * B ≤ q * j * m := by rw [hj] at hleft; linarith only [hleft]
  have hi : q * j * m ≤ (v + 2) * B := by rw [hj] at hright; linarith only [hright]
  refine ⟨b, j, ⟨hb, hj', hj, ?_, ?_⟩, ?_⟩
  · linarith only [lo, Nat.mul_le_mul_right j (Nat.mul_le_mul hq' approx.den_le)]
  · apply Nat.le_of_mul_le_mul_left _ hm
    have h : 2 * (v + 2) ≤ m := by omega
    linarith only [hi, Nat.mul_le_mul_right B h]
  · linarith only [hi, Nat.mul_le_mul_right B (show v + 2 ≤ 2 * v by omega)]

/-- The harmonic weight of the usable residues of a denominator m. -/
def band (m : ℕ) : ℝ :=
  ∑ v ∈ Ico 4 (m / 4 + 1), (1 : ℝ) / v

theorem band_nonneg (m : ℕ) : 0 ≤ band m := by
  exact sum_nonneg fun _ _ ↦ by positivity

/-- A finite harmonic estimate, by telescoping first differences of log. -/
theorem log_le_band (hm : 0 < m) :
    Real.log m - 2 * Real.log 4 ≤ band m := by
  have h₀ : 0 < (m : ℝ) := by positivity
  by_cases h : 4 ≤ m / 4 + 1
  · have h₁ : (m : ℝ) ≤ 4 * ((m / 4 + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show m ≤ 4 * (m / 4 + 1) by omega)
    have hlog := Real.log_le_log h₀ h₁
    rw [Real.log_mul (by norm_num) (by positivity)] at hlog
    calc
      _ ≤ Real.log (↑(m / 4 + 1 : ℕ)) - Real.log (↑(4 : ℕ)) := by
        push_cast at *
        linarith
      _ = ∑ i ∈ Ico 4 (m / 4 + 1), (Real.log (↑(i + 1 : ℕ)) - Real.log i) :=
        (sum_Ico_sub (fun k : ℕ ↦ Real.log k) h).symm
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        have hi' : 0 < i := by rw [mem_Ico] at hi; omega
        rw [← Real.log_div (by positivity) (by positivity)]
        refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
        push_cast
        field_simp
        linarith
  · have h₁ : (m : ℝ) ≤ 4 * 4 := by exact_mod_cast (show m ≤ 4 * 4 by omega)
    have hlog := Real.log_le_log h₀ h₁
    rw [Real.log_mul (by norm_num) (by norm_num)] at hlog
    linarith [band_nonneg m]

/-- We allow more than one pair (b,j) to give the same l. Only one
such pair at a time is needed for this lower bound. -/
structure Charges (B Q l : ℕ) (w : ℕ → ℝ) : Prop where
  nonneg : ∀ q, 0 ≤ w q
  at_hit : ∀ q, 0 < q → q ≤ Q → ∀ b j, Hit B Q l q b j →
    1 / ((q : ℝ) * j) ≤ w q

private theorem permute_block (hm : 0 < m) (ha : Nat.Coprime a m)
    (c : ℕ) (f : ℕ → ℝ) :
    ∑ v ∈ range m, f v = ∑ x ∈ range m, f ((c + x + 1) * a % m) := by
  let g x := (c + x + 1) * a % m
  have hinj : Set.InjOn g ↑(range m) := by
    intro i hi j hj hij
    have h : c + i + 1 ≡ c + j + 1 [MOD m] :=
      Nat.ModEq.cancel_right_of_coprime ha.symm hij
    exact (Nat.ModEq.add_left_cancel' c (Nat.ModEq.add_right_cancel' 1 h)).eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)
  have heq : (range m).image g = range m := by
    apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨i, _, rfl⟩ := mem_image.mp hv
      exact mem_range.mpr (Nat.mod_lt _ hm)
    · exact (card_image_of_injOn hinj).ge
  exact (congrArg (fun s ↦ ∑ v ∈ s, f v) heq.symm).trans (sum_image hinj)

/-- One complete block of consecutive denominators. -/
theorem block_lower_bound (hB : 0 < B) (hsize : Q ^ 3 ≤ B)
    (approx : Approximation B Q l a m)
    {w : ℕ → ℝ} (hw : Charges B Q l w) {c : ℕ} (hc : c + m ≤ Q) :
    m / (2 * (B : ℝ)) * band m ≤ ∑ x ∈ range m, w (c + x + 1) := by
  let f (v : ℕ) := if v ∈ Ico 4 (m / 4 + 1) then (1 : ℝ) / v else 0
  have hm : 0 < m := Nat.zero_lt_of_lt approx.num_lt
  have hband : band m = ∑ v ∈ range m, f v := by
    unfold f
    rw [← sum_filter]
    have hf : (range m).filter (· ∈ Ico 4 (m / 4 + 1)) = Ico 4 (m / 4 + 1) := by
      ext v
      simp only [mem_filter, mem_range, mem_Ico]
      omega
    rw [hf]
    rfl
  rw [hband, permute_block hm approx.coprime c, mul_sum]
  apply sum_le_sum
  intro x hx
  have hx' := mem_range.mp hx
  let q := c + x + 1
  have hq : 0 < q := by unfold q; omega
  have hq' : q ≤ Q := by unfold q; omega
  let v := q * a % m
  change (m : ℝ) / (2 * B) * f v ≤ w q
  unfold f
  split_ifs with hv
  · rw [mem_Ico] at hv
    obtain ⟨b, j, hj, hweight⟩ := hit_of_residue hB hsize approx hq hq'
      (v := v) rfl hv.1 (by omega)
    refine le_trans ?_ (hw.at_hit q hq hq' b j hj)
    have hv' : 0 < v := by omega
    have hj' := hj.positive
    have h : (q : ℝ) * j * m ≤ 2 * B * v := by exact_mod_cast hweight
    field_simp
    linarith
  · rw [mul_zero]
    exact hw.nonneg q

private theorem sum_blocks (w : ℕ → ℝ) {b : ℝ} (hw : ∀ q, 0 ≤ w q)
    (hb : ∀ c, c + m ≤ Q → b ≤ ∑ x ∈ range m, w (c + x + 1)) :
    ((Q / m : ℕ) : ℝ) * b ≤ ∑ x ∈ range Q, w (x + 1) := by
  have h (t : ℕ) (ht : t * m ≤ Q) :
      (t : ℝ) * b ≤ ∑ x ∈ range (t * m), w (x + 1) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.succ_mul] at ht ⊢
      rw [Nat.cast_succ, add_mul, one_mul, sum_range_add]
      exact add_le_add (ih (by omega)) (hb (t * m) ht)
  have hle := Nat.div_mul_le_self Q m
  exact (h _ hle).trans
    (sum_le_sum_of_subset_of_nonneg (range_mono hle) fun i _ _ ↦ hw (i+1))

/-- Sum the complete blocks and discard the nonnegative remainder. -/
theorem harmonic_bound (hB : 0 < B) (hsize : Q ^ 3 ≤ B)
    (approx : Approximation B Q l a m) {w : ℕ → ℝ} (hw : Charges B Q l w) :
    (Q : ℝ) / (4 * B) * (Real.log m - 2 * Real.log 4) ≤
      ∑ x ∈ range Q, w (x + 1) := by
  have hm : 0 < m := Nat.zero_lt_of_lt approx.num_lt
  have ht : Q ≤ 2 * (Q / m) * m := by
    have hdiv : 1 ≤ Q / m := (Nat.le_div_iff_mul_le hm).mpr (by simpa using approx.den_le)
    have hh := Nat.mul_le_mul_left m hdiv
    have hu := Nat.mod_lt Q hm
    linarith only [Nat.div_add_mod Q m, hu, hh]
  refine le_trans ?_ (sum_blocks w hw.nonneg
    (fun c hc ↦ block_lower_bound hB hsize approx hw hc))
  calc
    _ ≤ (Q : ℝ) / (4 * B) * band m :=
      mul_le_mul_of_nonneg_left (log_le_band hm) (by positivity)
    _ ≤ (↑(Q / m : ℕ) : ℝ) * (m / (2 * (B : ℝ))) * band m := by
      refine mul_le_mul_of_nonneg_right ?_ (band_nonneg m)
      have ht' : (Q : ℝ) ≤ 2 * (↑(Q / m : ℕ) : ℝ) * m := by exact_mod_cast ht
      field_simp
      linarith
    _ = _ := mul_assoc _ _ _

/-- The exceptional frequencies with a small denominator. Equivalently,
an m with m⁴ ≤ Q gives distance from ml/B to the integers at most 1/Q. -/
def SmallDen (B Q l : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ m ^ 4 ≤ Q ∧ ∃ a : ℕ,
    a * B * Q ≤ l * m * Q + B ∧ l * m * Q ≤ a * B * Q + B

/-- Outside the exceptional set, Dirichlet approximation gives a reduced
fraction in [0,1) of denominator greater than the fourth root of Q. -/
theorem large_denominator (hB : 0 < B) (hQ : 0 < Q)
    (hl : l < B) (h : ¬ SmallDen B Q l) :
    ∃ a m, Approximation B Q l a m ∧ Q < m ^ 4 := by
  have h₁ : B < l * Q := by
    by_contra! hle
    exact h ⟨1, by decide, by simpa using (show 1 ≤ Q by omega), 0, by simp, by simpa using hle⟩
  have h₂ : l * Q + B < B * Q := by
    by_contra! hle
    exact h ⟨1, by decide, by simpa using (show 1 ≤ Q by omega), 1, by simpa using hle,
      by simpa using (Nat.mul_le_mul_right Q hl.le).trans (Nat.le_add_right _ B)⟩
  obtain ⟨r, hr, hd⟩ := Real.exists_rat_abs_sub_le_and_den_le ((l : ℝ) / B) hQ
  have hm := r.den_pos
  rw [Rat.cast_def] at hr
  have heq : |(l : ℝ) * r.den - r.num * B| =
      |(l : ℝ) / B - r.num / (r.den : ℝ)| * (B * (r.den : ℝ)) := by
    rw [← abs_of_pos (show (0 : ℝ) < B * (r.den : ℝ) by positivity), ← abs_mul]
    congr 1
    field_simp
  have herr : |(l : ℝ) * r.den * Q - r.num * B * Q| ≤ B := by
    rw [← sub_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ Q by positivity), heq]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr (by positivity))
      (by positivity)).trans ?_
    field_simp
    linarith
  obtain ⟨hlow, hhigh⟩ := abs_le.mp herr
  have hlow' : r.num * (B : ℤ) * Q ≤ (l : ℤ) * r.den * Q + B := by
    exact_mod_cast (show (r.num : ℝ) * B * Q ≤ (l : ℝ) * r.den * Q + B by linarith)
  have hhigh' : (l : ℤ) * r.den * Q ≤ r.num * (B : ℤ) * Q + B := by
    exact_mod_cast (show (l : ℝ) * r.den * Q ≤ (r.num : ℝ) * B * Q + B by linarith)
  have hpos : 0 ≤ r.num := by
    by_contra! hneg
    have h₃ : (B : ℤ) < (l : ℤ) * Q := by exact_mod_cast h₁
    have h₄ : (B : ℤ) ≤ B * (r.den : ℤ) := by
      exact_mod_cast (Nat.le_mul_of_pos_right B hm)
    linarith only [hhigh', h₄,
      mul_lt_mul_of_pos_right h₃ (show (0 : ℤ) < r.den by positivity),
      mul_nonpos_of_nonpos_of_nonneg hneg.le (show (0 : ℤ) ≤ B * (Q : ℤ) by positivity)]
  have he : (r.num.natAbs : ℤ) = r.num := by omega
  have hlt : r.num.natAbs < r.den := by
    by_contra! hle
    have hu : (r.den : ℤ) ≤ r.num := by omega
    have h₃ : (l : ℤ) * Q + B < (B : ℤ) * Q := by exact_mod_cast h₂
    have h₄ : (B : ℤ) ≤ B * (r.den : ℤ) := by
      exact_mod_cast (Nat.le_mul_of_pos_right B hm)
    linarith only [hlow', h₄,
      mul_lt_mul_of_pos_right h₃ (show (0 : ℤ) < r.den by positivity),
      mul_le_mul_of_nonneg_right hu (show (0 : ℤ) ≤ B * (Q : ℤ) by positivity)]
  rw [← he] at hlow' hhigh'
  have ha : Approximation B Q l r.num.natAbs r.den :=
    ⟨hlt, hd, r.reduced, by exact_mod_cast hlow', by exact_mod_cast hhigh'⟩
  refine ⟨_, _, ha, ?_⟩
  by_contra! hsmall
  exact h ⟨r.den, hm, hsmall, _, ha.lower, ha.upper⟩

/-- A common lower bound for the total weight of every nonexceptional
frequency. The coefficient of log Q is explicit. -/
def gain (B Q : ℕ) : ℝ :=
  (Q : ℝ) / (16 * B) * (Real.log Q - 8 * Real.log 4)

theorem gain_le (hB : 0 < B) (hQ : 0 < Q) (hsize : Q ^ 3 ≤ B)
    (hl : l < B) (h : ¬ SmallDen B Q l) {w : ℕ → ℝ} (hw : Charges B Q l w) :
    gain B Q ≤ ∑ x ∈ range Q, w (x + 1) := by
  obtain ⟨a, m, ha, hm⟩ := large_denominator hB hQ hl h
  have hlog := Real.log_le_log (show (0 : ℝ) < Q by positivity)
    (show (Q : ℝ) ≤ (m : ℝ) ^ 4 by exact_mod_cast hm.le)
  rw [Real.log_pow] at hlog
  norm_num at hlog
  refine le_trans ?_ (harmonic_bound hB hsize ha hw)
  unfold gain
  calc
    _ ≤ (Q : ℝ) / (16 * B) * (4 * Real.log m - 8 * Real.log 4) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

end Schinzel.Grid
