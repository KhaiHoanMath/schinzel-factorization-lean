module

public import Schinzel.WittCriticalValues

/-!
# The total loss at the critical values

Write `L = log N`. A family indexed by a relation of length `V` has a
point count and a total height budget controlled by `M ≤ A N / V`.
For `V ≥ L^(q+5)`, the second term of the four-chart inequality costs
at most a constant times `N/L^5`, just as the first term does. The
degree bound `d ≥ N/(A L^3)` leaves a saving of two logarithms.

The arithmetic input below is an estimate for each individual family.
The argument allows the indexing sets and all point counts to vary.
-/

@[expose] public section

namespace Schinzel.Witt.LineAtlas

open ArithmeticPlaces NumberField Real Filter Asymptotics

noncomputable section

variable {α ι σ β : Type*}

/-- The excess at the critical values of one monomial. Values equal to
one may be included, since they contribute zero. -/
def criticalExcessSum (s : Finset α) (t : Finset ι) (F : α → Type)
    [∀ r, Field (F r)] [∀ r, NumberField (F r)]
    (x : ∀ r, ι → F r) (a : ι → ℤ) : ℝ :=
  let y (r : α) := ∏ i ∈ t, x r i ^ a i
  ∑ r ∈ s, (height (y r - 1) - numeratorRadical (y r - 1))

theorem criticalExcessSum_nonneg (s : Finset α) (t : Finset ι) (F : α → Type)
    [∀ r, Field (F r)] [∀ r, NumberField (F r)]
    (x : ∀ r, ι → F r) (a : ι → ℤ)
    (hx : ∀ r ∈ s, ∀ i ∈ t, x r i ≠ 0) :
    0 ≤ criticalExcessSum s t F x a := by
  unfold criticalExcessSum
  dsimp only
  refine Finset.sum_nonneg fun r hr ↦ ?_
  let y := ∏ i ∈ t, x r i ^ a i
  have hy : y ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi ↦ zpow_ne_zero _ (hx r hr i hi)
  change 0 ≤ height (y - 1) - numeratorRadical (y - 1)
  by_cases h : y - 1 = 0
  · rw [h]
    simp [height, numeratorRadical, primeOrder]
  rw [← excess_eq_height_sub hy h]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg ((canonical hy h).nonneg i) (le_max_right _ _)

/-- A coefficient uniform in the lengths of all omitted relations. -/
def criticalLossConstant (q : ℕ) (A B C : ℝ) : ℝ :=
  B * (1 + C * (1 + 4 * (2 : ℝ)^q)) * A^2

private theorem family_loss {q : ℕ} (hq : 1 ≤ q) {A C N d V M E L : ℝ}
    (hA : 1 ≤ A) (hC : 0 ≤ C) (hN : 0 ≤ N) (hL : 2 ≤ L)
    (hd : N / (A * L^3) ≤ d) (hV : L^(q+5) ≤ V)
    (hM : M ≤ A*N/V)
    (he : E ≤ C * (V*M/L^5 + 4*M*(2*L)^q)) :
    N/V*L + E ≤ (1+C*(1+4*(2:ℝ)^q)) * A^2 * d / L^2 := by
  have ha : 0 < A := zero_lt_one.trans_le hA
  have hl : 0 < L := by linarith only [hL]
  have hl' : 1 ≤ L := by linarith only [hL]
  have hv : 0 < V := (pow_pos hl _).trans_le hV
  have hn := (div_le_iff₀ (by positivity : 0 < A*L^3)).mp hd
  have hbound : A*N/L^5 ≤ A^2*d/L^2 := by
    calc
      _ ≤ A * (d * (A * L^3)) / L^5 := by gcongr
      _ = _ := by field_simp
  have hvm : V*M/L^5 ≤ A^2*d/L^2 := by
    rw [mul_comm V]
    exact (div_le_div_of_nonneg_right ((le_div_iff₀ hv).mp hM) (by positivity)).trans hbound
  have hq' : A*N/V * L^q ≤ A^2*d/L^2 := by
    calc
      _ ≤ A*N/L^(q+5) * L^q := by gcongr
      _ = A*N/L^5 := by rw [pow_add]; field_simp
      _ ≤ _ := hbound
  have hterm : N/V*L ≤ A^2*d/L^2 := by
    have he' : N ≤ A*N := le_mul_of_one_le_left hN hA
    have hlq : L ≤ L^q := le_self_pow₀ hl' (by omega)
    exact (show N/V*L ≤ A*N/V*L^q by gcongr).trans hq'
  have hother : 4*M*(2*L)^q ≤ 4*(2:ℝ)^q * (A^2*d/L^2) := by
    rw [mul_pow, show 4*M*(2^q*L^q) = 4*(2:ℝ)^q*(M*L^q) by ring]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hM (by positivity : 0 ≤ L^q)).trans hq') (by positivity)
  refine (add_le_add hterm (he.trans
    (mul_le_mul_of_nonneg_left (add_le_add hvm hother) hC))).trans_eq ?_
  ring

/-- The sum in Section 3, with all conjugates counted in the individual
families and with the additional term `(N/V) log N` for each family. -/
theorem total_critical_loss_le {q : ℕ} (hq : 1 ≤ q) {A B C N d L : ℝ}
    (hA : 1 ≤ A) (hC : 0 ≤ C) (hN : 0 ≤ N) (hL : 2 ≤ L)
    (hd : N / (A * L^3) ≤ d) (I : Finset σ) (hI : (I.card : ℝ) ≤ B)
    (V M E : σ → ℝ)
    (h : ∀ i ∈ I, L^(q+5) ≤ V i ∧ M i ≤ A*N/V i ∧
      0 ≤ E i ∧ E i ≤ C * (V i*M i/L^5 + 4*M i*(2*L)^q)) :
    |∑ i ∈ I, (N / V i * L + E i)| ≤ criticalLossConstant q A B C * d / L^2 := by
  have ha : 0 < A := zero_lt_one.trans_le hA
  have hl : 0 < L := by linarith only [hL]
  have hd' : 0 ≤ d := (div_nonneg hN (by positivity)).trans hd
  rw [abs_of_nonneg (Finset.sum_nonneg fun i hi ↦
    add_nonneg (mul_nonneg (div_nonneg hN ((pow_pos hl _).le.trans (h i hi).1)) hl.le)
      (h i hi).2.2.1)]
  calc
    _ ≤ ∑ _i ∈ I, (1+C*(1+4*(2:ℝ)^q))*A^2*d/L^2 := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      obtain ⟨hv, hM, _, he⟩ := h i hi
      exact family_loss hq hA hC hN hL hd hv hM he
    _ ≤ B * ((1+C*(1+4*(2:ℝ)^q))*A^2*d/L^2) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hI (by positivity)
    _ = _ := by unfold criticalLossConstant; ring

/-- In a fixed rank, the number of omitted relations is bounded. Summation
preserves the two-logarithm saving, so even division by the degree alone
gives a quantity tending to zero. -/
theorem total_critical_loss_isLittleO {l : Filter β} {q : ℕ} (hq : 1 ≤ q)
    {A B C : ℝ} (hA : 1 ≤ A) (hC : 0 ≤ C)
    (N d : β → ℝ) (I : β → Finset σ) (V M E : β → σ → ℝ)
    (hN : Tendsto N l atTop)
    (h : ∀ᶠ b in l, ((I b).card : ℝ) ≤ B ∧ N b/(A*log (N b)^3) ≤ d b ∧
      ∀ i ∈ I b, log (N b)^(q+5) ≤ V b i ∧ M b i ≤ A*N b/V b i ∧
        0 ≤ E b i ∧ E b i ≤ C * (V b i*M b i/log (N b)^5 +
          4*M b i*(2*log (N b))^q)) :
    let e := fun b ↦ ∑ i ∈ I b, (N b/V b i*log (N b) + E b i)
    e =o[l] d ∧ e =o[l] (fun b ↦ d b * log (log (N b))) := by
  intro e
  have hL := Real.tendsto_log_atTop.comp hN
  have hs : e =o[l] d := by
    refine IsLittleO.of_bound fun ε hε ↦ ?_
    filter_upwards [h, hN.eventually (eventually_ge_atTop 0),
      hL.eventually (eventually_ge_atTop 2),
      hL.eventually (eventually_ge_atTop (criticalLossConstant q A B C / ε))]
      with b hb hn hl hk
    change 2 ≤ log (N b) at hl
    change criticalLossConstant q A B C / ε ≤ log (N b) at hk
    obtain ⟨hI, hd, hi⟩ := hb
    have ha : 0 < A := zero_lt_one.trans_le hA
    have hp : 0 < log (N b) := by linarith only [hl]
    have hd' : 0 ≤ d b := (div_nonneg hn (by positivity)).trans hd
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hd']
    refine (total_critical_loss_le hq hA hC hn hl hd (I b) hI (V b) (M b) (E b) hi).trans ?_
    have hk' : criticalLossConstant q A B C ≤ log (N b)^2 * ε :=
      (div_le_iff₀ hε).mp (hk.trans (le_self_pow₀ (by linarith only [hl]) (by decide)))
    rw [div_le_iff₀ (by positivity : 0 < log (N b)^2)]
    exact (mul_le_mul_of_nonneg_right hk' hd').trans_eq (by ring)
  refine ⟨hs, IsLittleO.of_bound fun ε hε ↦ ?_⟩
  filter_upwards [hs.def hε,
    (Real.tendsto_log_atTop.comp hL).eventually (eventually_ge_atTop 1)] with b hb hb'
  change 1 ≤ log (log (N b)) at hb'
  rw [norm_mul]
  have hn : 1 ≤ ‖log (log (N b))‖ := hb'.trans (le_abs_self _)
  exact hb.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (norm_nonneg _) hn) hε.le)

end
end Schinzel.Witt.LineAtlas
