module

public import Schinzel.GridGainArithmetic
public import Schinzel.EvaluationSheetEstimate
public import Schinzel.IndexedEntry
public import Schinzel.IndexedCriterion

@[expose] public section

/-!
# The scalar estimates in the plane argument

The quantities below do not depend on the infinite place or on the sets
of retained roots. In particular, one can check them without constructing
the minors. The discriminant enters only through the determinant loss.
-/

namespace Schinzel
open Polynomial NumberField Real Grid Finset

variable {K : Type*} [Field K] [NumberField K] {F G : Polynomial (K[X])}
    {H : K[X]} {B L n d q Q P : ℕ} {v : InfinitePlace K} {M C₀ A τ : ℝ}

/-- A common choice of scales for the covers of orders 1 through Q.
P is the half-width of the Laurent approximation, A its accuracy
exponent, and τ the exponent left after applying the shifts. -/
structure PlaneScale (n B L Q P : ℕ) (M A τ : ℝ) : Prop where
  L_pos : 0 < L
  gap : 2*L ≤ B
  M_min : 12 ≤ M
  mesh : (L:ℝ)*M^6 ≤ B
  Q_pos : 0 < Q
  B_min : 6*Q^42 ≤ B
  Q_min : 16*log 4 ≤ log Q
  order : (Q:ℝ) ≤ L*M
  P_pos : 0 < P
  band : 2*P*Q ≤ B
  A_min : 12 ≤ A
  growth : (P:ℝ) ≤ exp A
  margin : 240*A*((L:ℝ)*M^4) ≤ P
  size : 8 * P * (M + π + 1) ≤ B
  τ_pos : 0 < τ
  volume : log ((n : ℝ)*B) ≤ τ
  shift : τ + M + π + 1 ≤ A

/-- X counts the initial omissions, W bounds the logarithmic loss in the
minor and R allows for the columns lost in the approximation. E and Δ
are the two errors used in the degree estimate. -/
structure PlaneBudget (G : Polynomial (K[X])) (H : K[X]) (n B L d Q P : ℕ)
    (M C₀ τ : ℝ) where
  X : ℝ
  W : ℝ
  R : ℝ
  D₀ : ℝ
  E : ℝ
  Δ : ℝ
  initial : n*(Q : ℝ)*(4*(L+Q+1)+1) + patchLossConstant C₀ * (1/M) * n * B + 2*L ≤ X
  loss : (Module.finrank ℚ K : ℝ) *
      (d * log ((n : ℝ)*B) - discriminantHeight H + 2*d*planeCoefficientHeight G) +
      2 * X * log d + 2 * d * log 4 ≤ W
  nonneg : 0 ≤ R
  deleted : W ≤ 2 * (R - X) * τ
  holes : 720 * (R + 3 * (2*(n : ℝ)*Q*P + R)) ≤ E
  size : (d : ℝ) + 2*n*Q*P ≤ D₀
  log_cost : W + d * log 9 + 4 * d * C₀ +
      (2*(2*(n : ℝ)*Q*P) + R) * log (2*(n : ℝ)*B) ≤ D₀
  radial : 4*d*C₀ ≤ D₀
  sampling : samplingFactor * D₀ ≤ Δ
  phase : (n:ℝ)*B ≤ (Q:ℝ)^35 * Δ
  correction : (Q:ℝ)^2*E ≤ Δ

theorem IndexedDivisor.sheets_of_approximants [NeZero B] (D : IndexedDivisor F G H B L n d M C₀ v)
    (D₀ : PlaneData F G H B L n d) (hd : d ≤ n*B)
    (hc : ∀ j, 0 < j → j ≤ Q →
      Irreducible (bivariateLaurent (coverPoly (B%j) j F)))
    (hC : 0 ≤ C₀) (hh : (Module.finrank ℚ K : ℝ) * planeCoefficientHeight G ≤ C₀)
    (S : PlaneScale n B L Q P M A τ) (T : PlaneBudget G H n B L d Q P M C₀ τ)
    (hm : ∀ q, 0 < q → q ≤ Q → D.LargeMinor (n*B) q)
    (ha : ∀ q : ℕ, [NeZero q] → q ≤ Q → D.Approximants q P A) :
    SheetBounds D.row Q d T.E T.Δ := by
  let _ : NeZero n := ⟨D₀.pos.ne'⟩
  have hQ := S.Q_pos
  have hΔ : 0 ≤ T.Δ := by
    have hw := T.phase
    exact nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ (n:ℝ)*B).trans hw) (by positivity)
  refine SheetBounds.of_completed S.Q_pos hΔ ?_
  intro q inst hq
  have hp := S.P_pos
  let _ : NeZero (coverShifts d n L q + 2*P) := ⟨by omega⟩
  have hB := S.B_min
  have hpow : Q ≤ Q^42 := Nat.le_self_pow (by decide) Q
  obtain ⟨I, u, hI, hmiss, he, hl⟩ := hm q (NeZero.pos q) hq
  have hi : I.card ≤ d := by simpa using card_le_univ I
  have hb := D.scalar_bounds_of_minor (by omega) hq (by omega) hd hi S.band S.gap
    hC hh hmiss T.initial S.τ_pos S.volume T.loss T.nonneg T.deleted T.holes
    T.size T.log_cost T.radial T.sampling
  obtain ⟨p, hcircle, herr⟩ := D.matrix_approx S.L_pos S.M_min S.mesh hd S.shift (ha q hq) hI u
  obtain ⟨U, C, hc, hdet⟩ := (CyclicData.mk D₀ (hc q (NeZero.pos q) hq)).completed_determinant
    (P := P) (NeZero.pos q) v D.z D.nonzero D.root I u he hl (D.coverSheet hI q)
    p hb.τ_pos.le hb.log_le hcircle herr
  exact D.sheet_estimate_of_scalar hI U C hc hdet hb

end Schinzel
