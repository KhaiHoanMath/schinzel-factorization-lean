module

public import Schinzel.PencilResidues
public import Schinzel.PencilHeightRadical

@[expose] public section

/-!
# From the rectangular determinant to the critical-value loss

The common field enters the proof only through the determinant
estimate. The heights of the original coordinates, the radicals
and the discriminants used in the Witt inequality are all
computed over the individual residue fields.
-/

noncomputable section
namespace Schinzel.Critical.Chart
open NumberField Module Real Finset Witt.ArithmeticPlaces Witt.LineAtlas

variable {K L ι α : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  {s : Finset ι} {a a' : ι → ℤ} {B C m : ℕ} (D : Chart s a a' B C)
  {d : ι → ℚ} {H : ℝ} {b c p q v : Vec m}

/-- A bound for the sum of the costs in the asymmetric estimate. -/
def budget (D : Chart s a a' B C) (m : ℕ) (d : ι → ℚ) (H : ℝ) : ℝ :=
  ((m:ℝ) + 8) * D.total d H +
    (((4*B+1)*(4*C+1) : ℕ) : ℝ) * (2 * log (((4*B+1)*(4*C+1) : ℕ) : ℝ))

theorem coord_cost (hp : p = D.u • b + D.v • c) (hq : q = D.w • b + D.z • c)
    (hb : radius b ≤ B) (hc : radius c ≤ C) {T S : K} (ht : T ≠ 0) (hs : S ≠ 0) :
    ∑ j, height (coord p q T S j) ≤ m * D.mass T S := by
  refine le_trans (b := ∑ _ : Fin m, D.mass T S) ?_ (by simp)
  refine sum_le_sum fun j _ => ?_
  have he : coord p q T S j = D.X T S ^ b j * D.Y T S ^ c j := by
    rw [D.monomial ht hs,coord,congrFun hp j,congrFun hq j]
    rfl
  rw [he]
  exact (character_height _ _ (V := 1) (B := B) (C := C) (m := b j) (n := c j)
    (by rw [one_mul]; exact Nat.cast_le.mpr ((inBox_radius b j).trans hb))
    (by rw [one_mul]; exact Nat.cast_le.mpr ((inBox_radius c j).trans hc))).trans_eq (one_mul _)

variable [Fintype α] {F : α → Type} [∀ r, Field (F r)] [∀ r, NumberField (F r)]
  {t u : ∀ r, F r}
theorem sum_budget (e : ∀ r, F r →+* L)
    (ha : Set.InjOn a s) (hd : ∀ i ∈ s, d i ≠ 0)
    (hinj : Function.Injective (fun r => (e r (t r),e r (u r))))
    (hg : ∀ r, IntermediateField.adjoin ℚ {t r,u r} = ⊤)
    (h : ∀ r, Centre s a a' (fun i => algebraMap ℚ (F r) (d i)) (t r) (u r))
    (hH : 0 ≤ H) (hN : ∀ i ∈ s, ‖(a i : ℂ)‖ ≤ exp H)
    (hp : p = D.u • b + D.v • c) (hq : q = D.w • b + D.z • c)
    (hb : radius b ≤ B) (hc : radius c ≤ C) :
    (∑ r, ((∑ j, height (coord p q (t r) (u r) j)) + logRootDiscr (F r))) ≤
      D.budget m d H := by
  obtain ⟨hcount,hm⟩ := D.coordinates e ha hd hinj h hH hN
  let A : ℕ := (4*B+1)*(4*C+1)
  have hA : 0 ≤ 2 * log (A:ℝ) := by
    exact mul_nonneg (by norm_num) (log_natCast_nonneg A)
  unfold budget
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (m:ℝ)+8))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcount) hA))
  rw [Finset.mul_sum,← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r _
  have hc₁ := D.coord_cost hp hq hb hc (h r).nonzero_t (h r).nonzero_s
  have hc₂ := D.residue_cost ha hd (hg r) (h r)
  linarith only [hc₁,hc₂]
/-- The asymmetric estimate for the actual critical values. The
three numerical tests refer only to the rectangle, the size of the
line and the original polynomial. No individual height or field
discriminant bounds occur in the hypotheses. -/
theorem excess (e : ∀ r, F r →+* L)
    (ha : Set.InjOn a s) (hd : ∀ i ∈ s, d i ≠ 0)
    (hinj : Function.Injective (fun r => (e r (t r),e r (u r))))
    (hg : ∀ r, IntermediateField.adjoin ℚ {t r,u r} = ⊤)
    (h : ∀ r, Centre s a a' (fun i => algebraMap ℚ (F r) (d i)) (t r) (u r))
    (hH : 0 ≤ H) (hN : ∀ i ∈ s, ‖(a i : ℂ)‖ ≤ exp H)
    (hp : p = D.u • b + D.v • c) (hq : q = D.w • b + D.z • c)
    (hb : radius b ≤ B) (hc : radius c ≤ C)
    (hpv : line p v = 0) (hqv : line q v = 1)
    {M Z : ℝ} (hz : 2 ≤ Z) (hm : (((4*B+1)*(4*C+1) : ℕ) : ℝ) ≤ M)
    (hlog : 1 + log (((4*B+1)*(4*C+1) : ℕ) : ℝ) ≤ 2*Z)
    (hbudget : D.budget m d H ≤ M*Z)
    (P : ∀ r, RangePredicate (F r))
    (hP : ∀ r, RangeTop (P r)) (hW : ∀ r, AffineTheorem (P r)) :
    (∑ r, (height (u r - 1) - numeratorRadical (u r - 1))) ≤
      (40+18*(6*(16+Witt.denominatorConstant))) *
        ((radius v:ℝ)*M/Z^5 + 4*M*(2*Z)^(7*(32^18 : ℕ)+1)) := by
  have hdeg (r : α) (_ : r ∈ univ) : 1 + log (degree (F r)) ≤ 2*Z := by
    have hf := (D.discriminant ha hd (hg r) (h r)).1
    exact le_trans (add_le_add_right
      (log_le_log degree_pos (Nat.cast_le.mpr hf)) 1) hlog
  have hn : ((univ : Finset α).card : ℝ) ≤ M := by
    rw [card_univ]
    exact (Nat.cast_le.mpr (D.coordinates e ha hd hinj h hH hN).1).trans hm
  have hex := critical_loss_bound univ univ F
    (fun r => coord p q (t r) (u r)) v P (fun r _ => hP r) (fun r _ => hW r)
    (fun r _ j _ => coord_ne p q (h r).nonzero_t (h r).nonzero_s j)
    hz (Nat.cast_nonneg (radius v)) (fun j _ => Nat.cast_le.mpr (inBox_radius v j))
    hdeg hn ((D.sum_budget e ha hd hinj hg h hH hN hp hq hb hc).trans hbudget)
  have hy (r) := coord_recovers hpv hqv (h r).nonzero_t (h r).nonzero_s
  refine le_trans ?_ hex
  exact le_of_eq (Finset.sum_congr rfl fun r _ =>
    congrArg (fun z : F r => height (z-1) - numeratorRadical (z-1)) (hy r))

end Schinzel.Critical.Chart
