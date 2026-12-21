module

public import Schinzel.ChartCommon
public import Schinzel.MinimalGap
public import Schinzel.RootHeightExponent

@[expose] public section

/-!
# A bound for the span of each minimal vanishing sum

No independence condition on the exponents is imposed here. In particular
the bound applies if the entire support breaks up into smaller sums.
-/

namespace Schinzel
open scoped Polynomial Classical
universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} {F G : Laurent K n}

theorem block_span_bound (F : Laurent K n) :
    ∃ C : ℕ, 0 < C ∧ ∀ (a : Vec n) (p : K[X]) [Fact (Irreducible p)]
      (hp : p.coeff 0 ≠ 0), RankOne.NonTorsion p → ∀ x : ℕ, 0 < x → p.natDegree ≤ x ^ x →
      ∀ s ⊆ F.coeff.support, MinimalSum (blockTerms F a p hp) s →
      ∀ v ∈ s, ∀ w ∈ s, (line a (w - v)).natAbs ≤ C * p.natDegree * x ^ 3 := by
  obtain ⟨B, hb, h⟩ := minimal_gap_height.{u} F.coeff.support (fun i => F.coeff i)
  obtain ⟨C, hc, hC⟩ := root_log_height_exponent K B hb
  refine ⟨C, hc, ?_⟩
  intro a p hpi hp ht x hx hd s hs hm v hv w hw
  let _ : Module.Finite K (AdjoinRoot p) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis hpi.out.ne_zero).basis
  let _ : NumberField (AdjoinRoot p) := NumberField.of_module_finite K _
  rw [map_sub]
  exact hC p hp ht _ _ hx hd (h (AdjoinRoot p) (algebraMap K (AdjoinRoot p))
    (rootUnit p hp) (line a) s hs hm w hw v hv)

/-- Simultaneous vanishing forces a short relation. For degree at
most x^x, a cubic threshold in x suffices. -/
theorem log_common_degree (hi : Irreducible F) (hg : ¬ F ∣ G) :
    ∃ C : ℕ, 0 < C ∧ ∀ (x : ℕ), 0 < x → ∀ a : Vec n, NoShortRelation (C * x ^ 3) a →
      ∀ p : K[X], Irreducible p → p.coeff 0 ≠ 0 → RankOne.NonTorsion p →
      p.toLaurent ∣ spec a F → p.toLaurent ∣ spec a G → x ^ x < p.natDegree := by
  obtain ⟨A, ha, hA⟩ := chart_common hi hg
  obtain ⟨B, hb, hB⟩ := block_span_bound F
  obtain ⟨C, _, hC⟩ := block_span_bound G
  let M := B + C
  have hm : 0 < M := Nat.add_pos_left hb _
  refine ⟨A * (A * M), by positivity, ?_⟩
  intro x hx a hshort p hp hc ht hf hd
  let _ : Fact (Irreducible p) := ⟨hp⟩
  by_contra! he
  rw [mul_assoc A (A * M)] at hshort
  have hlt := hA a (A * M * x ^ 3) (M * p.natDegree * x ^ 3) (by positivity) hshort p hc hf hd
  refine (show A * (M * p.natDegree * x ^ 3) = A * M * x ^ 3 * p.natDegree by ring).not_gt ?_
  apply hlt
  intro H hH s hs hmin v hv w hw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hH
  rcases hH with rfl | rfl
  · exact (hB a p hc ht x hx he s hs hmin v hv w hw).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right ..)))
  · exact (hC a p hc ht x hx he s hs hmin v hv w hw).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_left ..)))

/-- The polynomial form used for power ranges. -/
theorem common_short_relation (hi : Irreducible F) (hg : ¬ F ∣ G) (k : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (x : ℕ), 0 < x → ∀ a : Vec n, NoShortRelation (C * x ^ 5) a →
      ∀ p : K[X], Irreducible p → p.coeff 0 ≠ 0 → RankOne.NonTorsion p →
      p.toLaurent ∣ spec a F → p.toLaurent ∣ spec a G → x ^ k < p.natDegree := by
  obtain ⟨C, hc, hC⟩ := log_common_degree hi hg
  refine ⟨C * (k+1)^3, by positivity, ?_⟩
  intro x hx a ha p hp h0 ht hf hd
  have hle : C * ((k+1)*x)^3 ≤ C * (k+1)^3 * x^5 := by
    rw [mul_pow, ← mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (by decide))
  exact (scaled_power_le k x hx).trans_lt (hC _ (by positivity) a
    (fun v hv h => ha v hv fun i => (h i).trans hle) p hp h0 ht hf hd)

end Schinzel
