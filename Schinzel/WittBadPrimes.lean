module

public import Schinzel.WittOtherContacts
public import Schinzel.FiniteContactDifferent

/-!
# The bad primes of a critical point

Ramified primes are charged to the different. Every other exclusion
is a failure of one of a fixed list of nonzero elements to be a unit.
This list can include the integer `t! ∏ cⱼ`, the coordinates, the
transverse derivative and the first nonzero moment.
-/

@[expose] public section

namespace Schinzel.Witt.ArithmeticPlaces

open NumberField Real FiniteContact

noncomputable section

variable {ι : Type*} {K : Type*} [Field K] [NumberField K]

private def nonunitCost (z : K) (v : FinitePlace K) : ℝ :=
  if primeOrder v z = 0 then 0 else primeStep v

private theorem nonunitCost_nonneg (z : K) (v : FinitePlace K) :
    0 ≤ nonunitCost z v := by
  unfold nonunitCost
  split
  · exact le_rfl
  · exact (primeStep_pos v).le

private theorem sum_nonunitCost_le (T : Finset (FinitePlace K)) (z : K) :
    (∑ v ∈ T, nonunitCost z v) / degree K ≤ 2 * height z := by
  classical
  by_cases hz : z = 0
  · simp [hz, height, nonunitCost, primeOrder]
  let S := T ∪ (FinitePlace.hasFiniteMulSupport hz).toFinset
  have hs : Function.support (nonunitCost z) ⊆ (S : Set _) := by
    intro v hv
    refine Finset.mem_union.mpr (.inr ((Set.Finite.mem_toFinset _).mpr ?_))
    intro h
    have hu : v z = 1 := h
    have ho := primeOrder_log v hz
    rw [hu, log_one, neg_zero] at ho
    have ho' : primeOrder v z = 0 := by
      exact_mod_cast (mul_eq_zero.mp ho.symm).resolve_right (primeStep_pos v).ne'
    exact hv (by simp [nonunitCost, ho'])
  refine le_trans ?_ (divisorRadical_le_height hz)
  change _ ≤ (∑ᶠ v, nonunitCost z v) / degree K
  rw [finsum_eq_sum_of_support_subset _ hs]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun v _ _ ↦ nonunitCost_nonneg z v)) degree_pos.le

/-- A prime in `B` is ramified or one of the entries is a nonunit.
A prime occurring for several reasons is still counted only once. -/
theorem badWeight_le (B : Finset (FinitePlace K)) (t : Finset ι) (z : ι → K)
    (hb : ∀ v ∈ B, (∃ p : ℕ, p.Prime ∧ 2 ≤ primeExp v p) ∨
      ∃ i ∈ t, primeOrder v (z i) ≠ 0) :
    badWeight B ≤ logRootDiscr K + 2 * ∑ i ∈ t, height (z i) := by
  have hterm (v : FinitePlace K) (hv : v ∈ B) :
      primeStep v ≤ (diffExp v : ℝ)*logNorm v + ∑ i ∈ t, nonunitCost (z i) v := by
    rcases hb v hv with ⟨p, hp, he⟩ | ⟨j, hj, ho⟩
    · have hd := primeExp_sub_one_le v hp
      have he' : (1:ℝ) ≤ diffExp v := by exact_mod_cast (show 1 ≤ diffExp v by omega)
      exact le_add_of_le_of_nonneg (le_mul_of_one_le_left (logNorm_pos v).le he')
        (Finset.sum_nonneg fun _ _ ↦ nonunitCost_nonneg _ _)
    · refine le_add_of_nonneg_of_le (mul_nonneg (Nat.cast_nonneg _) (logNorm_pos v).le) ?_
      have he : primeStep v = nonunitCost (z j) v := by simp [nonunitCost, ho]
      exact he.trans_le (Finset.single_le_sum (f := fun i ↦ nonunitCost (z i) v)
        (fun _ _ ↦ nonunitCost_nonneg _ _) hj)
  unfold badWeight
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum hterm) degree_pos.le).trans ?_
  rw [Finset.sum_add_distrib, add_div]
  refine add_le_add (div_le_div_of_nonneg_right (sum_different B) degree_pos.le) ?_
  rw [Finset.sum_comm, Finset.sum_div, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ sum_nonunitCost_le B (z i)

end
end Schinzel.Witt.ArithmeticPlaces

namespace Schinzel.Witt.LineAtlas

open ArithmeticPlaces NumberField Real FiniteContact

noncomputable section
variable {α ι κ : Type*}

/-- The residue field and the places selected for summation may vary
from one point to the next. `a` is the omitted relation. -/
def contactFamily (s : Finset α) (t : Finset ι) (F : α → Type)
    [∀ r, Field (F r)] [∀ r, NumberField (F r)]
    (x : ∀ r, ι → F r) (a : ι → ℤ) (T : ∀ r, Finset (FinitePlace (F r))) : ℝ :=
  let y (r : α) := ∏ j ∈ t, x r j ^ a j
  ∑ r ∈ s, (contactWeight (y r) (T r) + 2 * archContact (y r))

theorem contactFamily_nonneg (s : Finset α) (t : Finset ι) (F : α → Type)
    [∀ r, Field (F r)] [∀ r, NumberField (F r)]
    (x : ∀ r, ι → F r) (a : ι → ℤ) (T : ∀ r, Finset (FinitePlace (F r))) :
    0 ≤ contactFamily s t F x a T := by
  unfold contactFamily
  dsimp only
  exact Finset.sum_nonneg fun r _ ↦ add_nonneg (contactWeight_nonneg _ _)
    (mul_nonneg (by norm_num) (archContact_nonneg _))

/-- At a surviving simple contact, at least one exclusion from the good
primes applies. The auxiliary entries `z` may include the coefficient
product times the factorial, the first moment and the transverse derivative. -/
def SimpleContactsBad (s : Finset α) (t : Finset ι) (u : Finset κ) (F : α → Type)
    [∀ r, Field (F r)] [∀ r, NumberField (F r)]
    (x : ∀ r, ι → F r) (a : ι → ℤ) (T : ∀ r, Finset (FinitePlace (F r)))
    (z : ∀ r, κ → F r) : Prop :=
  ∀ r ∈ s, ∀ v ∈ T r, primeOrder v ((∏ j ∈ t, x r j ^ a j) - 1) = 1 →
    (∃ p : ℕ, p.Prime ∧ 2 ≤ primeExp v p) ∨
      (∃ j ∈ t, primeOrder v (x r j) ≠ 0) ∨ ∃ j ∈ u, primeOrder v (z r j) ≠ 0

/-- Control of an entire family of remaining contacts by its Witt
excess and the original height and discriminant budget. -/
theorem contactFamily_le (s : Finset α) (t : Finset ι) (u : Finset κ) (F : α → Type)
    [∀ r, Field (F r)] [∀ r, NumberField (F r)]
    (x : ∀ r, ι → F r) (a : ι → ℤ) (T : ∀ r, Finset (FinitePlace (F r)))
    (z : ∀ r, κ → F r) (hx : ∀ r ∈ s, ∀ j ∈ t, x r j ≠ 0)
    (hs : SimpleContactsBad s t u F x a T z)
    {D : ℝ} (hb : (∑ r ∈ s, ((∑ j ∈ t, height (x r j)) +
      (∑ j ∈ u, height (z r j)) + logRootDiscr (F r))) ≤ D) :
    contactFamily s t F x a T ≤ 2 * (criticalExcessSum s t F x a + D) := by
  classical
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add_right hb _) (by norm_num : (0:ℝ) ≤ 2))
  unfold criticalExcessSum contactFamily
  dsimp only
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r hr
  let y := ∏ j ∈ t, x r j ^ a j
  let B := (T r).filter fun v ↦ primeOrder v (y-1) = 1
  have hy : y ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj ↦ zpow_ne_zero _ (hx r hr j hj)
  have hc := contactWeight_le hy (T r) B
    (fun v hv he ↦ Finset.mem_filter.mpr ⟨hv, he⟩)
  have hbad : badWeight B ≤ logRootDiscr (F r) +
      2 * ((∑ j ∈ t, height (x r j)) + ∑ j ∈ u, height (z r j)) := by
    let w : ι ⊕ κ → F r := Sum.elim (x r) (z r)
    have hw : (∑ j ∈ t.disjSum u, height (w j)) =
        (∑ j ∈ t, height (x r j)) + ∑ j ∈ u, height (z r j) := by
      rw [Finset.sum_disjSum]
      rfl
    rw [← hw]
    apply badWeight_le B (t.disjSum u) w
    intro v hv
    obtain ⟨hv', he⟩ := Finset.mem_filter.mp hv
    rcases hs r hr v hv' he with hp | ⟨j, hj, ho⟩ | ⟨j, hj, ho⟩
    · exact Or.inl hp
    · exact Or.inr ⟨.inl j, by simpa using hj, ho⟩
    · exact Or.inr ⟨.inr j, by simpa using hj, ho⟩
  dsimp [y] at hc
  linarith only [hc, hbad, logRootDiscr_nonneg (K := F r)]

/-- Transfer the estimate from the excess to all the surviving contact
weights. The factor is independent of the points, the relation lengths
and the residue fields. -/
theorem contactFamily_scaled_le (s : Finset α) (t : Finset ι) (u : Finset κ) (F : α → Type)
    [∀ r, Field (F r)] [∀ r, NumberField (F r)]
    (x : ∀ r, ι → F r) (a : ι → ℤ) (T : ∀ r, Finset (FinitePlace (F r)))
    (z : ∀ r, κ → F r) (hx : ∀ r ∈ s, ∀ j ∈ t, x r j ≠ 0)
    (hs : SimpleContactsBad s t u F x a T z)
    {Q M A L : ℝ} (hA : 1 ≤ A) (hL : 0 ≤ L) (hQ : 0 ≤ Q) (hM : M ≤ A*Q)
    (hb : (∑ r ∈ s, ((∑ j ∈ t, height (x r j)) +
      (∑ j ∈ u, height (z r j)) + logRootDiscr (F r))) ≤ M*L) :
    |Q*L + contactFamily s t F x a T| ≤
      (1+2*A) * (Q*L + criticalExcessSum s t F x a) := by
  have he := criticalExcessSum_nonneg s t F x a hx
  have h := contactFamily_le s t u F x a T z hx hs hb
  rw [abs_of_nonneg (add_nonneg (mul_nonneg hQ hL) (contactFamily_nonneg _ _ _ _ _ _))]
  linarith only [h, mul_le_mul_of_nonneg_right hM hL, he, mul_le_mul_of_nonneg_right hA he]

end
end Schinzel.Witt.LineAtlas
