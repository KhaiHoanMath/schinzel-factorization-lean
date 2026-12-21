module

public import Schinzel.RamSimpleBudget
public import Schinzel.DeterminantProduct

@[expose] public section

/-!
# From the valuation estimates to the root discriminant

The argument is pointwise in the direction and in the root. Every simple
contact is charged directly to the different of the root field. No local
degree or extra factor of the number of conjugates occurs in that charge.
-/

namespace Schinzel
open NumberField Real Module LaurentPolynomial
open scoped Classical

namespace Ramification
variable {L : Type*} [Field L] [NumberField L]

/-- The archimedean logarithmic deficits and the positive finite
valuations together pay for the entire scale of the direction. -/
theorem log_scale {y : L} (hy : y ≠ 0) (N : ℝ) (S : Finset (FinitePlace L))
    (hs : (FinitePlace.hasFiniteMulSupport hy).toFinset ⊆ S) :
    (finrank ℚ L : ℝ) * log N ≤
      (∑ w : InfinitePlace L, (w.mult:ℝ) * max 0 (log N - log (w y))) +
      ∑ w ∈ S, max 0 (-log (w y)) := by
  have ha : (finrank ℚ L : ℝ) * log N - ∑ w : InfinitePlace L, (w.mult:ℝ) * log (w y) ≤
      ∑ w : InfinitePlace L, (w.mult:ℝ) * max 0 (log N - log (w y)) := by
    rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _)
  have hf : -(∑ w ∈ S, log (w y)) ≤ ∑ w ∈ S, max 0 (-log (w y)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun _ _ => le_max_right _ _
  linarith only [ha,hf,determinant_product_formula hy S hs]

/-- A general inequality with an arbitrary distinguished set of finite
places. It is enough that the sum over that set fits in the different. -/
theorem root_discr_of_sum {y : L} (hy : y ≠ 0) {N C : ℝ}
    {S A : Finset (FinitePlace L)}
    (hs : (FinitePlace.hasFiniteMulSupport hy).toFinset ⊆ S) (ha : A ⊆ S)
    (hd : ∑ w ∈ A, max 0 (-log (w y)) ≤ log ((discr L).natAbs:ℝ))
    (h : (∑ w ∈ S \ A, max 0 (-log (w y))) +
        ∑ w : InfinitePlace L, (w.mult:ℝ) * max 0 (log N - log (w y)) ≤
      C * (finrank ℚ L : ℝ) * log (log N)) :
    log N - C * log (log N) ≤ log (rootDiscr L) := by
  have he := log_scale hy N S hs
  rw [← Finset.sum_sdiff ha] at he
  rw [rootDiscr_def, log_rpow (by simpa using discr_ne_zero L), Int.cast_abs, inv_mul_eq_div,
    le_div_iff₀ (by exact_mod_cast Module.finrank_pos)]
  rw [Nat.cast_natAbs,Int.cast_abs] at hd
  linarith only [he,hd,h]

/-- The contact equation at the subset A suffices, even at wildly
ramified places. -/
theorem root_discr_of_simple {y : L} (hy : y ≠ 0) {N C : ℝ}
    {S A : Finset (FinitePlace L)}
    (hs : (FinitePlace.hasFiniteMulSupport hy).toFinset ⊆ S) (ha : A ⊆ S)
    (hd : ∀ w ∈ A, ∃ p j : ℕ, p.Prime ∧ 0 < j ∧ w y ^ j = w (p:L) ^ (j-1))
    (h : (∑ w ∈ S \ A, max 0 (-log (w y))) +
        ∑ w : InfinitePlace L, (w.mult:ℝ) * max 0 (log N - log (w y)) ≤
      C * (finrank ℚ L : ℝ) * log (log N)) :
    log N - C * log (log N) ≤ log (rootDiscr L) :=
  root_discr_of_sum hy hs ha (FiniteContact.sum_simple A y hd) h

variable {n : ℕ} {F : Laurent ℚ n} {a : Vec n} {x : Lˣ}

/-- For actual roots, simple-contact data can be supplied over a separate
extension at each prime. The Euler derivative is evaluated in L. -/
theorem root_discr_of_contacts {C₁ C₂ : ℝ}
    (hx : eval₂ (algebraMap ℚ L) x (spec a F) = 0)
    (hy : eval₂ (algebraMap ℚ L) x (spec a (euler (line a) F)) ≠ 0)
    (ha : ∑ w : InfinitePlace L, (w.mult : ℝ) * max 0
        (log (radius a) - log (w (eval₂ (algebraMap ℚ L) x (spec a (euler (line a) F))))) ≤
          C₁ * (finrank ℚ L : ℝ) * log (log (radius a)))
    (hf : ∀ S : Finset (FinitePlace L), (∀ w ∈ S, ¬ HasContact w F a x) →
      ∑ w ∈ S, max 0 (-log (w (eval₂ (algebraMap ℚ L) x (spec a (euler (line a) F))))) ≤
        C₂ * (finrank ℚ L : ℝ) * log (log (radius a))) :
    log (radius a) - (C₁ + C₂) * log (log (radius a)) ≤ log (rootDiscr L) := by
  let S := (FinitePlace.hasFiniteMulSupport hy).toFinset
  let A := S.filter (fun w => HasContact w F a x)
  refine root_discr_of_simple hy (S := S) (A := A) (Finset.Subset.refl _)
    (Finset.filter_subset _ _) ?_ ?_
  · intro w hw
    obtain ⟨E,_,hg⟩ := (Finset.mem_filter.mp hw).2
    exact FiniteContact.equation_of_good hx hg
  · have he := hf (S \ A) (fun w hw hg =>
      (Finset.mem_sdiff.mp hw).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hw).1,hg⟩))
    exact (add_le_add he ha).trans_eq (by ring)

end Ramification

variable {n : ℕ} {F : Laurent ℚ n}

/-- A single bound for the two remaining terms, without a separate height
or genericity hypothesis. -/
theorem rationalRamification_of_budget {C : ℝ} (hc : 0 < C)
    (h : Outside (fun a => coordGcd a = 1 →
      ∀ (L : Type) [Field L] [NumberField L] (pb : PowerBasis ℚ L) (x : Lˣ),
        (x:L) = pb.gen → (∀ k : ℕ, 0 < k → x^k ≠ 1) →
        eval₂ (algebraMap ℚ L) x (spec a F) = 0 →
        let y := eval₂ (algebraMap ℚ L) x (spec a (euler (line a) F))
        ∃ (hy : y ≠ 0) (S A : Finset (FinitePlace L)),
          (FinitePlace.hasFiniteMulSupport hy).toFinset ⊆ S ∧ A ⊆ S ∧
          (∀ w ∈ A, ∃ p j : ℕ, p.Prime ∧ 0 < j ∧ w y ^ j = w (p:L) ^ (j-1)) ∧
          (∑ w ∈ S \ A, max 0 (-log (w y))) +
            ∑ w : InfinitePlace L, (w.mult:ℝ) * max 0 (log (radius a) - log (w y)) ≤
              C * (finrank ℚ L : ℝ) * log (log (radius a)))) :
    RationalRamification F := by
  refine ⟨C,hc,h.mono ?_⟩
  intro a ha hg L _ _ pb x hgen ht hx
  obtain ⟨hy,S,A,hs,hA,hd,hb⟩ := ha hg L pb x hgen ht hx
  exact Ramification.root_discr_of_simple hy hs hA hd hb

/-- The two bounds can depend on different constants and exceptional
sets. The degree normalizations cancel in the final inequality. -/
theorem rationalRamification_of_losses {D : ℝ}
    (hreg : Outside (fun a => ∀ (L : Type) [Field L] [NumberField L] (pb : PowerBasis ℚ L)
      (x : Lˣ), (x:L) = pb.gen → (∀ k : ℕ, 0 < k → x^k ≠ 1) →
      eval₂ (algebraMap ℚ L) x (spec a F) = 0 → RamHeight.Regular F a x D))
    (ha : ArchimedeanLoss F D) (hf : FiniteLoss F D) :
    RationalRamification F := by
  obtain ⟨A,hA,harch⟩ := ha
  obtain ⟨B,hB,hfin⟩ := hf
  refine ⟨A+B,add_pos hA hB,(hreg.and (harch.and hfin)).mono ?_⟩
  rintro a ⟨hr,ha',hf'⟩ hg L _ _ pb x hgen ht hx
  have r := hr L pb x hgen ht hx
  exact Ramification.root_discr_of_contacts hx r.simple (ha' hg L pb x hgen ht hx r)
    (hf' hg L pb x hgen ht hx r)

theorem rationalRamification_of_common_losses (hn : 2 ≤ n) (hi : Irreducible F)
    (hr : FullRank F) (hz : CommonZeros ℚ n)
    (h : ∀ D : ℝ, 0 < D → ArchimedeanLoss F D ∧ FiniteLoss F D) :
    RationalRamification F := by
  obtain ⟨D,hD,hd⟩ := RamHeight.outside_regular.{0} hz hn hi hr
  obtain ⟨ha,hf⟩ := h D hD
  exact rationalRamification_of_losses (hd.mono fun _ h L _ _ => h L) ha hf

theorem rationalRamification_of_losses_le_three (hn : 2 ≤ n) (h₃ : n ≤ 3)
    (hi : Irreducible F) (hr : FullRank F)
    (h : ∀ D : ℝ, 0 < D → ArchimedeanLoss F D ∧ FiniteLoss F D) :
    RationalRamification F :=
  rationalRamification_of_common_losses hn hi hr (commonZeros_two_or_three ℚ hn h₃) h

end Schinzel
