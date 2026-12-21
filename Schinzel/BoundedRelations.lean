module

public import Schinzel.CramerBound
public import Schinzel.FixedRelations

@[expose] public section

/-!
# Passing from fixed relations to all linear relations

Introduce the monomials one at a time. If the next lies in the span
of its predecessors, the coordinate estimate and Northcott give a
finite list of possible coefficient vectors. The common-zero theorem
excludes every vector on that list. The scalar clearing denominators
may depend on the point.
-/

noncomputable section
namespace Schinzel
open scoped Polynomial Classical
open Module
variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {F : Laurent K n}

/-- Inserting a new exponent at the end of a proposed linear relation. -/
theorem avoid_span_vector (hz : CommonZeros K n) (hi : Irreducible F)
    {t : Finset (Vec n)} {v : Vec n} (hv : v ∉ t) (ht : insert v t ⊂ F.coeff.support)
    (c : t → K) :
    Outside (fun a => ∀ (p : K[X]) [Fact (Irreducible p)] (hp : p.coeff 0 ≠ 0),
      RankOne.NonTorsion p → p.toLaurent ∣ spec a F →
      (rootUnit p hp).val ^ line a v ≠ ∑ i : t, algebraMap K (AdjoinRoot p) (c i) *
        ((rootUnit p hp).val ^ line a i.val)) := by
  let f : Vec n → K := fun i => if h : i ∈ t then c ⟨i,h⟩ else -1
  refine (fixed_independence hz hi _ ht f ⟨v, Finset.mem_insert_self .., by simp [f,hv]⟩).mono ?_
  intro a H p _ hp hn hd he
  apply H p hp hn hd
  rw [Finset.sum_insert hv, show f v = -1 by simp [f,hv], map_neg, map_one, neg_one_mul,
    he, ← Finset.sum_attach t]
  apply neg_add_eq_zero.mpr
  refine Finset.sum_congr (by ext; simp) ?_
  intro i _
  simp [f]

/-- Uniform independence for monomials admitting bounded simultaneous
integral representatives. -/
theorem outside_bounded_independence (hz : CommonZeros K n) (hi : Irreducible F)
    (B : ℝ) (hb : 1 ≤ B) (t : Finset (Vec n)) (ht : t ⊂ F.coeff.support) :
    Outside (fun a => ∀ (p : K[X]) [Fact (Irreducible p)] [NumberField (AdjoinRoot p)]
      (hp : p.coeff 0 ≠ 0), RankOne.NonTorsion p → p.toLaurent ∣ spec a F →
      ∀ y : AdjoinRoot p, y ≠ 0 →
      (∀ i ∈ t, IsIntegral ℤ ((rootUnit p hp).val ^ line a i * y) ∧
        ∀ σ : AdjoinRoot p →+* ℂ, ‖σ ((rootUnit p hp).val ^ line a i * y)‖ ≤ B) →
      LinearIndepOn K (fun i => (rootUnit p hp).val ^ line a i * y) (t : Set (Vec n))) := by
  induction t using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | @insert v t hv ih =>
    let A := ((Nat.factorial (Fintype.card t) : ℝ) * B ^ Fintype.card t) ^ finrank ℚ K
    let S := {u : K | Height.mulHeight₁ u ≤ A}
    let _ : Fintype S := (NumberField.finite_setOfPred_mulHeight₁_le K A).fintype
    have he := Outside.all (s := (Finset.univ : Finset (t → S)))
      (fun c _ => avoid_span_vector hz hi hv ht (fun i => (c i).val))
    refine ((ih (lt_of_le_of_lt (Finset.subset_insert v t) ht)).and he).mono ?_
    rintro a ⟨ha,hc⟩ p _ _ hp hn hd y hy hy'
    have h0 := ha p hp hn hd y hy (fun i h => hy' i (Finset.mem_insert_of_mem h))
    rw [Finset.coe_insert, linearIndepOn_insert (by simpa using hv)]
    refine ⟨h0, ?_⟩
    intro hspan
    let z := (rootUnit p hp).val
    let x : t → AdjoinRoot p := fun i => z ^ line a i.val * y
    have hspan' : z ^ line a v * y ∈ Submodule.span K (Set.range x) := by
      rw [show Set.range x = (fun i => z ^ line a i * y) '' (t : Set (Vec n)) from
        Set.range_domRestrict (fun i => z ^ line a i * y) (t : Set (Vec n))]
      exact hspan
    obtain ⟨c, h⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hspan'
    simp only [Algebra.smul_def] at h
    obtain ⟨hyv,hayv⟩ := hy' v (Finset.mem_insert_self ..)
    have hbnd : ∀ j, c j ∈ S := coordinate_height hb x h0 _ c h.symm
      (fun i => (hy' _ (Finset.mem_insert_of_mem i.property)).1) hyv
      (fun σ i => (hy' _ (Finset.mem_insert_of_mem i.property)).2 σ) hayv
    apply hc (fun i => ⟨c i, hbnd i⟩) (Finset.mem_univ _) p hp hn hd
    apply mul_right_cancel₀ hy
    rw [Finset.sum_mul]
    simpa only [x, mul_assoc] using h.symm

end Schinzel
