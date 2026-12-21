module

public import Schinzel.PowerCommon
public import Schinzel.BoxDivision
public import Schinzel.BoxWidth
public import Schinzel.FullRank

@[expose] public section

/-!
# The height bound from the whole support

A proper subsum defines a second Laurent equation independent of the first.
A common nontorsion factor would have degree larger than any fixed power of
the relation threshold, but also smaller than the radius of the direction.
When either quantity is polynomially bounded the entire sum is minimal,
so the full width of its support is available in the height bound.
-/

noncomputable section
namespace Schinzel
open AddMonoidAlgebra
open scoped Polynomial Classical
universe u

variable {K : Type u} [Field K] {n : ℕ} {F : Laurent K n}

/-- A nonempty proper subsum cannot be a multiple of the original Laurent
polynomial. Indeed a multiplier preserving the support is a scalar. -/
theorem not_dvd_proper_subsum (hf : F ≠ 0) {t : Finset (Vec n)}
    (ht : t ⊂ F.coeff.support) (ht' : t.Nonempty) :
    ¬F ∣ ∑ v ∈ t, single v (F.coeff v) := by
  let G := ∑ v ∈ t, single v (F.coeff v)
  have hcoeff (v : Vec n) : G.coeff v = if v ∈ t then F.coeff v else 0 := by
    unfold G
    rw [coeff_sum, Finsupp.finsetSum_apply]
    simp only [coeff_single, Finsupp.single_apply, Finset.sum_ite_eq']
  have hs : G.coeff.support ⊆ F.coeff.support := by
    intro v hv
    by_contra hn
    have hvt : v ∉ t := fun h => hn (ht.1 h)
    exact Finsupp.mem_support_iff.mp hv ((hcoeff v).trans (ite_eq_right hvt))
  rintro ⟨H, he⟩
  obtain ⟨c, rfl⟩ := scalar_of_support_subset (Q := H) hf (by rw [← he]; exact hs)
  have h (v : Vec n) : F.coeff v * c = if v ∈ t then F.coeff v else 0 := by
    rw [← hcoeff, show G = _ from he, coeff_mul_single_zero]
  obtain ⟨v, hv⟩ := ht'
  have hc : c ≠ 0 := fun hz => Finsupp.mem_support_iff.mp (ht.1 hv)
    (by simpa [hz, hv] using (h v).symm)
  obtain ⟨w, hw, hwt⟩ := Finset.exists_of_ssubset ht
  exact mul_ne_zero (Finsupp.mem_support_iff.mp hw) hc ((h w).trans (ite_eq_right hwt))

variable [NumberField K]

/-- The minimality assertion needs a polynomial bound only on the degree
of the factor or on the radius of the line. -/
theorem minimal_sum_of_power_bound (hn : 2 ≤ n) (hi : Irreducible F) (k : ℕ) :
    ∃ N : ℕ, ∀ D : ℕ, N ≤ D → ∀ a : Vec n, NoShortRelation D a →
      ∀ p : K[X], ∀ [Fact (Irreducible p)] (hp : p.coeff 0 ≠ 0),
        RankOne.NonTorsion p → p.toLaurent ∣ spec a F →
        p.natDegree ≤ D ^ k ∨ radius a ≤ D ^ k →
        MinimalSum (blockTerms F a p hp) F.coeff.support := by
  have hcut (t : Finset (Vec n)) (ht : t ⊂ F.coeff.support) (ht' : t.Nonempty) :
      ∃ N : ℕ, ∀ D : ℕ, N ≤ D → ∀ a : Vec n, NoShortRelation D a →
        ∀ p : K[X], ∀ [Fact (Irreducible p)] (hp : p.coeff 0 ≠ 0),
          RankOne.NonTorsion p → p.toLaurent ∣ spec a F →
          p.natDegree ≤ D ^ k ∨ radius a ≤ D ^ k →
          (∑ v ∈ t, blockTerms F a p hp v) ≠ 0 := by
    have hg := not_dvd_proper_subsum hi.ne_zero ht ht'
    obtain ⟨A, hA⟩ := power_common hi hg k
    obtain ⟨B, hB⟩ := (eventually_generic_iff _).mp
      (outside_common_degree (by omega : 0 < n) hi hg Nat.one_pos)
    refine ⟨max A B, ?_⟩
    intro D hD a ha p hpi hp htors hd hb hz
    rw [sum_blockTerms_eq, lineEvalPoly_eq_zero_iff] at hz
    have hbig := hA D ((le_max_left ..).trans hD) a ha p hpi.out hp htors hd hz
    have hsmall := hB a (fun v hv h => ha v hv fun i =>
      (h i).trans ((le_max_right ..).trans hD)) p hp hd hz
    rw [one_mul] at hsmall
    exact hbig.not_ge (hb.elim id fun h => hsmall.le.trans h)
  choose! N hN using hcut
  refine ⟨F.coeff.support.powerset.sup N, ?_⟩
  intro D hD a ha p _ hp htors hd hb
  refine ⟨Finsupp.support_nonempty_iff.mpr (coeff_eq_zero.not.mpr hi.ne_zero),
    sum_blockTerms F a p hp hd, ?_⟩
  intro t ht ht'
  have hle := Finset.le_sup (f := N) (Finset.mem_powerset.mpr ht.1)
  exact hN t ht ht' D (hle.trans hD) a ha p hp htors hd hb

/-- For a minimal sum, choose the pair with largest projected difference.
Full affine rank bounds the radius by a fixed multiple of that difference. -/
theorem sharp_root_gap_of_minimal (hr : FullRank F) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ a : Vec n, ∀ p : K[X],
      ∀ [Fact (Irreducible p)] [NumberField (AdjoinRoot p)] (hp : p.coeff 0 ≠ 0),
      MinimalSum (blockTerms F a p hp) F.coeff.support →
      Height.mulHeight₁ (↑(rootUnit p hp) : AdjoinRoot p) ^ radius a ≤
        B ^ Module.finrank ℚ (AdjoinRoot p) := by
  obtain ⟨A, ha, hgap⟩ := minimal_gap_height.{u} F.coeff.support (fun i => F.coeff i)
  obtain ⟨M, _, hrad⟩ := hr.radius_bound
  refine ⟨A ^ M, one_le_pow₀ ha, ?_⟩
  intro a p _ _ hp hm
  let f := fun x : Vec n × Vec n => (line a x.1 - line a x.2).natAbs
  obtain ⟨⟨v, w⟩, hvw, hmax⟩ := Finset.exists_max_image _ f (hm.1.product hm.1)
  obtain ⟨hv, hw⟩ := Finset.mem_product.mp hvw
  have hr' := hrad a (f (v, w)) fun i hi j hj =>
    hmax (i, j) (Finset.mem_product.mpr ⟨hi, hj⟩)
  have h := hgap (AdjoinRoot p) (algebraMap K (AdjoinRoot p))
    (rootUnit p hp) (line a) _ (Finset.Subset.refl _) hm v hv w hw
  apply (pow_le_pow_right₀ (Height.one_le_mulHeight₁ _) hr').trans
  rw [Nat.mul_comm, pow_mul, ← pow_mul A, Nat.mul_comm M, pow_mul]
  exact pow_le_pow_left₀ (by positivity) h M

/-- A polynomial degree bound suffices regardless of the radius. -/
theorem sharp_root_gap_of_degree (hn : 2 ≤ n) (hi : Irreducible F) (hr : FullRank F)
    (k : ℕ) :
    ∃ (N : ℕ) (B : ℝ), 1 ≤ B ∧ ∀ D : ℕ, N ≤ D → ∀ a : Vec n, NoShortRelation D a →
      ∀ p : K[X], ∀ [Fact (Irreducible p)] [NumberField (AdjoinRoot p)] (hp : p.coeff 0 ≠ 0),
        RankOne.NonTorsion p → p.toLaurent ∣ spec a F → p.natDegree ≤ D ^ k →
        Height.mulHeight₁ (↑(rootUnit p hp) : AdjoinRoot p) ^ radius a ≤
          B ^ Module.finrank ℚ (AdjoinRoot p) := by
  obtain ⟨N, hN⟩ := minimal_sum_of_power_bound hn hi k
  obtain ⟨B, hb, hB⟩ := sharp_root_gap_of_minimal hr
  refine ⟨N, B, hb, ?_⟩
  intro D hD a ha p _ _ hp ht hd hdeg
  exact hB a p hp (hN D hD a ha p hp ht hd (.inl hdeg))

/-- On lines of polynomially bounded radius, every nontorsion factor
satisfies the sharp height bound. -/
theorem sharp_root_gap (hn : 2 ≤ n) (hi : Irreducible F) (hr : FullRank F) (k : ℕ) :
    ∃ (N : ℕ) (B : ℝ), 1 ≤ B ∧ ∀ D : ℕ, N ≤ D → ∀ a : Vec n, NoShortRelation D a →
      radius a ≤ D ^ k → ∀ p : K[X],
      ∀ [Fact (Irreducible p)] [NumberField (AdjoinRoot p)] (hp : p.coeff 0 ≠ 0),
        RankOne.NonTorsion p → p.toLaurent ∣ spec a F →
        Height.mulHeight₁ (↑(rootUnit p hp) : AdjoinRoot p) ^ radius a ≤
          B ^ Module.finrank ℚ (AdjoinRoot p) := by
  obtain ⟨N, hN⟩ := minimal_sum_of_power_bound hn hi k
  obtain ⟨B, hb, hB⟩ := sharp_root_gap_of_minimal hr
  refine ⟨N, B, hb, ?_⟩
  intro D hD a ha hrad p _ _ hp ht hd
  exact hB a p hp (hN D hD a ha p hp ht hd (.inr hrad))

end Schinzel
