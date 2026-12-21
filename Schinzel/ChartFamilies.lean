module

public import Schinzel.MinimalSums
public import Schinzel.ChartLift
public import Schinzel.BoxLower

@[expose] public section

/-!
# A finite family of equations for minimal vanishing sums

Fix an exponent lattice. For each subset of the support contained in a
coset of that lattice, choose a lift once and for all. When every minimal
vanishing block lies in a coset, the corresponding lifts have a common
factor on the projected line. Any common divisor before specialization
pulls back to a divisor of the original equation.
-/

noncomputable section
namespace Schinzel
open Matrix AddMonoidAlgebra LaurentPolynomial
open scoped Matrix Polynomial

variable {r n : ℕ} {K : Type*} [Field K]

/-- The summand at exponent `v`, evaluated at the distinguished root
of the irreducible polynomial `p`. -/
def blockTerms (F : Laurent K n) (a : Vec n) (p : K[X]) [Fact (Irreducible p)]
    (hp : p.coeff 0 ≠ 0) (v : Vec n) : AdjoinRoot p :=
  algebraMap K (AdjoinRoot p) (F.coeff v) *
    ((rootUnit p hp : (AdjoinRoot p)ˣ) : AdjoinRoot p) ^ line a v

theorem sum_blockTerms_eq (F : Laurent K n) (a : Vec n) (p : K[X]) [Fact (Irreducible p)]
    (hp : p.coeff 0 ≠ 0) (t : Finset (Vec n)) :
    (∑ v ∈ t, blockTerms F a p hp v) =
      lineEvalPoly a p hp (∑ v ∈ t, single v (F.coeff v)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  change _ = eval₂ (algebraMap K (AdjoinRoot p)) (rootUnit p hp)
    (spec a (single v (F.coeff v)))
  rw [spec_single, single_eq_C_mul_T, eval₂_C_mul_T, Units.val_zpow_eq_zpow_val]
  rfl

theorem sum_blockTerms (F : Laurent K n) (a : Vec n) (p : K[X]) [Fact (Irreducible p)]
    (hp : p.coeff 0 ≠ 0) (hd : p.toLaurent ∣ spec a F) :
    ∑ v ∈ F.coeff.support, blockTerms F a p hp v = 0 := by
  rw [sum_blockTerms_eq]
  have he : (∑ v ∈ F.coeff.support, single v (F.coeff v)) = F := sum_coeff_single F
  rw [he]
  exact lineEvalPoly_eq_zero_of_dvd hp hd

theorem blockTerms_ne_zero (F : Laurent K n) (a : Vec n) (p : K[X]) [Fact (Irreducible p)]
    (hp : p.coeff 0 ≠ 0) {v : Vec n} (hv : v ∈ F.coeff.support) :
    blockTerms F a p hp v ≠ 0 := by
  unfold blockTerms
  exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap K (AdjoinRoot p)).injective).mpr
    (Finsupp.mem_support_iff.mp hv)) (zpow_ne_zero _ (rootUnit p hp).ne_zero)

/-- The ambient family of lifts is fixed before choosing a direction or
a polynomial factor on that line. -/
theorem chart_family (F : Laurent K n) (W : Matrix (Fin r) (Fin n) ℤ) :
    ∃ S : Finset (Laurent K r), ∀ (a : Vec n) (p : K[X]) [Fact (Irreducible p)]
      (hp : p.coeff 0 ≠ 0), F ≠ 0 → p.toLaurent ∣ spec a F →
      (∀ t ⊆ F.coeff.support, MinimalSum (blockTerms F a p hp) t →
        ∀ v ∈ t, ∀ w ∈ t, ∃ u : Vec r, u ᵥ* W = w - v) →
      ∃ s ⊆ S, (∃ H ∈ s, H ≠ 0) ∧
        (∀ R : Laurent K r, (∀ H ∈ s, R ∣ H) → chartPull W R ∣ F) ∧
        (∀ H ∈ s, p.toLaurent ∣ spec (W *ᵥ a) H) := by
  classical
  choose! H U hu he using fun t => chart_lift W t F.coeff
  let S := F.coeff.support.powerset.image H
  refine ⟨S, ?_⟩
  intro a p _ hp hF hd hblock
  let s := S.filter fun P => p.toLaurent ∣ spec (W *ᵥ a) P
  have common (R : Laurent K r) (hR : ∀ P ∈ s, R ∣ P) : chartPull W R ∣ F := by
    have hsum : (∑ v ∈ F.coeff.support, single v (F.coeff v)) = F := sum_coeff_single F
    rw [← hsum]
    apply minimal_sum_dvd (fun v => single v (F.coeff v)) (sum_blockTerms F a p hp hd)
    intro t ht hm
    have hc := hblock t ht hm
    have hunit := hu t hc
    have hfac := he t hc
    have heval := hm.2.1
    rw [sum_blockTerms_eq, lineEvalPoly_eq_zero_iff, hfac, map_mul, spec_chartPull] at heval
    have hmem : H t ∈ s := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_image_of_mem H (Finset.mem_powerset.mpr ht), ?_⟩
      exact heval.trans (associated_unit_mul_left _ _ (hunit.map _)).dvd
    rw [hfac]
    exact dvd_mul_of_dvd_right (map_dvd _ (hR _ hmem)) _
  refine ⟨s, Finset.filter_subset _ _, ?_, common, fun H hH => (Finset.mem_filter.mp hH).2⟩
  by_contra! hz
  have hd0 := common 0 (fun P hP => by rw [hz P hP])
  rw [map_zero, zero_dvd_iff] at hd0
  exact hF hd0

end Schinzel
