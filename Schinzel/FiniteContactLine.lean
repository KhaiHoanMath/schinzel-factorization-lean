module

public import Schinzel.FiniteContactGood
public import Schinzel.FiniteContactDifferent
public import Schinzel.RootGap
public import Schinzel.Reduced

@[expose] public section

/-!
# The simple-contact contribution to (mv:finite)

At each place of the root field choose one contact witness in a
valued extension. The centre need not lie in the root field, and the
valued-field structure may depend on the place. The Euler derivative belongs to
the root field, so its valuation is an integer multiple of log N(w).
-/

noncomputable section
namespace Schinzel.FiniteContact

open NumberField LaurentPolynomial Finset

variable {n : ℕ} {K L : Type*} [Field K] [Field L]

theorem eval_euler (φ : K →+* L) (x : Lˣ) (a : Vec n) (F : Laurent K n) (l : Vec n →+ ℤ) :
    eval₂ φ x (spec a (euler l F)) =
      ∑ i ∈ F.coeff.support, φ (F.coeff i) * (x:L) ^ line a i * (l i:L) := by
  rw [eval₂_spec_sum]
  have hs : (euler l F).coeff.support ⊆ F.coeff.support := by
    intro i hi
    rw [Finsupp.mem_support_iff, euler_coeff] at hi
    exact Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hi)
  rw [sum_subset hs (fun i _ hi => by
    rw [Finsupp.notMem_support_iff.mp hi,map_zero,zero_mul])]
  refine sum_congr rfl fun i _ => ?_
  rw [euler_coeff,map_mul,map_intCast]
  ring

variable [NumberField K] {w : FinitePlace K} {a : Vec n} {F : Laurent ℚ n} {x : Kˣ}

/-- A place admitting a simple contact, with the original exponents
and coefficients. The absolute value in the ambient field is scaled
to extend w. -/
def GoodAt (L : Type*) [Field L] (w : FinitePlace K) (F : Laurent ℚ n)
    (a : Vec n) (x : Kˣ) : Prop :=
  ∃ (v : AbsoluteValue L ℝ) (φ : K →+* L) (b : Vec n) (t u : L) (p j : ℕ),
    IsNonarchimedean v ∧ (∀ z : K, v (φ z) = w z) ∧
    Good v F.coeff.support (line a) (line b) (fun i => φ (algebraMap ℚ K (F.coeff i)))
      (φ x) t u p j

/-- The contact equation concerns exactly R(β), with no extra factor
from the shift clearing negative exponents. -/
theorem equation_of_good (hx : eval₂ (algebraMap ℚ K) x (spec a F) = 0)
    (h : GoodAt L w F a x) :
    ∃ p j : ℕ, p.Prime ∧ 0 < j ∧
      w (eval₂ (algebraMap ℚ K) x (spec a (euler (line a) F))) ^ j = w (p:K) ^ (j-1) := by
  obtain ⟨v,φ,b,t,u,p,j,hv,he,good⟩ := h
  have : CharZero L := ⟨fun _ _ heq =>
    Nat.cast_injective (R := K) (φ.injective (by rwa [map_natCast,map_natCast]))⟩
  refine ⟨p,j,good.prime,good.positive,?_⟩
  rw [eval₂_spec_sum] at hx
  have hφ := congrArg φ hx
  simp only [map_sum,map_mul,map_zpow₀,map_zero] at hφ
  rw [eval_euler,← he,← he,map_sum,map_natCast]
  simp only [map_mul,map_zpow₀,map_intCast]
  exact sparse_equation hv good hφ

/-- Summing the simple contacts in the normalization by ideal norms
gives the coefficient one in front of the log discriminant. -/
theorem sum_good (S : Finset (FinitePlace K)) (hx : eval₂ (algebraMap ℚ K) x (spec a F) = 0)
    (h : ∀ w ∈ S, GoodAt L w F a x) :
    ∑ w ∈ S, max 0 (-Real.log
      (w (eval₂ (algebraMap ℚ K) x (spec a (euler (line a) F))))) ≤
        Real.log ((discr K).natAbs:ℝ) :=
  sum_simple S _ fun w hw => equation_of_good hx (h w hw)

end Schinzel.FiniteContact
