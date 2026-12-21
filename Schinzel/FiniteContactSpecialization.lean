module

public import Schinzel.FiniteContactGroups
public import Schinzel.ProjectedGcd
public import Schinzel.RamHeight

@[expose] public section

/-!
# Applying the local estimate to a root of the specialization

The budget is stated in the field of the root. The witnesses for a
critical point may lie in an arbitrary algebraically closed valued
extension. No completion of the root field is needed.
-/

noncomputable section
namespace Schinzel.FiniteContact

open NumberField LaurentPolynomial Finset Real

variable {K L ι : Type*} [Field K] [Field L] {s : Finset ι} {a b : ι → ℤ}
  {c : ι → K} {x : K} {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) {E : ℝ} {q : ℕ}

/-- The quantities charged at a root and a place before assignment.
The logarithmic slope condition includes the cost of making all
monomials integral by division by the largest one. -/
structure Allowance (v : AbsoluteValue K ℝ) (s : Finset ι) (a b : ι → ℤ) (c : ι → K)
    (x : K) (q : ℕ) (E : ℝ) : Prop where
  positive : 0 ≤ E
  gcd : -log (v (q:K)) ≤ E
  factorial : -log (v (s.card.factorial:K)) ≤ E
  subsum : ∀ I : Finset ι, I.Nonempty → I ⊂ s → -log (v (∑ i ∈ I, values a c x i)) ≤ E
  slope : ∀ i ∈ s, log (v (x ^ a i)) - log (v (FiniteContact.slope s b (values a c x))) ≤ E

theorem values_map (φ : K →+* L) (a : ι → ℤ) (c : ι → K) (x : K) (i : ι) :
    values a (fun i => φ (c i)) (φ x) i = φ (values a c x i) := by
  rw [values,values,map_mul,map_zpow₀]

theorem slope_map (φ : K →+* L) (a : ι → ℤ) (w : ι → K) :
    slope s a (fun i => φ (w i)) = φ (slope s a w) := by
  simp only [slope,map_sum,map_mul,map_intCast]

theorem response_map (φ : K →+* L) (a : ι → ℤ) (c : ι → K) (x : K) :
    response s a (fun i => φ (c i)) (φ x) = φ (response s a c x) := by
  simp only [response,map_sum,map_mul,map_intCast,map_zpow₀]

theorem Allowance.map (h : Allowance v s a b c x q E) (φ : K →+* L)
    {w : AbsoluteValue L ℝ} (he : ∀ y, w (φ y) = v y) :
    Allowance w s a b (fun i => φ (c i)) (φ x) q E := by
  refine ⟨h.positive,?_,?_,?_,?_⟩
  · rw [← map_natCast φ,he]; exact h.gcd
  · rw [← map_natCast φ,he]; exact h.factorial
  · intro I hi hs
    simp only [values_map,← map_sum,he]
    exact h.subsum _ hi hs
  · intro i hi
    have hval : values a (fun i => φ (c i)) (φ x) = fun i => φ (values a c x i) :=
      funext (values_map φ a c x)
    rw [hval, slope_map,← map_zpow₀,he,he]
    exact h.slope i hi

theorem minimal_map (hm : MinimalSum (values a c x) s) (φ : K →+* L) :
    MinimalSum (values a (fun i => φ (c i)) (φ x)) s := by
  refine ⟨hm.1,?_,?_⟩
  · simp only [values_map,← map_sum,hm.2.1,map_zero]
  · intro I hi hs
    simp only [values_map,← map_sum]
    exact (map_ne_zero_iff _ φ.injective).mpr (hm.2.2 I hi hs)

include hv

theorem normalized_local [CharZero K] [IsAlgClosed K]
    (he : q = (s ×ˢ s).gcd (fun p => (a p.1 - a p.2).natAbs)) (hq : 0 < q)
    (hsep : Set.InjOn a s) (hc : ∀ i ∈ s, c i ≠ 0) (hint : ∀ i ∈ s, v (c i) ≤ 1)
    (hx : x ≠ 0) (hm : MinimalSum (values a c x) s)
    (ha : response s a c x ≠ 0) (hb : slope s b (values a c x) ≠ 0)
    (h : Allowance v s a b c x q E) :
    max 0 (-log (v (response s a c x))) ≤ 3 * s.card * E ∨
      ∃ (t u : K) (j : ℕ), Assigned v s a b c x t u ∧ Order s a b c t u j ∧
        max 0 (-log (v (response s a c x))) ≤
          3 * s.card * E + s.card * (-log (v (t/x-1))) := by
  obtain ⟨l,hl,hmax⟩ := exists_max_image s (fun i => v (x ^ a i)) hm.1
  let r := (x ^ a l)⁻¹
  have hn : x ^ a l ≠ 0 := zpow_ne_zero _ hx
  have hr : r ≠ 0 := inv_ne_zero hn
  have hw (i : ι) (hi : i ∈ s) : v (r * values a c x i) ≤ 1 := by
    rw [values,map_mul,map_mul,show r = _ from rfl,map_inv₀,inv_mul_le_iff₀ (v.pos hn),mul_one]
    exact (mul_le_of_le_one_left (v.nonneg _) (hint i hi)).trans (hmax i hi)
  have he' : -log (v (r * slope s b (values a c x))) ≤ E := by
    rw [map_mul,log_mul (v.pos hr).ne' (v.pos hb).ne',show r = _ from rfl,map_inv₀,log_inv]
    linarith only [h.slope l hl]
  rcases finite_local hv hx he hq hm.2.1 (fun I hi hs => hm.2.2 I hs hi) hr hw ha hb
    h.positive h.subsum he' h.gcd h.factorial with h|⟨t,u,hass,hle⟩
  · exact Or.inl h
  obtain ⟨j,ho⟩ := hass.order hv hsep hc
  exact Or.inr ⟨t,u,j,hass,ho,hle⟩

end Schinzel.FiniteContact
