module

public import Schinzel.FiniteContactSpecialization
public import Schinzel.RamSimpleBudget

@[expose] public section

/-!
# The local alternative away from simple contacts

We work over the root field with the normalization by ideal norms.
Only after the costs have been specified is the absolute value
extended to its algebraic closure. A prime and a point satisfying
the good reduction conditions cannot have order-one contact here.
-/

noncomputable section
namespace Schinzel.FiniteContact

open NumberField Finset LaurentPolynomial Real

variable {n : ℕ} {K L : Type} [Field K] [NumberField K] [Field L]
  {F : Laurent ℚ n} {a b : Vec n} {x : Kˣ} {D E : ℝ}

def coefficients (K : Type*) [Field K] [CharZero K] (F : Laurent ℚ n) (i : Vec n) :=
  algebraMap ℚ K (F.coeff i)

theorem euler_value (F : Laurent ℚ n) (a b : Vec n) (x : Kˣ) :
    slope F.coeff.support (line b) (values (line a) (coefficients K F) (x:K)) =
      eval₂ (algebraMap ℚ K) x (spec a (euler (line b) F)) :=
  (eval_euler (algebraMap ℚ K) x a F (line b)).symm

theorem response_value (F : Laurent ℚ n) (a : Vec n) (x : Kˣ) :
    response F.coeff.support (line a) (coefficients K F) (x:K) =
      eval₂ (algebraMap ℚ K) x (spec a (euler (line a) F)) :=
  euler_value F a a x

/-- Only the nonunit and higher order alternatives remain. -/
def Other {L ι : Type*} [Field L] (v : AbsoluteValue L ℝ) (s : Finset ι) (a b : ι → ℤ) (c : ι → L)
    (t u : L) (j : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → s.card ≤ p → v (p:L) < 1 → v t = 1 →
    v (FiniteJet.jet s a (weight a b c t u) j) = 1 →
    v (transverse s a b c t u) = 1 → v (u-1) ≠ v (p:L)

/-- At a place without a simple contact the estimate uses one
actual algebraic critical point, of order strictly below t. -/
theorem regular_at_place [IsAlgClosed L]
    (w : FinitePlace K) (v : AbsoluteValue L ℝ) (hv : IsNonarchimedean v)
    (φ : K →+* L) (he : ∀ y, v (φ y) = w y)
    (hr : FullRank F) (hF : F ≠ 0) (ha : coordGcd a = 1) (hb : line b ≠ 0)
    (hsep : Set.InjOn (line a) F.coeff.support)
    (hint : ∀ i ∈ F.coeff.support, w (coefficients K F i) ≤ 1)
    (hreg : RamHeight.Regular F a x D)
    (h : Allowance w.val F.coeff.support (line a) (line b) (coefficients K F) (x:K)
      (projectedGcd F.coeff.support a) E)
    (hn : ¬ HasContact w F a x) :
    let y := eval₂ (algebraMap ℚ K) x (spec a (euler (line a) F))
    let s := F.coeff.support
    let c := fun i => φ (coefficients K F i)
    max 0 (-log (w y)) ≤ 3 * s.card * E ∨
      ∃ (t u : L) (j : ℕ), Assigned v s (line a) (line b) c (φ x) t u ∧
        Order s (line a) (line b) c t u j ∧ Other v s (line a) (line b) c t u j ∧
        max 0 (-log (w y)) ≤ 3 * s.card * E + s.card * (-log (v (t/φ x-1))) := by
  have : CharZero L := ⟨fun _ _ hl => Nat.cast_injective (R := K)
    (φ.injective (by rwa [map_natCast,map_natCast]))⟩
  let c := fun i => φ (coefficients K F i)
  have hc (i : Vec n) (hi : i ∈ F.coeff.support) : c i ≠ 0 :=
    (map_ne_zero_iff _ φ.injective).mpr ((map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr
      (Finsupp.mem_support_iff.mp hi))
  have hi (i : Vec n) (hi : i ∈ F.coeff.support) : v (c i) ≤ 1 :=
    (he _).trans_le (hint i hi)
  have hy : response F.coeff.support (line a) c (φ x) ≠ 0 := by
    unfold c
    rw [response_map,response_value]
    exact (map_ne_zero_iff _ φ.injective).mpr hreg.simple
  have hb' : slope F.coeff.support (line b) (values (line a) c (φ x)) ≠ 0 := by
    rw [show values (line a) c (φ x) =
      (fun i => φ (values (line a) (coefficients K F) (x:K) i)) from
        funext (values_map φ _ _ _),slope_map,euler_value]
    exact (map_ne_zero_iff _ φ.injective).mpr (hreg.rigid.euler_ne_zero hF hr hb)
  have hm : MinimalSum (values (line a) (coefficients K F) (x:K)) F.coeff.support :=
    hreg.minimal
  have h' := normalized_local hv rfl (hr.projectedGcd_bound ha).1 hsep hc hi
    ((map_ne_zero_iff _ φ.injective).mpr x.ne_zero) (minimal_map hm φ) hy hb' (h.map φ he)
  unfold c at h'
  rw [response_map,response_value,he] at h'
  rcases h' with h'|⟨t,u,j,hass,ho,hc'⟩
  · exact Or.inl h'
  refine Or.inr ⟨t,u,j,hass,ho,?_,hc'⟩
  intro p hp hsize hover ht hl hs heq
  exact hn ⟨L,inferInstance,v,φ,b,t,u,p,j,hv,he,
    hass.good ho hp hsize hover ht heq hi hl hs⟩

end Schinzel.FiniteContact
