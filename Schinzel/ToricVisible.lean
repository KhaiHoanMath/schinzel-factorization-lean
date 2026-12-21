module

public import Schinzel.CoreWidth
public import Schinzel.PowerAvoid

@[expose] public section

/-!
# Detecting nontorsion factors by lines

A visible factor has a nontorsion zero on at least one line on which it
does not vanish identically. A proper power map cannot preserve such a
factor, even if its affine rank is smaller than the ambient rank.
-/

namespace Schinzel

open Matrix LaurentPolynomial

variable {K : Type*} [Field K] {n : ℕ} {H : Laurent K n}

/-- A nonzero specialization of H has a nontorsion root. -/
def Visible (H : Laurent K n) : Prop :=
  ∃ u : Vec n, spec u H ≠ 0 ∧ ¬ TorsionOnly (spec u H)

/-- The forward orbit of a nontorsion zero under a proper power
map is infinite, whereas the specialized Laurent polynomial is nonzero. -/
theorem Visible.not_dvd_power_pull (h : Visible H) {m : ℕ} (hm : 2 ≤ m) :
    ¬ H ∣ pull ((m:ℤ) • (1 : Mat n)) H := by
  classical
  intro hd
  obtain ⟨u,hu,ht⟩ := h
  apply ht
  apply (torsionOnly_iff hu).mpr
  intro x hx
  by_contra hn
  have hn' : ¬ IsOfFinOrder x := fun hx' => hn (isOfFinOrder_iff_pow_eq_one.mp hx')
  have hinj : Function.Injective (fun k : ℕ => (x : AlgebraicClosure K)^k) := by
    intro i j h
    apply (injective_pow_iff_not_isOfFinOrder.mpr hn')
    exact Units.ext (by simpa using h)
  obtain ⟨g,j,hg,he⟩ := exists_ordinary_shift hu
  have hg' : g ≠ 0 := by intro h; simp [h] at hg
  have ha : Associated (spec u H) g.toLaurent := by
    rw [he]
    exact associated_mul_unit_left _ _ (isUnit_T _)
  have hall (k : ℕ) : Polynomial.aeval ((x:AlgebraicClosure K)^(m^k)) g = 0 := by
    have hdiv := _root_.map_dvd (spec u) (dvd_iterated_power_pull hd k)
    have hy := eval₂_zero_of_dvd hdiv hx
    rw [spec_pull,Matrix.smul_mulVec,one_mulVec,eval₂_scaled_direction,zpow_natCast] at hy
    have hr := (ha.map (eval₂ (algebraMap K (AlgebraicClosure K)) (x^(m^k)))).eq_zero_iff.mp hy
    rwa [eval₂_toLaurent,Units.val_pow_eq_pow_val,← Polynomial.aeval_def] at hr
  refine Set.infinite_range_of_injective (hinj.comp (Nat.pow_right_injective hm))
    ((g.aroots (AlgebraicClosure K)).finite_toSet.subset ?_)
  rintro _ ⟨k,rfl⟩
  exact Polynomial.mem_aroots.mpr ⟨hg',hall k⟩

end Schinzel
