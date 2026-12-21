module

public import Schinzel.IntermediateSeriesSupport
public import Mathlib.RingTheory.MvPowerSeries.Inverse

@[expose] public section

/-!
# The normal crossing condition at the chosen corner

The least exponent in the support is found by minimizing total
degree. Its monomial divides the entire series. The quotient has a
nonvanishing constant term.
-/

noncomputable section
namespace Schinzel.Toric
open MvPowerSeries
open scoped Matrix

variable {K L : Type*} [Field K] [Field L] {σ : Type*}

def NormalCrossings (f : MvPowerSeries σ L) : Prop :=
  ∃ (n : σ →₀ ℕ) (u : MvPowerSeries σ L), IsUnit u ∧ f = monomial n 1 * u

lemma normalCrossings_of_least {f : MvPowerSeries σ L} {d : σ →₀ ℕ}
    (hd : coeff d f ≠ 0) (hle : ∀ n, coeff n f ≠ 0 → d ≤ n) : NormalCrossings f := by
  classical
  let u : MvPowerSeries σ L := fun n => coeff (n+d) f
  have hu (n : σ →₀ ℕ) : coeff n u = coeff (n+d) f := rfl
  refine ⟨d,u,?_,?_⟩
  · rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero,← coeff_zero_eq_constantCoeff_apply,hu,
      zero_add]
    exact hd
  ext n
  rw [coeff_monomial_mul]
  split
  next h => rw [hu,tsub_add_cancel_of_le h,one_mul]
  next h => exact not_ne_iff.mp fun hn => h (hle n hn)

lemma normalCrossings_of_ordered {f : MvPowerSeries (Option Unit) L}
    (hf : f ≠ 0) (ho : ∀ m, coeff m f ≠ 0 → ∀ n, coeff n f ≠ 0 → m ≤ n ∨ n ≤ m) :
    NormalCrossings f := by
  classical
  have he : ∃ k : ℕ, ∃ n, coeff n f ≠ 0 ∧ n none + n (some ()) = k := by
    by_contra! h
    apply hf
    ext n
    rw [map_zero]
    exact not_ne_iff.mp fun hn => h _ n hn rfl
  obtain ⟨d,hd,hk⟩ := Nat.find_spec he
  refine normalCrossings_of_least hd fun n hn => ?_
  rcases ho d hd n hn with h|h
  · exact h
  have hmin : Nat.find he ≤ n none + n (some ()) := Nat.find_min' he ⟨n,hn,rfl⟩
  have h₀ := h none
  have h₁ := h (some ())
  intro t
  cases t with
  | none => omega
  | some u =>
    have h₁' : d (some ()) ≤ n (some ()) := by omega
    exact Subsingleton.elim () u ▸ h₁'

theorem localSeries_crossings (ι : K →+* L) (F : Polynomial (Polynomial K))
    (hf : cornerBase F ≠ 0) (ho : Ordered (cornerBase F)) :
    NormalCrossings (localSeries ι F) := by
  have hn : F ≠ 0 := fun h => hf (h ▸ map_zero _)
  refine normalCrossings_of_ordered ((map_ne_zero_iff _ (localSeries_injective ι)).mpr hn) ?_
  intro d hd n hn
  rw [localSeries_coeff,map_ne_zero_iff _ ι.injective] at hd hn
  have hle {a b : Option Unit →₀ ℕ}
      (h : ![(a (some ()):ℤ),(a none:ℤ)] ≤ ![(b (some ()):ℤ),(b none:ℤ)]) : a ≤ b := by
    intro i
    cases i with
    | none => simpa using h 1
    | some u => cases u; simpa using h 0
  exact (ho _ (Finsupp.mem_support_iff.mpr hd) _ (Finsupp.mem_support_iff.mpr hn)).imp hle hle

end Schinzel.Toric
