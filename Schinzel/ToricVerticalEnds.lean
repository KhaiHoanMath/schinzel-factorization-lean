module

public import Schinzel.ToricLocalSplitting
public import Schinzel.IntermediateCrossings

@[expose] public section

/-!
# The two local equations of the derivative resultant

Write y for the longitudinal parameter and t for the transverse one.
The least and greatest exponents of y already occur at t = 0.
At zero the local equation is y^a times a unit. At infinity put
v = 1/y. Multiplication by v^b makes the equation a unit in K[[v,t]].
-/

noncomputable section
namespace Schinzel.Toric
open Polynomial

variable {K : Type*} [Field K] {D : Polynomial (K[X])}

/-- Coefficients of v^b D(1/v,t), indexed with t in the first slot
and v in the second. This formula is used when deg_y D ≤ b. -/
def atReciprocal (D : Polynomial (K[X])) (b : ℕ) :
    MvPowerSeries (Option Unit) K := fun n =>
  if n (some ()) ≤ b then (D.coeff (n none)).coeff (b-n (some ())) else 0

private theorem central_nonzero (h : PreservesSupport D) (hn : D ≠ 0) : D.coeff 0 ≠ 0 := by
  intro he
  apply hn
  ext r m
  rw [coeff_zero,coeff_zero]
  exact not_ne_iff.mp fun hr => h m r hr (by rw [he,coeff_zero])

theorem PreservesSupport.at_infinity (h : PreservesSupport D) (hn : D ≠ 0) :
    ∃ b : ℕ, (∀ j, (D.coeff j).natDegree ≤ b) ∧ IsUnit (atReciprocal D b) := by
  let b := (D.coeff 0).natDegree
  refine ⟨b,fun j => natDegree_le_iff_coeff_eq_zero.mpr ?_,?_⟩
  · intro i hi
    exact not_ne_iff.mp fun hh => h i j hh (coeff_eq_zero_of_natDegree_lt hi)
  rw [MvPowerSeries.isUnit_iff_constantCoeff,isUnit_iff_ne_zero,
    ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  change (if 0 ≤ b then (D.coeff 0).coeff (b-0) else 0) ≠ 0
  rw [ite_eq_left (Nat.zero_le _),Nat.sub_zero]
  exact leadingCoeff_ne_zero.mpr (central_nonzero h hn)

theorem PreservesSupport.at_zero (h : PreservesSupport D) (hn : D ≠ 0) :
    ∃ (a : ℕ) (u : MvPowerSeries (Option Unit) K), IsUnit u ∧
      localSeries (RingHom.id K) D = MvPowerSeries.monomial (seriesIndex a 0) 1 * u := by
  classical
  let H := localSeries (RingHom.id K) D
  have hex : ∃ i, (D.coeff 0).coeff i ≠ 0 :=
    ⟨_,leadingCoeff_ne_zero.mpr (central_nonzero h hn)⟩
  let a := Nat.find hex
  let d := seriesIndex a 0
  have hd : MvPowerSeries.coeff d H ≠ 0 := by
    unfold H d
    rw [localSeries_coeff_index]
    exact Nat.find_spec hex
  have hle (n) (hh : MvPowerSeries.coeff n H ≠ 0) : d ≤ n := by
    unfold H at hh
    rw [localSeries_coeff,cornerBase_coeff,RingHom.id_apply] at hh
    have ha : a ≤ n (some ()) := Nat.find_min' hex (h _ _ hh)
    intro i
    cases i with
    | none => simp [d,seriesIndex]
    | some u => cases u; simpa [d,seriesIndex] using ha
  let u : MvPowerSeries (Option Unit) K := fun n => MvPowerSeries.coeff (n+d) H
  have hu (n) : MvPowerSeries.coeff n u = MvPowerSeries.coeff (n+d) H := rfl
  refine ⟨a,u,?_,?_⟩
  · rw [MvPowerSeries.isUnit_iff_constantCoeff,isUnit_iff_ne_zero,
      ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,hu,zero_add]
    exact hd
  change H = MvPowerSeries.monomial d 1 * u
  ext n
  rw [MvPowerSeries.coeff_monomial_mul]
  split
  next h => rw [hu,tsub_add_cancel_of_le h,one_mul]
  next h => exact not_ne_iff.mp fun hm => h (hle n hm)

/-- A splitting at each end is requested under a condition solely
at that end. The transverse parameter plays no role in the monomial. -/
def VerticalSplitting (K : Type*) [Field K] : Prop :=
  ∀ P : Polynomial (Polynomial (K[X])), P.Monic → 2 ≤ P.natDegree →
    let A := P.resultant P.derivative
    ((∃ (a : ℕ) (u : MvPowerSeries (Option Unit) K), IsUnit u ∧
      localSeries (RingHom.id K) A = MvPowerSeries.monomial (seriesIndex a 0) 1 * u) →
        SplitAtZero P) ∧
    ((∃ b : ℕ, (∀ j, (A.coeff j).natDegree ≤ b) ∧ IsUnit (atReciprocal A b)) →
        SplitAtInfinity P)

theorem VerticalSplitting.ends (h : VerticalSplitting K) : TwoEndSplitting K := by
  intro P hm hd hn hs
  have h' := h P hm hd
  exact ⟨h'.1 (hs.at_zero hn),h'.2 (hs.at_infinity hn)⟩

theorem VerticalSplitting.regularity [CharZero K] (h : VerticalSplitting K) :
    EndRegularity K := h.ends.regularity

end Schinzel.Toric
