module

public import Schinzel.ArchOrbitBound
public import Schinzel.WittOtherContacts

@[expose] public section

/-!
# Charging the archimedean contact to the Witt estimate

The contact in the logarithmic group estimate is exactly the
archimedean term in the arithmetic excess. The empty finite set
suffices here. The finite-place argument may use the same excess
with its own multiplicities.
-/

namespace Schinzel.Arch
open Real Finset NumberField Module
open Schinzel.Witt Schinzel.Witt.LineAtlas Schinzel.Witt.ArithmeticPlaces

variable {ι : Type*} {s : Finset ι} {n : ι → ℤ} {c : ι → ℂ}
variable {K : Type} [Field K] [NumberField K] {x : K} {H : ℝ} {V : Finset (Mark ι)}

theorem contact_le_excess (hx : x ≠ 0) :
    contact x ≤ height (x-1) - numeratorRadical (x-1) := by
  have h := contactWeight_le hx ∅ ∅ (fun _ h _ => h)
  have hb : badWeight (∅ : Finset (FinitePlace K)) = 0 := by simp [badWeight]
  have he : contact x = archContact x := rfl
  rw [hb,← he] at h
  linarith only [h,contactWeight_nonneg x ∅]

/-- Express S as a character of coordinates with small heights. -/
structure CharacterData (x : K) where
  Index : Type
  support : Finset Index
  z : Index → K
  a : Index → ℤ
  R : ℕ
  U : ℝ
  D : ℝ
  nonzero : ∀ i ∈ support, z i ≠ 0
  equation : x = ∏ i ∈ support, z i ^ a i
  scale : 4 ≤ R
  positive : 0 ≤ U
  size : ∀ i ∈ support, ((a i).natAbs:ℝ) ≤ U
  degree_bound : 1 + log (degree K) ≤ D

namespace CharacterData

noncomputable def price (p : CharacterData x) : ℝ :=
  (40+18*(6*(16+denominatorConstant))) *
    ((p.U/p.R + 2*(p.R:ℝ)^3) * (∑ i ∈ p.support, pointHeight (p.z i)) +
      (p.R:ℝ)^(32^18 : ℕ)*(p.D^(32^18 : ℕ) + logRootDiscr K))

theorem bound (p : CharacterData x) (h : AffineVanishing K) :
    contact x ≤ p.price := by
  have hn : x ≠ 0 := p.equation.trans_ne (prod_ne_zero_iff.mpr
    fun i hi => zpow_ne_zero _ (p.nonzero i hi))
  refine (contact_le_excess hn).trans ?_
  have he := critical_excess h p.support p.z p.a p.nonzero p.scale p.positive p.size p.degree_bound
  conv_lhs => rw [p.equation]
  exact he

end CharacterData

namespace Catalogue

theorem witt_bound (U : Catalogue s n c V) (hH : 1 ≤ H)
    (hn : ∀ i ∈ s, ‖(n i:ℂ)‖ ≤ exp H)
    (hm : ∀ i ∈ U.support, ∀ j ∈ s, ‖((U.orbit i).m j:ℂ)‖ ≤ exp H)
    (hj : ∀ i ∈ U.support, (U.orbit i).j ≤ s.card)
    (p : ∀ i, CharacterData (U.orbit i).S)
    (h : ∀ i ∈ U.support, AffineVanishing (U.K i)) :
    U.total H ≤ orbitConstant s.card * H * U.degrees + 6*U.heights +
      ∑ i ∈ U.support, (finrank ℚ (U.K i):ℝ) * (p i).price := by
  apply (U.total_le hH hn hm hj).trans
  exact add_le_add le_rfl (sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left ((p i).bound (h i hi)) (Nat.cast_nonneg _))

end Catalogue
end Schinzel.Arch
