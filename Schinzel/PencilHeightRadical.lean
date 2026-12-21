module

public import Schinzel.PencilHeightBasis
public import Schinzel.WittCriticalValues

@[expose] public section

/-!
# Heights and radicals of the omitted character

At each point use the residue field of that point. Its normalized
height agrees with the height after any extension. The radical is
taken in the residue field itself. A large character exponent costs
a factor in the ordinary height only.
-/

noncomputable section
namespace Schinzel.Critical
open Finset
open Schinzel.Witt.ArithmeticPlaces Schinzel.Witt.LineAtlas

variable {m : ℕ} {u h v : Vec m} {R : ℝ}

/-- The estimates for an arbitrary list of critical values. The base
field is allowed to vary, even among points with the same value. -/
theorem sum_S_of_coordinates {α : Type*} (I : Finset α)
    {K : α → Type} [∀ r, Field (K r)] [∀ r, NumberField (K r)]
    {t s : ∀ r, K r}
    (hu : line u v = 0) (hh : line h v = 1)
    (ht : ∀ r ∈ I, t r ≠ 0) (hs : ∀ r ∈ I, s r ≠ 0)
    (hR : ∑ r ∈ I, ∑ j, pointHeight (coord u h (t r) (s r) j) ≤ R) :
    (∑ r ∈ I, pointHeight (s r)) ≤ (radius v:ℝ) * R ∧
    (∑ r ∈ I, divisorRadical (s r)) ≤ 2 * R := by
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg _))
    rw [mul_sum]
    refine sum_le_sum fun r hr ↦ ?_
    rw [show pointHeight (s r) =
      pointHeight (∏ j, coord u h (t r) (s r) j ^ v j) from
        congrArg pointHeight (coord_recovers hu hh (ht r hr) (hs r hr))]
    exact height_monomial univ (coord u h (t r) (s r)) v
      (fun j _ ↦ Nat.cast_le.mpr (inBox_radius v j))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hR (by norm_num : (0:ℝ) ≤ 2))
    rw [mul_sum]
    refine sum_le_sum fun r hr ↦ ?_
    rw [show divisorRadical (s r) =
      divisorRadical (∏ j, coord u h (t r) (s r) j ^ v j) from
        congrArg divisorRadical (coord_recovers hu hh (ht r hr) (hs r hr))]
    exact divisorRadical_prod_zpow_le_height univ
      (fun j _ ↦ coord_ne u h (ht r hr) (hs r hr) j) v

/-- For points in a common number field, use the weighted bound on the
reduced coordinates directly. -/
theorem sum_S_of_basis {α K : Type} [Field K] [NumberField K] [Fintype α]
    {F : Laurent ℚ m} {b c : Vec m} {σ τ κ l : ℤ} {t s : α → K}
    (hF : 0 < m * F.coeff.support.sup radius)
    (hu : u = σ • b + τ • c) (hh : h = κ • b + l • c)
    (hd : σ*l-τ*κ = 1 ∨ σ*l-τ*κ = -1)
    (hv : line u v = 0) (hv' : line h v = 1)
    (ht : ∀ r, t r ≠ 0) (hs : ∀ r, s r ≠ 0)
    (hR : let D := Chart.of_basis F u h b c σ τ κ l hu hh hd
          ∑ r, (((m * F.coeff.support.sup radius * radius b:ℕ):ℝ) *
            pointHeight (D.X (t r) (s r)) +
            ((m * F.coeff.support.sup radius * radius c:ℕ):ℝ) *
            pointHeight (D.Y (t r) (s r))) ≤ R) :
    (∑ r, pointHeight (s r)) ≤ (radius v:ℝ) * (m * R) ∧
    (∑ r, divisorRadical (s r)) ≤ 2 * (m * R) :=
  sum_S_of_coordinates univ (K := fun _ => K) (t := t) (s := s) hv hv'
    (fun r _ ↦ ht r) (fun r _ ↦ hs r) (sum_coord_height hF hu hh hd ht hs hR)

end Schinzel.Critical
