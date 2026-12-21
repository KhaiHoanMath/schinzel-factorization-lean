module

public import Schinzel.PencilHeightChart
public import Schinzel.ArchRectangle

@[expose] public section

/-!
# The omitted character in the original torus

Return from the two reduced coordinates to the ambient torus.  A row
dual to the transverse direction recovers S.  The height cost of the
coordinates contains no factor from the length of this row.
-/

noncomputable section
namespace Schinzel.Critical
open Finset Matrix

variable {K α : Type*} [Field K] {m : ℕ} {T S : K}

/-- The j-th original torus coordinate on the two-dimensional plane. -/
def coord (u h : Vec m) (T S : K) (j : Fin m) := T ^ u j * S ^ h j

theorem coord_ne (u h : Vec m) (ht : T ≠ 0) (hs : S ≠ 0) (j : Fin m) :
    coord u h T S j ≠ 0 := mul_ne_zero (zpow_ne_zero _ ht) (zpow_ne_zero _ hs)

theorem coord_prod (u h v : Vec m) (ht : T ≠ 0) (hs : S ≠ 0) :
    ∏ j, coord u h T S j ^ v j = T ^ line u v * S ^ line h v := by
  suffices ∀ I : Finset (Fin m), ∏ j ∈ I, coord u h T S j ^ v j =
      T ^ (∑ j ∈ I, v j * u j) * S ^ (∑ j ∈ I, v j * h j) from this univ
  intro I
  induction I using Finset.induction_on with
  | empty => simp
  | @insert j I hj ih =>
    rw [prod_insert hj, ih, sum_insert hj, sum_insert hj, zpow_add₀ ht,
      zpow_add₀ hs, mul_comm (v j) (u j), mul_comm (v j) (h j), _root_.zpow_mul, _root_.zpow_mul,
      coord, mul_zpow]
    ring

theorem coord_recovers {u h v : Vec m} (hu : line u v = 0) (hh : line h v = 1)
    (ht : T ≠ 0) (hs : S ≠ 0) :
    S = ∏ j, coord u h T S j ^ v j := by
  rw [coord_prod _ _ _ ht hs, hu, hh, zpow_zero, zpow_one, one_mul]

theorem dual_recovers {A E : Mat (m+1)} (he : A*E = 1) (i : Fin m)
    (ht : T ≠ 0) (hs : S ≠ 0) :
    S = ∏ j, coord (E.col 0) (E.col i.succ) T S j ^ A i.succ j := by
  refine coord_recovers ?_ ?_ ht hs
  · change (A*E) i.succ 0 = 0
    rw [he, Matrix.one_apply_ne (Fin.succ_ne_zero i)]
  · change (A*E) i.succ i.succ = 1
    rw [he, Matrix.one_apply_eq]

variable {F : Laurent ℚ m} {u h b c : Vec m} {σ τ κ l : ℤ}

/-- Height of all the ambient coordinates, recovered from a weighted
height estimate in a reduced basis. -/
theorem sum_coord_height [NumberField K] [Fintype α] {t s : α → K} {R : ℝ}
    (hF : 0 < m * F.coeff.support.sup radius)
    (hu : u = σ • b + τ • c) (hh : h = κ • b + l • c)
    (hd : σ*l-τ*κ = 1 ∨ σ*l-τ*κ = -1)
    (ht : ∀ r, t r ≠ 0) (hs : ∀ r, s r ≠ 0)
    (hR : let D := Chart.of_basis F u h b c σ τ κ l hu hh hd
          ∑ r, (((m * F.coeff.support.sup radius * radius b:ℕ):ℝ) *
            pointHeight (D.X (t r) (s r)) +
            ((m * F.coeff.support.sup radius * radius c:ℕ):ℝ) *
            pointHeight (D.Y (t r) (s r))) ≤ R) :
    ∑ r, ∑ j, pointHeight (coord u h (t r) (s r) j) ≤ (m:ℝ) * R := by
  let D := Chart.of_basis F u h b c σ τ κ l hu hh hd
  have he (r : α) (j : Fin m) :
      D.X (t r) (s r) ^ b j * D.Y (t r) (s r) ^ c j = coord u h (t r) (s r) j := by
    rw [D.monomial (ht r) (hs r)]
    have h₁ : u j = D.u*b j+D.v*c j := congrFun hu j
    have h₂ : h j = D.w*b j+D.z*c j := congrFun hh j
    rw [coord, h₁, h₂]
  have hm (d : Vec m) (j : Fin m) (_ : j ∈ univ) :
      (d j).natAbs ≤ m * F.coeff.support.sup radius * radius d :=
    (inBox_radius d j).trans (Nat.le_mul_of_pos_left _ hF)
  have hc := D.sum_coordinate_height univ b c (hm b) (hm c) (t := t) (u := s) hR
  simpa only [he, card_univ, Fintype.card_fin] using hc

end Schinzel.Critical
