module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Simultaneous approximation in complex boxes

Partition each real and imaginary coordinate into half-open intervals
of length one half. The indices of the resulting squares have a finite
product type, so two points in a sufficiently large family lie in the
same square at every coordinate.
-/

noncomputable section
namespace Schinzel
namespace ComplexBoxes

def count (B : ℝ) : ℕ := ⌊4 * B⌋₊ + 1

def index (B x : ℝ) (hx : |x| ≤ B) : Fin (count B) :=
  ⟨⌊2 * (x + B)⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (by linarith [(abs_le.mp hx).2]))⟩

theorem index_close {B x y : ℝ} {hx : |x| ≤ B} {hy : |y| ≤ B}
    (he : index B x hx = index B y hy) : |x - y| < 1 / 2 := by
  have h : ⌊2 * (x + B)⌋₊ = ⌊2 * (y + B)⌋₊ := congrArg Fin.val he
  have lx := Nat.floor_le (show 0 ≤ 2 * (x + B) by linarith [(abs_le.mp hx).1])
  have ly := Nat.floor_le (show 0 ≤ 2 * (y + B) by linarith [(abs_le.mp hy).1])
  have ux := Nat.lt_floor_add_one (2 * (x + B))
  have uy := Nat.lt_floor_add_one (2 * (y + B))
  rw [h] at lx ux
  rw [abs_lt]
  constructor <;> linarith

def square (B : ℝ) (z : ℂ) (hz : ‖z‖ ≤ B) : Fin (count B) × Fin (count B) :=
  (index B z.re ((Complex.abs_re_le_norm _).trans hz),
   index B z.im ((Complex.abs_im_le_norm _).trans hz))

theorem square_close {B : ℝ} {z w : ℂ} {hz : ‖z‖ ≤ B} {hw : ‖w‖ ≤ B}
    (he : square B z hz = square B w hw) : ‖z - w‖ < 1 := by
  have h := Prod.mk.inj he
  apply lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _)
  rw [Complex.sub_re, Complex.sub_im]
  linarith [index_close h.1, index_close h.2]

theorem count_le {B : ℝ} (hb : 1 ≤ B) : (count B : ℝ) ≤ 16 * B := by
  rw [count, Nat.cast_add, Nat.cast_one]
  linarith [Nat.floor_le (show 0 ≤ 4 * B by linarith)]

end ComplexBoxes
open ComplexBoxes

theorem complex_box_collision {ι Ω : Type*} [Fintype ι] [Fintype Ω]
    (z : Ω → ι → ℂ) (B : ι → ℝ) (hb : ∀ i, 1 ≤ B i)
    (hz : ∀ x i, ‖z x i‖ ≤ B i)
    (h : (∏ i, (16 * B i)^2) < (Fintype.card Ω : ℝ)) :
    ∃ x y : Ω, x ≠ y ∧ ∀ i, ‖z x i - z y i‖ < 1 := by
  classical
  let C := ∀ i, Fin (count (B i)) × Fin (count (B i))
  let f : Ω → C := fun x i => square _ _ (hz x i)
  have hc : (Fintype.card C : ℝ) ≤ ∏ i, (16 * B i)^2 := by
    simp only [C, Fintype.card_pi, Fintype.card_prod, Fintype.card_fin, Nat.cast_prod,
      Nat.cast_mul, sq]
    refine Finset.prod_le_prod₀ (fun i _ => mul_self_nonneg _) ?_
    intro i _
    exact mul_self_le_mul_self (Nat.cast_nonneg _) (count_le (hb i))
  have hcard : Fintype.card C < Fintype.card Ω := by exact_mod_cast hc.trans_lt h
  obtain ⟨x, y, hxy, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  exact ⟨x, y, hxy, fun i => square_close (congrFun he i)⟩

end Schinzel
