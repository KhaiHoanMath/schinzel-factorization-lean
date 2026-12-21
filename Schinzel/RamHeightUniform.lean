module

public import Schinzel.RamHeightTotal
public import Schinzel.ArchJetHeight

@[expose] public section

/-!
# Uniform bounds for a reduced Laurent plane

Assume BC ≤ LM and M ≤ N. Here L depends on the original support,
and M is the ratio of the size of the line to the length of the
omitted relation. Under the bound H ≤ L log N on log frequencies
the pencil cost is at most a constant times M log N. All constants
are independent of the number field containing the points.
-/

noncomputable section
namespace Schinzel.Critical.Chart
open Arch Finset Real

variable {K ι : Type*} [Field K] [NumberField K] {s : Finset ι} {a b : ι → ℤ}
  {B C : ℕ} (D : Critical.Chart s a b B C) {N M L H : ℝ}

private theorem size_le (k : ℕ) (hB : 1 ≤ B) (hC : 1 ≤ C) (hBC : (B:ℝ)*C ≤ L*M) :
    (↑((k*B+1)*(k*C+1):ℕ):ℝ) ≤ ((k:ℝ)+1)^2 * (L*M) := by
  have h (n : ℕ) (hn : 1 ≤ n) : k*n+1 ≤ (k+1)*n := by
    rw [add_mul,one_mul]
    exact Nat.add_le_add_left hn _
  calc
    _ ≤ (↑(((k+1)*B)*((k+1)*C):ℕ):ℝ) := Nat.cast_le.mpr (Nat.mul_le_mul (h _ hB) (h _ hC))
    _ = ((k:ℝ)+1)^2 * ((B:ℝ)*C) := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hBC (sq_nonneg _)

theorem area_le (hB : 1 ≤ B) (hC : 1 ≤ C) (hBC : (B:ℝ)*C ≤ L*M) :
    (↑((4*B+1)*(4*C+1):ℕ):ℝ) ≤ (25*L)*M := by
  rw [mul_assoc (25:ℝ)]
  convert size_le 4 hB hC hBC using 1; norm_num

theorem log_size_le {R : ℝ} (hL : 1 ≤ L) (hM : M ≤ N) (hN : 1 ≤ log N)
    (hpos : 0 < N) (hR : 0 ≤ R) (hr : R ≤ (81*L)*M) :
    log (R+1) ≤ (81*L+2)*log N := by
  have hn : 1 ≤ N := by rw [← Real.log_nonneg_iff hpos]; exact zero_le_one.trans hN
  have hl : 0 < L := zero_lt_one.trans_le hL
  have hle : R+1 ≤ (81*L+1)*N := by
    rw [add_mul,one_mul]
    exact add_le_add (hr.trans (mul_le_mul_of_nonneg_left hM (by positivity))) hn
  refine (log_le_log (by positivity) hle).trans ?_
  rw [log_mul (by positivity) hpos.ne']
  have hh : log (81*L+1) ≤ (81*L+1)*log N :=
    (log_le_self (by positivity)).trans (le_mul_of_one_le_right (by positivity) hN)
  linarith

def totalConstant (s : Finset ι) (d : ι → ℚ) (L : ℝ) : ℝ :=
  2 * s.card * (81 * L) * (81*L+2 + log 2 + (∑ i ∈ s, rationalCost (d i)) +
    s.card * (L + log (1+s.card)))

theorem total_le (d : ι → ℚ) (hB : 1 ≤ B) (hC : 1 ≤ C) (hL : 1 ≤ L)
    (hM : M ≤ N) (hN : 1 ≤ log N) (hpos : 0 < N) (hBC : (B:ℝ)*C ≤ L*M) (hH : H ≤ L*log N) :
    D.total (fun i => algebraMap ℚ K (d i)) H ≤ totalConstant s d L * M * log N := by
  let R : ℝ := ↑((8*B+1)*(8*C+1):ℕ)
  let A := ∑ i ∈ s, rationalCost (d i)
  have hR : 0 ≤ R := Nat.cast_nonneg _
  have hA : 0 ≤ A := sum_nonneg fun i _ => rationalCost_nonneg _
  have hl : 0 < L := zero_lt_one.trans_le hL
  have hr : R ≤ 81*L*M := by
    rw [mul_assoc (81:ℝ)]
    convert size_le 8 hB hC hBC using 1; norm_num
  have hw : 0 ≤ log (1 + s.card) := log_nonneg (by simp)
  have ht : 0 ≤ log 2 := log_nonneg (by norm_num)
  have hf : (∑ i ∈ s, pointHeight (algebraMap ℚ K (d i))) ≤ A * log N :=
    (sum_le_sum fun i _ => height_rational K (d i)).trans (le_mul_of_one_le_right hA hN)
  have h₀ := add_le_add (add_le_add (log_size_le hL hM hN hpos hR hr)
    (le_mul_of_one_le_right ht hN)) (add_le_add hf (mul_le_mul_of_nonneg_left
      (add_le_add hH (le_mul_of_one_le_right hw hN)) (Nat.cast_nonneg (α := ℝ) s.card)))
  have h₁ : 0 ≤ log N := zero_le_one.trans hN
  have h₂ := (mul_le_mul_of_nonneg_left h₀ hR).trans
    (mul_le_mul_of_nonneg_right hr (by positivity))
  unfold total Pencil.cost totalConstant
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂
    (Nat.cast_nonneg (α := ℝ) s.card)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  unfold A
  ring

end Schinzel.Critical.Chart
