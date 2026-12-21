module

public import Schinzel.TransferRelations
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# A binary direction in the form Bv + w

Apply Dirichlet's theorem to the ratio of the smaller coordinate to the
absolute value of the larger one. This gives a positive denominator m
and a vector v with m a close to N v, where N is the radius of a.
Rounding N/m down costs at most one copy of v. The cubic lower bound
on N absorbs this error, even when m is as large as M.
-/

namespace Schinzel
open Matrix
open scoped Matrix

variable {M N m B : ℕ}

private theorem binary_dirichlet (y : ℤ) (hM : 0 < M) (hN : 0 < N) :
    ∃ (m : ℕ) (w : ℤ), 0 < m ∧ m ≤ M ∧
      ((m : ℤ)*y - (N : ℤ)*w).natAbs*M ≤ N := by
  obtain ⟨m, hm, hmM, he⟩ := Real.exists_nat_abs_mul_sub_round_le ((y : ℝ) / N) hM
  let w := round ((m : ℝ) * ((y : ℝ) / N))
  refine ⟨m, w, hm, hmM, ?_⟩
  have hN' : (0 : ℝ) < N := by positivity
  have hM' : (0 : ℝ) < M := by positivity
  have h : |(m : ℝ) * ((y : ℝ) / N) - w| * M ≤ 1 :=
    (le_div_iff₀ hM').mp (he.trans (one_div_le_one_div_of_le hM' (by linarith)))
  have hr : |(m : ℝ) * y - (N : ℝ) * w| * M ≤ N := by
    rw [show (m : ℝ)*y - (N : ℝ)*w = N * ((m : ℝ)*((y : ℝ)/N) - w) by
      field_simp, abs_mul, abs_of_pos hN', mul_assoc]
    exact (mul_le_mul_of_nonneg_left h hN'.le).trans_eq (mul_one _)
  have hi : |(m : ℤ)*y - (N : ℤ)*w| * M ≤ (N : ℤ) := by exact_mod_cast hr
  rw [← Int.natCast_natAbs] at hi
  exact_mod_cast hi

private theorem binary_largest (x : ℤ) (m : ℕ) (hx : x.natAbs = N) :
    ∃ v : ℤ, v.natAbs = m ∧ (m : ℤ)*x = (N : ℤ)*v := by
  by_cases hp : 0 ≤ x
  · refine ⟨m, by simp, ?_⟩
    rw [show x = (N : ℤ) by omega, mul_comm]
  · refine ⟨-(m : ℤ), by simp, ?_⟩
    rw [show x = -(N : ℤ) by omega]
    ring

private theorem binary_direction (a : Vec 2) (hM : 0 < M) (hN : 0 < radius a) :
    ∃ (m : ℕ) (v : Vec 2), 0 < m ∧ m ≤ M ∧
      (∃ i, (a i).natAbs = radius a ∧ (v i).natAbs = m) ∧
      ∀ i, ((m : ℤ)*a i - (radius a : ℤ)*v i).natAbs*M ≤ radius a := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin 2)).Nonempty) (fun j => (a j).natAbs)
  change radius a = (a i).natAbs at hi
  fin_cases i
  · obtain ⟨m, w, hm, hmM, he⟩ := binary_dirichlet (a 1) hM hN
    obtain ⟨v, hv, hx⟩ := binary_largest _ m hi.symm
    refine ⟨m, ![v,w], hm, hmM, ⟨0, hi.symm, hv⟩, ?_⟩
    intro j
    fin_cases j
    · change (m:ℤ) * a 0 = (radius a : ℤ)*v at hx
      change (↑m*a 0 - (↑(radius a) : ℤ)*v).natAbs*M ≤ _
      rw [hx]; simp
    · exact he
  · obtain ⟨m, w, hm, hmM, he⟩ := binary_dirichlet (a 0) hM hN
    obtain ⟨v, hv, hx⟩ := binary_largest _ m hi.symm
    refine ⟨m, ![w,v], hm, hmM, ⟨1, hi.symm, hv⟩, ?_⟩
    intro j
    fin_cases j
    · exact he
    · change (m:ℤ) * a 1 = (radius a : ℤ)*v at hx
      change (↑m*a 1 - (↑(radius a) : ℤ)*v).natAbs*M ≤ _
      rw [hx]; simp

/-- A parallel integral vector with a nonzero coordinate at the
maximum of a primitive direction has at least the same radius there. -/
private theorem binary_independent (a v : Vec 2) (ha : coordGcd a = 1)
    (hm : 0 < m) (hN : m < radius a) (i : Fin 2)
    (hi : (a i).natAbs = radius a) (hv : (v i).natAbs = m) :
    v 0 * a 1 ≠ v 1 * a 0 := by
  intro he
  have h (j k : Fin 2) : v j * a k = v k * a j := by
    fin_cases j <;> fin_cases k
    · rfl
    · exact he
    · exact he.symm
    · rfl
  have hg : m * coordGcd a = radius a * coordGcd v := by
    rw [← coordGcd_smul, ← coordGcd_smul]
    unfold coordGcd
    apply Finset.gcd_congr rfl
    intro j _
    simp only [Pi.smul_apply, smul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
    rw [← hv, ← hi, ← Int.natAbs_mul, h i j, Int.natAbs_mul, Nat.mul_comm]
  rw [ha, Nat.mul_one] at hg
  exact hN.not_ge (Nat.le_of_dvd hm ⟨coordGcd v, hg⟩)

private theorem binary_first_bound (x v : ℤ) (hM : 0 < M) (hm : m ≤ M)
    (hN : 0 < N) (hx : x.natAbs ≤ N)
    (he : ((m : ℤ)*x - (N : ℤ)*v).natAbs*M ≤ N) :
    v.natAbs ≤ 2*M := by
  have hd := (Nat.le_mul_of_pos_right _ hM).trans he
  apply Nat.le_of_mul_le_mul_left _ hN
  calc
    N * v.natAbs = ((N : ℤ)*v).natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
    _ = ((m : ℤ)*x + -((m : ℤ)*x - (N : ℤ)*v)).natAbs := by ring_nf
    _ ≤ ((m : ℤ)*x).natAbs + (-((m : ℤ)*x - (N : ℤ)*v)).natAbs := Int.natAbs_add_le ..
    _ ≤ M*N + N := by
      rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_neg]
      exact Nat.add_le_add (Nat.mul_le_mul hm hx) hd
    _ ≤ M*N + M*N := Nat.add_le_add_left (Nat.le_mul_of_pos_left N hM) _
    _ = N * (2*M) := by ring

private theorem binary_rounding (x v : ℤ) (hm : 0 < m) (hmM : m ≤ M)
    (hN : 16*M^3 ≤ N) (hB : B = N/m) (hb : N ≤ 2*m*B)
    (hv : v.natAbs ≤ 2*M) (he : ((m : ℤ)*x - (N : ℤ)*v).natAbs*M ≤ N) :
    (x - (B : ℤ)*v).natAbs*M ≤ 8*B := by
  have hr : ((N : ℤ) - m * (B : ℤ)).natAbs ≤ M := by
    have ht : N < (B+1)*m := by
      rw [hB]
      exact (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm B] at ht
    have hl : m*B ≤ N := by rw [hB]; exact Nat.mul_div_le _ _
    have hc : (N : ℤ) - ↑m * (B : ℤ) = ↑N - ((m*B : ℕ) : ℤ) := by simp
    rw [hc]
    omega
  have hc : (((N : ℤ) - m * (B : ℤ))*v).natAbs*M ≤ N := by
    rw [Int.natAbs_mul]
    calc
      _ ≤ M * (2*M) * M := Nat.mul_le_mul_right _ (Nat.mul_le_mul hr hv)
      _ = 2 * M^3 := by ring
      _ ≤ 16 * M^3 := by gcongr; decide
      _ ≤ N := hN
  apply Nat.le_of_mul_le_mul_left _ hm
  calc
    m * ((x - (B : ℤ)*v).natAbs*M) = ((m : ℤ)*(x - (B : ℤ)*v)).natAbs*M := by
      rw [Int.natAbs_mul, Int.natAbs_natCast, mul_assoc]
    _ = (((m : ℤ)*x - (N : ℤ)*v) + ((N : ℤ) - m * (B : ℤ))*v).natAbs*M := by ring_nf
    _ ≤ (((m : ℤ)*x - (N : ℤ)*v).natAbs +
          (((N : ℤ) - m * (B : ℤ))*v).natAbs)*M :=
        Nat.mul_le_mul_right _ (Int.natAbs_add_le ..)
    _ ≤ N + N := by rw [add_mul]; exact Nat.add_le_add he hc
    _ ≤ 2*m*B + 2*m*B := Nat.add_le_add hb hb
    _ = m*(4*B) := by ring
    _ ≤ m*(8*B) := by gcongr; decide

/-- Decompose a primitive binary direction into the two columns of a
nonsingular integer matrix evaluated along the power line (B,1). -/
theorem binary_approx (a : Vec 2) (ha : coordGcd a = 1) {M : ℕ}
    (hM : 2 ≤ M) (hN : 16*M^3 ≤ radius a) :
    ∃ (V : Mat 2) (B : ℕ), V.det ≠ 0 ∧ V *ᵥ ![(B:ℤ),1] = a ∧
      (∀ i, (V i 0).natAbs ≤ 2*M) ∧ (∀ i, (V i 1).natAbs * M ≤ 8*B) ∧
      radius a ≤ 4*M*B ∧ B ≤ radius a := by
  have hp : 0 < M := by omega
  have hlt : M < radius a := by
    have hm : M ≤ M^3 := Nat.le_self_pow (by decide) _
    omega
  obtain ⟨m, v, hm, hmM, ⟨i, hi, hv⟩, he⟩ :=
    binary_direction a hp (hp.trans hlt)
  have hd := binary_independent a v ha hm (hmM.trans_lt hlt) i hi hv
  let B := radius a / m
  have hb : radius a ≤ 2*m*B := by
    have hB : 0 < B := Nat.div_pos (hmM.trans hlt.le) hm
    calc
      _ ≤ (B+1)*m := ((Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self B)).le
      _ ≤ (B+B)*m := Nat.mul_le_mul_right _ (by omega)
      _ = 2*m*B := by ring
  have hv' (j : Fin 2) : (v j).natAbs ≤ 2*M :=
    binary_first_bound _ _ hp hmM (hp.trans hlt) (inBox_radius a j) (he j)
  let V : Mat 2 := Matrix.of fun j => ![v j, a j - (B : ℤ) * v j]
  refine ⟨V, B, ?_, ?_, hv', ?_, hb.trans ?_, Nat.div_le_self _ _⟩
  · rw [Matrix.det_fin_two]
    change v 0 * (a 1 - (B : ℤ)*v 1) - (a 0 - (B : ℤ)*v 0)*v 1 ≠ 0
    convert sub_ne_zero.mpr hd using 1
    ring
  · funext j
    simp [V, mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · intro j
    exact binary_rounding _ _ hm hmM hN rfl hb (hv' j) (he j)
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) hmM)

end Schinzel
