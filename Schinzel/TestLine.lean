module

public import Schinzel.Lattice
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Directions avoiding short relations

The vector of powers of B avoids all nonzero integral relations whose
coefficients have absolute value strictly less than B. It can also be used
to choose test lines inside a prescribed congruence class (§7.5).
-/

namespace Schinzel

open scoped Matrix

variable {n : ℕ}

/-- The direction (1, B, …, Bⁿ⁻¹). -/
def powersDirection (n B : ℕ) : Vec n := fun i ↦ (B : ℤ) ^ i.val

theorem noShortRelation_powers {N B : ℕ} (hB : N < B) :
    NoShortRelation N (powersDirection n B) := by
  induction n with
  | zero =>
    intro v hv
    exact (hv (Subsingleton.elim _ _)).elim
  | succ n ih =>
    intro v hv hnorm heq
    let w : Vec n := fun i ↦ v i.succ
    have hrec : v 0 + (w ⬝ᵥ powersDirection n B) * (B : ℤ) = 0 := by
      unfold powersDirection dotProduct at heq ⊢
      rw [Fin.sum_univ_succ] at heq
      simpa only [w, Fin.val_zero, Fin.val_succ, pow_zero, mul_one, pow_succ,
        Finset.sum_mul, mul_assoc] using heq
    have ht : w ⬝ᵥ powersDirection n B = 0 := by
      by_contra h
      have hpos : 0 < (w ⬝ᵥ powersDirection n B).natAbs := Int.natAbs_pos.mpr h
      have h0 := hnorm 0
      rw [eq_neg_of_add_eq_zero_left hrec, Int.natAbs_neg, Int.natAbs_mul,
        Int.natAbs_natCast] at h0
      exact (Nat.not_le_of_gt hB) ((Nat.le_mul_of_pos_left _ hpos).trans h0)
    have hw : w = 0 := by
      by_contra h
      exact ih w h (fun i ↦ hnorm i.succ) ht
    apply hv
    funext i
    refine Fin.cases ?_ (fun j ↦ congrFun hw j) i
    simpa only [ht, zero_mul, add_zero, Pi.zero_apply] using hrec

theorem noShortRelation_smul_iff {N : ℕ} (a : Vec n) {k : ℤ} (hk : k ≠ 0) :
    NoShortRelation N (k • a) ↔ NoShortRelation N a := by
  unfold NoShortRelation
  simp only [dotProduct_smul, smul_ne_zero_iff_right hk]

/-- The equality ν(k(1,m)) = m in the introduction, expressed by all thresholds. -/
theorem noShortRelation_pair_iff {N m : ℕ} (hm : 0 < m) {k : ℤ} (hk : k ≠ 0) :
    NoShortRelation N (k • powersDirection 2 m) ↔ N < m := by
  rw [noShortRelation_smul_iff _ hk]
  refine ⟨?_, fun h ↦ noShortRelation_powers h⟩
  intro h
  by_contra h'
  let v : Vec 2 := ![(m : ℤ), -1]
  have hv : v ≠ 0 := by
    intro heq
    have := congrFun heq 1
    simp [v] at this
  apply h v hv
  · intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa [v] using Nat.le_of_not_lt h'
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      simp [v]
      omega
  · simp [dotProduct, powersDirection, Fin.sum_univ_two, v]

theorem exists_generic (S : Finset (Vec n)) : ∃ a, Generic S a := by
  obtain ⟨N, h⟩ := (eventually_generic_iff (Generic S)).mp ⟨S, fun _ h ↦ h⟩
  exact ⟨_, h _ (noShortRelation_powers (Nat.lt_succ_self N))⟩

/-- A positive representative of an integer modulo e, between e and 2e. -/
def positiveLift (e : ℕ) (x : ℤ) : ℕ := (x : ZMod e).val + e

theorem positiveLift_lt {e : ℕ} (he : 0 < e) (x : ℤ) :
    positiveLift e x < 2 * e := by
  let _ : NeZero e := ⟨he.ne'⟩
  unfold positiveLift
  have := (x : ZMod e).val_lt
  omega

/-- A direction in the class of a. Its radix 2eH + 1 is congruent to 1 modulo e. -/
def residueDirection (e H : ℕ) (a : Vec n) : Vec n :=
  fun i ↦ (positiveLift e (a i) : ℤ) * powersDirection n (2 * e * H + 1) i

theorem residueDirection_mod {e H : ℕ} (he : 0 < e) (a : Vec n) (i : Fin n) :
    (residueDirection e H a i : ZMod e) = (a i : ZMod e) := by
  let _ : NeZero e := ⟨he.ne'⟩
  simp [residueDirection, positiveLift, powersDirection]

theorem noShortRelation_residue {e H : ℕ} (he : 0 < e) (a : Vec n) :
    NoShortRelation H (residueDirection e H a) := by
  intro v hv hb heq
  let w : Vec n := fun i ↦ v i * (positiveLift e (a i) : ℤ)
  have hne : w ≠ 0 := by
    intro hw
    apply hv
    funext i
    have hp : (positiveLift e (a i) : ℤ) ≠ 0 := by unfold positiveLift; omega
    exact (mul_eq_zero.mp (show v i * (positiveLift e (a i) : ℤ) = 0 from
      congrFun hw i)).resolve_right hp
  have hnorm : ∀ i, (w i).natAbs ≤ 2 * e * H := by
    intro i
    dsimp only [w]
    rw [Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
    exact Nat.mul_le_mul (positiveLift_lt he _).le (hb i)
  apply noShortRelation_powers (Nat.lt_succ_self _) w hne hnorm
  simpa only [w, dotProduct, residueDirection, mul_assoc] using heq

/-- A bound on the size of a direction that retains the dependence on dimension. -/
def residueBound (n e H : ℕ) : ℕ := 2 * e * (2 * e * H + 1) ^ (n - 1)

theorem residueDirection_bound {e H : ℕ} (he : 0 < e) (a : Vec n) (i : Fin n) :
    (residueDirection e H a i).natAbs ≤ residueBound n e H := by
  unfold residueDirection residueBound powersDirection
  rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow, Int.natAbs_natCast]
  exact Nat.mul_le_mul (positiveLift_lt he _).le (Nat.pow_le_pow_right (by omega) (by omega))

theorem dotProduct_bound {H A : ℕ} {v x : Vec n}
    (hv : ∀ i, (v i).natAbs ≤ H) (hx : ∀ i, (x i).natAbs ≤ A) :
    (v ⬝ᵥ x).natAbs ≤ n * (H * A) := by
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin n, H * A := Finset.sum_le_sum fun i _ ↦ by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (hv i) (hx i)
    _ = _ := by simp

/-- Constructive version of the test-line argument of §7.5, with integer thresholds.

The small radix K + 1 separates the small normals. The large radix 2eH + 1
takes care of all the remaining normals. The free coefficient C lets one
trade the lower bound R on dot products against the side length Z.
-/
theorem exists_test_line {e H K C R Z : ℕ} (he : 0 < e) (hK : K ≤ H)
    (hC : n * (H * residueBound n e H) + R < e * C)
    (hZ : residueBound n e H + e * C * (K + 1) ^ (n - 1) ≤ Z) (a : Vec n) :
    ∃ d : Vec n, (∀ i, (d i : ZMod e) = (a i : ZMod e)) ∧
      (∀ i, (d i).natAbs ≤ Z) ∧ NoShortRelation H d ∧
      ∀ v : Vec n, v ≠ 0 → (∀ i, (v i).natAbs ≤ K) → R < (v ⬝ᵥ d).natAbs := by
  let x := residueDirection e H a
  let y := powersDirection n (K + 1)
  let c : ℤ := ↑(e * C)
  let d : Vec n := x + c • y
  have hx : ∀ i, (x i).natAbs ≤ residueBound n e H := residueDirection_bound he a
  have hc : c.natAbs = e * C := Int.natAbs_natCast _
  have hlarge : ∀ v : Vec n, (∀ i, (v i).natAbs ≤ H) →
      v ⬝ᵥ y ≠ 0 → R < (v ⬝ᵥ d).natAbs := by
    intro v hv hy
    have h₁ := dotProduct_bound hv hx
    have h₂ : e * C ≤ (c * (v ⬝ᵥ y)).natAbs := by
      rw [Int.natAbs_mul, hc]
      exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hy)
    have heq : c * (v ⬝ᵥ y) = v ⬝ᵥ d + -(v ⬝ᵥ x) := by
      rw [show d = x + c • y from rfl, dotProduct_add, dotProduct_smul, smul_eq_mul]
      ring
    have h₃ := Int.natAbs_add_le (v ⬝ᵥ d) (-(v ⬝ᵥ x))
    rw [← heq, Int.natAbs_neg] at h₃
    omega
  refine ⟨d, ?_, ?_, ?_, ?_⟩
  · intro i
    simp [d, c, x, residueDirection_mod he]
  · intro i
    have hi : (y i).natAbs ≤ (K+1) ^ (n-1) := by
      dsimp only [y, powersDirection]
      rw [Int.natAbs_pow, Int.natAbs_natCast]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    change (x i + c * y i).natAbs ≤ _
    refine (Int.natAbs_add_le _ _).trans (le_trans ?_ hZ)
    rw [Int.natAbs_mul, hc]
    exact Nat.add_le_add (hx i) (Nat.mul_le_mul_left _ hi)
  · intro v hv hn hzero
    by_cases hy : v ⬝ᵥ y = 0
    · apply noShortRelation_residue he a v hv hn
      simpa only [d, x, dotProduct_add, dotProduct_smul, hy, smul_zero, add_zero] using hzero
    · have h := hlarge v hn hy
      rw [hzero] at h
      exact Nat.not_lt_zero _ h
  · intro v hv hn
    exact hlarge v (fun i ↦ (hn i).trans hK)
      (noShortRelation_powers (Nat.lt_succ_self K) v hv hn)

private theorem residueBound_mul_le {e H : ℕ} (hn : 0 < n) (he : 0 < e) (hH : 0 < H) :
    n * (H * residueBound n e H) ≤ n * (3 * e) ^ n * H ^ n := by
  have heH : 1 ≤ e * H := Nat.mul_pos he hH
  have hb : 2 * e * H + 1 ≤ 3 * e * H := by
    rw [mul_assoc, mul_assoc 3]
    omega
  calc
    _ ≤ n * (H * (3 * e * (3 * e * H) ^ (n - 1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hb _)))
    _ = n * (3 * e * H) ^ n := by
      have hp : (3 * e * H) ^ n = (3 * e * H) ^ (n - 1) * (3 * e * H) := by
        rw [← pow_succ, Nat.sub_add_cancel hn]
      rw [hp]
      ring
    _ = _ := by rw [mul_pow, mul_assoc]

private theorem test_line_budget {e K R A : ℕ} (hn : 0 < n) (he : 0 < e) (hK : 0 < K)
    (hcost : 4 * e * 2 ^ n ≤ K) (hA : A ≤ R) :
    A + e * (3 * R) * (K + 1) ^ (n - 1) ≤ R * K ^ (2 * n) := by
  have hpow : (K + 1) ^ (n - 1) ≤ (2 * K) ^ n :=
    (Nat.pow_le_pow_left (show K + 1 ≤ 2 * K by omega) _).trans
      (Nat.pow_le_pow_right (by omega) (Nat.sub_le ..))
  have hA' : A ≤ R * (e * (2 * K) ^ n) :=
    hA.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos he (Nat.pow_pos (by omega))))
  calc
    _ ≤ R * (e * (2 * K) ^ n) + e * (3 * R) * (2 * K) ^ n :=
      Nat.add_le_add hA' (Nat.mul_le_mul_left _ hpow)
    _ = R * ((4 * e * 2 ^ n) * K ^ n) := by rw [mul_pow]; ring
    _ ≤ R * (K ^ n * K ^ n) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (hcost.trans (Nat.le_self_pow (by omega) _)))
    _ = _ := by rw [← pow_add, two_mul]

/-- The scales from §7.5, with K the integer bound on support differences.
Here H = K^(4n), Z = H^(n+1), and the separation threshold
H^n K^(2n) is precisely Z / √H. The hypotheses hold for fixed n and
sufficiently large K whenever e grows more slowly than every power of K. -/
theorem exists_test_line_scaled {e K : ℕ} (hn : 0 < n) (he : 0 < e) (hK : 0 < K)
    (hsize : n * (3 * e) ^ n ≤ K) (hcost : 4 * e * 2 ^ n ≤ K) (a : Vec n) :
    let H := K ^ (4 * n)
    ∃ d : Vec n, (∀ i, (d i : ZMod e) = (a i : ZMod e)) ∧
      (∀ i, (d i).natAbs ≤ H ^ (n + 1)) ∧ NoShortRelation H d ∧
      ∀ v : Vec n, v ≠ 0 → (∀ i, (v i).natAbs ≤ K) →
        H ^ n * K ^ (2 * n) < (v ⬝ᵥ d).natAbs := by
  let H := K ^ (4 * n)
  let R := H ^ n * K ^ (2 * n)
  have hH : 0 < H := Nat.pow_pos hK
  have hR : 0 < R := Nat.mul_pos (Nat.pow_pos hH) (Nat.pow_pos hK)
  have hD : n * (H * residueBound n e H) ≤ R := by
    refine (residueBound_mul_le hn he hH).trans ?_
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ (hsize.trans (Nat.le_self_pow (by omega) _))
  have hA : residueBound n e H ≤ R := by
    exact (Nat.le_mul_of_pos_left _ hH).trans ((Nat.le_mul_of_pos_left _ hn).trans hD)
  refine exists_test_line (H := H) (C := 3 * R) he (Nat.le_self_pow (by omega) K) ?_ ?_ a
  · change n * (H * residueBound n e H) + R < e * (3 * R)
    exact lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left _ he)
  · refine (test_line_budget hn he hK hcost hA).trans ?_
    change H ^ n * K ^ (2 * n) * K ^ (2 * n) ≤ H ^ (n + 1)
    rw [mul_assoc, ← pow_add, show 2 * n + 2 * n = 4 * n by omega, pow_succ]

end Schinzel
