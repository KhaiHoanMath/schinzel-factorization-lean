module

public import Schinzel.RankInductionLine
public import Schinzel.BoxDivision

@[expose] public section

/-!
# Comparing the two common-divisor estimates

The upper estimate is linear in the reciprocal relation threshold
apart from powers of the intermediate frame size. The latter loss
is subpower along the selected subsequence. Squaring it suffices for
the comparison with a single degree exponent.
-/

namespace Schinzel.CommonDescent
open Filter Intermediate
open scoped Polynomial

variable {K : Type*} [Field K] {n s C T M : ℕ}

def cutoff (s C : ℕ) := 2*C*(2*C*s*3^(s-1)*s+1)

def loss (n s C T : ℕ) := 2 * cutoff s (C*T) * n * T

theorem cutoff_pos (s : ℕ) (hc : 0 < C) : 0 < cutoff s C :=
  Nat.mul_pos (Nat.mul_pos (by decide) hc) (Nat.succ_pos _)

theorem loss_dominate (hn : 0 < n) (ht : 1 ≤ T) :
    cutoff s (C*T) ≤ loss n s C T := by
  unfold loss
  exact ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
    (Nat.le_mul_of_pos_right _ hn)).trans (Nat.le_mul_of_pos_right _ ht)

theorem subpower_loss {M T : ℕ → ℕ} (hm : Tendsto M atTop atTop) (h : Subpower M T)
    (n s C : ℕ) : Subpower M (fun i => loss n s C (T i)) := by
  have h₀ := (Subpower.const hm C).mul h
  have h₁ := (Subpower.const hm 2).mul h₀
  have h₂ := ((h₁.mul (Subpower.const hm s)).mul (Subpower.const hm (3^(s-1)))).mul
    (Subpower.const hm s)
  have h₃ : Subpower M (fun i => 2*(C*T i)*s*3^(s-1)*s+1) := by
    apply ((Subpower.const hm 2).mul (h₂.max (Subpower.const hm 1))).mono
    filter_upwards with i
    omega
  exact (((Subpower.const hm 2).mul (h₁.mul h₃)).mul (Subpower.const hm n)).mul h

theorem common_degree_cutoff {P Q : Laurent K s} {b : Vec s}
    (hs : 0 < s) (hf : Irreducible P) (hg : ¬ P ∣ Q)
    (hP : P ∈ window K s C) (hQ : Q ∈ window K s C)
    (hC : 0 < C) (hM : cutoff s C ≤ M) (hb : NoShortRelation M b)
    {q : K[X]} (hc : q.coeff 0 ≠ 0)
    (hdP : q.toLaurent ∣ spec b P) (hdQ : q.toLaurent ∣ spec b Q) :
    M * q.natDegree < 2 * cutoff s C * radius b := by
  let R := 2*C*s*3^(s-1)*s
  let D := M / cutoff s C
  have ht := cutoff_pos s hC
  have hD : 0 < D := Nat.div_pos hM ht
  have hB : 2*C*s*3^(s-1)*(s*D) < (R+1)*D := by
    rw [← Nat.mul_assoc,add_mul,one_mul]
    exact Nat.lt_add_of_pos_right hD
  have hh : NoShortRelation (2 * (C * ((R+1)*D))) b := by
    apply hb.weaken
    rw [← mul_assoc,← mul_assoc]
    exact Nat.mul_div_le M (cutoff s C)
  have hd := common_degree_lt hs hf hg hP hQ hC hD hB hh hc hdP hdQ
  have hle : M ≤ 2*cutoff s C*D := by
    have h₀ : M % cutoff s C < cutoff s C := Nat.mod_lt _ ht
    have h₁ := Nat.mod_add_div M (cutoff s C)
    have h₂ := Nat.le_mul_of_pos_right (cutoff s C) hD
    rw [mul_assoc]
    unfold D at *
    omega
  exact (Nat.mul_le_mul_right _ hle).trans_lt (by
    rw [mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left hd (Nat.mul_pos (by decide) ht))

/-- The fixed exponent `2(A+1)` is enough if the new direction
has radius at most `M^A`. -/
theorem incompatible {a d E A : ℕ} (hm : 2 ≤ M) (he : E^2 < M)
    (hsize : a ≤ M^A) (hu : M*d < E*a)
    (hl : a^(2*(A+1)-1) ≤ d^(2*(A+1))) : False := by
  let k := 2*(A+1)
  have hk : 1 ≤ k := by unfold k; omega
  have he' : E^k * a ≤ M^k := calc
    _ ≤ M^(A+1)*M^A := Nat.mul_le_mul (by
      rw [show k = 2*(A+1) from rfl,pow_mul]
      exact Nat.pow_le_pow_left he.le _) hsize
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by unfold k; omega)
  have ht : (M*d)^k < (E*a)^k := Nat.pow_lt_pow_left hu (by omega)
  rw [mul_pow,mul_pow] at ht
  apply ht.not_ge
  calc
    _ = E^k * a * a^(k-1) := by
      rw [mul_assoc,← pow_succ',Nat.sub_add_cancel hk]
    _ ≤ _ := Nat.mul_le_mul he' hl

end Schinzel.CommonDescent
