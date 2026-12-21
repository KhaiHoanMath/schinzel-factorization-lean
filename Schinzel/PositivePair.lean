module

public import Schinzel.Laurent
public import Schinzel.TestLine

@[expose] public section

/-!
# Simultaneous positive projections

An invertible two-row minor gives an integral direction on which two
independent vectors both pair positively. A fixed generic perturbation of
a large multiple preserves both signs.
-/

namespace Schinzel
open scoped Matrix

/-- An open cone given by finitely many strict positive inequalities
contains a generic integral direction whenever it contains an integral
direction. -/
theorem generic_positive {n : ℕ} {D : Finset (Vec n)} {a : Vec n}
    (ha : ∀ v ∈ D, 0 < line a v) (s : Finset (Vec n)) :
    ∃ c, Generic s c ∧ ∀ v ∈ D, 0 < line c v := by
  obtain ⟨b, hb⟩ := exists_generic s
  let N := (s ∪ D).sup fun v => (v ⬝ᵥ b).natAbs
  let m := (N : ℤ) + 1
  have hm : 0 ≤ m := by unfold m; omega
  have bound (v : Vec n) (hv : v ∈ s ∪ D) : -m < v ⬝ᵥ b ∧ v ⬝ᵥ b < m := by
    have h : (v ⬝ᵥ b).natAbs ≤ N := Finset.le_sup (f := fun x => (x ⬝ᵥ b).natAbs) hv
    unfold m
    omega
  have pos (v : Vec n) (hv : v ∈ s ∪ D) (h : 0 < v ⬝ᵥ a) :
      0 < v ⬝ᵥ (m • a + b) := by
    have h₁ := (bound v hv).1
    have h₂ := mul_le_mul_of_nonneg_left (show 1 ≤ v ⬝ᵥ a by omega) hm
    rw [mul_one] at h₂
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    omega
  refine ⟨m • a + b, ?_, fun v hv => pos v (Finset.mem_union_right _ hv) (ha v hv)⟩
  intro v hv hne
  have hvs := Finset.mem_union_left D hv
  rcases lt_trichotomy (v ⬝ᵥ a) 0 with h | h | h
  · have h₁ := (bound v hvs).2
    have h₂ := mul_le_mul_of_nonneg_left (show v ⬝ᵥ a ≤ -1 by omega) hm
    rw [mul_neg_one] at h₂
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    omega
  · rw [dotProduct_add, dotProduct_smul, h, smul_zero, zero_add]
    exact hb v hv hne
  · exact (pos v hvs h).ne'

theorem generic_positive_pair {n : ℕ} {d e : Vec n}
    (hi : ∃ i j, d i * e j ≠ d j * e i) (s : Finset (Vec n)) :
    ∃ a, Generic s a ∧ 0 < line a d ∧ 0 < line a e := by
  obtain ⟨i, j, hij⟩ := hi
  let Δ := d i * e j - d j * e i
  let a := Δ • ((e j - d j) • (Pi.single i 1 : Vec n) + (d i - e i) • Pi.single j 1)
  have hΔ : 0 < Δ ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hij)
  have h (v : Vec n) : line a v = Δ * ((e j - d j) * v i + (d i - e i) * v j) := by
    change v ⬝ᵥ a = _
    simp only [a, dotProduct_add, dotProduct_smul, dotProduct_single_one, smul_eq_mul]
  have hd : 0 < line a d := by
    rw [h, show Δ * ((e j - d j) * d i + (d i - e i) * d j) = Δ ^ 2 by unfold Δ; ring]
    exact hΔ
  have he : 0 < line a e := by
    rw [h, show Δ * ((e j - d j) * e i + (d i - e i) * e j) = Δ ^ 2 by unfold Δ; ring]
    exact hΔ
  obtain ⟨c, hc, hpos⟩ := generic_positive (D := {d, e}) (a := a) (by simp [hd, he]) s
  exact ⟨c, hc, hpos d (by simp), hpos e (by simp)⟩

end Schinzel
