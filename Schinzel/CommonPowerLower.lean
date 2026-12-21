module

public import Schinzel.CommonChartBound
public import Schinzel.PowerCommon

@[expose] public section

/-!
# Near-linear degree of a hypothetical common factor

A single minimal vanishing block has span at most C d x³ for d ≤ x^x.
The chart argument makes the same estimate valid for the radius N of
the direction. Choosing x close to the (3k)-th root of d and using
degree escape to absorb fixed constants gives N^(k−1) ≤ d^k.
-/
namespace Schinzel
open scoped Classical Polynomial
variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {F G : Laurent K n}

theorem common_radius_bound (hi : Irreducible F) (hg : ¬ F ∣ G)
    (ih : ∀ r, 0 < r → r < n → CommonZeros K r) :
    ∃ C : ℕ, 0 < C ∧ Outside (fun a => ∀ p : K[X], Irreducible p → p.coeff 0 ≠ 0 →
      RankOne.NonTorsion p → p.toLaurent ∣ spec a F → p.toLaurent ∣ spec a G →
      ∀ x : ℕ, 0 < x → p.natDegree ≤ x^x → radius a ≤ C * p.natDegree * x^3) := by
  obtain ⟨A, ha, hA⟩ := common_block_bound hi hg ih
  obtain ⟨B, hb, hB⟩ := block_span_bound F
  obtain ⟨C, _, hC⟩ := block_span_bound G
  let M := B+C
  have hm : 0 < M := Nat.add_pos_left hb _
  refine ⟨A*M, Nat.mul_pos ha hm, hA.mono ?_⟩
  intro a h p hp hc ht hf hd x hx he
  let _ : Fact (Irreducible p) := ⟨hp⟩
  refine h (M * p.natDegree * x^3) p hc ht hf hd ?_ |>.trans_eq (by ring)
  intro H hH s hs hmin v hv w hw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hH
  rcases hH with rfl | rfl
  · exact (hB a p hc ht x hx he s hs hmin v hv w hw).trans (by unfold M; gcongr; omega)
  · exact (hC a p hc ht x hx he s hs hmin v hv w hw).trans (by unfold M; gcongr; omega)

theorem absorb_common_radius {C k : ℕ} (hk : 1 ≤ k) :
    ∃ B : ℕ, ∀ d N : ℕ, B < d →
      (∀ x : ℕ, 0 < x → d ≤ x^x → N ≤ C*d*x^3) → N^(k-1) ≤ d^k := by
  obtain ⟨A,ha,hr⟩ := round_exponent (3*k) (3*k) (by omega)
  refine ⟨(C^(k-1)*A)^(3*k),?_⟩
  intro d N hd hu
  obtain ⟨x,hx,h₁,h₂⟩ := hr d (lt_of_le_of_lt (Nat.zero_le _) hd)
  have hp : 0 < x := by omega
  have hc : C^(k-1)*A ≤ x :=
    ((Nat.pow_lt_pow_iff_left (by omega : 3*k ≠ 0)).mp (hd.trans_le h₁)).le
  have hpow : C^(k-1) * (x^3)^(k-1) ≤ d := by
    apply Nat.le_of_mul_le_mul_left _ ha
    calc
      _ = C^(k-1)*A * x^(3*(k-1)) := by rw [pow_mul]; ring
      _ ≤ x^3 * x^(3*(k-1)) := Nat.mul_le_mul_right _ (hc.trans (Nat.le_self_pow (by decide) _))
      _ = x^(3*k) := by rw [← pow_add]; congr 1; omega
      _ ≤ _ := h₂
  have hl := hu x hp (h₁.trans (Nat.pow_le_pow_right hp hx))
  calc
    _ ≤ (C*d*x^3)^(k-1) := Nat.pow_le_pow_left hl _
    _ = C^(k-1)*(x^3)^(k-1)*d^(k-1) := by rw [mul_pow,mul_pow]; ring
    _ ≤ d*d^(k-1) := Nat.mul_le_mul_right _ hpow
    _ = d^k := by rw [← pow_succ',Nat.sub_add_cancel hk]

theorem common_degree_lower (hi : Irreducible F) (hg : ¬ F ∣ G)
    (ih : ∀ r, 0 < r → r < n → CommonZeros K r) : CommonDegreeLower F G := by
  intro k hk
  obtain ⟨C,_,hc⟩ := common_radius_bound hi hg ih
  obtain ⟨B,hB⟩ := absorb_common_radius (C := C) hk
  obtain ⟨D,hD⟩ := power_common hi hg 1
  obtain ⟨M,hM⟩ := (eventually_generic_iff _).mp hc
  let A := max B (max D M)
  have hda : D ≤ A := le_trans (le_max_left ..) (le_max_right ..)
  have hma : M ≤ A := le_trans (le_max_right ..) (le_max_right ..)
  refine (eventually_generic_iff _).mpr ⟨A,?_⟩
  intro a ha p hp h₀ ht hf hgp
  have hn := nonTorsion_of_not_torsionOnly ht
  have hd := hD A hda a ha p hp h₀ hn hf hgp
  rw [pow_one] at hd
  exact hB p.natDegree (radius a) (lt_of_le_of_lt (le_max_left ..) hd)
    (hM _ (fun v hv h => ha v hv fun i => (h i).trans hma) p hp h₀ hn hf hgp)

end Schinzel
