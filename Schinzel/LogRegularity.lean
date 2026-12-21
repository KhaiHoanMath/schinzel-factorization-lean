module

public import Schinzel.CoreRegularity
public import Schinzel.LogCommon
public import Schinzel.LogTransfer

@[expose] public section

/-!
# Relations on every factor of degree at most m^m

For a fixed window, the coefficients of the test equation can depend
on the direction and on the factor. Only the size of its support is
fixed. The argument also gives simplicity, including in the reciprocal
case. The restriction here is on the degree of one factor, which can
be small even on a very long line.
-/

namespace Schinzel
open AddMonoidAlgebra
open scoped Polynomial Classical
variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {F : Laurent K n}

theorem minimal_of_log_degree (hi : Irreducible F) :
    ∃ C : ℕ, 0 < C ∧ ∀ m : ℕ, 0 < m → ∀ a : Vec n, NoShortRelation (C * m^3) a →
      ∀ (p : K[X]) [Fact (Irreducible p)] (hp : p.coeff 0 ≠ 0),
      RankOne.NonTorsion p → p.toLaurent ∣ spec a F → p.natDegree ≤ m^m →
      MinimalSum (blockTerms F a p hp) F.coeff.support := by
  have hcut (t : Finset (Vec n)) (ht : t ⊂ F.coeff.support) (ht' : t.Nonempty) :=
    log_common_degree hi (not_dvd_proper_subsum hi.ne_zero ht ht')
  choose! A hA using hcut
  refine ⟨F.coeff.support.powerset.sup A + 1, by omega, ?_⟩
  intro m hm a ha p hp h0 hnt hd hdeg
  refine ⟨Finsupp.support_nonempty_iff.mpr (coeff_eq_zero.not.mpr hi.ne_zero),
    sum_blockTerms F a p h0 hd, ?_⟩
  intro t ht ht' hz
  rw [sum_blockTerms_eq, lineEvalPoly_eq_zero_iff] at hz
  have hle := Finset.le_sup (f := A) (Finset.mem_powerset.mpr ht.1)
  exact (hA t ht ht').2 m hm a (fun v hv h => ha v hv fun i =>
    (h i).trans (Nat.mul_le_mul_right _ (hle.trans (Nat.le_succ _)))) p hp.out h0 hnt hd hz
    |>.not_ge hdeg

/-- An estimate uniform over all coefficient vectors on the chosen box. -/
theorem log_relations (hn : 2 ≤ n) (hi : Irreducible F) (hr : FullRank F) (M : ℕ) :
    ∃ R : ℕ, 0 < R ∧ ∀ m : ℕ, 0 < m → ∀ a : Vec n, NoShortRelation (R * m^3) a →
      ∀ (p : K[X]), Irreducible p → p.coeff 0 ≠ 0 → RankOne.NonTorsion p →
        p.toLaurent ∣ spec a F → p.natDegree ≤ m^m →
        ∀ G ∈ window K n M, p.toLaurent ∣ spec a G → F ∣ G := by
  obtain ⟨b, hb⟩ := exists_window F
  let C := b + M + 1
  have hC : 0 < C := Nat.succ_pos _
  have hf : F ∈ window K n C := window_mono (by unfold C; omega : b ≤ C) hb
  let L := 2 * C * n * 3 ^ (n - 1) * n
  obtain ⟨A, ha, hA⟩ := minimal_of_log_degree hi
  obtain ⟨B, hb', hB⟩ := degree_of_minimal hr
  refine ⟨A + 2 * (C * ((L+1)*B)), by positivity, ?_⟩
  intro m hm a hshort p hp h0 ht hd hdeg G hG hg
  let _ : Fact (Irreducible p) := ⟨hp⟩
  have hmin := hA m hm a (fun v hv h => hshort v hv fun i =>
    (h i).trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..))) p h0 ht hd hdeg
  have hrad := hB a p h0 ht hmin m hm hdeg
  by_contra h
  have hG' : G ∈ window K n C := window_mono (by unfold C; omega : M ≤ C) hG
  let D := B*m^3
  have hD : 0 < D := by unfold D; positivity
  have hgap : 2 * C * n * 3 ^ (n - 1) * (n * D) < (L + 1) * D := by
    rw [← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self L) hD
  have hs : NoShortRelation (2 * (C * ((L + 1) * D))) a := by
    unfold D
    rw [← mul_assoc (L+1), ← mul_assoc C, ← mul_assoc]
    exact fun v hv h' => hshort v hv fun i =>
      (h' i).trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..))
  apply (common_degree_lt (by omega) hi h hf hG' hC hD hgap hs h0 hd hg).not_ge
  exact hrad.trans_eq (by unfold D; ac_rfl)

end Schinzel
