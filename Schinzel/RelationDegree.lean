module

public import Schinzel.FullRankGap
public import Schinzel.RootHeightExponent
public import Schinzel.RankOneLaurent
public import Schinzel.Torsion

@[expose] public section

/-!
# Lower bounds on the degrees of nontorsion factors

A long shortest relation gives a height bound for high powers of a
specialized root. For a nontorsion root the height estimate in the other
direction limits that exponent. Rounding the degree up to a perfect
`5k`-th power gives a degree lower bound with exponent `k / (k + 1)`.
-/

namespace Schinzel
open scoped Polynomial
universe u
variable {K : Type u} [Field K] [NumberField K] {n : ℕ} {F : Laurent K n}

/-- A bound uniform in the direction and in the nontorsion factor. -/
theorem relation_degree (hn : 2 ≤ n) (hi : Irreducible F) (hr : FullRank F)
    (k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, 0 < C ∧ ∀ (D : ℕ) (a : Vec n), NoShortRelation D a →
      ∀ p : K[X], Irreducible p → p.coeff 0 ≠ 0 → RankOne.NonTorsion p →
        p.toLaurent ∣ spec a F → D ^ k ≤ C * p.natDegree ^ (k + 1) := by
  obtain ⟨B, L, hB, hL, gap⟩ := root_gap.{u} hn hi hr
  obtain ⟨M, hM, upper⟩ := root_height_exponent K (5 * k) B hB
  obtain ⟨A, hA, round⟩ := round_exponent (5 * k) 1 (by positivity)
  let C := L * (M + 2)
  have hC : 0 < C := Nat.mul_pos hL (by omega)
  refine ⟨C ^ k * A, by positivity, ?_⟩
  intro D a ha p hp hc ht hd
  let _ : Fact (Irreducible p) := ⟨hp⟩
  let _ : Module.Finite K (AdjoinRoot p) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis hp.ne_zero).basis
  let _ : NumberField (AdjoinRoot p) := NumberField.of_module_finite K _
  have hdeg := hp.natDegree_pos
  obtain ⟨x, hx, hlo, hhi⟩ := round p.natDegree hdeg
  let g := M * p.natDegree * x ^ 5 + 1
  have hlt : D < L * (g + 1) := by
    by_contra! h
    have hrel : NoShortRelation (L * (g + 1)) a :=
      fun v hv hsmall => ha v hv (fun i => (hsmall i).trans h)
    have hg := gap (AdjoinRoot p) (rootUnit p hc) a g hrel
      (lineEvalPoly_eq_zero_of_dvd hc hd)
    exact Nat.not_succ_le_self _ (upper p hc ht g x hx hlo hg)
  have hl : D ≤ C * p.natDegree * x ^ 5 := by
    have hpos : 1 ≤ p.natDegree * x ^ 5 := Nat.mul_pos hdeg (Nat.pow_pos hx)
    refine hlt.le.trans ?_
    unfold C g
    rw [mul_assoc L, mul_assoc L]
    apply Nat.mul_le_mul_left
    rw [add_mul, add_mul, mul_assoc 2]
    omega
  calc
    D ^ k ≤ (C * p.natDegree * x ^ 5) ^ k := Nat.pow_le_pow_left hl k
    _ = C ^ k * p.natDegree ^ k * x ^ (5 * k) := by rw [mul_pow, mul_pow, pow_mul]
    _ ≤ C ^ k * p.natDegree ^ k * (A * p.natDegree) := Nat.mul_le_mul_left _ hhi
    _ = C ^ k * A * p.natDegree ^ (k + 1) := by rw [pow_succ]; ring

/-- For a divisor of the core the nontorsion condition is automatic
on a nonzero specialization. The finitely bounded range of possible
relation lengths for zero specializations is absorbed in the constant. -/
theorem relation_degree_core (hn : 2 ≤ n) (hi : Irreducible F) (hr : FullRank F)
    (k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, 0 < C ∧ ∀ (D : ℕ) (a : Vec n), NoShortRelation D a →
      ∀ p : K[X], Irreducible p → p.coeff 0 ≠ 0 →
        p.toLaurent ∣ core (spec a F) → D ^ k ≤ C * p.natDegree ^ (k + 1) := by
  obtain ⟨C, hC, bound⟩ := relation_degree hn hi hr k hk
  obtain ⟨N, hN⟩ := (eventually_generic_iff (fun a => spec a F ≠ 0)).mp
    ⟨collisionSet F, fun _ => spec_ne_zero hi.ne_zero⟩
  refine ⟨max C (N ^ k), hC.trans_le (le_max_left _ _), ?_⟩
  intro D a ha p hp hc hd
  rcases le_total D N with h | h
  · exact ((Nat.pow_le_pow_left h k).trans (le_max_right _ _)).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp.natDegree_pos))
  have hne := hN a (fun v hv hs => ha v hv fun i => (hs i).trans h)
  have ht : RankOne.NonTorsion p := by
    apply RankOne.ordinary_nontorsion (Associated.refl _)
    rintro (_ | j) hm
    · omega
    intro hdiv
    exact (RankOne.toLaurent_irreducible hp hc).not_isUnit
      (((isCore_core hne).free j).isUnit_of_dvd' hd hdiv)
  exact (bound D a ha p hp hc ht (hd.trans (isCore_core hne).dvd)).trans
    (Nat.mul_le_mul_right _ (le_max_left _ _))

end Schinzel
