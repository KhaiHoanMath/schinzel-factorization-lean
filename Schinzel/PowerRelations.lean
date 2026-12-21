module

public import Schinzel.SharpRootGap
public import Schinzel.SparseRadical

@[expose] public section

/-!
# Relations at roots of polynomially bounded degree

The height bound places the degree above any fixed multiple of the
radius divided by the relation threshold. A second equation of bounded
support would give the opposite inequality, uniformly in its coefficients.
Thus the original equation generates all such relations. The Euler
derivative gives simplicity as a consequence.
-/

namespace Schinzel
open AddMonoidAlgebra
open scoped Polynomial

variable {K : Type*} [Field K] {n : ℕ} {F : Laurent K n}

/-- Specializing the Euler derivative with weight a gives the univariate
Euler derivative, expressed in the Laurent ring on one generator. -/
theorem euler_spec_collapse (a : Vec n) (F : Laurent K n) :
    euler RankOne.coordinate.toAddMonoidHom (RankOne.collapse.symm (spec a F)) =
      RankOne.collapse.symm (spec a (euler (line a) F)) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp [euler_zero]
  | add P Q hP hQ =>
    rw [map_add, map_add, euler_add, hP, hQ, euler_add, map_add, map_add]
  | single v c =>
    rw [spec_single, RankOne.collapse, symm_mapDomainRingEquiv,
      mapDomainRingEquiv_single, euler_single, euler_single, spec_single,
      mapDomainRingEquiv_single]
    rfl

/-- A repeated factor of the specialization divides its Euler derivative. -/
theorem dvd_spec_euler_of_sq_dvd {a : Vec n} {P : LaurentPolynomial K}
    (h : P ^ 2 ∣ spec a F) : P ∣ spec a (euler (line a) F) := by
  have hd := map_dvd RankOne.collapse.symm h
  rw [map_pow] at hd
  have h' := pow_dvd_euler (m := 1) RankOne.coordinate.toAddMonoidHom hd
  rw [pow_one, euler_spec_collapse] at h'
  have hh := map_dvd RankOne.collapse h'
  rwa [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply] at hh

variable [NumberField K]

/-- The radius is at most t times the degree, with t smaller than any
prescribed positive fraction of the relation threshold for D large. -/
theorem power_degree_radius (hn : 2 ≤ n) (hi : Irreducible F) (hr : FullRank F)
    (k m : ℕ) :
    ∃ N : ℕ, ∀ D : ℕ, N ≤ D → ∀ a : Vec n, NoShortRelation D a →
      ∀ p : K[X], Irreducible p → p.coeff 0 ≠ 0 → RankOne.NonTorsion p →
        p.toLaurent ∣ spec a F → p.natDegree ≤ D ^ k →
        ∃ t : ℕ, 0 < t ∧ m * t ≤ D ∧ radius a ≤ t * p.natDegree := by
  obtain ⟨N, B, hb, hB⟩ := sharp_root_gap_of_degree hn hi hr k
  obtain ⟨C, hc, hC⟩ := root_height_exponent K (6 * k) B hb
  obtain ⟨A, ha, hround⟩ := round_exponent 6 0 (by decide)
  refine ⟨max N ((A * (m * C + 1)) ^ 6), ?_⟩
  intro D hD a hdir p hp hp0 ht hd hdeg
  obtain ⟨hN, hlarge⟩ := max_le_iff.mp hD
  have hpos : 0 < D := lt_of_lt_of_le (by positivity) hlarge
  obtain ⟨x, _, hl, hu⟩ := hround D hpos
  have hx : A * (m * C + 1) ≤ x := le_of_not_gt fun h =>
    (Nat.pow_lt_pow_left h (by decide : 6 ≠ 0)).not_ge (hlarge.trans hl)
  have hx' : 0 < x := lt_of_lt_of_le (by positivity) hx
  refine ⟨C * x ^ 5, by positivity, ?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_left _ ha
    calc
      A * (m * (C * x ^ 5)) = A * (m * C) * x ^ 5 := by ac_rfl
      _ ≤ x * x ^ 5 := Nat.mul_le_mul_right _
        ((Nat.mul_le_mul_left A (Nat.le_succ _)).trans hx)
      _ = x ^ 6 := (pow_succ' ..).symm
      _ ≤ A * D := hu
  · let _ : Fact (Irreducible p) := ⟨hp⟩
    let _ : Module.Finite K (AdjoinRoot p) :=
      Module.Finite.of_basis (AdjoinRoot.powerBasis hp.ne_zero).basis
    let _ : NumberField (AdjoinRoot p) := NumberField.of_module_finite K _
    have hd' : p.natDegree ≤ x ^ (6 * k) := by
      rw [pow_mul]
      exact hdeg.trans (Nat.pow_le_pow_left hl k)
    exact (hC p hp0 ht _ _ hx' hd' (hB D hN a hdir p hp0 ht hd hdeg)).trans_eq
      (by ac_rfl)

/-- Uniformity in G is essential. Its coefficients may depend on the
direction and even on the chosen irreducible factor. -/
theorem power_relations (hn : 2 ≤ n) (hi : Irreducible F) (hr : FullRank F) (k M : ℕ) :
    ∃ N : ℕ, ∀ D : ℕ, N ≤ D → ∀ a : Vec n, NoShortRelation D a →
      ∀ p : K[X], Irreducible p → p.coeff 0 ≠ 0 → RankOne.NonTorsion p →
        p.toLaurent ∣ spec a F → p.natDegree ≤ D ^ k →
        ∀ G ∈ window K n M, p.toLaurent ∣ spec a G → F ∣ G := by
  obtain ⟨b, hb⟩ := exists_window F
  let C := b + M + 1
  have hC : 0 < C := Nat.succ_pos _
  have hf : F ∈ window K n C := window_mono (by unfold C; omega : b ≤ C) hb
  let L := 2 * C * n * 3 ^ (n - 1) * n
  obtain ⟨N, hN⟩ := power_degree_radius hn hi hr k (2 * (C * (L + 1)))
  refine ⟨N, ?_⟩
  intro D hD a ha p hp hp0 ht hd hdeg G hG hg
  by_contra h
  obtain ⟨t, ht', hle, hrad⟩ := hN D hD a ha p hp hp0 ht hd hdeg
  have hG' : G ∈ window K n C := window_mono (by unfold C; omega : M ≤ C) hG
  have hB : 2 * C * n * 3 ^ (n - 1) * (n * t) < (L + 1) * t := by
    rw [← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self L) ht'
  have hshort : NoShortRelation (2 * (C * ((L + 1) * t))) a := by
    rw [← mul_assoc C, ← mul_assoc]
    exact fun v hv h' => ha v hv fun i => (h' i).trans hle
  exact (common_degree_lt (by omega) hi h hf hG' hC ht' hB hshort hp0 hd hg).not_ge hrad

/-- On the original support every relation is a scalar multiple of F. -/
theorem power_relations_support (hn : 2 ≤ n) (hi : Irreducible F) (hr : FullRank F)
    (k : ℕ) :
    ∃ N : ℕ, ∀ D : ℕ, N ≤ D → ∀ a : Vec n, NoShortRelation D a →
      ∀ p : K[X], Irreducible p → p.coeff 0 ≠ 0 → RankOne.NonTorsion p →
        p.toLaurent ∣ spec a F → p.natDegree ≤ D ^ k →
        ∀ G : Laurent K n, G.coeff.support ⊆ F.coeff.support →
          p.toLaurent ∣ spec a G → ∃ c : K, G = F * single 0 c := by
  obtain ⟨M, hM⟩ := exists_window F
  obtain ⟨N, hN⟩ := power_relations hn hi hr k M
  refine ⟨N, ?_⟩
  intro D hD a ha p hp hp0 ht hd hdeg G hG hg
  have hg' : G ∈ window K n M :=
    mem_window.mpr fun v hv => mem_window.mp hM v (hG hv)
  obtain ⟨H, rfl⟩ := hN D hD a ha p hp hp0 ht hd hdeg G hg' hg
  obtain ⟨c, rfl⟩ := scalar_of_support_subset hi.ne_zero hG
  exact ⟨c, rfl⟩

/-- The Euler derivative gives an independent relation if a nontorsion
factor occurs twice. The bounded-degree hypothesis rules this out. -/
theorem power_simple (hn : 2 ≤ n) (hi : Irreducible F) (hr : FullRank F) (k : ℕ) :
    ∃ N : ℕ, ∀ D : ℕ, N ≤ D → ∀ a : Vec n, NoShortRelation D a →
      ∀ p : K[X], Irreducible p → p.coeff 0 ≠ 0 → RankOne.NonTorsion p →
        p.natDegree ≤ D ^ k → ¬ p.toLaurent ^ 2 ∣ spec a F := by
  obtain ⟨M, hM⟩ := exists_window F
  obtain ⟨N, hN⟩ := power_relations hn hi hr k M
  refine ⟨max N 1, ?_⟩
  intro D hD a ha p hp hp0 ht hdeg hsq
  obtain ⟨hN', hD'⟩ := max_le_iff.mp hD
  have hl : line a ≠ 0 := by
    intro h
    have ho : (fun _ : Fin n => (1 : ℤ)) ≠ 0 :=
      fun he => one_ne_zero (congrFun he ⟨0, by omega⟩)
    exact ha _ ho (fun _ => hD') (DFunLike.congr_fun h _)
  have hw : euler (line a) F ∈ window K n M := by
    apply mem_window.mpr
    intro v hv
    rw [Finsupp.mem_support_iff, euler_coeff] at hv
    exact mem_window.mp hM v (Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hv))
  have hd := (dvd_pow_self p.toLaurent (by decide : 2 ≠ 0)).trans hsq
  exact hr.not_dvd_euler hi.ne_zero hl
    (hN D hN' a ha p hp hp0 ht hd hdeg _ hw (dvd_spec_euler_of_sq_dvd hsq))

end Schinzel
