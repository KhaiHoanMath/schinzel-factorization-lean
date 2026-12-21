module

public import Schinzel.ToricVisible
public import Schinzel.GenericIrreducibility
public import Schinzel.NormDisjoint
public import Schinzel.Separation

@[expose] public section

/-!
# Visibility, character divisors and isogenies

An irreducible Laurent equation over a number field has a visible line
if and only if it divides no nonconstant character minus one. Visibility
therefore passes to each component of every isogeny pullback. For the
forward implication the line may lie entirely in the kernel of the
character. Differentiation deals with this case without moving the line.
-/

namespace Schinzel

open Matrix LaurentPolynomial AddMonoidAlgebra

variable {K : Type*} [Field K] {n : ℕ} {H G : Laurent K n} {V : Mat n}

private theorem spec_unit_of_char_kernel [CharZero K] {v u : Vec n} (hv : v ≠ 0)
    (hu : spec u H ≠ 0) (he : dotProduct v u = 0)
    (hd : H ∣ single v 1 - 1) : IsUnit (spec u H) := by
  obtain ⟨J,hJ⟩ := hd
  have h0 : spec u J = 0 := by
    apply (mul_eq_zero.mp (show spec u H * spec u J = 0 from ?_)).resolve_left hu
    rw [← map_mul,← hJ,map_sub,map_one,spec_single,he,← one_def,sub_self]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  let ℓ := Pi.evalAddMonoidHom (fun _ : Fin n => ℤ) i
  have hne : (ℓ v:K) ≠ 0 := Int.cast_ne_zero.mpr hi
  have h1 : euler ℓ (1 : Laurent K n) = 0 := by
    rw [one_def,euler_single,map_zero,Int.cast_zero,zero_mul,AddMonoidAlgebra.single_zero]
  have h := congrArg (euler ℓ) (sub_eq_iff_eq_add.mp hJ)
  rw [euler_single,mul_one,euler_add,euler_mul,h1,add_zero] at h
  have hu' := (monomial_unit v hne).map (spec u)
  rw [h,map_add,map_mul,h0,mul_zero,zero_add,map_mul] at hu'
  exact isUnit_of_mul_isUnit_left hu'

theorem Visible.nonTorsion [CharZero K] (h : Visible H) : NonTorsion H := by
  obtain ⟨u,hu,ht⟩ := h
  intro v hv hd
  by_cases h0 : dotProduct v u = 0
  · exact ht ⟨[],(spec_unit_of_char_kernel hv hu h0 hd).dvd⟩
  apply ht
  apply (torsionOnly_iff hu).mpr
  intro x hx
  have hz := eval₂_zero_of_dvd (_root_.map_dvd (spec u) hd) hx
  rw [map_sub,map_one,spec_single,single_eq_C_mul_T,map_one,one_mul,map_sub,map_one,
    eval₂_T,sub_eq_zero] at hz
  exact ⟨_, Int.natAbs_pos.mpr h0,pow_natAbs_eq_one.mpr (Units.ext hz)⟩

theorem FullRank.visible [NumberField K] (hr : FullRank H) (hn : 2 ≤ n)
    (hi : Irreducible H) : Visible H := by
  have hz : Outside (fun a => spec a H ≠ 0) :=
    ⟨collisionSet H,fun _ => spec_ne_zero hi.ne_zero⟩
  obtain ⟨a,ha,h⟩ := (hz.and (outside_core_nonunit hn hi hr)).exists_direction
  refine ⟨a,ha,?_⟩
  intro ht
  exact h (isUnit_of_dvd_one (((isCore_core ha).unique (core_one ht)).dvd))

private theorem visible_one {H : Laurent K 1}
    (h : NonTorsion H) (hi : Irreducible H) : Visible H := by
  let _ := laurent_pid K
  have he : spec ![1] H = RankOne.collapse H := by
    clear h hi
    induction H using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ h₁ h₂ => rw [map_add,h₁,h₂,map_add]
    | single v c =>
      rw [spec_single,dotProduct,Fin.sum_univ_one,RankOne.collapse,mapDomainRingEquiv_single]
      simp
      exact Or.inl rfl
  have hj : Irreducible (RankOne.collapse H) :=
    (MulEquiv.irreducible_iff RankOne.collapse).mpr hi
  refine ⟨![1],by rw [he]; exact hj.ne_zero,?_⟩
  rw [he]
  rintro ⟨l,hl⟩
  induction l with
  | nil => exact hj.not_isUnit (isUnit_of_dvd_one hl)
  | cons j l ih =>
    rw [List.map_cons,List.prod_cons] at hl
    exact ih ((hj.prime.dvd_or_dvd hl).resolve_left
      (RankOne.collapse_nontorsion h (j+1) (by omega)))

theorem NonTorsion.visible [NumberField K] (h : NonTorsion H) (hi : Irreducible H) :
    Visible H := by
  induction n with
  | zero => exact (not_irreducible_zero_dim H hi).elim
  | succ n ih =>
    by_cases hn : n = 0
    · subst n; exact visible_one h hi
    by_cases hr : FullRank H
    · exact hr.visible (by omega) hi
    obtain ⟨U,hu,Q,he⟩ := rank_drop hi.ne_zero hr
    obtain ⟨hj,hq⟩ := descend_hypotheses hu he hi h
    obtain ⟨u,h₀,ht⟩ := ih (nonTorsion_of_extend hq) (irreducible_extend_iff.mp hj)
    let b : Vec (n+1) := U⁻¹ *ᵥ Fin.cons 0 u
    have ha : Associated (spec b H) (spec u Q) := by
      have ha := he.map (spec b)
      simpa [spec_pull,spec_extend,b,mulVec_mulVec,mul_nonsing_inv U hu] using ha
    refine ⟨b,fun hz => h₀ (ha.eq_zero_iff.mp hz),?_⟩
    rintro ⟨l,hl⟩
    exact ht ⟨l,ha.symm.dvd.trans hl⟩

theorem visible_iff_nonTorsion [NumberField K] (hi : Irreducible H) :
    Visible H ↔ NonTorsion H := ⟨Visible.nonTorsion,fun h => h.visible hi⟩

/-- Multiplication of the character by det(V)² puts it in the
exponent lattice of V. Pullback regularity then detects the original
common divisor. -/
theorem NonTorsion.factor (h : NonTorsion H) (hi : Irreducible H)
    (hv : V.det ≠ 0) (hg : Irreducible G) (hd : G ∣ pull V H) : NonTorsion G := by
  intro v hn hdiv
  let t := V.det.natAbs^2
  have ht : (t:ℤ) = V.det * V.det := by simp [t, sq]
  let w := V.det • (v ᵥ* V.adjugate)
  have he : w ᵥ* V = (t:ℤ) • v := by
    unfold w
    rw [ht,smul_vecMul,vecMul_vecMul,adjugate_mul,vecMul_smul,
      vecMul_one,smul_smul]
  have hw : w ≠ 0 := by
    intro h0
    rw [h0,zero_vecMul,ht] at he
    exact hn ((smul_eq_zero.mp he.symm).resolve_left (mul_ne_zero hv hv))
  apply factor_not_dvd_pull hv hi (h w hw) hg hd
  rw [map_sub,map_one,pull_single,he]
  refine hdiv.trans ?_
  have hh := sub_one_dvd_pow_sub_one (single v (1:K)) t
  rwa [AddMonoidAlgebra.single_pow,one_pow,← Nat.cast_smul_eq_nsmul ℤ] at hh

theorem Visible.factor [NumberField K] (h : Visible H) (hi : Irreducible H)
    (hv : V.det ≠ 0) (hg : Irreducible G) (hd : G ∣ pull V H) : Visible G :=
  (h.nonTorsion.factor hi hv hg hd).visible hg

end Schinzel
