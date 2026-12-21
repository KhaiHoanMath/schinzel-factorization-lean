module

public import Schinzel.BoundedRelations
public import Schinzel.MinimalPair
public import Schinzel.PowerRelations
public import Schinzel.ThreeZeros

@[expose] public section

/-!
# Uniqueness of the support relation and simplicity

A minimal relation among the specialized monomials gives simultaneous
bounded representatives. After omitting any one term, the remaining
terms are linearly independent. Subtracting a multiple of the original
relation then proves uniqueness. The logarithmic derivative cannot give
a second relation.
-/

namespace Schinzel
open AddMonoidAlgebra
open scoped Classical Polynomial

universe u
variable {K : Type u} [Field K] [NumberField K] {n : ℕ} {F : Laurent K n}

theorem outside_support_deletion (hz : CommonZeros K n) (hi : Irreducible F)
    {t : Finset (Vec n)} (ht : t ⊂ F.coeff.support) :
    Outside (fun a => ∀ (p : K[X]) [Fact (Irreducible p)] (_hp : p.coeff 0 ≠ 0),
      RankOne.NonTorsion p → p.toLaurent ∣ spec a F →
      ∀ G : Laurent K n, G.coeff.support ⊆ t → p.toLaurent ∣ spec a G → G = 0) := by
  obtain ⟨B, hb, hpair⟩ := minimal_pair.{u} F.coeff.support (fun v => F.coeff v)
  refine ((minimal_sum_of_common hz hi).and
    (outside_bounded_independence hz hi B hb t ht)).mono ?_
  rintro a ⟨hmin, hind⟩ p hpi hp hnt hd G hg hdg
  let _ : Module.Finite K (AdjoinRoot p) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis hpi.out.ne_zero).basis
  let _ : NumberField (AdjoinRoot p) := NumberField.of_module_finite K _
  obtain ⟨y, hy, hbd⟩ := hpair (AdjoinRoot p) (algebraMap K (AdjoinRoot p))
    (rootUnit p hp) (line a) _ (Finset.Subset.refl _) (hmin p hp hnt hd)
  have hli := hind p hp hnt hd y hy (fun i h => hbd i (ht.1 h))
  have hzero : G.coeff = 0 := by
    apply (linearIndepOn_iff.mp hli) G.coeff ((Finsupp.mem_supported _ _).mpr hg)
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    have he := congrArg (· * y) (sum_blockTerms G a p hp hdg)
    simpa only [Finset.sum_mul, blockTerms, Algebra.smul_def, mul_assoc, zero_mul] using he
  ext i
  rw [hzero, coeff_zero]

theorem outside_support_rigidity (hz : CommonZeros K n) (hi : Irreducible F) :
    Outside (fun a => ∀ (p : K[X]) [Fact (Irreducible p)] (_hp : p.coeff 0 ≠ 0),
      RankOne.NonTorsion p → p.toLaurent ∣ spec a F →
      ∀ G : Laurent K n, G.coeff.support ⊆ F.coeff.support → p.toLaurent ∣ spec a G →
        ∃ c : K, G = F * single 0 c) := by
  obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr (show F.coeff ≠ 0 by
    intro h; apply hi.ne_zero; ext i; rw [h, coeff_zero])
  refine (outside_support_deletion hz hi (Finset.erase_ssubset hv)).mono ?_
  intro a h p _ hp hnt hd G hg hdg
  let c := G.coeff v / F.coeff v
  refine ⟨c, sub_eq_zero.mp (h p hp hnt hd _ ?_ ?_)⟩
  · intro i hi'
    rw [Finsupp.mem_support_iff, coeff_sub, Finsupp.sub_apply, coeff_mul_single_zero] at hi'
    apply Finset.mem_erase.mpr
    refine ⟨?_, ?_⟩
    · rintro rfl
      exact hi' (sub_eq_zero.mpr (mul_div_cancel₀ _ (Finsupp.mem_support_iff.mp hv)).symm)
    · by_contra hn
      have hG := Finsupp.notMem_support_iff.mp (mt (@hg i) hn)
      exact hi' (by rw [hG, Finsupp.notMem_support_iff.mp hn, zero_mul, sub_zero])
  · rw [map_sub, map_mul]
    exact dvd_sub hdg (hd.trans (dvd_mul_right ..))

theorem outside_simple_of_common (hz : CommonZeros K n) (hn : 2 ≤ n)
    (hi : Irreducible F) (hr : FullRank F) :
    Outside (fun a => ∀ p : K[X], Irreducible p → p.coeff 0 ≠ 0 →
      RankOne.NonTorsion p → ¬ p.toLaurent ^ 2 ∣ spec a F) := by
  have hrel : Outside (fun a : Vec n => NoShortRelation 1 a) :=
    (eventually_generic_iff _).mpr ⟨1, fun _ h => h⟩
  refine (hrel.and (outside_support_rigidity hz hi)).mono ?_
  rintro a ⟨ha, h⟩ p hp hp0 ht hsq
  let _ : Fact (Irreducible p) := ⟨hp⟩
  have hl : line a ≠ 0 := by
    intro he
    have ho : (fun _ : Fin n => (1 : ℤ)) ≠ 0 :=
      fun h' => one_ne_zero (congrFun h' ⟨0, by omega⟩)
    exact ha _ ho (fun _ => le_rfl) (DFunLike.congr_fun he _)
  have hs : (euler (line a) F).coeff.support ⊆ F.coeff.support := by
    intro v hv
    rw [Finsupp.mem_support_iff, euler_coeff] at hv
    exact Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hv)
  exact hr.not_dvd_euler hi.ne_zero hl (by
    obtain ⟨c, he⟩ := h p hp0 ht ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hsq)
      _ hs (dvd_spec_euler_of_sq_dvd hsq)
    exact ⟨_, he⟩)

end Schinzel
