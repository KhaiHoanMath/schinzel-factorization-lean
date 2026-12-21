module

public import Schinzel.Reduction
public import Schinzel.TestLine

@[expose] public section

/-!
# Detecting irreducibility by generic lines

If generic lines give irreducible specializations before deletion of the
torsion part, then every isogeny pullback is irreducible. In full rank
over a number field these specializations generically survive deletion.
-/

noncomputable section
namespace Schinzel
open Matrix AddMonoidAlgebra
open scoped Matrix

variable {K : Type*} [Field K] {n : ℕ} {F : Laurent K n} {U : Mat n}

/-- A specialization with distinct terms reflects units. -/
theorem isUnit_of_spec {a : Vec n} (ha : Generic (collisionSet F) a)
    (h : IsUnit (spec a F)) : IsUnit F := by
  have h' := h.map (RankOne.collapse (K := K)).symm
  obtain ⟨v, c, hc, he⟩ := unit_single h'
  apply_fun RankOne.collapse at he
  rw [RingEquiv.apply_symm_apply, RankOne.collapse, mapDomainRingEquiv_single] at he
  have hs := spec_support_eq_image (F := F) ha
  rw [he, coeff_single, Finsupp.support_single _ hc] at hs
  have ho : F.coeff.support.card = 1 := by
    rw [← Finset.card_image_of_injOn (support_separated F ha), ← hs]
    exact Finset.card_singleton _
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp ho
  have hne : F.coeff w ≠ 0 := Finsupp.mem_support_iff.mp (by simp [hw])
  have hw' : F = single w (F.coeff w) := by
    ext i
    rw [coeff_single, Finsupp.single_apply]
    split
    · subst i; rfl
    · rename_i hne'
      exact Finsupp.notMem_support_iff.mp (by simp [hw, Ne.symm hne'])
  rw [hw']
  exact monomial_unit w hne


theorem Outside.exists_direction {P : Vec n → Prop} (h : Outside P) :
    ∃ a, P a := by
  obtain ⟨S, hS⟩ := h
  obtain ⟨a, h⟩ := exists_generic S
  exact ⟨a, hS a h⟩

theorem Outside.pullback {P : Vec n → Prop} (h : Outside P) (hu : U.det ≠ 0) :
    Outside (fun b => P (U *ᵥ b)) := by
  obtain ⟨S, hS⟩ := h
  refine ⟨S.image (fun v => v ᵥ* U), fun b hb => hS _ ?_⟩
  intro v hv hv0
  rw [dotProduct_mulVec]
  apply hb _ (Finset.mem_image_of_mem _ hv)
  intro he
  exact hv0 (exponent_injective hu (he.trans (zero_vecMul U).symm))

/-- Generic irreducibility of the univariate specialization implies
irreducibility of the original Laurent equation. -/
theorem irreducible_of_spec (h : Outside (fun a => Irreducible (spec a F))) :
    Irreducible F := by
  obtain ⟨a, ha⟩ := h.exists_direction
  refine ⟨fun hu => ha.not_isUnit (hu.map _), ?_⟩
  intro P Q he
  have hp : Outside (Generic (collisionSet P)) := ⟨_, fun _ h => h⟩
  have hq : Outside (Generic (collisionSet Q)) := ⟨_, fun _ h => h⟩
  obtain ⟨b, hi, hb, hb'⟩ := (h.and (hp.and hq)).exists_direction
  exact (hi.isUnit_or_isUnit (by rw [he, map_mul])).imp
    (isUnit_of_spec hb) (isUnit_of_spec hb')

theorem irreducible_pull_of_spec (h : Outside (fun a => Irreducible (spec a F)))
    (hu : U.det ≠ 0) : Irreducible (pull U F) := by
  apply irreducible_of_spec
  simpa only [spec_pull] using h.pullback hu


theorem FullRank.two_terms {K : Type*} [Field K] {J : Laurent K n} (hr : FullRank J)
    (hn : 0 < n) : 2 ≤ J.coeff.support.card := by
  let ℓ : Vec n →+ ℤ := Pi.evalAddMonoidHom (fun _ ↦ ℤ) ⟨0, hn⟩
  have hℓ : ℓ ≠ 0 := fun he ↦ one_ne_zero (DFunLike.congr_fun he (fun _ ↦ 1))
  obtain ⟨v, hv, w, hw, h⟩ := hr ℓ hℓ
  exact Finset.one_lt_card.mpr ⟨v, hv, w, hw, ne_of_apply_ne _ h⟩

variable [NumberField K]

/-- Any positive modulus works if the generic specialization itself
is irreducible. The factor list consists of the whole pullback. -/
theorem finite_rule_of_irreducible_spec (hn : 2 ≤ n) (hr : FullRank F)
    (h : Outside (fun a => Irreducible (spec a F))) {e : ℕ} (he : 0 < e) :
    FiniteRule F e := by
  have hf := irreducible_of_spec h
  apply finite_rule_of_fixed he
  intro V hV
  refine ⟨[pull V F], (h.and (outside_core_nonunit hn hf hr)).mono ?_⟩
  rintro a ⟨hir, hnu⟩ _ b hb
  have hi := irreducible_pull_of_spec h hV
  have hc := (isCore_core hir.ne_zero).dvd
  have hass := (hir.dvd_iff.mp hc).resolve_left hnu
  have hb' : spec b (pull V F) = spec a F := by rw [spec_pull, hb]
  refine ⟨hb, hir.ne_zero, by simp, by simpa using hi, ?_, by simp, ?_⟩
  · intro J hm
    obtain rfl := List.mem_singleton.mp hm
    rw [hb']
    exact ⟨hir.ne_zero, hass.irreducible hir⟩
  · simp [hb']

theorem conclusion_of_irreducible_spec (hn : 2 ≤ n) (hr : FullRank F)
    (h : Outside (fun a => Irreducible (spec a F))) : Conclusion F :=
  ⟨(finite_rule_of_irreducible_spec hn hr h (Nat.one_pos)).forget,
    fun _ hs => finite_rule_of_irreducible_spec hn hr h
      (Smith.uniform_list_second.{_,0,0} (F := F) hn hs).1⟩

end Schinzel

