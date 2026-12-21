module

public import Schinzel.ToricVisibleFactor
public import Schinzel.FibreReduction

@[expose] public section

/-!
# Retaining the visible factors

Extract the visible irreducible factors with their multiplicities.
The product contains the univariate core on every line for which the
specialization is nonzero. Both properties persist under isogenies.
-/

namespace Schinzel

open Matrix

variable {K : Type*} [Field K] {n s : ℕ}
  {J : Laurent K n} {F G : Laurent K s} {V : Rect n s} {B : Mat s}

def AllVisible (F : Laurent K s) : Prop :=
  ∀ Q, Irreducible Q → Q ∣ F → Visible Q

theorem AllVisible.of_dvd (h : AllVisible F) (hd : G ∣ F) : AllVisible G :=
  fun Q hi hq => h Q hi (hq.trans hd)

theorem AllVisible.mul (h : AllVisible F) (hg : AllVisible G) : AllVisible (F*G) := by
  let _ := laurent_ufd K s
  exact fun Q hi hq => (hi.prime.dvd_or_dvd hq).elim (h Q hi) (hg Q hi)

theorem Visible.allVisible (h : Visible G) (hg : Irreducible G) : AllVisible G := by
  intro Q hi hd
  have ha := dvd_dvd_iff_associated.mp ⟨hd, hi.dvd_symm hg hd⟩
  obtain ⟨u,hu,ht⟩ := h
  have he := ha.map (spec u)
  refine ⟨u,fun hz => hu (he.eq_zero_iff.mp hz),?_⟩
  rintro ⟨l,hl⟩
  exact ht ⟨l,he.symm.dvd.trans hl⟩

theorem AllVisible.pull [NumberField K] (h : AllVisible G) (hg : G ≠ 0) (hB : B.det ≠ 0) :
    AllVisible (pull B G) := by
  let _ := laurent_ufd K s
  induction G using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hg rfl).elim
  | unit u hu => exact fun Q hi hd => (hi.not_isUnit (isUnit_of_dvd_unit hd (hu.map _))).elim
  | mul a i ha hi ih =>
    rw [map_mul]
    refine AllVisible.mul ?_ (ih (h.of_dvd (dvd_mul_left _ _)) ha)
    intro Q hq hd
    exact (h _ hi (dvd_mul_right _ _)).factor hi hB hq hd

theorem CarriesCore.pull (h : CarriesCore J V G) (B : Mat s) :
    CarriesCore J (V*B) (pull B G) := by
  constructor
  · rw [chartPull_mul]
    exact _root_.map_dvd (Schinzel.pull B) h.1
  · intro x hx
    rw [← mulVec_mulVec] at hx
    rw [← mulVec_mulVec,spec_pull]
    exact h.2 _ hx

private theorem extract_visible (hf : F ≠ 0) :
    ∃ G : Laurent K s, G ∣ F ∧ AllVisible G ∧
      ∀ u : Vec s, spec u F ≠ 0 → core (spec u F) ∣ spec u G := by
  let _ := laurent_ufd K s
  induction F using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hf rfl).elim
  | unit u hu =>
    exact ⟨u,dvd_rfl,fun Q hi hd => (hi.not_isUnit (isUnit_of_dvd_unit hd hu)).elim,
      fun _ hne => (isCore_core hne).dvd⟩
  | mul a i ha hi ih =>
    obtain ⟨G,hd,hg,hcore⟩ := ih ha
    by_cases hv : Visible i
    · refine ⟨i*G,mul_dvd_mul dvd_rfl hd,(hv.allVisible hi).mul hg,?_⟩
      intro u hu
      rw [map_mul] at hu
      have h₁ := isCore_core (left_ne_zero_of_mul hu)
      have h₂ := isCore_core (right_ne_zero_of_mul hu)
      rw [map_mul,map_mul]
      exact ((isCore_core hu).unique (h₁.mul h₂)).dvd.trans
        (mul_dvd_mul h₁.dvd (hcore _ (right_ne_zero_of_mul hu)))
    · refine ⟨G,hd.trans (dvd_mul_left _ _),hg,?_⟩
      intro u hu
      rw [map_mul] at hu
      have ht : TorsionOnly (spec u i) :=
        by_contra fun h => hv ⟨u,left_ne_zero_of_mul hu,h⟩
      have h₂ := isCore_core (right_ne_zero_of_mul hu)
      have he := (isCore_core hu).unique ((core_one ht).mul h₂)
      rw [one_mul] at he
      rw [map_mul]
      exact he.dvd.trans (hcore _ (right_ne_zero_of_mul hu))

theorem exists_visible_carrier (h : chartPull V J ≠ 0) :
    ∃ G, CarriesCore J V G ∧ AllVisible G := by
  obtain ⟨G,hd,hg,hc⟩ := extract_visible h
  refine ⟨G,⟨hd,?_⟩,hg⟩
  intro u hu
  rw [← spec_chartPull] at hu ⊢
  exact hc u hu

end Schinzel
