module

public import Schinzel.TheoremA
public import Schinzel.OneVariable
public import Schinzel.Extend
public import Schinzel.RankDrop

@[expose] public section

/-!
# Descent to the affine span

The non-full-rank case in §7.6 requires two changes to the data in the finite
list. A unimodular change of variables acts on its matrices by left
multiplication with the inverse. An extra unused variable adds an identity
block. Neither operation changes the specialized factors.
-/

noncomputable section
namespace Schinzel
open Matrix AddMonoidAlgebra
variable {K : Type*} [Field K] {n : ℕ} {F Q : Laurent K n} {U : Mat n}

def changeVariables (U : Mat n) (hu : IsUnit U.det) :
    Laurent K n ≃+* Laurent K n where
  __ := pull U
  invFun := pull U⁻¹
  left_inv P := by
    change pull U⁻¹ (pull U P) = P
    rw [← pull_mul, mul_nonsing_inv U hu, pull_one]
  right_inv P := by
    change pull U (pull U⁻¹ P) = P
    rw [← pull_mul, nonsing_inv_mul U hu, pull_one]

theorem descend_hypotheses (hu : IsUnit U.det) (ha : Associated F (pull U Q))
    (hf : Irreducible F) (ht : NonTorsion F) :
    Irreducible Q ∧ NonTorsion Q := by
  have hj := ha.irreducible hf
  refine ⟨(MulEquiv.irreducible_iff (changeVariables (K := K) U hu)).mp hj, ?_⟩
  intro v hv hd
  have hn : v ᵥ* U ≠ 0 :=
    fun h => hv (exponent_injective hu.ne_zero (h.trans (map_zero _).symm))
  apply ht _ hn
  apply ha.dvd.trans
  simpa only [map_sub, pull_single, map_one] using map_dvd (pull U) hd

theorem Induces.change (hu : IsUnit U.det) (ha : Associated F (pull U Q))
    {a b : Vec n} {V : Mat n} {l : List (Laurent K n)}
    (h : Induces Q (U *ᵥ a) V b l) : Induces F a (U⁻¹ * V) b l := by
  have hp := ha.map (spec a)
  rw [spec_pull] at hp
  have hn := mt hp.eq_zero_iff.mp h.nonzero
  have hc := (isCore_core hn).unique ((isCore_core h.nonzero).transport hp)
  refine ⟨?_, hn, ?_, h.factors, h.surviving, h.distinct, hc.trans h.target⟩
  · rw [← mulVec_mulVec, h.direction, mulVec_mulVec, nonsing_inv_mul U hu, one_mulVec]
  · have he := ha.map (pull (U⁻¹ * V))
    rw [← pull_mul, ← mul_assoc, mul_nonsing_inv U hu, one_mul] at he
    exact he.trans h.source

theorem FactorizationRule.change (h : FactorizationRule Q)
    (hu : IsUnit U.det) (ha : Associated F (pull U Q)) : FactorizationRule F := by
  classical
  obtain ⟨s, hs, he⟩ := h
  have ht := (eventually_generic_iff _).mpr he
  have inv := (isUnit_nonsing_inv_det _ hu).ne_zero
  refine ⟨s.image (fun V => U⁻¹ * V), ?_, (eventually_generic_iff _).mp ?_⟩
  · intro W hw
    obtain ⟨V, hv, rfl⟩ := Finset.mem_image.mp hw
    rw [det_mul]
    exact mul_ne_zero inv (hs _ hv)
  apply (Outside.descend inv ht).mono
  intro a h'
  have hi : U⁻¹ *ᵥ U *ᵥ a = a := by rw [mulVec_mulVec, nonsing_inv_mul U hu, one_mulVec]
  obtain ⟨V, hv, b, l, hl⟩ := h' _ hi
  exact ⟨_, Finset.mem_image_of_mem _ hv, b, l, hl.change hu ha⟩

/-- Descent with no arithmetic hypotheses beyond the one-variable base case.
Only the full-rank cases in dimensions two through n are needed. -/
theorem reduce_to_full_rank [NumberField K] (hf : Irreducible F) (ht : NonTorsion F)
    (step : ∀ r : ℕ, 2 ≤ r → r ≤ n → ∀ P : Laurent K r,
      Irreducible P → NonTorsion P → FullRank P → FactorizationRule P) :
    FactorizationRule F := by
  induction n with
  | zero => exact (not_irreducible_zero_dim F hf).elim
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      exact finite_rule_one hf ht
    by_cases hr : FullRank F
    · exact step _ (by omega) le_rfl F hf ht hr
    obtain ⟨U, hu, Q, ha⟩ := rank_drop hf.ne_zero hr
    obtain ⟨hj, hq⟩ := descend_hypotheses hu ha hf ht
    have h := ih (irreducible_extend_iff.mp hj) (nonTorsion_of_extend hq)
      (fun r h2 hr => step r h2 (by omega))
    exact h.extend.change hu ha

/-- The first and the strengthened conclusions of Theorem A for one input.
The number field and nontorsion irreducible equation are quantified below. -/
def Conclusion (F : Laurent K n) : Prop :=
  FactorizationRule F ∧ (2 ≤ n → ∀ hr : FullRank F, FiniteRule F (modulus hr))

/-- The statement to be proved unconditionally in all dimensions. -/
def TheoremA (K : Type*) [Field K] [NumberField K] (n : ℕ) : Prop :=
  ∀ F : Laurent K n, Irreducible F → NonTorsion F → Conclusion F

/-- Theorem A in dimension one, with its hypotheses exactly as in higher rank. -/
theorem theoremA_one (K : Type*) [Field K] [NumberField K] : TheoremA K 1 :=
  fun _ hf ht => ⟨finite_rule_one hf ht, fun hn => by omega⟩

/-- Three inputs of the original reduction. Reduction.lean eliminates the first two. -/
structure Inputs (K : Type*) [Field K] (n : ℕ) : Prop where
  components : ∀ F : Laurent K n, Irreducible F → NonTorsion F →
    FullRank F → ComponentDescription F
  common : CommonZeros K n
  line : LineTheorem K n

/-- Both conclusions for every Laurent polynomial in n variables, conditional
on the indicated inputs in dimensions two through n. -/
theorem theoremA_of_inputs [NumberField K]
    (H : ∀ r : ℕ, 2 ≤ r → r ≤ n → Inputs K r) : TheoremA K n := by
  have full (r : ℕ) (h2 : 2 ≤ r) (hr : r ≤ n) (P : Laurent K r)
      (hp : Irreducible P) (ht : NonTorsion P) (hs : FullRank P) :
      FiniteRule P (modulus hs) := by
    have h := H r h2 hr
    exact fullRank_reduction h2 hp hs (h.components P hp ht hs) h.common h.line
  intro F hf ht
  refine ⟨reduce_to_full_rank hf ht ?_, fun hn => full n hn le_rfl F hf ht⟩
  exact fun r h2 hr P hp ht hs => (full r h2 hr P hp ht hs).forget

end Schinzel
