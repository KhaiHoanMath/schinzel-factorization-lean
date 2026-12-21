module

public import Schinzel.Specialization
public import Schinzel.FullRank
public import Schinzel.SmithBasis

@[expose] public section

/-!
# The second Smith invariant and the last step of Theorem A

We distinguish three inputs. The geometric one describes the fibres of two
maps from a common power cover. It makes no reference to the second Smith
invariant. The other two concern specialization on a line and common zeros.
-/

noncomputable section
namespace Schinzel

open Smith AddMonoidAlgebra Matrix
variable {K : Type*} [Field K] {n : ℕ} {F : Laurent K n}

def geometric (F : Laurent K n) : Laurent (AlgebraicClosure K) n :=
  mapRingHom (Vec n) (algebraMap K (AlgebraicClosure K)) F

@[simp] theorem support_geometric (F : Laurent K n) :
    (geometric F).coeff.support = F.coeff.support := by
  ext v
  simp [geometric, coeff_mapRingHom]

/-- The set X indexes the geometric components over one fixed component of F.
Two ground-field labels agree precisely when the components differ by a
conjugation preserving that base component and a lattice translation. -/
structure OrbitLabels (F : Laurent K n) (U : Mat n) {X Γ : Type}
    [AddAction (Vec n) X] (conj : Γ → X → X) where
  label : X → Fin (factorCount (pull U F))
  onto : Function.Surjective label
  fibre : ∀ x y, label x = label y ↔
    ∃ g : Γ, x ∈ AddAction.orbit U.mulVecLin.range.toAddSubgroup (conj g y)

/-- The geometric input. Both pullbacks must use the same normalized factors
and the same conjugations. No comparison of the counts is assumed. -/
def ComponentDescription (F : Laurent K n) : Prop :=
  ∀ U V : Mat n, U.det ≠ 0 → V.det ≠ 0 →
    ∃ (σ X Γ : Type) (_ : Fintype σ) (_ : Fintype X) (_ : Nonempty X)
      (_ : AddAction (Vec n) X) (P : Laurent (AlgebraicClosure K) n)
      (G : σ × X → Laurent (AlgebraicClosure K) n)
      (k : σ) (ζ : (AlgebraicClosure K)ˣ) (m : ℕ) (conj : Γ → X → X),
      DeckData (geometric F) P G k ζ m ∧
      Nonempty (OrbitLabels F (U * V) conj) ∧ Nonempty (OrbitLabels F U conj)

/-- Equal kernel relations give equal numbers of labels. -/
theorem count_eq_of_fibres {X : Type*} {r s : ℕ} {p : X → Fin r} {q : X → Fin s}
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (he : ∀ x y, p x = p y ↔ q x = q y) : r = s := by
  have aux {i j : ℕ} {f : X → Fin i} {g : X → Fin j} (hf : Function.Surjective f)
      (h : ∀ x y, g x = g y → f x = f y) : i ≤ j := by
    let t := Function.surjInv hf
    have ht : Function.RightInverse t f := Function.rightInverse_surjInv hf
    have hinj : Function.Injective (g ∘ t) := by
      intro a b hab
      exact (ht a).symm.trans ((h _ _ hab).trans (ht b))
    simpa using Fintype.card_le_of_injective _ hinj
  exact le_antisymm (aux hp fun x y => (he x y).mpr) (aux hq fun x y => (he x y).mp)

/-- The modulus used in the second assertion of Theorem A. -/
def modulus (hr : FullRank F) : ℕ := secondInvariant _ (vertexLattice_rank hr)

theorem countComparison_of_components (hr : FullRank F) (h : ComponentDescription F) :
    CountComparison F (modulus hr) := by
  intro U V hU hV he
  obtain ⟨σ, X, Γ, iσ, iX, hX, act, P, G, k, ζ, m, conj, hD, ⟨p⟩, ⟨q⟩⟩ := h U V hU hV
  have hR : FullRank (geometric F) := by simpa [FullRank] using hr
  have hm : modulus hR = modulus hr := by
    unfold modulus
    simp
  apply le_of_eq
  apply count_eq_of_fibres p.onto q.onto
  intro x y
  rw [p.fibre, q.fibre]
  apply exists_congr
  intro g
  have horb := hD.orbit_second hR (U * V).mulVecLin.range (conj g y)
  change AddAction.orbit ((U * V).mulVecLin.range ⊔ multiples n (modulus hR)).toAddSubgroup
      (conj g y) = _ at horb
  rw [hm, he] at horb
  rw [horb]

/-- The line-specialization assertion needed by the induction in §7. -/
def LineTheorem (K : Type*) [Field K] (n : ℕ) : Prop :=
  ∀ J : Laurent K n, Irreducible J → FullRank J →
    Outside (fun b => StableAlong J b → Irreducible (core (spec b J)))

/-- Conditional full-rank reduction, with the image lattice prescribed by d₂. -/
theorem fullRank_reduction [CharZero K] (hn : 2 ≤ n) (hf : Irreducible F)
    (hr : FullRank F) (hD : ComponentDescription F) (hz : CommonZeros K n)
    (hl : LineTheorem K n) : FiniteRule F (modulus hr) := by
  apply finite_rule_of_inputs hf (uniform_list_second.{_,0,0} (F := F) hn hr).1
    (countComparison_of_components hr hD) hz
  intro U hU J hj hd
  exact hl J hj (fullRank_factor hU hf hr hj hd)

end Schinzel
