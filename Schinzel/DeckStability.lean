module

public import Schinzel.DeckTwist
public import Schinzel.Galois

@[expose] public section

/-!
# Stability under translation in the direction of a line

If a direction a lifts to b through an isogeny, translation by the
point with coordinates ζ to the powers aᵢ lifts to translation by the
corresponding point for b. This preserves the irreducibility tests
defining stability. For ζ of finite order only finitely many translates
of a fixed equation occur.
-/

noncomputable section
namespace Schinzel
open Matrix AddMonoidAlgebra
open scoped Matrix
variable {K : Type*} [Field K] {n : ℕ} {P : Laurent K n} {a : Vec n}

theorem deck_single (ζ : Kˣ) (a v : Vec n) (c : K) :
    deck ζ a (single v c) = single v ((ζ ^ dotProduct v a).val * c) := by
  ext w
  rw [← deck_twist, coeff_single, coeff_single, Finsupp.single_apply, Finsupp.single_apply]
  split
  · next h => rw [h]
  · exact mul_zero _

theorem pull_deck (U : Mat n) (ζ : Kˣ) (b : Vec n) (P : Laurent K n) :
    pull U (deck ζ (U *ᵥ b) P) = deck ζ b (pull U P) := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single v c => rw [deck_single, pull_single, pull_single, deck_single, dotProduct_mulVec]

theorem stableAlong_deck (hs : StableAlong P a) (ζ : Kˣ) :
    StableAlong (deck ζ a P) a := by
  intro U hU ha
  have hi := hs U hU ha
  obtain ⟨b, hb⟩ := LinearMap.mem_range.mp ha
  change U *ᵥ b = a at hb
  rw [← hb, pull_deck]
  exact (MulEquiv.irreducible_iff (deck ζ b)).mpr hi

theorem geometric_deck (ζ : Kˣ) (a : Vec n) (P : Laurent K n) :
    geometric (deck ζ a P) =
      deck (Units.map (algebraMap K (AlgebraicClosure K)).toMonoidHom ζ) a (geometric P) := by
  ext v
  rw [geometric_coeff, ← deck_twist, ← deck_twist, geometric_coeff, map_mul, ← map_zpow]
  rfl

theorem irreducible_geometric_deck (hi : Irreducible (geometric P)) (ζ : Kˣ) (a : Vec n) :
    Irreducible (geometric (deck ζ a P)) := by
  rw [geometric_deck, MulEquiv.irreducible_iff]
  exact hi

theorem finite_deck (P : Laurent K n) {ζ : Kˣ} (hζ : IsOfFinOrder ζ) :
    Set.Finite (Set.range (fun a : Vec n => deck ζ a P)) := by
  classical
  let p := orderOf ζ
  let _ : NeZero p := ⟨hζ.orderOf_pos.ne'⟩
  let s := P.coeff.support
  let image : (↥s → rootsOfUnity p K) → Laurent K n := fun c =>
    ofCoeff (Finsupp.onFinset s
      (fun v => if hv : v ∈ s then (↑(c ⟨v,hv⟩).val : K) * P.coeff v else 0)
      (by intro v h; by_contra hv; simp [hv] at h))
  apply (Set.finite_range image).subset
  rintro _ ⟨a, rfl⟩
  have hm (v : Vec n) : ζ ^ dotProduct v a ∈ rootsOfUnity p K := by
    rw [mem_rootsOfUnity, ← zpow_natCast, ← zpow_mul, zpow_mul', zpow_natCast]
    rw [show p = orderOf ζ from rfl, pow_orderOf_eq_one, one_zpow]
  refine ⟨fun v => ⟨_, hm v.val⟩, ?_⟩
  ext v
  rw [← deck_twist]
  change (if v ∈ s then (↑(ζ ^ dotProduct v a) : K) * P.coeff v else 0) =
    (↑(ζ ^ dotProduct v a) : K) * P.coeff v
  split
  · rfl
  · next h => rw [Finsupp.notMem_support_iff.mp h, mul_zero]

end Schinzel
