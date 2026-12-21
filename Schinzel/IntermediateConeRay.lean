module

public import Schinzel.IntermediateConeFacet

@[expose] public section

/-!
# A bounded nonzero integral ray

No strict feasibility is needed. In dimension at least two a coordinate
direction independent of the original point either yields a ray at
once, or takes the point to a proper face without reaching the origin.
-/

namespace Schinzel.Cone
open Matrix Intermediate
open scoped Matrix

variable {n D : ℕ}

def Small (n A : ℕ) : Prop :=
  ∀ (D : ℕ) (S : Finset (Vec n)) (c : Vec n), n+2 ≤ D → bound D S → c ≠ 0 → Inside S c →
    ∃ y : Vec n, y ≠ 0 ∧ inBox (D^A) y ∧ Inside S y

lemma small_one : Small 1 1 := by
  intro D S c hd _ hn hc
  have hc₀ : c 0 ≠ 0 := by
    intro h
    exact hn (funext fun i => by rw [Subsingleton.elim i 0]; exact h)
  rcases lt_or_gt_of_ne hc₀ with h|h
  · refine ⟨fun _ => -1,fun hz => by have := congrFun hz 0; simp at this,
      fun _ => by simp; omega,?_⟩
    intro v hv
    have hh := hc v hv
    simp [dotProduct] at hh ⊢
    exact le_of_not_gt fun h' => hh.not_gt (mul_neg_of_pos_of_neg h' h)
  refine ⟨fun _ => 1,fun hz => by have := congrFun hz 0; simp at this,
    fun _ => by simp; omega,?_⟩
  intro v hv
  have hh := hc v hv
  simp [dotProduct] at hh ⊢
  exact le_of_not_gt fun h' => hh.not_gt (mul_neg_of_neg_of_pos h' h)

lemma next_face {S : Finset (Vec n)} {c : Vec n} (hn : 2 ≤ n)
    (hc : Inside S c) (hne : c ≠ 0) :
    (∃ y : Vec n, y ≠ 0 ∧ inBox 1 y ∧ Inside S y) ∨
    ∃ v ∈ S, v ≠ 0 ∧ ∃ x : Vec n, x ≠ 0 ∧ Inside S x ∧ v ⬝ᵥ x = 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  obtain ⟨i,hi⟩ := Fintype.exists_ne_of_one_lt_card
    (by rw [Fintype.card_fin]; omega : 1 < Fintype.card (Fin n)) j
  let y : Vec n := Pi.single i 1
  by_cases h : ∃ v ∈ S, 0 < v ⬝ᵥ y
  · right
    obtain ⟨v,hv,hvy,hx⟩ := first_face hc h
    refine ⟨v,hv,fun he => by simp [he] at hvy,contact c y v,?_,hx,contact_zero _ _ _⟩
    intro he
    have hh := congrFun he j
    simp only [contact,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hh
    have hy : y j = 0 := by simp [y,hi.symm]
    rw [hy,mul_zero,sub_zero] at hh
    exact mul_ne_zero hvy.ne' hj hh
  left
  refine ⟨-y,by simp [y],?_,?_⟩
  · intro k
    simp [y,Pi.single_apply]
    split <;> simp
  intro v hv
  rw [dotProduct_neg,neg_nonneg]
  exact le_of_not_gt fun h' => h ⟨v,hv,h'⟩

lemma small_step {A : ℕ} (ih : Small n A) (hn : 1 ≤ n) :
    Small (n+1) (4*n+1+(4*n+2)*A) := by
  intro D S c hd hs hne hc
  rcases next_face (by omega) hc hne with ⟨y,hy,hb,hy'⟩|⟨v,hv,hv',x,hx,hx',hz⟩
  · exact ⟨y,hy,fun i => (hb i).trans (Nat.one_le_pow _ _ (by omega)),hy'⟩
  obtain ⟨V,L,hLV,hV,_,he⟩ := split_kernel (by omega) (by omega) hv' (hs v hv)
  have heq := (he x).mp hz
  have hLx : L *ᵥ x ≠ 0 := by
    intro h
    rw [h,mulVec_zero] at heq
    exact hx heq.symm
  have hd' := Nat.le_self_pow (show 4*n+2 ≠ 0 by omega) D
  obtain ⟨z,hz₀,hb,hz'⟩ := ih _ _ (L *ᵥ x) (by omega) (restrict_bound hs hV (by omega)) hLx
    (inside_restrict.mpr (by rwa [heq]))
  refine ⟨V *ᵥ z,fun h => hz₀ (split_injective hLV (h.trans (V.mulVec_zero).symm)),
    ?_,inside_restrict.mp hz'⟩
  intro i
  apply (inBox_radius _ i).trans
  refine (hV.radius_mulVec z).trans ?_
  exact (Nat.mul_le_mul_left _ (Finset.sup_le fun j _ => hb j)).trans (lifted_bound (by omega))

theorem short_ray (n : ℕ) : ∃ A, 1 ≤ A ∧ Small n A := by
  induction n with
  | zero =>
    refine ⟨1,le_rfl,?_⟩
    intro D S c _ _ hne
    exact (hne (funext fun i => Fin.elim0 i)).elim
  | succ n ih =>
    obtain ⟨A,_,hA⟩ := ih
    by_cases h : n = 0
    · subst n
      exact ⟨1,le_rfl,small_one⟩
    exact ⟨_,by omega,small_step hA (by omega)⟩

end Schinzel.Cone
