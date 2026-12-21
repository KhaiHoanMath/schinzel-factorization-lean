module

public import Schinzel.IntermediateHeight

@[expose] public section

/-!
# Descending to a face of an integral cone

Moving from a given point in the negative of a chosen direction hits
a first face. Multiplication by the denominator keeps the new point
integral, and the split kernel of the face normal gives a coordinate
system for the next induction step.
-/

namespace Schinzel.Cone
open Matrix Intermediate
open scoped Matrix

variable {n s D : ℕ}

def Inside (S : Finset (Vec n)) (x : Vec n) : Prop :=
  ∀ v ∈ S, 0 ≤ v ⬝ᵥ x

def Pointed (S : Finset (Vec n)) : Prop :=
  ∀ x : Vec n, (∀ v ∈ S, v ⬝ᵥ x = 0) → x = 0

def bound (D : ℕ) (S : Finset (Vec n)) : Prop := ∀ v ∈ S, inBox D v

variable {S : Finset (Vec n)} {c y : Vec n}

def contact (c y v : Vec n) := (v ⬝ᵥ y) • c - (v ⬝ᵥ c) • y

lemma contact_zero (c y v : Vec n) : v ⬝ᵥ contact c y v = 0 := by
  rw [contact,dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,mul_comm,
    sub_self]

lemma first_face (hc : Inside S c) (hy : ∃ v ∈ S, 0 < v ⬝ᵥ y) :
    ∃ v ∈ S, 0 < v ⬝ᵥ y ∧ Inside S (contact c y v) := by
  obtain ⟨z,hz,hzy⟩ := hy
  let f := fun v : Vec n => ((v ⬝ᵥ c : ℤ) : ℚ) / (v ⬝ᵥ y : ℤ)
  obtain ⟨v,hv,hmin⟩ := Finset.exists_min_image (S.filter fun v => 0 < v ⬝ᵥ y) f
    ⟨z,Finset.mem_filter.mpr ⟨hz,hzy⟩⟩
  obtain ⟨hvS,hvy⟩ := Finset.mem_filter.mp hv
  refine ⟨v,hvS,hvy,?_⟩
  intro w hw
  rw [contact,dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,sub_nonneg]
  by_cases hwy : 0 < w ⬝ᵥ y
  · have hh := (div_le_div_iff₀ (by exact_mod_cast hvy : 0 < ((v ⬝ᵥ y : ℤ) : ℚ))
        (by exact_mod_cast hwy : 0 < ((w ⬝ᵥ y : ℤ) : ℚ))).mp
      (hmin w (Finset.mem_filter.mpr ⟨hw,hwy⟩))
    rw [mul_comm (v ⬝ᵥ y)]
    exact_mod_cast hh
  exact (mul_nonpos_of_nonneg_of_nonpos (hc v hvS) (le_of_not_gt hwy)).trans
    (mul_nonneg hvy.le (hc w hw))

def restrict (S : Finset (Vec n)) (V : Rect n s) : Finset (Vec s) :=
  S.image fun v => v ᵥ* V

lemma inside_restrict {V : Rect n s} {x : Vec s} :
    Inside (restrict S V) x ↔ Inside S (V *ᵥ x) := by
  constructor
  · intro h v hv
    rw [dotProduct_mulVec]
    exact h _ (Finset.mem_image_of_mem _ hv)
  intro h w hw
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
  rw [← dotProduct_mulVec]
  exact h _ hv

lemma pointed_restrict (h : Pointed S) {V : Rect n s} {L : Rect s n} (hl : L*V = 1) :
    Pointed (restrict S V) := by
  intro x hx
  apply split_injective hl
  rw [mulVec_zero]
  apply h
  intro v hv
  rw [dotProduct_mulVec]
  exact hx _ (Finset.mem_image_of_mem _ hv)

lemma restrict_bound {S : Finset (Vec (n+1))} {V : Rect (n+1) n}
    (hs : bound D S) (hv : entryBound (D^(4*n)) V) (hd : n+1 ≤ D) :
    bound (D^(4*n+2)) (restrict S V) := by
  intro x hx
  obtain ⟨v,hvS,rfl⟩ := Finset.mem_image.mp hx
  intro i
  apply (hv.restrict (hs _ hvS) i).trans
  rw [pow_succ,pow_succ' D (4*n)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd)

lemma lifted_bound {B : ℕ}
    (hd : n+1 ≤ D) : n*D^(4*n)*(D^(4*n+2))^B ≤ D^(4*n+1+(4*n+2)*B) := by
  rw [pow_add D (4*n+1),pow_succ' D (4*n),pow_mul D (4*n+2)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

end Schinzel.Cone
