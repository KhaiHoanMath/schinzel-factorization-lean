module

public import Schinzel.RamHeightJet
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-!
# Interpolation on a rectangular set of monomials
-/

noncomputable section
namespace Schinzel.Critical
open Finset
open scoped Classical
variable {K α : Type*} [Field K] {X Y f g : α → K} {B C : ℕ}

abbrev Indices (B C : ℕ) := Fin (B+1) × Fin (C+1)

def row (B C : ℕ) (X Y : α → K) (r : α) (j : Indices B C) : K :=
  X r ^ j.1.val * Y r ^ j.2.val

/-- The restriction of the polynomials of bidegree at most (B,C). -/
def rect (B C : ℕ) (X Y : α → K) : Submodule K (α → K) :=
  Submodule.span K (Set.range fun j : Indices B C => fun r => row B C X Y r j)

theorem monomial_mem {p q : ℕ} (hp : p ≤ B) (hq : q ≤ C) :
    (fun r => X r ^ p * Y r ^ q) ∈ rect B C X Y :=
  Submodule.subset_span ⟨(⟨p,Nat.lt_succ_of_le hp⟩,⟨q,Nat.lt_succ_of_le hq⟩),rfl⟩

theorem rect_mul (hf : f ∈ rect B C X Y) (hg : g ∈ rect B C X Y) :
    f * g ∈ rect (2*B) (2*C) X Y := by
  let M := rect (2*B) (2*C) X Y
  refine Submodule.span_induction₂ (p := fun f g _ _ => f * g ∈ M)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hf hg
  · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    have h₁ := i.1.isLt
    have h₂ := j.1.isLt
    have h₃ := i.2.isLt
    have h₄ := j.2.isLt
    have h := monomial_mem (X := X) (Y := Y) (show i.1.val+j.1.val ≤ 2*B by omega)
      (show i.2.val+j.2.val ≤ 2*C by omega)
    convert h using 1
    ext r
    simp only [row,Pi.mul_apply,pow_add]
    ring
  · intro g _; rw [zero_mul]; exact M.zero_mem
  · intro f _; rw [mul_zero]; exact M.zero_mem
  · intro f g h _ _ _ hf hg; rw [add_mul]; exact M.add_mem hf hg
  · intro f g h _ _ _ hg hh; rw [mul_add]; exact M.add_mem hg hh
  · intro a f g _ _ h; rw [smul_mul_assoc]; exact M.smul_mem a h
  · intro a f g _ _ h; rw [mul_smul_comm]; exact M.smul_mem a h

variable [Fintype α]

theorem sum_vanish {u : α → K} (hu : ∑ r, u r • row B C X Y r = 0)
    (hf : f ∈ rect B C X Y) : ∑ r, u r * f r = 0 := by
  refine Submodule.span_induction (p := fun g _ => ∑ r, u r * g r = 0) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨j,rfl⟩
    have he := congrFun hu j
    rw [Finset.sum_apply] at he
    simpa only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using he
  · simp
  · intro g h _ _ hg hh
    simp only [Pi.add_apply,mul_add,sum_add_distrib,hg,hh,add_zero]
  · intro a g _ hg
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ a,← mul_sum,hg,mul_zero]

/-- It is enough to separate each point from the others of equal or
higher order. A dependence would have a term of least order. -/
theorem independent_of_triangular (ord : α → ℕ)
    (h : ∀ r, ∃ f ∈ rect B C X Y, f r ≠ 0 ∧
        ∀ t, r ≠ t → ord r ≤ ord t → f t = 0) :
    LinearIndependent K (row B C X Y) := by
  by_contra hdep
  obtain ⟨u,hu,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hdep
  obtain ⟨r,hr,hmin⟩ := exists_min_image (univ.filter (fun j => u j ≠ 0)) ord
    ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨f,hf,hfr,hzero⟩ := h r
  have hz := sum_vanish hu hf
  rw [sum_eq_single r] at hz
  · exact mul_ne_zero (mem_filter.mp hr).2 hfr hz
  · intro t ht hne
    by_cases he : u t = 0
    · rw [he,zero_mul]
    rw [hzero _ hne.symm (hmin _ (mem_filter.mpr ⟨ht,he⟩)),mul_zero]
  · simp

theorem card_le_of_rows (h : LinearIndependent K (row B C X Y)) :
    Fintype.card α ≤ (B+1) * (C+1) := by
  simpa [Module.finrank_pi,Indices] using h.fintype_card_le_finrank

end Schinzel.Critical
