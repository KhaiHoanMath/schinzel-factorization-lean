module

public import Mathlib.Basic.Real.Basic
public import Schinzel.RamHeightBezout

@[expose] public section

/-!
# Entries of the critical-coordinate pencil

When the line weights are distinct, every constant column contains
only coefficients of the two equations and zeros. The other columns
contain only 0, 1, -1 and the variable (or X - 1 in width zero).
-/

noncomputable section
namespace Schinzel.Critical.Pencil
open Polynomial Finset Matrix
open scoped Classical
variable {K ι : Type*} [Field K] [Infinite K] {B D : ℕ}
  {s : Finset ι} {p q : ι → ℕ} {a : ι → ℤ} {c d : ι → K}

theorem shifted_coeff (j : Indices (2*B) (2*D)) (i : Rows B D)
    {u v : ℕ} (hu : u ≤ B) (hv : v ≤ D) :
    coeffs K (4*B) (4*D) (mon K j * fun t => t.1 ^ u * t.2 ^ v) i =
      if j.1.val + u = i.1.val ∧ j.2.val + v = i.2.val then 1 else 0 := by
  have hj := Nat.le_of_lt_succ j.1.isLt
  have hk := Nat.le_of_lt_succ j.2.isLt
  let k : Rows B D := (⟨j.1.val+u,by omega⟩,⟨j.2.val+v,by omega⟩)
  have he : mon K j * (fun t => t.1 ^ u * t.2 ^ v) = mon K k := by
    ext t
    simp only [mon,k,Pi.mul_apply,pow_add]
    ring
  rw [he,coeffs_mon,Pi.single_apply]
  simp only [k,Prod.ext_iff,Fin.ext_iff,eq_comm]

theorem eq_entry (ha : AffineWeight s p q a) (hinj : Set.InjOn a s)
    (hp : ∀ i ∈ s, p i ≤ B) (hq : ∀ i ∈ s, q i ≤ D)
    (c : ι → K) (j : Indices (2*B) (2*D)) (i : Rows B D) :
    eqCol B D (equation s p q c) (mon K j) i = 0 ∨
    ∃ k ∈ s, eqCol B D (equation s p q c) (mon K j) i = C (c k) := by
  let P (k : ι) := j.1.val + p k = i.1.val ∧ j.2.val + q k = i.2.val
  have he : equation s p q c = ∑ k ∈ s, c k • (fun r : K × K => r.1 ^ p k * r.2 ^ q k) := by
    ext r
    simp only [equation,value,term,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_assoc]
  have he' : eqCol B D (equation s p q c) (mon K j) i =
      C (∑ k ∈ s, if P k then c k else 0) := by
    simp only [eqCol,he,mul_sum,mul_smul_comm,lift,LinearMap.coe_mk,AddHom.coe_mk,map_sum,
      Finset.sum_apply,map_smul,Pi.smul_apply]
    refine sum_congr rfl fun k hk => ?_
    rw [shifted_coeff j i (hp k hk) (hq k hk)]
    simp only [P,Polynomial.smul_eq_C_mul, ← map_mul,mul_ite,mul_one,mul_zero]
  rw [he']
  by_cases h : ∃ k ∈ s, P k
  · obtain ⟨k,hk,hp'⟩ := h
    right
    refine ⟨k,hk,?_⟩
    rw [sum_eq_single_of_mem k hk,ite_eq_left hp']
    intro l hl hne
    apply ite_eq_right
    intro hl'
    apply hne
    apply hinj hl hk
    obtain ⟨u,v,w,hw⟩ := ha
    rw [hw l hl,hw k hk,Nat.add_left_cancel (hl'.1.trans hp'.1.symm),
      Nat.add_left_cancel (hl'.2.trans hp'.2.symm)]
  · left
    rw [sum_eq_zero fun k hk => ite_eq_right (fun h' => h ⟨k,hk,h'⟩), map_zero]

theorem var_entry (j : Indices (2*B) (2*D)) (i : Rows B D) :
    varCol B D (mon K j) i = 0 ∨ varCol B D (mon K j) i = -1 ∨
      varCol B D (mon K j) i = X ∨ varCol B D (mon K j) i = X-1 := by
  have he := shifted_coeff (K := K) j i (Nat.zero_le B) (Nat.zero_le D)
  have he' := shifted_coeff (K := K) j i (le_refl B) (Nat.zero_le D)
  simp only [pow_zero,mul_one,← Pi.one_def] at he he'
  simp only [varCol,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,lift,LinearMap.coe_mk,
    AddHom.coe_mk]
  unfold shift
  rw [he,he']
  split_ifs <;> simp

theorem entry (ha : AffineWeight s p q a) (hinj : Set.InjOn a s)
    (hp : ∀ i ∈ s, p i ≤ B) (hq : ∀ i ∈ s, q i ≤ D)
    (c d : ι → K) (i : Rows B D) (j : Cols B D) :
    let P := pencil B D s p q c d i j
    P = 0 ∨ P = -1 ∨ P = X ∨ P = X-1 ∨ ∃ k ∈ s, P = C (c k) ∨ P = C (d k) := by
  intro P
  rcases j with ⟨_ | (_ | _),j⟩
  · rcases var_entry (K := K) j i with h|h|h|h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
  · rcases eq_entry ha hinj hp hq c j i with h|⟨k,hk,h⟩
    · exact .inl h
    · exact .inr (.inr (.inr (.inr ⟨k,hk,.inl h⟩)))
  · rcases eq_entry ha hinj hp hq d j i with h|⟨k,hk,h⟩
    · exact .inl h
    · exact .inr (.inr (.inr (.inr ⟨k,hk,.inr h⟩)))

theorem linear (ha : AffineWeight s p q a) (hinj : Set.InjOn a s)
    (hp : ∀ i ∈ s, p i ≤ B) (hq : ∀ i ∈ s, q i ≤ D)
    (c d : ι → K) (i : Rows B D) (j : Cols B D) :
    (pencil B D s p q c d i j).natDegree ≤ 1 := by
  rcases entry ha hinj hp hq c d i j with h|h|h|h|⟨k,_,h|h⟩ <;> rw [h] <;> try simp
  exact (natDegree_sub_le _ _).trans (by simp)

theorem bounded (ha : AffineWeight s p q a) (hinj : Set.InjOn a s)
    (hp : ∀ i ∈ s, p i ≤ B) (hq : ∀ i ∈ s, q i ≤ D)
    (v : K → ℝ) {A : ℝ} (hv : ∀ z, v (-z) = v z) (h₀ : v 0 ≤ A) (h₁ : v 1 ≤ A)
    (hc : ∀ k ∈ s, v (c k) ≤ A) (hd : ∀ k ∈ s, v (d k) ≤ A)
    (i : Rows B D) (j : Cols B D) (n : ℕ) :
    v ((pencil B D s p q c d i j).coeff n) ≤ A := by
  rcases entry ha hinj hp hq c d i j with h|h|h|h|⟨k,hk,h|h⟩ <;> rw [h]
  · simpa using h₀
  · rw [coeff_neg,hv,coeff_one]; split <;> assumption
  · rw [coeff_X]; split <;> assumption
  · rw [coeff_sub,coeff_X,coeff_one]
    rcases n with _|(_|n) <;> simp [hv,h₀,h₁]
  · rw [coeff_C]; split
    · exact hc k hk
    · exact h₀
  · rw [coeff_C]; split
    · exact hd k hk
    · exact h₀

end Schinzel.Critical.Pencil
