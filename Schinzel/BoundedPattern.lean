module

public import Schinzel.LiftPattern

@[expose] public section

/-!
# Simultaneous lifting of bounded systems of exponent differences

For fixed lists of linear forms, the subset of equations satisfied on
a particular line can vary. There are only finitely many subsets. Taking
their joint exceptional set allows the second list of exponents and
the subset of equations to be chosen after the specialization direction.
-/

namespace Schinzel
open Matrix
open scoped Matrix
variable {n m : ℕ}

/-- Preserve every equality from a finite collection of pairs of linear forms.
The reverse implication follows by applying the distinguished direction. -/
theorem lift_all_patterns {ι : Type*} [Fintype ι] (hn : 0 < n)
    (A : ι → Vec m) (B : ι → Vec n) :
    Outside (fun a : Vec n => ∀ b : Vec m,
      ∃ (U : Mat n) (V : Matrix (Fin m) (Fin n) ℤ) (c : Vec n),
        U.det ≠ 0 ∧ U *ᵥ c = a ∧ V *ᵥ c = b ∧
        ∀ i, A i ⬝ᵥ b = B i ⬝ᵥ a ↔ A i ᵥ* V = B i ᵥ* U) := by
  classical
  let left (t : Finset ι) : Matrix (↥t) (Fin m) ℤ := Matrix.of fun i => A i.val
  let right (t : Finset ι) : Matrix (↥t) (Fin n) ℤ := Matrix.of fun i => B i.val
  have h := Outside.all (s := (Finset.univ : Finset (Finset ι)))
    (fun t _ => lift_pattern hn (left t) (right t))
  refine h.mono ?_
  intro a ha b
  let t := Finset.univ.filter fun i => A i ⬝ᵥ b = B i ⬝ᵥ a
  have ht : left t *ᵥ b = right t *ᵥ a :=
    funext fun i => (Finset.mem_filter.mp i.property).2
  obtain ⟨U,V,c,hU,hu,hv,he⟩ := ha t (Finset.mem_univ _) b ht
  refine ⟨U,V,c,hU,hu,hv,?_⟩
  intro i
  constructor
  · intro hi
    have hit : i ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    exact congrArg (fun M : Matrix (↥t) (Fin n) ℤ => M ⟨i,hit⟩) he
  · intro hi
    rw [← hv, ← hu, dotProduct_mulVec, dotProduct_mulVec, hi]

/-- An arbitrary list of m integer exponents can be lifted simultaneously
with all coincidences among its differences and with the projected
differences of a fixed support. -/
theorem lift_differences_fixed (hn : 0 < n) (s : Finset (Vec n)) (m : ℕ) :
    Outside (fun a : Vec n => ∀ b : Vec m,
      ∃ (U : Mat n) (V : Matrix (Fin m) (Fin n) ℤ) (c : Vec n),
        U.det ≠ 0 ∧ U *ᵥ c = a ∧ V *ᵥ c = b ∧
        (∀ i j k l, b i - b j = b k - b l → V i - V j = V k - V l) ∧
        ∀ i j v w, v ∈ s → w ∈ s → b i - b j = (v-w) ⬝ᵥ a →
          V i - V j = (v-w) ᵥ* U) := by
  let I := Fin m × Fin m
  let D (p : I) : Vec m := Pi.single p.1 1 - Pi.single p.2 1
  let A (p : I × (I ⊕ (↥s × ↥s))) : Vec m :=
    Sum.elim (fun q => D p.1 - D q) (fun _ => D p.1) p.2
  let B (p : I × (I ⊕ (↥s × ↥s))) : Vec n :=
    Sum.elim (fun _ => 0) (fun q => q.1.val - q.2.val) p.2
  refine (lift_all_patterns hn A B).mono ?_
  intro a ha b
  obtain ⟨U,V,c,hU,hu,hv,he⟩ := ha b
  refine ⟨U,V,c,hU,hu,hv,?_,?_⟩
  · intro i j k l
    have h := (he ((i,j), Sum.inl (k,l))).mp
    simpa only [A, B, Sum.elim_inl, D, sub_dotProduct, single_one_dotProduct,
      zero_dotProduct, sub_vecMul, single_one_vecMul, zero_vecMul, sub_eq_zero,
      Matrix.row_def] using h
  · intro i j v w hv' hw'
    have h := (he ((i,j), Sum.inr (⟨v,hv'⟩,⟨w,hw'⟩))).mp
    simpa only [A, B, Sum.elim_inr, D, sub_dotProduct, single_one_dotProduct,
      sub_vecMul, single_one_vecMul, Matrix.row_def] using h

/-- The exceptional hyperplanes can be fixed using just the upper bound
for the length of the variable list. -/
theorem lift_differences (hn : 0 < n) (s : Finset (Vec n)) (M : ℕ) :
    Outside (fun a : Vec n => ∀ m : ℕ, m ≤ M → ∀ b : Vec m,
      ∃ (U : Mat n) (V : Matrix (Fin m) (Fin n) ℤ) (c : Vec n),
        U.det ≠ 0 ∧ U *ᵥ c = a ∧ V *ᵥ c = b ∧
        (∀ i j k l, b i - b j = b k - b l → V i - V j = V k - V l) ∧
        ∀ i j v w, v ∈ s → w ∈ s → b i - b j = (v-w) ⬝ᵥ a →
          V i - V j = (v-w) ᵥ* U) := by
  have h := Outside.all (s := Finset.range (M+1)) (fun m _ => lift_differences_fixed hn s m)
  exact h.mono fun _ ha m hm => ha m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))

end Schinzel
