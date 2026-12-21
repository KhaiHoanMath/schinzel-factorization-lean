module

public import Schinzel.IntermediateConeRay

@[expose] public section

/-!
# A bounded cone containing the chosen point

Starting with a short ray in a pointed cone, subtract the largest
permitted multiple of the ray. Induction in the first face met gives
one fewer column. Boundary inputs are allowed here, so the columns
and the coefficients may initially be degenerate.
-/

namespace Schinzel.Cone
open Matrix Intermediate
open scoped Matrix

variable {n s D : ℕ}

def Columns (S : Finset (Vec n)) (V : Rect n s) : Prop :=
  ∀ i, Inside S (V.col i)

def adjoin (y : Vec (n+1)) (Z : Rect (n+1) n) : Mat (n+1) :=
  Matrix.of fun i => Fin.cons (y i) (Z i)

lemma adjoin_mulVec (y : Vec (n+1)) (Z : Rect (n+1) n) (t : ℤ) (w : Vec n) :
    adjoin y Z *ᵥ Fin.cons t w = t • y + Z *ᵥ w := by
  funext i
  simp [adjoin,mulVec,dotProduct,Fin.sum_univ_succ,mul_comm]

lemma adjoin_bound {y : Vec (n+1)} {Z : Rect (n+1) n}
    (hy : inBox D y) (hz : entryBound D Z) : entryBound D (adjoin y Z) := by
  intro i j
  cases j using Fin.cases with
  | zero => exact hy _
  | succ j => simpa [adjoin] using hz i j

lemma columns_adjoin {S : Finset (Vec (n+1))} {y : Vec (n+1)} {V : Rect (n+1) n} {Z : Mat n}
    (hy : Inside S y) (hz : Columns (restrict S V) Z) :
    Columns S (adjoin y (V*Z)) := by
  intro j
  cases j using Fin.cases with
  | zero => exact hy
  | succ j =>
    have he : (adjoin y (V*Z)).col j.succ = V *ᵥ Z.col j := by
      funext i
      rw [Matrix.col_apply]
      simp only [adjoin,Matrix.of_apply,Fin.cons_succ]
      rfl
    rw [he]
    exact inside_restrict.mp (hz j)

def Spans (n A : ℕ) : Prop :=
  ∀ (D : ℕ) (S : Finset (Vec n)) (c : Vec n), n+2 ≤ D → bound D S → Pointed S → Inside S c →
    ∃ (V : Mat n) (w : Vec n) (k : ℕ), entryBound (D^A) V ∧ Columns S V ∧
      (∀ i, 0 ≤ w i) ∧ 1 ≤ k ∧ V *ᵥ w = (k:ℤ) • c

lemma span_step {A R : ℕ} (ih : Spans n A) (hr : Small (n+1) R) :
    Spans (n+1) (max R (4*n+1+(4*n+2)*A)) := by
  intro D S c hd hs hp hc
  have hd₀ : 0 < D := by omega
  by_cases hne : c = 0
  · subst c
    refine ⟨0,0,1,fun _ _ => by simp,?_,fun _ => le_rfl,le_rfl,by simp⟩
    intro j v _
    simp
  obtain ⟨y,hy,hb,hy'⟩ := hr D S c hd hs hne hc
  have hpos : ∃ v ∈ S, 0 < v ⬝ᵥ y := by
    by_contra! h
    exact hy (hp y fun v hv => le_antisymm (h v hv) (hy' v hv))
  obtain ⟨v,hv,hvy,hx⟩ := first_face hc hpos
  have hv₀ : v ≠ 0 := fun h => by simp [h] at hvy
  obtain ⟨V,L,hLV,hV,_,he⟩ := split_kernel (by omega) (by omega) hv₀ (hs v hv)
  have heq := (he _).mp (contact_zero c y v)
  have hd' := Nat.le_self_pow (show 4*n+2 ≠ 0 by omega) D
  obtain ⟨Z,w,k,hZ,hcol,hw,hk,he'⟩ := ih _ _ (L *ᵥ contact c y v) (by omega)
    (restrict_bound hs hV (by omega)) (pointed_restrict hp hLV)
    (inside_restrict.mpr (by rwa [heq]))
  let t := (k : ℤ) * (v ⬝ᵥ c)
  let m := (v ⬝ᵥ y).toNat
  have hm : 0 < m := by unfold m; omega
  have hm' : (m : ℤ) = v ⬝ᵥ y := Int.toNat_of_nonneg hvy.le
  refine ⟨adjoin y (V*Z),Fin.cons t w,k*m,?_,columns_adjoin hy' hcol,?_,Nat.mul_pos hk hm,?_⟩
  · exact adjoin_bound (fun i => (hb i).trans (Nat.pow_le_pow_right hd₀ (le_max_left _ _)))
      ((hV.product hZ).weaken ((lifted_bound (by omega)).trans
        (Nat.pow_le_pow_right hd₀ (le_max_right _ _))))
  · intro i
    cases i using Fin.cases with
    | zero => exact mul_nonneg (Int.natCast_nonneg _) (hc _ hv)
    | succ i => simpa using hw i
  · rw [adjoin_mulVec,← mulVec_mulVec,he',mulVec_smul,heq,contact,smul_sub,
      smul_smul,smul_smul,Nat.cast_mul,hm']
    exact add_sub_cancel _ _

theorem span_cone (n : ℕ) : ∃ A, 1 ≤ A ∧ Spans n A := by
  induction n with
  | zero =>
    refine ⟨1,le_rfl,?_⟩
    intro D S c _ _ _ _
    exact ⟨0,0,1,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      le_rfl,funext fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨A,_,hA⟩ := ih
    obtain ⟨R,hR,hr⟩ := short_ray (n+1)
    exact ⟨_,hR.trans (le_max_left _ _),span_step hA hr⟩

end Schinzel.Cone
