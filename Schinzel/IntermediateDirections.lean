module

public import Schinzel.ArchConstruction
public import Schinzel.FiniteContactConclusion

@[expose] public section

/-!
# A short transverse direction in the retained frame

The dual column at a discarded index is replaced by the original
direction. No such index can contribute a transverse critical pair.
This preserves the fixed index type while allowing the auxiliary
direction to involve an arbitrary multiple of the original direction.
-/

namespace Schinzel.FiniteContact
open Matrix Arch
open scoped Matrix

variable {n L : ℕ} {B C : Mat (n+1)} {e : Vec (n+1)}

def activeColumns (B C : Mat (n+1)) (L : ℕ) (j : Fin (n+1)) : Vec (n+1) :=
  if j = 0 ∨ L ≤ radius (B j) then C.col j else C.col 0

lemma line_span_active (h : B*C = 1)
    (he : ∀ i ∉ retained B L, (B *ᵥ e) i.succ = 0) :
    (line e : Vec (n+1) → ℤ) ∈ Submodule.span ℤ (Set.range
      (fun i => (line (activeColumns B C L i) : Vec (n+1) → ℤ))) := by
  have heq : (line e : Vec (n+1) → ℤ) =
      ∑ i, (B *ᵥ e) i • (line (C.col i) : Vec (n+1) → ℤ) := by
    funext v
    have hh : v ⬝ᵥ e = v ⬝ᵥ (C *ᵥ (B *ᵥ e)) := by
      rw [mulVec_mulVec,mul_eq_one_comm.mp h,one_mulVec]
    simp only [line,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul]
    rw [hh,dotProduct_mulVec,dotProduct_comm]
    rfl
  rw [heq]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : i = 0 ∨ L ≤ radius (B i)
  · apply Submodule.smul_mem
    exact Submodule.subset_span ⟨i,by simp [activeColumns,hi]⟩
  cases i using Fin.cases with
  | zero => exact (hi (Or.inl rfl)).elim
  | succ i =>
    rw [he i (fun h => hi (Or.inr (Finset.mem_filter.mp h).2)),zero_smul]
    exact Submodule.zero_mem _

theorem exists_short_active (h : B*C = 1) (L : ℕ) :
    ∃ e : Vec (n+1), (line e : Vec (n+1) → ℤ) ∈ Submodule.span ℤ (Set.range
      (fun i => (line (activeColumns B C L i) : Vec (n+1) → ℤ))) ∧
      line e ≠ 0 ∧ radius e ≤ shortLimit n L := by
  obtain ⟨e,he,hb,hv⟩ := short_direction B (retained B L) L fun i hi =>
    (not_le.mp (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))).le
  exact ⟨e,line_span_active h hv,he,hb⟩

lemma active_eq_of_retained {i : Fin n} (hi : i ∈ retained B L) :
    activeColumns B C L i.succ = C.col i.succ := by
  simp [activeColumns,(Finset.mem_filter.mp hi).2]

lemma Occurs.active {K κ : Type*} [Field K] {v : AbsoluteValue K ℝ}
    {s : Finset (Vec (n+1))} {a : Vec (n+1)} {c : Vec (n+1) → K}
    {S : Finset κ} {x : κ → K} {r : Record (Fin (n+1)) K}
    (h : Occurs v s (line a) (fun i => line (activeColumns B C L i)) c S x r)
    (hc : C.col 0 = a) :
    ∃ i ∈ retained B L, r.index = i.succ ∧ activeColumns B C L r.index = C.col i.succ := by
  have hne : activeColumns B C L r.index ≠ C.col 0 := by
    intro he
    obtain ⟨_,_,hh⟩ := h.1
    simp only [he,hc] at hh
    exact hh.smooth hh.critical
  cases hi : r.index using Fin.cases with
  | zero => simp [hi,activeColumns] at hne
  | succ i =>
    have hret : i ∈ retained B L := by
      by_contra hw
      have hn : ¬ L ≤ radius (B i.succ) := fun hx => hw (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,hx⟩)
      simp [hi,activeColumns,hn] at hne
    exact ⟨i,hret,rfl,active_eq_of_retained hret⟩

end Schinzel.FiniteContact
