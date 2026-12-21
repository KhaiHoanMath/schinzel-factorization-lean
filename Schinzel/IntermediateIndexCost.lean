module

public import Schinzel.IntermediateOmission

@[expose] public section

/-!
# Splitting the finite-place cost by the omitted relation

Each record belongs to a unique index. A nonzero indexed sum contains
at least one record, so its index comes from a retained relation.
-/

noncomputable section
namespace Schinzel.FiniteContact
open Finset NumberField Module Arch
open scoped Classical

variable {K L ι κ β : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Fintype κ] {s : Finset ι} {u : ι → ℤ} {d : β → ι → ℤ} {c : ι → L} {y : κ → L}

def Costs.slice (P : Costs s u d c y) (i : β) : ℝ :=
  ∑ w ∈ P.places, ∑ r ∈ P.records w with r.index = i,
    charge (P.valuation w) s u d (fun z => closureMap L (c z)) (sizes (P.valuation w) s u) r

theorem Costs.total_eq [Fintype β] (P : Costs s u d c y) : P.total = ∑ i, P.slice i := by
  unfold Costs.total Costs.slice
  rw [sum_comm (s := univ)]
  apply sum_congr rfl
  intro w _
  exact (sum_fiberwise (P.records w) Record.index _).symm

lemma Costs.slice_witness (P : Costs s u d c y) (i : β) (hi : P.slice i ≠ 0) :
    ∃ w ∈ P.places, ∃ r ∈ P.records w, r.index = i := by
  by_contra! h
  apply hi
  apply sum_eq_zero
  intro w hw
  apply sum_eq_zero
  intro r hr
  obtain ⟨hr',he⟩ := mem_filter.mp hr
  exact (h w hw r hr' he).elim

variable {m n : ℕ} {F : Laurent ℚ m} {a : Vec m} {b : β → Vec m} {x : Kˣ}

def FieldCosts.part (P : FieldCosts F a b x) (i : β) : ℝ :=
  P.slice i / (finrank ℚ (Splitting K):ℝ)

theorem FieldCosts.amount_eq [Fintype β] (P : FieldCosts F a b x) :
    P.amount = ∑ i, P.part i := by
  rw [FieldCosts.amount,Costs.total_eq,sum_div]
  rfl

theorem FieldCosts.active {F : Laurent ℚ (n+1)} {a : Vec (n+1)} {B C : Mat (n+1)} {M : ℕ}
    (P : FieldCosts F a (activeColumns B C M) x) (hc : C.col 0 = a)
    {i : Fin (n+1)} (hi : P.part i ≠ 0) :
    ∃ j ∈ retained B M, i = j.succ ∧ activeColumns B C M i = C.col j.succ := by
  have hn : P.slice i ≠ 0 := by
    intro hz
    exact hi (by rw [FieldCosts.part,hz,zero_div])
  obtain ⟨w,hw,r,hr',he⟩ := P.slice_witness i hn
  obtain ⟨j,hj,hij,hc'⟩ := (P.valid w hw r hr').active hc
  rw [he] at hij hc'
  exact ⟨j,hj,hij,hc'⟩

end Schinzel.FiniteContact
