module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Sum

@[expose] public section

/-!
# Ordering the columns by chart

Number the two classes independently and concatenate the resulting
enumerations. Either class may be empty.
-/

namespace Schinzel

theorem chart_partition {ι : Type*} [Fintype ι] (p : ι → Prop) :
    ∃ (m n : ℕ) (e : (Fin m ⊕ Fin n) ≃ ι),
      (∀ i, p (e (.inl i))) ∧ ∀ i, ¬p (e (.inr i)) := by
  classical
  let f := (Fintype.equivFin {i : ι // p i}).symm
  let g := (Fintype.equivFin {i : ι // ¬p i}).symm
  exact ⟨_, _, (Equiv.sumCongr f g).trans (Equiv.sumCompl p),
    fun i => (f i).property, fun i => (g i).property⟩

end Schinzel
