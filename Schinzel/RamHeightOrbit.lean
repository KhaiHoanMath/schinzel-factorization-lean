module

public import Schinzel.RamHeightCentreBudget
public import Schinzel.PencilHeightEmbedding
public import Schinzel.FiniteContactDescent

@[expose] public section

/-!
# The finite-place budget summed over complete orbits

The degree factor for an orbit is the number of embeddings of the
residue field. The pencil is applied to the disjoint union of these
embeddings, each with weight one.
-/

noncomputable section
namespace Schinzel.FiniteContact
open Finset NumberField Module Critical
open scoped Classical

variable {ι β E : Type} [Field E] [CharZero E] [IsAlgClosed E]
  {s : Finset ι} {a b : ι → ℤ} {d : ι → ℚ} {B C : ℕ} {A : ℝ}

def ChartBudget (_D : Chart s a b B C) (d : ι → ℚ) (A : ℝ) : Prop :=
  ∀ (α L : Type) [Fintype α] [Field L] [NumberField L]
    (F : α → Type) [∀ r, Field (F r)] [∀ r, NumberField (F r)]
    (t u : ∀ r, F r) (e : ∀ r, F r →+* L) (j : α → ℕ),
    Function.Injective (fun r => (e r (t r),e r (u r))) →
    (∀ r, IntermediateField.adjoin ℚ {t r,u r} = ⊤) →
    (∀ r, Centre s a b (fun i => algebraMap ℚ (F r) (d i)) (t r) (u r)) →
    (∀ r, j r ≤ s.card) →
    ∑ r, centreBudget s a b (fun i => algebraMap ℚ (F r) (d i)) (t r) (u r) (j r) ≤ A

theorem ChartBudget.orbits {D : Chart s a b B C} (hb : ChartBudget D d A)
    (ha : Set.InjOn a s) (hd : ∀ i ∈ s, d i ≠ 0)
    (I : Finset (CentreOrbit E s a b d))
    (hi : Function.Injective (fun z : Σ o : I, o.val.E →+* E =>
      (z.2 z.1.val.x,z.2 z.1.val.y)))
    (j : I → ℕ) (hj : ∀ r, j r ≤ s.card) :
    ∑ r : I, (finrank ℚ r.val.E:ℝ) * centreBudget s a b
      (fun i => algebraMap ℚ r.val.E (d i)) r.val.x r.val.y (j r) ≤ A := by
  let Z := Σ o : I, o.val.E →+* E
  let t (z : Z) := z.1.val.x
  let u (z : Z) := z.1.val.y
  obtain ⟨L,hL,e,hi',_⟩ := D.common_embeddings (F := fun z : Z => z.1.val.E)
    (t := t) (u := u) (fun z => z.2) ha hd hi (fun z => z.1.val.gen)
    (fun z => z.1.val.centre)
  apply le_trans _ (hb Z L (fun z => z.1.val.E) t u e (fun z => j z.1)
    hi' (fun z => z.1.val.gen) (fun z => z.1.val.centre) (fun z => hj z.1))
  unfold Z
  rw [Fintype.sum_sigma]
  refine sum_le_sum fun o _ => ?_
  change _ ≤ ∑ _ : o.val.E →+* E, centreBudget s a b (fun i => algebraMap ℚ o.val.E (d i))
    o.val.x o.val.y (j o)
  rw [sum_const,card_univ,nsmul_eq_mul,Embeddings.card]

end Schinzel.FiniteContact
