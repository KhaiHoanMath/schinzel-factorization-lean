module

public import Schinzel.RamHeightRecordSum
public import Schinzel.FiniteContactOrbit
public import Schinzel.IntermediateCostBound

@[expose] public section

/-!
# Finite-place descent for every index

The field and embeddings in the pencil argument need not be the
field of the original root or of its conjugates. We use the residue
field of each critical pair to compute its degree and its charge.
-/

namespace Schinzel.FiniteContact
open Finset NumberField Critical Witt.ArithmeticPlaces
open scoped Classical

variable {ι β κ L : Type} [Field L] [NumberField L] [Fintype κ] {s : Finset ι}
  {a : ι → ℤ} {b : β → ι → ℤ} {X : κ → L} {d : ι → ℚ} {A : ℝ} {B C : ℕ}

theorem Costs.orbitEstimate (P : Costs s a b (fun z => algebraMap ℚ L (d z)) X) (i : β)
    (ha : Set.InjOn a s) : P.OrbitEstimate (d := d) i := by
  intro K _ _ r T _ hc hj hv ho
  exact orbit_sum (r := r) (d := b) P.valuation (closureMap L) P.nonarch P.extendsPlace
    P.places T ha hc hj hv ho

theorem Costs.chart_amount (P : Costs s a b (fun z => algebraMap ℚ L (d z)) X) (i : β)
    {D : Chart s a (b i) B C} (hb : ChartBudget D d A)
    (ha : Set.InjOn a s) (hd : ∀ z ∈ s, d z ≠ 0) :
    P.slice i / degree L ≤ A :=
  P.chart_amount_of_orbit_estimate i hb ha hd (P.orbitEstimate (d := d) i ha)

theorem indexedDescent {n : ℕ} (F : Laurent ℚ (n+1)) : IndexedDescent F := by
  intro K _ _ u J h x P i X Y U A hb ha
  exact Costs.chart_amount (d := F.coeff) P i hb ha
    (fun z hz => Finsupp.mem_support_iff.mp hz)

end Schinzel.FiniteContact
