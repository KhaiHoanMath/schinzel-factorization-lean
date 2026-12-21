module

public import Schinzel.RamHeightRecordPartition
public import Schinzel.IntermediateIndexCost

@[expose] public section

/-!
# One transverse direction at all places

The proof partitions the finite set of records separately at each
place. A fixed orbit then contributes over exactly those embeddings
which occur at the place, with no multiplicity for repeated assignment.
-/

noncomputable section
namespace Schinzel.FiniteContact
open Finset NumberField Module Critical Witt.ArithmeticPlaces
open scoped Classical

variable {ι β κ L : Type} [Field L] [NumberField L] [Fintype κ] {s : Finset ι}
  {a : ι → ℤ} {b : β → ι → ℤ} {X : κ → L} {d : ι → ℚ} {A : ℝ} {B C : ℕ}

variable (P : Costs s a b (fun z => algebraMap ℚ L (d z)) X)

def Costs.OrbitEstimate (i : β) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r : Record β K)
    (T : FinitePlace L → Finset (K →+* AlgebraicClosure L)), r.index = i →
    Centre s a (b r.index) (fun z => algebraMap ℚ K (d z)) r.t r.u →
    Order s a (b r.index) (fun z => algebraMap ℚ K (d z)) r.t r.u r.j →
    (∀ v ∈ P.places, ∀ φ ∈ T v, P.valuation v (φ r.u) = 1) →
    (∀ v ∈ P.places, ∀ φ ∈ T v, Other (P.valuation v) s a (b r.index)
      (φ ∘ fun z => algebraMap ℚ K (d z)) (φ r.t) (φ r.u) r.j) →
    (∑ v ∈ P.places, ∑ φ ∈ T v, charge (P.valuation v) s a b
      (φ ∘ fun z => algebraMap ℚ K (d z)) (sizes (P.valuation v) s a) (r.map φ)) / degree L ≤
      (finrank ℚ K:ℝ) * centreBudget s a (b r.index) (fun z => algebraMap ℚ K (d z)) r.t r.u r.j

private theorem rat_coeff {K : Type} [Field K] [CharZero K] (d : ι → ℚ) (φ : K →+* AlgebraicClosure L) :
    (φ ∘ fun z => algebraMap ℚ K (d z)) =
      (fun z => closureMap L (algebraMap ℚ L (d z))) := by
  ext z
  simp

theorem Costs.chart_amount_of_orbit_estimate (i : β) {D : Chart s a (b i) B C}
    (hb : ChartBudget D d A) (ha : Set.InjOn a s) (hd : ∀ z ∈ s, d z ≠ 0)
    (hE : P.OrbitEstimate (d := d) i) : P.slice i / degree L ≤ A := by
  obtain ⟨I,hi,ho⟩ := D.orbits (AlgebraicClosure L) ha hd
  choose j hj using fun o : I => o.val.centre.order ha
    (fun z hz => (map_ne_zero (algebraMap ℚ o.val.E)).mpr (hd z hz))
  have hco : (fun z => closureMap L (algebraMap ℚ L (d z))) =
      (fun z => algebraMap ℚ (AlgebraicClosure L) (d z)) := by
    ext z
    simp
  let f (v : FinitePlace L) := charge (P.valuation v) s a b
    (fun z => closureMap L (algebraMap ℚ L (d z))) (sizes (P.valuation v) s a)
  have he : P.slice i = ∑ v ∈ P.places, ∑ o : I, ∑ φ ∈ chosen i j (P.records v) o,
      f v ((orbitRecord i j o).map φ) := by
    refine sum_congr rfl fun v hv => partition i j hj hi ho _ ?_ _
    intro r hr he
    obtain ⟨⟨_,_,h⟩,hj',_⟩ := P.valid v hv r hr
    rw [he,hco] at h hj'
    exact ⟨h.asCentre (P.nonarch v),hj'⟩
  rw [he,sum_comm,sum_div]
  refine le_trans ?_ (hb.orbits ha hd I hi j (fun o => (hj o).upper.le))
  refine sum_le_sum fun o _ => ?_
  let R := orbitRecord i j o
  let T (v) := chosen i j (P.records v) o
  have hu : ∀ v ∈ P.places, ∀ φ ∈ T v, P.valuation v (φ R.u) = 1 := by
    intro v hv φ hφ
    obtain ⟨⟨_,_,h⟩,_,_⟩ := P.valid v hv (R.map φ) (mem_filter.mp hφ).2
    exact unit_of_near (P.nonarch v) h.near
  have ht : ∀ v ∈ P.places, ∀ φ ∈ T v, Other (P.valuation v) s a (b R.index)
      (φ ∘ fun z => algebraMap ℚ o.val.E (d z)) (φ R.t) (φ R.u) R.j := by
    intro v hv φ hφ
    rw [rat_coeff]
    exact (P.valid v hv (R.map φ) (mem_filter.mp hφ).2).2.2
  have h := hE o.val.E R T rfl o.val.centre (hj o) hu ht
  simp only [rat_coeff] at h
  exact h

end Schinzel.FiniteContact
