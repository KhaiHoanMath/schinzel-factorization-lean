module

public import Schinzel.Smith

@[expose] public section

/-!
# Orbit counting with multiplicities

An invariant multiset is a sum of orbits with constant multiplicity on
each orbit. Neither the acting group nor the ambient set must be finite.
-/

namespace Schinzel

variable {A X : Type*} [AddCommGroup A] [AddAction A X] {l : Multiset X} {x : X}

/-- Invariance of a multiset forces its support to contain each orbit it meets. -/
theorem orbit_subset_support (hx : x ∈ l)
    (h : ∀ a : A, l.map (fun y => a +ᵥ y) = l) :
    AddAction.orbit A x ⊆ {y | y ∈ l} := by
  intro y hy
  obtain ⟨a, rfl⟩ := AddAction.mem_orbit_iff.mp hy
  change a +ᵥ x ∈ l
  rw [← h a]
  exact Multiset.mem_map.mpr ⟨x, hx, rfl⟩

/-- A point in an invariant finite multiset has finite-index stabilizer. -/
theorem finite_stab_quot (hx : x ∈ l)
    (h : ∀ a : A, l.map (fun y => a +ᵥ y) = l) :
    Finite (A ⧸ AddAction.stabilizer A x) := by
  classical
  have hs : (AddAction.orbit A x).Finite := l.toFinset.finite_toSet.subset
    fun _ hy ↦ Multiset.mem_toFinset.mpr (orbit_subset_support hx h hy)
  let _ := hs.to_subtype
  exact Finite.of_equiv _ (AddAction.orbitEquivQuotientStabilizer A x)

/-- The multiplicity function of an invariant multiset is constant on orbits. -/
theorem count_eq_of_mem_orbit [DecidableEq X]
    (h : ∀ a : A, l.map (fun y => a +ᵥ y) = l) {y : X}
    (hy : y ∈ AddAction.orbit A x) : l.count y = l.count x := by
  obtain ⟨a, rfl⟩ := AddAction.mem_orbit_iff.mp hy
  have hc := Multiset.count_map_eq_count' (fun y : X ↦ a +ᵥ y) l
    (AddAction.toPerm (β := X) a).injective x
  rw [h a] at hc
  exact hc

/-- An orbit contributes its stabilizer index times the multiplicity of
any one of its elements. This form also allows different stabilizers
on different orbits. -/
theorem dvd_card_of_dvd_indices {d : ℕ} (h : ∀ a : A, l.map (fun y => a +ᵥ y) = l)
    (hs : ∀ y ∈ l, d ∣ (AddAction.stabilizer A y).index) : d ∣ l.card := by
  classical
  let π := Quotient.mk (AddAction.orbitRel A X)
  have hπ : ∀ y ∈ l.toFinset, π y ∈ l.toFinset.image π :=
    fun _ hy ↦ Finset.mem_image_of_mem π hy
  rw [← Multiset.toFinset_sum_count_eq, ← Finset.sum_fiberwise_of_maps_to hπ]
  apply Finset.dvd_sum
  intro t ht
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ht
  have hy' := Multiset.mem_toFinset.mp hy
  let s := l.toFinset.filter (fun z ↦ π z = π y)
  have he : (s : Set X) = AddAction.orbit A y := by
    ext z
    simp only [s, Finset.mem_coe, Finset.mem_filter, π, Quotient.eq,
      AddAction.orbitRel_apply, Multiset.mem_toFinset]
    exact and_iff_right_of_imp (fun hz ↦ orbit_subset_support hy' h hz)
  have hsum : ∑ z ∈ s, l.count z = s.card * l.count y := by
    calc
      _ = ∑ _z ∈ s, l.count y := Finset.sum_congr rfl fun z hz ↦
        count_eq_of_mem_orbit h (he ▸ (show z ∈ (s : Set X) from hz))
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  change d ∣ ∑ z ∈ s, l.count z
  rw [hsum, ← Set.ncard_coe_finset, he, ← AddAction.index_stabilizer]
  exact dvd_mul_of_dvd_left (hs y hy') _

/-- In particular, a common stabilizer has index dividing the full
multiset cardinality, including all repeated factors. -/
theorem index_dvd_card (hx : x ∈ l)
    (h : ∀ a : A, l.map (fun y => a +ᵥ y) = l)
    (hs : ∀ y ∈ l, AddAction.stabilizer A y = AddAction.stabilizer A x) :
    (AddAction.stabilizer A x).index ∣ l.card := by
  apply dvd_card_of_dvd_indices h
  intro y hy
  exact dvd_of_eq (congrArg AddSubgroup.index ((hs x hx).trans (hs y hy).symm))

end Schinzel
