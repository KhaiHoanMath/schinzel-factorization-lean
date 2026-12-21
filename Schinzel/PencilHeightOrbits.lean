module

public import Schinzel.PencilHeightConjugates

@[expose] public section

/-!
# A disjoint list of the orbits of critical centres

Choose one generating pair for each distinct set of conjugates.
The disjointness statement is expressed as injectivity on the sum of
the embedding sets. It applies directly to the height sums in which
each conjugate has weight one.
-/

noncomputable section
namespace Schinzel.Critical

variable {ι : Type*} {s : Finset ι} {a b : ι → ℤ} {d : ι → ℚ} {B C : ℕ}

/-- A representative of a critical orbit with its exact field of definition. -/
structure CentreOrbit (K : Type*) [Field K] [CharZero K] (s : Finset ι)
    (a b : ι → ℤ) (d : ι → ℚ) where
  E : IntermediateField ℚ K
  [number : NumberField E]
  x : E
  y : E
  gen : IntermediateField.adjoin ℚ {x,y} = ⊤
  centre : Centre s a b (fun i => algebraMap ℚ E (d i)) x y

attribute [instance] CentreOrbit.number

namespace CentreOrbit
variable {K : Type*} [Field K] [CharZero K] (o : CentreOrbit K s a b d)

def points : Set (K × K) := Set.range fun σ : o.E →+* K ↦ (σ o.x,σ o.y)

theorem image (σ : o.E →+* K) :
    Centre s a b (fun i => algebraMap ℚ K (d i)) (σ o.x) (σ o.y) :=
  o.centre.map_rat σ

theorem points_subset :
    o.points ⊆ {p | Centre s a b (fun i => algebraMap ℚ K (d i)) p.1 p.2} := by
  rintro _ ⟨σ,rfl⟩
  exact o.image σ

private theorem injective {U : Set (CentreOrbit K s a b d)} (hu : U.Finite)
    (hi : Set.InjOn points U) :
    Function.Injective (fun z : Σ i : hu.toFinset, i.val.E →+* K ↦
      (z.2 z.1.val.x,z.2 z.1.val.y)) := by
  rintro ⟨i,σ⟩ ⟨j,τ⟩ he
  have hij : i = j :=
    Subtype.ext (hi (hu.mem_toFinset.mp i.property) (hu.mem_toFinset.mp j.property)
      (pair_ranges_eq i.val.gen j.val.gen σ τ he))
  subst j
  exact congrArg (Sigma.mk i) (pair_injective K i.val.gen he)

end CentreOrbit

/-- A partition into conjugacy classes, with one number field per class. -/
theorem Chart.orbits (D : Chart s a b B C) (K : Type*) [Field K] [CharZero K]
    [IsAlgClosed K] (ha : Set.InjOn a s) (hc : ∀ i ∈ s, d i ≠ 0) :
    ∃ I : Finset (CentreOrbit K s a b d),
      Function.Injective (fun z : Σ o : I, o.val.E →+* K ↦
        (z.2 z.1.val.x,z.2 z.1.val.y)) ∧
      ∀ x y, Centre s a b (fun i => algebraMap ℚ K (d i)) x y →
        ∃ o ∈ I, ∃ σ : o.E →+* K, (σ o.x,σ o.y) = (x,y) := by
  let G := CentreOrbit.points (K := K) (s := s) (a := a) (b := b) (d := d)
  obtain ⟨U,_,hi,he⟩ := (Set.surjOn_image G Set.univ).exists_subset_injOn_image_eq
  have hfin := D.finite_centres ha (c := fun i => algebraMap ℚ K (d i))
    (fun i hi ↦ (map_ne_zero _).mpr (hc i hi))
  have hu : U.Finite := Set.Finite.of_injOn (fun o _ ↦ o.points_subset) hi hfin.powerset
  refine ⟨hu.toFinset, CentreOrbit.injective hu hi, ?_⟩
  intro x y h
  obtain ⟨E,hn,t,u,ht,hu',hg,hp⟩ := D.residueField ha hc h
  let o : CentreOrbit K s a b d := ⟨E,t,u,hg,hp⟩
  have ho : (x,y) ∈ G o := ⟨E.val.toRingHom, Prod.ext ht hu'⟩
  have hm : G o ∈ G '' U := he.symm ▸ Set.mem_image_of_mem G (Set.mem_univ o)
  obtain ⟨p,hp,he'⟩ := hm
  refine ⟨p,hu.mem_toFinset.mpr hp,?_⟩
  change (x,y) ∈ G p
  rw [he']
  exact ho

end Schinzel.Critical
