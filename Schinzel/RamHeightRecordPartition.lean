module

public import Schinzel.RamHeightOrbit

@[expose] public section

/-!
# Passing from local records to disjoint orbits

At one place and one direction, each record belongs to exactly one
embedding of one critical orbit. The order attached to the record
is determined by the first nonzero jet.
-/

noncomputable section
namespace Schinzel.FiniteContact
open Finset NumberField Module Critical
open scoped Classical

variable {ι β E K : Type} [Field E] [CharZero E] [Field K] [CharZero K]
  {s : Finset ι} {a b : ι → ℤ} {d : ι → ℚ}

theorem Order.map_rat {T S : K} {j : ℕ}
    (h : Order s a b (fun i => algebraMap ℚ K (d i)) T S j) (φ : K →+* E) :
    Order s a b (fun i => algebraMap ℚ E (d i)) (φ T) (φ S) j := by
  have he : φ ∘ (fun i => algebraMap ℚ K (d i)) = (fun i => algebraMap ℚ E (d i)) := by
    ext i
    simp
  refine ⟨h.lower,h.upper,fun k hk => ?_,?_⟩
  · rw [← he,← map_leading,h.zeros k hk,map_zero]
  · rw [← he,← map_leading]
    exact (map_ne_zero φ).mpr h.leading

variable {I : Finset (CentreOrbit E s a b d)}

def orbitRecord (i : β) (j : I → ℕ) (o : I) : Record β o.val.E :=
  ⟨i,o.val.x,o.val.y,j o⟩

def chosen (i : β) (j : I → ℕ) (R : Finset (Record β E)) (o : I) :=
  univ.filter (fun φ : o.val.E →+* E => (orbitRecord i j o).map φ ∈ R)

theorem partition (i : β) (j : I → ℕ)
    (hj : ∀ o : I, Order s a b (fun z => algebraMap ℚ o.val.E (d z)) o.val.x o.val.y (j o))
    (hi : Function.Injective (fun z : Σ o : I, o.val.E →+* E =>
      (z.2 z.1.val.x,z.2 z.1.val.y)))
    (ho : ∀ x y, Centre s a b (fun z => algebraMap ℚ E (d z)) x y →
        ∃ o ∈ I, ∃ σ : o.E →+* E, (σ o.x,σ o.y) = (x,y))
    (R : Finset (Record β E))
    (hr : ∀ r ∈ R, r.index = i →
      Centre s a b (fun z => algebraMap ℚ E (d z)) r.t r.u ∧
      Order s a b (fun z => algebraMap ℚ E (d z)) r.t r.u r.j)
    (f : Record β E → ℝ) :
    (∑ r ∈ R.filter (fun r => r.index = i), f r) =
      ∑ o : I, ∑ φ ∈ chosen i j R o, f ((orbitRecord i j o).map φ) := by
  let Z := Σ o : I, o.val.E →+* E
  let g (z : Z) := (orbitRecord i j z.1).map z.2
  have hg : Function.Injective g := fun _ _ he => hi (congrArg (fun r => (r.t,r.u)) he)
  have he : R.filter (fun r => r.index = i) = (univ.filter (fun z => g z ∈ R)).image g := by
    ext r
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨hR,he⟩
      obtain ⟨hc,hj'⟩ := hr r hR he
      obtain ⟨o,ho',φ,hφ⟩ := ho r.t r.u hc
      let k : I := ⟨o,ho'⟩
      let z : Z := ⟨k,φ⟩
      obtain ⟨ht,hu⟩ := Prod.mk.inj hφ
      have hjo := (hj k).map_rat φ
      change Order s a b _ (φ o.x) (φ o.y) (j k) at hjo
      rw [ht,hu] at hjo
      have hgr : g z = r := by
        change Record.mk i (φ o.x) (φ o.y) (j k) = r
        rw [ht,hu,hjo.unique hj',← he]
      exact ⟨z,mem_filter.mpr ⟨mem_univ _,hgr.symm ▸ hR⟩,hgr⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨(mem_filter.mp hz).2,rfl⟩
  rw [he,sum_image hg.injOn,sum_filter]
  unfold Z
  rw [Fintype.sum_sigma]
  simp only [g,chosen,sum_filter]

end Schinzel.FiniteContact
