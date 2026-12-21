module

public import Schinzel.PencilHeightAlgebraic

@[expose] public section

/-!
# The conjugates of a pair of field generators

Two pairs whose embedding images meet have identical sets of images.
This lets us count each conjugate once even over a field which is
much larger than the fields of definition.
-/

noncomputable section
namespace Schinzel.Critical
open IntermediateField

variable {K E L : Type*} [Field K] [CharZero K] [Field E] [CharZero E]
    [Field L] [CharZero L] {x y : E} {u v : L}

theorem pair_injective (K : Type*) [Field K] [CharZero K]
    (h : IntermediateField.adjoin ℚ {x,y} = ⊤) :
    Function.Injective (fun σ : E →+* K ↦ (σ x,σ y)) := by
  intro σ τ he
  apply RingHom.ext
  intro z
  have hz : z ∈ IntermediateField.adjoin ℚ {x,y} := by rw [h]; exact mem_top
  refine adjoin_induction ℚ (motive := fun z _ => σ z = τ z)
    ?_ (fun _ ↦ by simp [eq_ratCast]) (fun _ _ _ _ hi hj ↦ by rw [map_add,map_add,hi,hj])
    (fun _ _ hi ↦ by rw [map_inv₀,map_inv₀,hi])
    (fun _ _ _ _ hi hj ↦ by rw [map_mul,map_mul,hi,hj]) hz
  intro w hw
  rcases Set.mem_insert_iff.mp hw with h | h
  · rw [h]; exact congrArg Prod.fst he
  · rw [Set.mem_singleton_iff.mp h]; exact congrArg Prod.snd he

private theorem fieldRange_pair (f : E →ₐ[ℚ] K)
    (h : IntermediateField.adjoin ℚ {x,y} = ⊤) :
    f.fieldRange = IntermediateField.adjoin ℚ {f x,f y} := by
  rw [AlgHom.fieldRange_eq_map, ← h, adjoin_map, Set.image_insert_eq, Set.image_singleton]

private theorem pair_equiv (hx : IntermediateField.adjoin ℚ {x,y} = ⊤)
    (hu : IntermediateField.adjoin ℚ {u,v} = ⊤)
    (f : E →ₐ[ℚ] K) (g : L →ₐ[ℚ] K) (he : (f x,f y) = (g u,g v)) :
    ∃ e : E ≃ₐ[ℚ] L, e x = u ∧ e y = v := by
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  have hf : f.fieldRange = g.fieldRange := by
    rw [fieldRange_pair f hx, fieldRange_pair g hu, h₁, h₂]
  let j := f.equivFieldRange.trans (equivOfEq hf)
  refine ⟨j.trans g.equivFieldRange.symm, ?_, ?_⟩
  · apply g.equivFieldRange.injective
    change g.equivFieldRange (g.equivFieldRange.symm (j x)) = _
    rw [AlgEquiv.apply_symm_apply]
    exact Subtype.ext h₁
  · apply g.equivFieldRange.injective
    change g.equivFieldRange (g.equivFieldRange.symm (j y)) = _
    rw [AlgEquiv.apply_symm_apply]
    exact Subtype.ext h₂

theorem pair_ranges_eq (hx : IntermediateField.adjoin ℚ {x,y} = ⊤)
    (hu : IntermediateField.adjoin ℚ {u,v} = ⊤)
    (f : E →+* K) (g : L →+* K) (he : (f x,f y) = (g u,g v)) :
    Set.range (fun σ : E →+* K ↦ (σ x,σ y)) = Set.range (fun τ : L →+* K ↦ (τ u,τ v)) := by
  obtain ⟨e,h₁,h₂⟩ := pair_equiv hx hu f.toRatAlgHom g.toRatAlgHom he
  subst u v
  ext z
  constructor
  · rintro ⟨σ,rfl⟩
    refine ⟨σ.comp e.symm.toRingEquiv.toRingHom,?_⟩
    change (σ (e.symm (e x)), σ (e.symm (e y))) = _
    rw [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]
  · rintro ⟨τ,rfl⟩
    exact ⟨τ.comp e.toRingEquiv.toRingHom,rfl⟩

end Schinzel.Critical
