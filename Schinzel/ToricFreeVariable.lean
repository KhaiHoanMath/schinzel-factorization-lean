module

public import Schinzel.ToricSurface

@[expose] public section

/-!
# Keeping one base variable free

The exponent in coordinate i becomes part of a coefficient in K(z).
The other coordinates remain Laurent variables. A coefficient-field
map in the opposite direction lets us test irreducibility over the
original fraction field without choosing a presentation of K(z).
-/

noncomputable section
namespace Schinzel.Toric

open Polynomial AddMonoidAlgebra

variable {K : Type*} [Field K] {s D : ℕ}

abbrev freeField (K : Type*) [Field K] := FractionRing (Laurent K 1)

def splitExponent (i : Fin (s+1)) : Vec (s+1) ≃+ Vec s × Vec 1 where
  toFun v := (v ∘ i.succAbove,fun _ => v i)
  invFun x := i.insertNth (x.2 0) x.1
  left_inv v := Fin.insertNth_eq_iff.mpr ⟨rfl,rfl⟩
  right_inv x := by
    apply Prod.ext
    · exact Fin.insertNth_comp_succAbove _ _ _
    · ext j
      change (i.insertNth (x.2 0) x.1 : Vec (s+1)) i = x.2 j
      rw [Fin.insertNth_apply_same,Subsingleton.elim 0 j]
  map_add' _ _ := rfl

def splitRing (i : Fin (s+1)) : Laurent K (s+1) ≃+* Laurent (Laurent K 1) s :=
  (mapDomainRingEquiv K (splitExponent i)).trans curryRingEquiv

def freeMap (i : Fin (s+1)) : Laurent K (s+1) →+* Laurent (freeField K) s :=
  (AddMonoidAlgebra.mapRingHom _ (algebraMap _ _)).comp (splitRing i).toRingHom

theorem freeMap_single (i : Fin (s+1)) (v : Vec (s+1)) (x : K) :
    freeMap i (single v x) = single (v ∘ i.succAbove)
      (algebraMap _ (freeField K) (single (fun _ : Fin 1 => v i) x)) := by
  rw [freeMap,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,
    splitRing,RingEquiv.trans_apply,mapDomainRingEquiv_single,curryRingEquiv_single,
    AddMonoidAlgebra.mapRingHom_single]
  rfl

theorem window_freeMap (i : Fin (s+1)) {F : Laurent K (s+1)}
    (hw : F ∈ window K (s+1) D) : freeMap i F ∈ window (freeField K) s D := by
  have hsum : F = ∑ v ∈ F.coeff.support, single v (F.coeff v) := (sum_coeff_single F).symm
  rw [hsum,map_sum]
  refine Submodule.sum_mem _ fun v hv => ?_
  rw [freeMap_single]
  exact single_mem_window (fun j => mem_window.mp hw v hv (i.succAbove j)) _

private theorem lift_coefficients {R L : Type*} [CommRing R] [IsDomain R] [Field L]
    {φ : Laurent R s →+* L} (hφ : Function.Injective φ) :
    ∃ ψ : Laurent (FractionRing R) s →+* L, ∀ x : Laurent R s,
      ψ (AddMonoidAlgebra.mapRingHom _ (algebraMap _ _) x) = φ x := by
  let f : R →+* L := φ.comp singleZeroRingHom
  have hf : Function.Injective f := by
    intro a b he
    have h : single (0:Vec s) a = single 0 b := hφ he
    simpa using congrArg (fun x : Laurent R s => x.coeff 0) h
  let g := φ.toMonoidHom.comp (AddMonoidAlgebra.of R (Vec s))
  let h := IsFractionRing.lift (K := FractionRing R) hf
  refine ⟨liftNCRingHom h g (fun x y => Commute.all _ _),?_⟩
  intro x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add]
  | single v r =>
    rw [AddMonoidAlgebra.mapRingHom_single,liftNCRingHom_single]
    change IsFractionRing.lift hf (algebraMap _ (FractionRing R) r) * φ (single v 1) = _
    rw [IsFractionRing.lift_algebraMap]
    change φ (single 0 r) * φ (single v 1) = _
    rw [← map_mul,single_mul_single,zero_add,mul_one]

theorem reverse_freeMap (K : Type*) [Field K] (i : Fin (s+1)) :
    ∃ ψ : Laurent (freeField K) s →+* FractionRing (Laurent K (s+1)),
      ψ.comp (freeMap i) = algebraMap _ _ := by
  let φ := (algebraMap (Laurent K (s+1)) (FractionRing (Laurent K (s+1)))).comp (splitRing (K := K) i).symm.toRingHom
  have hi : Function.Injective φ :=
    (IsFractionRing.injective _ _).comp (splitRing i).symm.injective
  obtain ⟨ψ,hψ⟩ := lift_coefficients hi
  refine ⟨ψ,RingHom.ext fun x => ?_⟩
  change ψ (AddMonoidAlgebra.mapRingHom _ (algebraMap _ _) (splitRing i x)) = _
  rw [hψ]
  change algebraMap _ _ ((splitRing i).symm (splitRing i x)) = _
  rw [RingEquiv.symm_apply_apply]

end Schinzel.Toric
