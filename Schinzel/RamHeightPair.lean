module

public import Schinzel.RamHeightPreimage
public import Schinzel.RamHeightFactor
public import Schinzel.ToricSheetDenominator
public import Mathlib.FieldTheory.Separable

@[expose] public section

/-!
# Existence of a lifted pair along the graph

The central specialization is assumed separable but reducible.
Choose a proper monic splitting over the function field. Both
factors are integral over the polynomial ring, which is integrally
closed. Their resultant is nonzero, so the coefficient recurrence
produces a splitting at every transverse order.
-/

noncomputable section
namespace Schinzel.Toric.Hensel
open Polynomial

variable {K : Type*} [Field K]

private theorem split {A : K[X]} (hm : A.Monic) (hd : 2 ≤ A.natDegree)
    (hr : ¬ Irreducible A) (hs : A.Separable) :
    ∃ p q : K[X], p.Monic ∧ q.Monic ∧ 0 < p.natDegree ∧ 0 < q.natDegree ∧
      A = p*q ∧ p.resultant q ≠ 0 := by
  rw [hm.irreducible_iff_natDegree] at hr
  have hn := not_forall.mp (fun h => hr ⟨hm.natDegree_pos.mp (by omega),h⟩)
  push Not at hn
  obtain ⟨p,q,hp,hq,he,hdp,hdq⟩ := hn
  rw [← he] at hs
  exact ⟨p,q,hp,hq,Nat.pos_of_ne_zero hdp,Nat.pos_of_ne_zero hdq,he.symm,
    ((isUnit_resultant_iff_isCoprime hp).mpr hs.isCoprime).ne_zero⟩

variable {P : Polynomial (Polynomial (K[X]))}

private theorem integral_factor {A : Polynomial (K[X])} {p : (FractionRing K[X])[X]}
    (hm : A.Monic) (hp : p.Monic)
    (hd : p ∣ A.map (algebraMap K[X] (FractionRing K[X]))) :
    p ∈ over (algebraMap K[X] (FractionRing K[X])).range :=
  mem_over.mpr fun i => IsIntegrallyClosed.algebraMap_eq_of_integral
    (isIntegral_coeff_of_dvd A p hm hp hd i)

def graphSeries (P : Polynomial (Polynomial (K[X]))) : GraphFactor K :=
  arrange (P.map (coeToPowerSeries.ringHom.comp
    (mapRingHom (algebraMap K[X] (FractionRing K[X])))))

theorem graphSeries_coeff (P : Polynomial (Polynomial (K[X]))) (r i : ℕ) :
    (layer (graphSeries P) r).coeff i = algebraMap _ _ ((P.coeff i).coeff r) := by
  rw [graphSeries,coeff_layer,coeff_map,RingHom.comp_apply,coeToPowerSeries.ringHom_apply,
    coeff_coe,coe_mapRingHom,coeff_map]

theorem graphSeries_zero (P : Polynomial (Polynomial (K[X]))) :
    layer (graphSeries P) 0 =
    (P.map (evalRingHom (0:K[X]))).map (algebraMap _ (FractionRing K[X])) := by
  ext i
  rw [graphSeries_coeff,coeff_map,coeff_map,coeff_zero_eq_eval_zero,coe_evalRingHom]

theorem graphSeries_lower (hm : P.Monic) (hd : 0 < P.natDegree) (n : ℕ) :
    (layer (graphSeries P) (n+1)).natDegree < P.natDegree := by
  let φ := coeToPowerSeries.ringHom.comp (mapRingHom (algebraMap K[X] (FractionRing K[X])))
  have he := lower_degree (hm.map φ) (by rwa [hm.natDegree_map]) n
  rw [layer_zero,(hm.map φ).natDegree_map,hm.natDegree_map] at he
  exact he

theorem exists_lifted_pair (hm : P.Monic) (hd : 2 ≤ P.natDegree)
    (hir : ¬ Irreducible ((P.map (evalRingHom (0:K[X]))).map
      (algebraMap _ (FractionRing K[X]))))
    (hsep : ((P.map (evalRingHom (0:K[X]))).map
      (algebraMap _ (FractionRing K[X]))).Separable) :
    ∃ F G : GraphFactor K, LiftedPair P F G ∧
      0 < (layer F 0).natDegree ∧ (layer F 0).natDegree < P.natDegree ∧
      0 < (layer G 0).natDegree ∧ (layer G 0).natDegree < P.natDegree := by
  let A := P.map (evalRingHom (0:K[X]))
  let φ := algebraMap K[X] (FractionRing K[X])
  have hmA : A.Monic := hm.map _
  have he : (A.map φ).natDegree = P.natDegree := (hmA.natDegree_map _).trans
    (hm.natDegree_map _)
  obtain ⟨p,q,hp,hq,dp,dq,hpq,hres⟩ := split (hmA.map φ) (hd.trans_eq he.symm) hir hsep
  have hdeg : P.natDegree = p.natDegree + q.natDegree := by
    rw [← he,hpq,hp.natDegree_mul hq]
  have ht : layer (graphSeries P) 0 = p*q := (graphSeries_zero P).trans hpq
  obtain ⟨F,G,he,hf,hg,hf',hg'⟩ := exists_lift dp dq
    (fun n => (graphSeries_lower hm (by omega) n).trans_eq hdeg) ht hres
  refine ⟨F,G,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · rw [he]; exact graphSeries_coeff _
  · rw [hf]; exact integral_factor hmA hp (by rw [show algebraMap K[X] _ = φ from rfl,hpq]; exact dvd_mul_right _ _)
  · rw [hg]; exact integral_factor hmA hq (by rw [show algebraMap K[X] _ = φ from rfl,hpq]; exact dvd_mul_left _ _)
  · rwa [hf]
  · rwa [hg]
  · rwa [hf]
  · rwa [hg]
  · rwa [hf]
  · rw [hf]; omega
  · rwa [hg]
  · rw [hg]; omega

end Schinzel.Toric.Hensel
