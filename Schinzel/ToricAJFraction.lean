module

public import Schinzel.ToricAJFinite
public import Schinzel.ToricPuiseuxEmbed
public import Schinzel.ToricAJRefine

@[expose] public section

/-!
# Two successive Newton–Puiseux expansions

First split in the outer parameter over the algebraic closure of
the inner Laurent series field. A single finite extension suffices for
all coefficients of all roots. Embed this extension back into the
Laurent series field by allowing a further ramification in the inner
parameter. Taking a common multiple gives the same index in both
variables. At this stage coefficients in the inner parameter may
still have poles.
-/

namespace Schinzel.Toric
open Polynomial

variable {K L : Type*} [Field K] [Field L]

theorem puiseux_outer_finite [CharZero K] (p : Polynomial (PowerSeries K)) (hp : p.Monic) :
    ∃ m : ℕ, ∃ hm : m ≠ 0, ∃ E : IntermediateField K (AlgebraicClosure K),
      FiniteDimensional K E ∧
      ((p.map (outerExpansion hm)).map (PowerSeries.map (algebraMap K E))).Splits := by
  let i := algebraMap K (AlgebraicClosure K)
  obtain ⟨m,hm,hs⟩ := Puiseux.resolves _ (hp.map (PowerSeries.map i))
  refine ⟨m,hm,series_finite_split (hp.map _) ?_⟩
  have he : (PowerSeries.map i).comp (outerExpansion hm) =
      (PowerSeries.expand m hm).toRingHom.comp (PowerSeries.map i) :=
    RingHom.ext (PowerSeries.map_expand m hm i)
  rw [map_map] at hs
  change ((p.map (outerExpansion hm)).map (PowerSeries.map i)).Splits
  rwa [map_map,he]

variable {m n : ℕ}

private theorem balanced_expansion (hm : m ≠ 0) (hn : n ≠ 0) :
    let i := algebraMap (PowerSeries L) (FractionRing (PowerSeries L))
    ajMap (L := L) (mul_ne_zero hn hm) =
      ((outerExpansion hn).comp (PowerSeries.map (fracExpand hm))).comp
        ((outerExpansion hm).comp
          (PowerSeries.map (i.comp (PowerSeries.expand n hn).toRingHom))) := by
  intro i
  apply RingHom.ext
  intro p
  change PowerSeries.map i (PowerSeries.expand (n*m) _ _) =
    PowerSeries.expand n hn (PowerSeries.map (fracExpand hm)
      (PowerSeries.expand m hm (PowerSeries.map (i.comp _) p)))
  rw [PowerSeries.map_expand,PowerSeries.expand_mul n hn m hm,PowerSeries.map_expand]
  apply congrArg (PowerSeries.expand n hn)
  apply congrArg (PowerSeries.expand m hm)
  ext j
  rw [PowerSeries.coeff_map,PowerSeries.coeff_map,PowerSeries.coeff_map,
    PowerSeries.coeff_map,RingHom.comp_apply]
  change i (PowerSeries.expand (n*m) _ _) = fracExpand hm (i (PowerSeries.expand n hn _))
  rw [fracExpand_apply]
  apply congrArg i
  rw [← PowerSeries.expand_mul]
  simp only [mul_comm m n]

theorem puiseux_split_two_monic [IsAlgClosed L] [CharZero L]
    (p : Polynomial (PowerSeries (PowerSeries L))) (hp : p.Monic) :
    ∃ m : ℕ, ∃ hm : m ≠ 0, (p.map (ajMap hm)).Splits := by
  let F := FractionRing (PowerSeries L)
  let i := algebraMap (PowerSeries L) F
  let _ : CharZero (PowerSeries L) :=
    charZero_of_injective_ringHom (R := L) PowerSeries.C_injective
  let _ : CharZero F := charZero_of_injective_ringHom
    (show Function.Injective i from IsFractionRing.injective _ _)
  obtain ⟨m,hm,E,hE,hs⟩ := puiseux_outer_finite _ (hp.map (PowerSeries.map i))
  obtain ⟨n,hn,φ,hφ⟩ := puiseux_embed (L := L) E
  have he : (((PowerSeries.map φ).comp (PowerSeries.map (algebraMap F E))).comp
      (outerExpansion hm)).comp (PowerSeries.map i) =
      (outerExpansion hm).comp (PowerSeries.map (i.comp (PowerSeries.expand n hn).toRingHom)) := by
    apply RingHom.ext
    intro f
    change PowerSeries.map φ (PowerSeries.map (algebraMap F E)
      (PowerSeries.expand m hm (PowerSeries.map i f))) =
      PowerSeries.expand m hm (PowerSeries.map (i.comp _) f)
    rw [PowerSeries.map_expand,PowerSeries.map_expand]
    apply congrArg (PowerSeries.expand m hm)
    ext j
    simp only [PowerSeries.coeff_map,RingHom.comp_apply]
    exact hφ _
  have hs' := hs.map (PowerSeries.map φ)
  rw [map_map,map_map,map_map,he] at hs'
  refine ⟨n*m,mul_ne_zero hn hm,?_⟩
  rw [balanced_expansion hm hn,← map_map]
  exact hs'.map _

theorem puiseux_split_two [IsAlgClosed L] [CharZero L]
    (p : Polynomial (PowerSeries (PowerSeries L))) (hp : p.Monic) (_hn : p.discr ≠ 0) :
    ∃ m : ℕ, ∃ hm : m ≠ 0, (p.map (ajMap hm)).Splits :=
  puiseux_split_two_monic p hp

end Schinzel.Toric
