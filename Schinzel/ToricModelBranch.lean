module

public import Schinzel.IntermediateBranchScale
public import Schinzel.ToricCentralGraph

@[expose] public section

/-!
# The branch equation of the central polynomial

Changing the integral coordinate multiplies the discriminant by a
Laurent unit. Thus the entire central resultant, apart from its
power of the coordinate, is available to pay for contacts.
-/

namespace Schinzel.Toric
open Polynomial

variable {K : Type*} [Field K] {q : Polynomial (Laurent K 2)}
  {P : Polynomial (Polynomial (K[X]))}

theorem central_toLaurent (B : ℕ) (p : Polynomial (K[X])) :
    ((evalRingHom (0:K[X])) (graphSubstitution B p)).toLaurent =
      spec (slope B) (cornerBase p) := by
  rw [← collapse_line]
  apply RankOne.collapse.symm.injective
  rw [RingEquiv.symm_apply_apply]
  apply innerFraction_injective
  change innerFraction (coverCoefficient _) = lineField (slope B) (cornerBase p)
  rw [innerFraction_coverCoefficient]
  exact DFunLike.congr_fun (central_coefficients B) p

private theorem monic_resultant_map {R S : Type*}
    [CommRing R] [IsDomain R] [CharZero R] [CommRing S] [IsDomain S] [CharZero S]
    {p : R[X]} (hp : p.Monic) (φ : R →+* S) :
    (p.map φ).resultant (derivative (p.map φ)) = φ (p.resultant (derivative p)) := by
  rw [natDegree_derivative,natDegree_derivative,hp.natDegree_map,
    derivative_map,resultant_map_map]

theorem OrdinaryModel.central_branch [CharZero K] (h : OrdinaryModel q P) (B : ℕ) :
    let R := (P.map (graphSubstitution B)).map (evalRingHom (0:K[X]))
    Associated (R.resultant R.derivative).toLaurent (spec (slope B) (branch q)) := by
  let _ := charZero_of_injective_algebraMap (algebraMap K (Laurent K 2)).injective
  obtain ⟨hm,m,hu,he⟩ := h
  dsimp only
  rw [monic_resultant_map (hm.map _),monic_resultant_map hm,central_toLaurent,
    ← monic_resultant_map hm,he,derivative_scale,resultant_scaleRoots,map_mul]
  exact associated_unit_mul_left _ _ ((hu.pow _).map _)

theorem OrdinaryModel.central_dvd [CharZero K] (h : OrdinaryModel q P) {B : ℕ} {β : K[X]}
    (hd : let R := (P.map (graphSubstitution B)).map (evalRingHom (0:K[X]))
          β ∣ R.resultant R.derivative) :
    β.toLaurent ∣ spec (slope B) (branch q) :=
  (h.central_branch B).dvd_iff_dvd_right.mp (_root_.map_dvd toLaurent hd)

end Schinzel.Toric
