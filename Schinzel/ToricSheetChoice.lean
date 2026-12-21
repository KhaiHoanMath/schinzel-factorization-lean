module

public import Schinzel.ToricSheetEstimate
public import Schinzel.ToricCornerRoot

@[expose] public section

/-!
# Choosing a factor through the local sheet

The formal sheet is taken over an algebraic closure. The factor
and its pole bounds are over the original field, as is the resulting
divisor of contacts. Both factors are treated symmetrically until
the sheet has selected one of them.
-/

namespace Schinzel.Toric
open Polynomial Hensel

variable {K L : Type*} [Field K] [Field L] {B d : ℕ}
  {Δ A : Laurent K 2} {F G : GraphFactor K}
  {P : Polynomial (Polynomial (K[X]))}

theorem LiftedPair.symm (h : LiftedPair P F G) : LiftedPair P G F :=
  ⟨by rw [mul_comm]; exact h.eq,h.second,h.first,h.monic₂,h.monic₁,h.lower₂,h.lower₁⟩

/-- Regularity of a proper lifted factor. The pole bound at infinity
is independent of transverse order. At finite places we retain the
part of the central resultant supported on the contact divisor. -/
def LiftRegular (B : ℕ) (Δ A : Laurent K 2) (F G : GraphFactor K) : Prop :=
  (∃ c : ℕ, ∀ r j, AtInfinity ((layer F r).coeff j) c) ∧
  ∃ f : K[X], ContactFactor Δ A (slope B) f ∧ RegularOff F G f

/-- Both lifted factors satisfy the same type of regularity condition. -/
def RegularPair (B : ℕ) (Δ A : Laurent K 2) (P : Polynomial (Polynomial (K[X])))
    (F G : GraphFactor K) : Prop :=
  LiftedPair P F G ∧
    0 < (layer F 0).natDegree ∧ (layer F 0).natDegree < P.natDegree ∧
    0 < (layer G 0).natDegree ∧ (layer G 0).natDegree < P.natDegree ∧
    LiftRegular B Δ A F G ∧ LiftRegular B Δ A G F

theorem RegularPair.symm (h : RegularPair B Δ A P F G) : RegularPair B Δ A P G F := by
  obtain ⟨hl,hf,hf',hg,hg',hr,hr'⟩ := h
  exact ⟨hl.symm,hg,hg',hf,hf',hr',hr⟩

theorem RegularPair.contact {ι : K →+* L} {τ : PowerSeries (L[X])}
    (h : RegularPair B Δ A P F G) (hd : 2 ≤ P.natDegree)
    (hi : Irreducible (P.map (algebraMap _ (FractionRing (Polynomial (K[X]))))))
    (ht : GraphGrowth B 0 τ) (hroot : P.eval₂ (graphExpansion ι) τ = 0)
    (hfr : FormalFactorRoot ι F τ) :
    ∃ f : K[X], ContactFactor Δ A (slope B) f ∧ B ≤ 128*P.natDegree^5*f.natDegree := by
  obtain ⟨hs,hk,hkd,_,_,⟨⟨c,hc⟩,f,hf,hfin⟩,_⟩ := h
  have hf' : f ≠ 0 := by
    intro hh
    exact hf.1 (by rw [hh,coeff_zero])
  exact ⟨f,hf,sheet_contact_bound hd rfl hi ht hroot hs hk hkd hf' hfin hc hfr⟩

end Schinzel.Toric
