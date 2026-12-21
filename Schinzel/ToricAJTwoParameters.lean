module

public import Schinzel.ToricAJFactorial
public import Schinzel.ToricAbhyankarJung

@[expose] public section

/-!
# The two-parameter theorem with a specified denominator

After raising both variables to d!, a monic degree-d polynomial
with normal crossing discriminant splits into linear factors.
The choice of names for the two parameters is immaterial.
-/

namespace Schinzel.Toric
open MvPowerSeries

variable {L σ τ : Type*} [Field L]

lemma rename_expand (e : σ ≃ τ) {m : ℕ} (hm : m ≠ 0) (f : MvPowerSeries σ L) :
    renameEquiv L e (expand m hm f) = expand m hm (renameEquiv L e f) := by
  ext n
  let d := Finsupp.embDomain e.symm.toEmbedding n
  have he : Finsupp.embDomain e.toEmbedding d = n := by
    ext i
    obtain ⟨j,rfl⟩ := e.surjective i
    change Finsupp.embDomain e.toEmbedding d (e.toEmbedding j) = n (e j)
    rw [Finsupp.embDomain_apply_self]
    calc
      d j = d (e.symm (e j)) := by rw [e.symm_apply_apply]
      _ = n (e j) := Finsupp.embDomain_apply_self e.symm.toEmbedding n (e j)
  change coeff n (rename e.toEmbedding (expand m hm f)) =
    coeff n (expand m hm (rename e.toEmbedding f))
  rw [← he,coeff_embDomain_rename]
  by_cases h : ∀ i, m ∣ d i
  · let v := d.mapRange (fun i => i / m) (Nat.zero_div m)
    have hv : m • v = d :=
      Finsupp.ext fun i => (Nat.eq_mul_of_div_eq_right (h i) rfl).symm
    have hvm : Finsupp.embDomain e.toEmbedding (m • v) =
        m • Finsupp.embDomain e.toEmbedding v := by
      ext i
      obtain ⟨j,rfl⟩ := e.surjective i
      change Finsupp.embDomain e.toEmbedding (m • v) (e.toEmbedding j) =
        (m • Finsupp.embDomain e.toEmbedding v) (e.toEmbedding j)
      rw [Finsupp.embDomain_apply_self,Finsupp.smul_apply,Finsupp.smul_apply,
        Finsupp.embDomain_apply_self]
    rw [← hv,hvm,coeff_expand_smul,coeff_expand_smul,coeff_embDomain_rename]
  obtain ⟨i,hi⟩ := not_forall.mp h
  rw [coeff_expand_of_not_dvd m hm _ hi,eq_comm]
  exact coeff_expand_of_not_dvd m hm _ (i := e.toEmbedding i)
    (by rwa [Finsupp.embDomain_apply_self])

theorem abhyankar_jung_factorial [IsAlgClosed L] [CharZero L] [Fintype σ]
    (hσ : Fintype.card σ = 2) (p : Polynomial (MvPowerSeries σ L))
    (hp : p.Monic) (ho : NormalCrossings p.discr) :
    (p.map (expand p.natDegree.factorial (Nat.factorial_ne_zero _)).toRingHom).Splits := by
  let _ : IsDomain (MvPowerSeries (Option Unit) L) := NoZeroDivisors.to_isDomain _
  let e : σ ≃ Option Unit := Fintype.equivOfCardEq (by simpa using hσ)
  let r := (renameEquiv L e).toRingEquiv
  have hn : NormalCrossings (p.map r.toRingHom).discr := by
    rw [monic_discr_map hp]
    obtain ⟨n,u,hu,he⟩ := ho
    refine ⟨Finsupp.mapDomain e n,_,hu.map r.toRingHom,?_⟩
    rw [he,map_mul]
    exact congrArg (· * r.toRingHom u) (rename_monomial e n 1)
  have hs := ((abhyankar_jung L).factorial (hp.map _) hn).map r.symm.toRingHom
  have he : ∀ m : ℕ, ∀ hm : m ≠ 0,
      r.symm.toRingHom.comp ((expand m hm).toRingHom.comp r.toRingHom) =
        (expand m hm).toRingHom := by
    intro m hm
    apply RingHom.ext
    intro f
    change r.symm (expand m hm (renameEquiv L e f)) = _
    rw [← rename_expand]
    exact r.symm_apply_apply _
  rw [Polynomial.map_map,Polynomial.map_map,RingHom.comp_assoc,he] at hs
  simpa only [hp.natDegree_map] using hs

end Schinzel.Toric
