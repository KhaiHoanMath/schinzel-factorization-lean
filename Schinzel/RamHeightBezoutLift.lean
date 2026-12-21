module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Polynomial.Subring
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Clearing a single linear Hensel step

Over any subring the resultant supplies an integral Bézout identity.
Multiplying by the complementary Bézout coefficient and reducing
modulo the monic central factor costs at most one resultant.
-/

noncomputable section
namespace Schinzel.Toric.Hensel
open Polynomial Finset

variable {K : Type*} [Field K] {R : Subring K} {p q f g : K[X]}

/-- The subring of polynomials integral at the specified place when
R is its valuation ring. -/
def over (R : Subring K) : Subring K[X] := (mapRingHom R.subtype).range

theorem mem_over : p ∈ over R ↔ ∀ i : ℕ, p.coeff i ∈ R := by
  constructor
  · rintro ⟨f,rfl⟩ i
    rw [coe_mapRingHom,coeff_map]
    exact (f.coeff i).property
  · intro h
    have he : (p.coeffs : Set K) ⊆ R := by
      intro r hr
      obtain ⟨i,_,rfl⟩ := Polynomial.mem_coeffs_iff.mp hr
      exact h _
    exact ⟨p.toSubring R he,p.map_toSubring R he⟩

theorem rem_mem (hp : p ∈ over R) (hq : q ∈ over R) (hm : q.Monic) :
    p %ₘ q ∈ over R := by
  obtain ⟨f,rfl⟩ := hp
  obtain ⟨g,rfl⟩ := hq
  have hg : g.Monic := by
    rw [Monic,coe_mapRingHom,leadingCoeff_map_of_injective R.subtype_injective] at hm
    exact R.subtype_injective (hm.trans (map_one R.subtype).symm)
  exact ⟨_,map_modByMonic (p := f) R.subtype hg⟩

theorem bezout (hp : p ∈ over R) (hq : q ∈ over R)
    (hn : 0 < p.natDegree) :
    ∃ u ∈ over R, ∃ v ∈ over R, p*u + q*v = C (p.resultant q) := by
  obtain ⟨f,rfl⟩ := hp
  obtain ⟨g,rfl⟩ := hq
  rw [coe_mapRingHom,natDegree_map_eq_of_injective R.subtype_injective] at hn
  obtain ⟨u,v,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl (.inl hn.ne')
  refine ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,?_⟩
  simp only [coe_mapRingHom,natDegree_map_eq_of_injective R.subtype_injective,
    resultant_map_map,← Polynomial.map_mul,← Polynomial.map_add,he,map_C]

theorem linear_step (hp : p ∈ over R) (hq : q ∈ over R)
    (hmp : p.Monic) (hmq : q.Monic) (hf : f.natDegree < p.natDegree)
    (hg : g.natDegree < q.natDegree) {x : K} (hx : C x * (p*g + q*f) ∈ over R) :
    C (p.resultant q) * (C x * f) ∈ over R ∧
      C (p.resultant q) * (C x * g) ∈ over R := by
  obtain ⟨u,hu,v,hv,he⟩ := bezout hp hq (lt_of_le_of_lt (Nat.zero_le _) hf)
  constructor
  · have h₁ : (C (p.resultant q) * (C x * f)).degree < p.degree := by
      rw [degree_eq_natDegree hmp.ne_zero]
      refine degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr ?_)
      exact (natDegree_C_mul_le _ _).trans_lt ((natDegree_C_mul_le _ _).trans_lt hf)
    have h₂ : p ∣ C (p.resultant q) * (C x * f) - v * (C x * (p*g + q*f)) := by
      refine ⟨u*C x*f - v*C x*g,?_⟩
      rw [← he]
      ring
    rw [← (modByMonic_eq_self_iff hmp).mpr h₁,modByMonic_eq_of_dvd_sub hmp h₂]
    exact rem_mem (mul_mem hv hx) hp hmp
  · have h₁ : (C (p.resultant q) * (C x * g)).degree < q.degree := by
      rw [degree_eq_natDegree hmq.ne_zero]
      refine degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr ?_)
      exact (natDegree_C_mul_le _ _).trans_lt ((natDegree_C_mul_le _ _).trans_lt hg)
    have h₂ : q ∣ C (p.resultant q) * (C x * g) - u * (C x * (p*g + q*f)) := by
      refine ⟨v*C x*g - u*C x*f,?_⟩
      rw [← he]
      ring
    rw [← (modByMonic_eq_self_iff hmq).mpr h₁,modByMonic_eq_of_dvd_sub hmq h₂]
    exact rem_mem (mul_mem hu hx) hq hmq

end Schinzel.Toric.Hensel
