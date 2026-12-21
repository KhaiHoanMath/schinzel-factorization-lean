module

public import Schinzel.RamHeightHensel
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section

/-!
# A common denominator supported at contacts

The resultant initially clears poles at every branch point. At
noncontacts we use the separate integrality condition to remove
the corresponding factors by Bézout. The same power of the contact
polynomial works at every order below the truncation.
-/

noncomputable section
namespace Schinzel.Toric.Hensel
open Polynomial

theorem remove_coprime {A K : Type*} [CommRing A] [Field K]
    (φ : A →+* K) {f g b c : A} {x : K} {n : ℕ}
    (h : φ ((f*g)^n) * x ∈ φ.range)
    (hc : IsCoprime b g) (he : φ b * x = φ c) :
    ∃ u : A, φ u = φ (f^n) * x := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨u,v,hu⟩ := hc.pow_right (n := n)
  refine ⟨u*(f^n*c) + v*z,?_⟩
  rw [map_add,map_mul,map_mul,map_mul,hz,← he,mul_pow,map_mul]
  calc
    _ = φ (u*b+v*g^n) * (φ (f^n)*x) := by rw [map_add,map_mul,map_mul]; ring
    _ = _ := by rw [hu,map_one,one_mul]

variable {K : Type*} [Field K] {R : ℕ}
  {F G : PowerSeries ((FractionRing K[X])[X])} {f g β : K[X]}

theorem clear_contacts
    (hp : ∀ r, layer (F*G) r ∈ over (algebraMap K[X] (FractionRing K[X])).range)
    (hf : layer F 0 ∈ over (algebraMap K[X] (FractionRing K[X])).range)
    (hg : layer G 0 ∈ over (algebraMap K[X] (FractionRing K[X])).range)
    (hmf : (layer F 0).Monic) (hmg : (layer G 0).Monic)
    (hdf : ∀ n, (layer F (n+1)).natDegree < (layer F 0).natDegree)
    (hdg : ∀ n, (layer G (n+1)).natDegree < (layer G 0).natDegree)
    (he : divisor F G = algebraMap _ _ β) (hd : β ∣ f*g)
    (hint : ∀ r < R, ∀ j : ℕ, ∃ b c : K[X], IsCoprime b g ∧
      algebraMap _ _ b * (layer F r).coeff j = algebraMap _ _ c) :
    ∀ r < R, ∀ j : ℕ, ∃ u : K[X],
      algebraMap _ _ u = algebraMap _ _ (f^(2*R)) * (layer F r).coeff j := by
  let φ := algebraMap K[X] (FractionRing K[X])
  intro r hr j
  obtain ⟨b,c,hbc,hx⟩ := hint r hr j
  apply remove_coprime φ _ hbc hx
  obtain ⟨z,hz⟩ := (pow_dvd_pow β (show 2*r-1 ≤ 2*R by omega)).trans
    (pow_dvd_pow_of_dvd hd (2*R))
  have hh := mem_over.mp (pole_growth hp hf hg hmf hmg hdf hdg r).1 j
  rw [coeff_C_mul,he,← map_pow] at hh
  rw [hz,map_mul,mul_right_comm]
  exact mul_mem hh (RingHom.mem_range.mpr ⟨z,rfl⟩)

end Schinzel.Toric.Hensel
