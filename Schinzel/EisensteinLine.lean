module

public import Schinzel.EisensteinPoly
public import Schinzel.Specialization
public import Schinzel.SpecEndpoints
public import Schinzel.RankOneLaurent

@[expose] public section

/-!
# Specializations with an Eisenstein prime at each possible leading term

Away from the collision hyperplanes the specialized coefficients agree
with the original ones. Translating the smallest exponent to zero makes
the two extreme terms the constant and leading terms. A prime chosen at
the latter then tests irreducibility in the ordinary polynomial ring.
-/

noncomputable section
namespace Schinzel
open AddMonoidAlgebra LaurentPolynomial
open scoped Polynomial

variable {n : ℕ} {F : Laurent ℤ n} {a : Vec n}

/-- Extend the coefficients of an integral Laurent polynomial to ℚ. -/
def rational (F : Laurent ℤ n) : Laurent ℚ n :=
  mapRingHom (Vec n) (algebraMap ℤ ℚ) F

@[simp] theorem support_rational (F : Laurent ℤ n) :
    (rational F).coeff.support = F.coeff.support := by
  ext v
  simp [rational, coeff_mapRingHom]

/-- At a fixed collision-free direction, choose a prime for the leading
term. No assumption on the rank of the support is needed. -/
theorem spec_irreducible_of_vertex_eisenstein (hcard : 2 ≤ F.coeff.support.card)
    (h : ∀ v, Smith.Vertex F.coeff.support v → ∃ p : ℕ, p.Prime ∧ ¬ (p : ℤ) ∣ F.coeff v ∧
      (∀ u ∈ F.coeff.support, u ≠ v → (p : ℤ) ∣ F.coeff u) ∧
      ∀ w, Smith.Vertex F.coeff.support w → w ≠ v → ¬ (p : ℤ)^2 ∣ F.coeff w)
    (ha : Generic (collisionSet (rational F)) a) :
    Irreducible (spec a (rational F)) := by
  have hsep := support_separated _ ha
  rw [support_rational] at hsep
  obtain ⟨f, v, w, hv, hw, hne, hass, hpos, hl, hc, ho⟩ :=
    line_coeff_endpoints (algebraMap ℤ ℚ) hcard hsep
  obtain ⟨p, hp, hvp, hrest, hsquare⟩ := h v hv
  have hi : Irreducible (f.map (algebraMap ℤ ℚ)) := by
    apply eisenstein_rational hpos hp
    · rwa [hl]
    · intro i hi
      rcases ho i hi with he | ⟨u, hu, huv, he⟩
      · rw [he]
        exact dvd_zero _
      · rw [he]
        exact hrest u hu huv
    · rw [hc]
      exact hsquare w hw hne
  apply hass.symm.irreducible
  apply RankOne.toLaurent_irreducible hi
  rw [Polynomial.coeff_map, hc]
  exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℤ ℚ)).mpr
    (Finsupp.mem_support_iff.mp hw.1)

/-- A coefficientwise version that avoids determining the vertices. -/
theorem spec_irreducible_of_eisenstein (hcard : 2 ≤ F.coeff.support.card)
    (h : ∀ v ∈ F.coeff.support, ∃ p : ℕ, p.Prime ∧ ¬ (p : ℤ) ∣ F.coeff v ∧
      ∀ w ∈ F.coeff.support, w ≠ v → (p : ℤ) ∣ F.coeff w ∧ ¬ (p : ℤ)^2 ∣ F.coeff w)
    (ha : Generic (collisionSet (rational F)) a) :
    Irreducible (spec a (rational F)) := by
  apply spec_irreducible_of_vertex_eisenstein hcard _ ha
  intro v hv
  obtain ⟨p, hp, hlead, hrest⟩ := h v hv.1
  exact ⟨p, hp, hlead, fun u hu hne ↦ (hrest u hu hne).1,
    fun w hw hne ↦ (hrest w hw.1 hne).2⟩

/-- If each term is singled out by an Eisenstein prime, every specialization
away from the collision hyperplanes is irreducible over the rationals. -/
theorem outside_irreducible_of_eisenstein (hcard : 2 ≤ F.coeff.support.card)
    (h : ∀ v ∈ F.coeff.support, ∃ p : ℕ, p.Prime ∧ ¬ (p : ℤ) ∣ F.coeff v ∧
      ∀ w ∈ F.coeff.support, w ≠ v → (p : ℤ) ∣ F.coeff w ∧ ¬ (p : ℤ)^2 ∣ F.coeff w) :
    Outside (fun a ↦ Irreducible (spec a (rational F))) :=
  ⟨collisionSet (rational F), fun _ ↦ spec_irreducible_of_eisenstein hcard h⟩

end Schinzel
