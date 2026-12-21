module

public import Schinzel.ToricCarrier

@[expose] public section

/-!
# One test line detects every splitting

If a divisor carries the core and all its irreducible factors are
detected on the line, every nonunit divisor contributes a nonunit
core. A proper splitting would then split the irreducible line core.
-/

namespace Schinzel
open Matrix
open scoped Matrix

variable {n r : ℕ} {K : Type*} [Field K] {F G : Laurent K r} {d : Vec r}

/-- Detection of all visible irreducible factors at once. -/
def Detects (F : Laurent K r) (d : Vec r) : Prop :=
  ∀ Q, Irreducible Q → Q ∣ F → Visible Q → ¬ TorsionOnly (spec d Q)

lemma Detects.not_isUnit_core (ht : Detects F d) (hg : AllVisible G) (hd : G ∣ F)
    (h : spec d F ≠ 0) (hu : ¬ IsUnit G) : ¬ IsUnit (core (spec d G)) := by
  let _ := laurent_ufd K r
  have hs : spec d G ≠ 0 := ne_zero_of_dvd_ne_zero h (_root_.map_dvd _ hd)
  have hn : G ≠ 0 := fun hz => hs (by rw [hz,map_zero])
  obtain ⟨Q,hq,hQ⟩ := WfDvdMonoid.exists_irreducible_factor hu hn
  intro hc
  apply ht Q hq (hQ.trans hd) (hg Q hq hQ)
  obtain ⟨Z,hZ,l,hl⟩ := (isCore_core hs).split
  have hz : spec d G ∣ Z := hZ.dvd.trans ((mul_dvd_mul hc.dvd dvd_rfl).trans
    (dvd_of_eq (one_mul Z)))
  exact ⟨l,(_root_.map_dvd _ hQ).trans (hz.trans hl)⟩

/-- The multiplicities of both factors survive in the core. -/
lemma not_irreducible_core_of_pair {P X Y : LaurentPolynomial K}
    (hp : P ≠ 0) (hxy : X * Y ∣ P)
    (hx : ¬ IsUnit (core X)) (hy : ¬ IsUnit (core Y)) : ¬ Irreducible (core P) := by
  have h := ne_zero_of_dvd_ne_zero hp hxy
  have hc := (isCore_core (left_ne_zero_of_mul h)).mul (isCore_core (right_ne_zero_of_mul h))
  obtain ⟨Z,hZ⟩ := (isCore_core hp).greatest hc.free (hc.dvd.trans hxy)
  intro hi
  rw [mul_assoc] at hZ
  exact hy (IsUnit.mul_iff.mp ((hi.isUnit_or_isUnit hZ).resolve_left hx)).1

theorem Detects.irreducible (ht : Detects F d) (hg : AllVisible G) (hd : G ∣ F)
    (h : spec d F ≠ 0) (hc : core (spec d F) ∣ spec d G)
    (hi : Irreducible (core (spec d F))) : Irreducible G := by
  refine ⟨fun hu => hi.not_isUnit (isUnit_of_dvd_one (hc.trans (hu.map _).dvd)),?_⟩
  rintro X Y rfl
  by_contra! hus
  have hx : X ∣ X*Y := dvd_mul_right _ _
  have hy : Y ∣ X*Y := dvd_mul_left _ _
  have hcx := ht.not_isUnit_core (hg.of_dvd hx) (hx.trans hd) h hus.1
  have hcy := ht.not_isUnit_core (hg.of_dvd hy) (hy.trans hd) h hus.2
  have hm : spec d X * spec d Y ∣ spec d F := by
    simpa only [map_mul] using _root_.map_dvd (spec d) hd
  exact not_irreducible_core_of_pair h hm hcx hcy hi

variable {J : Laurent K n} {U : Rect n r}

theorem Detects.carrier (ht : Detects (chartPull U J) d) (hg : AllVisible G)
    (hc : CarriesCore J U G) (h : spec (U *ᵥ d) J ≠ 0)
    (hi : Irreducible (core (spec (U *ᵥ d) J))) : Irreducible G := by
  have hd := hc.2 d h
  rw [← spec_chartPull] at h hd hi
  exact ht.irreducible hg hc.1 h hd hi

theorem Detects.visible_carrier (ht : Detects (chartPull U J) d) (h : spec (U *ᵥ d) J ≠ 0)
    (hi : Irreducible (core (spec (U *ᵥ d) J))) :
    ∃ G, Irreducible G ∧ Visible G ∧ CarriesCore J U G := by
  have hn : chartPull U J ≠ 0 := by
    intro hz
    exact h (by rw [← spec_chartPull,hz,map_zero])
  obtain ⟨G,hc,hg⟩ := exists_visible_carrier hn
  have hi' := ht.carrier hg hc h hi
  exact ⟨G,hi',hg G hi' dvd_rfl,hc⟩

end Schinzel
