module

public import Schinzel.ToricClosedContacts

@[expose] public section

/-!
# Excluding a split graph by the contact count

Only the power cover selected by the local sheet is used in the
count. The reduced divisor is taken in the original torus and then
restricted to the surface. Its multiplicity along the graph detects
the contacts even if the surface restriction is not reduced.
-/

namespace Schinzel.Toric
open Polynomial Matrix

variable {K : Type*} [Field K] [CharZero K] {s D j n A : ℕ}
    {p : Polynomial (Laurent K s)} {w : Vec s} {U : Rect s 2}

private theorem reduced_size (hD : 2 ≤ D) :
    2*(2*D^2*D^2) ≤ D^16 := by
  have h : 4 ≤ D^4 := by
    exact (show 4 ≤ 2^4 by decide).trans (Nat.pow_le_pow_left hD _)
  calc
    _ = 4*D^4 := by ring
    _ ≤ D^4*D^4 := Nat.mul_le_mul_right _ h
    _ = D^8 := by ring
    _ ≤ D^16 := Nat.pow_le_pow_right (by omega) (by decide)

private theorem power_bounds
    (hD : 2 ≤ D) (hd : p.natDegree ≤ D) (hw : ∀ i, p.coeff i ∈ window K s D)
    (hp : PowerStable p) (hj : 1 ≤ j) (hj' : j ≤ p.natDegree) :
    let Δ := branch (p.map (pull (scale s j)))
    Δ ≠ 0 ∧ Δ ∈ window K s (D^16) ∧
      ∃ R ∈ window K s (D^16), ReducedEquation Δ R := by
  let q := p.map (pull (scale s j))
  have hi : Irreducible (q.map (algebraMap _ (FractionRing (Laurent K s)))) := by
    rw [show q = p.map (pull (scale s j)) from rfl,Polynomial.map_map]
    exact hp _ hj
  have hn := branch_ne_zero hi
  have hdeg : q.natDegree ≤ D^2 :=
    natDegree_map_le.trans (hd.trans (Nat.le_self_pow (by decide) _))
  have hbw := branch_window hdeg (fun i => by
    unfold q
    rw [coeff_map]
    exact window_scalar_cover (hw i) (hj'.trans hd))
  have he := reduced_size hD
  obtain ⟨R,hR,hr⟩ := reduced_window hn hbw
  exact ⟨hn,window_mono (by omega) hbw,R,window_mono he hR,hr⟩

private theorem no_pairing
    (hs : 0 < s) (hD : 2 ≤ D) (hd : p.natDegree ≤ D)
    (hw : ∀ i, p.coeff i ∈ window K s D) (hp : PowerStable p)
    (hr : NoShortRelation ((D^16)^(10*s+6)) w)
    (hj : 1 ≤ j) (hj' : j ≤ p.natDegree) :
    let Δ := branch (p.map (pull (scale s j)))
    ∃ R, ReducedEquation Δ R ∧
      ∀ f : K[X], ContactFactor Δ R w f →
        ¬ radius w ≤ 128*p.natDegree^5 * f.natDegree := by
  obtain ⟨hne,hbw,R,hR,hred⟩ := power_bounds hD hd hw hp hj hj'
  refine ⟨R,hred,?_⟩
  intro f hf hpair
  have hh : 2 ≤ D^16 := hD.trans (Nat.le_self_pow (by decide) _)
  have hlt := contact_degree_lt hs hh hne hbw
    (ne_zero_of_dvd_ne_zero hne hred.2.1) hred.1 hR hr hf
  have hsize : 128*p.natDegree^5 ≤ D^16 := by
    have h₇ : 128 ≤ D^7 := (by decide : 128 ≤ 2^7).trans (Nat.pow_le_pow_left hD _)
    refine (Nat.mul_le_mul h₇ (Nat.pow_le_pow_left hd 5)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  exact (Nat.not_le.mpr hlt) (hpair.trans (Nat.mul_le_mul_right _ hsize))

theorem surface_line (hgeom : SurfaceContact K)
    (hs : 0 < s) (hD : 2 ≤ D) (hm : p.Monic) (hd : 2 ≤ p.natDegree)
    (hd' : p.natDegree ≤ D) (hw : ∀ i, p.coeff i ∈ window K s D)
    (hp : PowerStable p) (ho : Ordered (branch p))
    (hr : NoShortRelation ((D^16)^(10*s+6)) w)
    (hu : ∀ i j, 0 ≤ U i j) (he : U *ᵥ slope (radius w) = w)
    (hcov : ∀ j : ℕ, 1 ≤ j → j ≤ p.natDegree →
          Irreducible ((p.map (chartPull U)).map (powerField K 2 j))) :
    Irreducible (p.map (lineField w)) := by
  have hpos : 0 < D := by omega
  have hB := radius_pos hs (Nat.one_le_iff_ne_zero.mpr (by positivity)) hr
  have hne : spec (slope (radius w)) (branch (p.map (chartPull U))) ≠ 0 := by
    rw [branch_chart hm,spec_chartPull,he]
    apply spec_ne_zero (branch_ne_zero hp.generic)
    intro v hv hn
    obtain ⟨x,hx,hv⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
    have hsize : 2*(2*D*D) ≤ (D^16)^(10*s+6) :=
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 2 ≠ 0) D))
        (Nat.le_self_pow (by decide : 2 ≠ 0) D))).trans
        ((reduced_size hD).trans (Nat.le_self_pow (by omega) _))
    exact hr _ hn fun i => (inBox_radius _ i).trans
      ((width_of_window (branch_window hd' hw) x hx y hy).trans hsize)
  have hord := ho.chart hu
  rw [← branch_chart hm] at hord
  have hdeg := hm.natDegree_map (chartPull U)
  by_contra hbad
  obtain ⟨j,hj,hj',hsplit⟩ := hgeom _ _ hB (hm.map _) (by rwa [hdeg]) hord hne
    (by rwa [hdeg]) (by rwa [lineField_chart,he])
  rw [hdeg] at hj'
  obtain ⟨R,hred,habs⟩ := no_pairing hs hD hd' hw hp hr hj hj'
  dsimp only at hsplit
  rw [branch_power_chart hm U hj,hdeg] at hsplit
  obtain ⟨k,hk⟩ := hred.2.2
  have hdv := _root_.map_dvd (chartPull U) hk
  rw [map_pow] at hdv
  obtain ⟨f,hf,hpair⟩ := hsplit _ (_root_.map_dvd (chartPull U) hred.2.1) ⟨k,hdv⟩
  exact habs f (hf.pullback he) hpair

end Schinzel.Toric
