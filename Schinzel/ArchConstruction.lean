module

public import Schinzel.ArchFiniteMarks

@[expose] public section

/-!
# Construction of the transverse frames

Retain the relation rows whose lengths are at least L. The discarded
rows are annihilated by the short direction. This gives a simultaneous
frame and a finite set of critical points, with both count estimates.
-/

namespace Schinzel.Arch
open Finset Matrix Real
open scoped Classical Matrix

variable {m : ℕ} {F : Laurent ℚ (m+1)} {u : Vec (m+1)}
variable {K E H Z : ℝ} {L : ℕ}

def retained (B : Mat (m+1)) (L : ℕ) : Finset (Fin m) :=
  univ.filter fun i => L ≤ radius (B i.succ)

/-- The exact finite set attached to a normalized reduced basis. -/
def OmissionLocus (F : Laurent ℚ (m+1)) (u : Vec (m+1)) (L : ℕ)
    (V : Finset (Mark (Vec (m+1)))) : Prop :=
  ∃ (B C : Mat (m+1)) (p : Fin (m+1)), B*C = 1 ∧ C.col 0 = u ∧
    (∏ j : Fin m, radius (B j.succ)) ≤ 2^(m*(m-1)/2)*radius u ∧
    (C p 0).natAbs = radius u ∧ (∀ i : Fin m, (C p i.succ).natAbs ≤ radius u) ∧
    Locus F.coeff.support (line u) (coefficients F)
      ((retained B L).image (dualChart B C p)) V

theorem construct_frame (hu : coordGcd u = 1) (hn : 0 < radius u)
    (hgen : Generic (collisionSet F) u)
    (hQ : 0 < log (radius u)) (hL : (log (radius u))^4 ≤ (L:ℝ))
    (he : 0 ≤ E) (hshort : lineSize F * shortLimit m L ≤ exp E)
    (hw : (1 + m * ((m+1:ℕ):ℝ)) * shortLimit m L < exp E)
    (hwidth : ((2^(m*(m-1)/2)*radius u:ℕ):ℝ) ≤ exp H)
    (hindex : lineSize F * ((minorConstant m + radius u:ℕ):ℝ) ≤ exp H)
    (hfreq : lineSize F * minorConstant m ≤ Z)
    (harea : (m:ℝ)*areaConstant F ≤ K) :
    ∃ (V : Finset (Mark (Vec (m+1)))) (e : Vec (m+1)), line e ≠ 0 ∧
      Nonempty (Frame F.coeff.support (line u) (line e) (coefficients F) (radius u) Z H E V) ∧
      OmissionLocus F u L V ∧ (V.card:ℝ)*(log (radius u))^4 ≤ K*radius u ∧
      (∑ R ∈ V, ‖R.chart.ℓ‖) ≤ K*radius u := by
  obtain ⟨B,C,p,h,hc,hb,hp,hs⟩ := normalized_basis hu hn
  subst u
  let I := retained B L
  let U := I.image (dualChart B C p)
  have hi := support_separated F hgen
  have hcoeff (i : Vec (m+1)) (hi : i ∈ F.coeff.support) : coefficients F i ≠ 0 :=
    (map_ne_zero _).mpr (Finsupp.mem_support_iff.mp hi)
  have hr : ∀ q ∈ U, ∃ P : Rectangle F.coeff.support (line (C.col 0)) q,
      (P.area:ℝ) * ‖q.ℓ‖ ≤ areaConstant F * (radius (C.col 0):ℝ) := by
    intro q hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    obtain ⟨P,hP⟩ := dual_area h hb p F i
    refine ⟨P,?_⟩
    simp only [dualChart,Complex.norm_natCast]
    exact_mod_cast hP
  obtain ⟨V,hV⟩ := finite_marks hi hcoeff (U := U) (fun q hq => by
    obtain ⟨P,_⟩ := hr q hq
    exact ⟨P⟩)
  have hl (q : Chart (Vec (m+1))) (hq : q ∈ U) : (log (radius (C.col 0)))^4 ≤ ‖q.ℓ‖ := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    simp only [dualChart,Complex.norm_natCast]
    exact hL.trans (Nat.cast_le.mpr (mem_filter.mp hi).2)
  obtain ⟨hcount,hwidth'⟩ := hV.bounds hi hcoeff hQ hl hr
  have hcard : (U.card:ℝ) ≤ m := by
    exact_mod_cast (card_image_le.trans ((card_le_univ I).trans_eq (Fintype.card_fin m)))
  have hcap : U.card * (areaConstant F * (radius (C.col 0):ℝ)) ≤ K*radius (C.col 0) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans harea) (by positivity)
  obtain ⟨e,he',hle,hI⟩ := short_direction B I L fun i hi =>
    (not_le.mp (fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩))).le
  have hle' : (radius e:ℝ) ≤ shortLimit m L := Nat.cast_le.mpr hle
  obtain ⟨fr,_⟩ := frame_of_dual h hn hb hp hs hI he
    ((mul_le_mul_of_nonneg_left hle' (lineSize_nonneg _)).trans hshort)
    ((mul_le_mul_of_nonneg_left hle' (by positivity)).trans_lt hw) hwidth hindex hfreq
    (V := V) fun i hi R hq hR => (hV R).mpr ⟨mem_image.mpr ⟨i,hi,hq.symm⟩,hR⟩
  exact ⟨V,e,he',⟨fr⟩,⟨B,C,p,h,rfl,hb,hp,hs,hV⟩,hcount.trans hcap,hwidth'.trans hcap⟩

end Schinzel.Arch
