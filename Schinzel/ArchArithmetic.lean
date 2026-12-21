module

public import Schinzel.ArchConclusion
public import Schinzel.ArchCatalogue
public import Schinzel.ArchRectCount

@[expose] public section

/-!
# The archimedean bound in terms of rectangles and absolute heights

This form of the theorem has no hypothesis on complex logarithmic
derivatives, local critical values, zero counts, or sums over roots.
The input consists of transverse frames, area estimates for coordinate
rectangles, and a sum of heights and contacts over number fields.
-/

namespace Schinzel.Arch
open Real Finset

variable {m : ℕ} {F : Laurent ℚ m} {a b : Vec m} {V : Finset (Mark (Vec m))}
variable {C K D : ℝ}

structure ArithmeticBounds (F : Laurent ℚ m) (a b : Vec m) (C K : ℝ)
    (V : Finset (Mark (Vec m)))
    (fr : Frame F.coeff.support (line a) (line b) (coefficients F) (radius a)
      C (K*log (radius a)) (K*log (log (radius a))) V) where
  cap : Chart (Vec m) → ℝ
  valid : ∀ R ∈ V, R.chart ∈ fr.charts ∧
    R.Critical F.coeff.support (line a) (coefficients F)
  rectangle : ∀ q ∈ fr.charts, ∃ P : Rectangle F.coeff.support (line a) q,
    (P.area:ℝ) ≤ cap q
  area : (∑ q ∈ fr.charts, cap q) * (log (radius a))^4 ≤ K*radius a
  weighted : (∑ q ∈ fr.charts, cap q * ‖q.ℓ‖) ≤ K*radius a
  orbits : Catalogue F.coeff.support (line a) (coefficients F) V
  heights : orbits.total (K*log (radius a)) * (log (radius a))^3 ≤ K*radius a

theorem ArithmeticBounds.critical
    {fr : Frame F.coeff.support (line a) (line b) (coefficients F) (radius a)
      C (K*log (radius a)) (K*log (log (radius a))) V}
    (h : ArithmeticBounds F a b C K V fr)
    (ha : Generic (collisionSet F) a) (hK : 0 ≤ K) : CriticalBounds F a V K := by
  have hi := support_separated F ha
  have hc (i : Vec m) (hi : i ∈ F.coeff.support) : coefficients F i ≠ 0 :=
    (map_ne_zero _).mpr (Finsupp.mem_support_iff.mp hi)
  have hlog : 0 ≤ log (radius a) := by
    rcases Nat.eq_zero_or_pos (radius a) with he|he
    · simp [he]
    · exact log_nonneg (by exact_mod_cast he)
  have hsum := count_weighted hi hc h.valid h.rectangle (fun _ => 1) (fun _ _ => zero_le_one)
  simp only [mul_one,sum_const,nsmul_eq_mul] at hsum
  exact ⟨(mul_le_mul_of_nonneg_right hsum (by positivity)).trans h.area,
    (count_weighted hi hc h.valid h.rectangle (fun q => ‖q.ℓ‖)
      (fun _ _ => norm_nonneg _)).trans h.weighted,
    (mul_le_mul_of_nonneg_right (h.orbits.bound (mul_nonneg hK hlog))
      (by positivity)).trans h.heights⟩

def ArithmeticFrames (F : Laurent ℚ m) : Prop :=
  ∃ C K : ℝ, lineSize F ≤ C ∧ 2 ≤ K ∧ Outside (fun a => coordGcd a = 1 →
    ∃ (V : Finset (Mark (Vec m))) (b : Vec m), line b ≠ 0 ∧
      ∃ fr : Frame F.coeff.support (line a) (line b) (coefficients F) (radius a)
        C (K*log (radius a)) (K*log (log (radius a))) V,
      Nonempty (ArithmeticBounds F a b C K V fr))

theorem ArithmeticFrames.uniform (h : ArithmeticFrames F) : UniformFrames F := by
  obtain ⟨C,K,hC,hK,h⟩ := h
  have hsep : Outside (fun a => Generic (collisionSet F) a) :=
    ⟨collisionSet F,fun _ h => h⟩
  refine ⟨C,K,hC,hK,(h.and hsep).mono ?_⟩
  rintro a ⟨ha,hgen⟩ hcop
  obtain ⟨V,b,hb,fr,⟨h⟩⟩ := ha hcop
  exact ⟨V,b,hb,⟨fr⟩,h.critical hgen (by linarith)⟩

theorem ArithmeticFrames.archimedeanLoss (h : ArithmeticFrames F) (hm : 2 ≤ m)
    (hf : F ≠ 0) (hfull : FullRank F) (hD : 0 ≤ D) : ArchimedeanLoss F D :=
  h.uniform.archimedeanLoss hm hf hfull hD

end Schinzel.Arch
