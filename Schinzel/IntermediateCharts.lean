module

public import Schinzel.IntermediateOmission

@[expose] public section

/-!
# Uniform geometric bounds for all omitted relations

We use the same two coordinates for the area, frequency, critical
height and excess estimates. The auxiliary scale is N divided by
the length of the relation which was omitted.
-/

namespace Schinzel.FiniteContact
open Real Matrix Arch Filter
open scoped Matrix

variable {n : ℕ} {F : Laurent ℚ (n+1)} {B C : Mat (n+1)} {a : Vec (n+1)} {R : ℝ}

structure OmissionChart (F : Laurent ℚ (n+1)) (a h v : Vec (n+1)) (R : ℝ) where
  b : Vec (n+1)
  c : Vec (n+1)
  X : ℕ
  Y : ℕ
  D : Critical.Chart F.coeff.support (line a) (line h) X Y
  hp : a = D.u • b + D.v • c
  hq : h = D.w • b + D.z • c
  hb : radius b ≤ X
  hc : radius c ≤ Y
  hpv : line a v = 0
  hqv : line h v = 1
  hB : 1 ≤ X
  hC : 1 ≤ Y
  hM : (radius a:ℝ)/radius v ≤ radius a
  hlog : 2 ≤ log (radius a)
  hpos : 0 < (radius a:ℝ)
  hst : 1+log (25*R) ≤ log (radius a)
  hBC : (X:ℝ)*Y ≤ R*((radius a:ℝ)/radius v)
  hfreq : 2*log (radius a) ≤ R*log (radius a)
  hH : 0 ≤ 2*log (radius a)
  hn : ∀ i ∈ F.coeff.support, ‖(line a i:ℂ)‖ ≤ exp (2*log (radius a))
  hm : ∀ i ∈ F.coeff.support, ‖(line h i:ℂ)‖ ≤ exp (2*log (radius a))

private lemma noncollinear (h : B*C = 1) (i : Fin n) {v : Vec (n+1)} {s t : ℤ}
    (hu : C.col 0 = s • v) (hh : C.col i.succ = t • v) : False := by
  have h₁ := line_col B C i.succ 0
  have h₂ := line_col B C i.succ i.succ
  rw [h,Matrix.one_apply_ne (Fin.succ_ne_zero i),hu] at h₁
  rw [h,Matrix.one_apply_eq,hh] at h₂
  change B i.succ ⬝ᵥ (s • v) = 0 at h₁
  change B i.succ ⬝ᵥ (t • v) = 1 at h₂
  rw [dotProduct_smul,smul_eq_mul] at h₁ h₂
  have hs := (mul_eq_zero.mp h₁).resolve_right (right_ne_zero_of_mul (h₂.trans_ne one_ne_zero))
  rw [hs,zero_smul] at hu
  exact Intermediate.col_ne_zero (Intermediate.split_injective h) _ hu

private def supportFactor (F : Laurent ℚ (n+1)) := (n+1) * F.coeff.support.sup radius + 1

private lemma frame_area {b c : Vec (n+1)} (h : OmissionBasis a B C) (i : Fin n)
    (hr : ((supportFactor F ^ 2 * (2*minorConstant n) : ℕ):ℝ) ≤ R)
    (hs : radius b * radius c * radius (B i.succ) ≤
      2 * (n+1).factorial * 2^(n*(n-1)/2) * radius a) :
    ((supportFactor F * radius b:ℕ):ℝ) * ((supportFactor F * radius c:ℕ):ℝ) ≤
      R*((radius a:ℝ)/radius (B i.succ)) := by
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (Nat.cast_pos.mpr (row_pos h.inv _))).mpr
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _))
  exact_mod_cast (show supportFactor F * radius b * (supportFactor F * radius c) *
    radius (B i.succ) ≤ supportFactor F^2 * (2*minorConstant n) * radius a from by
      unfold minorConstant
      convert Nat.mul_le_mul_left (supportFactor F^2) hs using 1 <;> ring)

private lemma enlarged_chart (F : Laurent ℚ (n+1)) {b c a h : Vec (n+1)}
    {s t k l : ℤ} (hp : a = s • b + t • c) (hq : h = k • b + l • c)
    (hd : s*l-k*t = 1 ∨ s*l-k*t = -1) :
    ∃ D : Critical.Chart F.coeff.support (line a) (line h)
        (supportFactor F * radius b) (supportFactor F * radius c),
      a = D.u • b + D.v • c ∧ h = D.w • b + D.z • c := by
  let D := Critical.Chart.of_basis F a h b c s t k l hp hq
    (by simpa only [mul_comm t k] using hd)
  exact ⟨⟨D.p,D.q,D.u,D.v,D.w,D.z,D.det,D.ha,D.hb,
    fun i hi => (D.hp i hi).trans (Nat.mul_le_mul_right _ (Nat.le_succ _)),
    fun i hi => (D.hq i hi).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩,hp,hq⟩

private lemma frequency (F : Laurent ℚ (n+1)) {N : ℕ} (hn : 1 ≤ N)
    (he : (lineSize F * ((minorConstant n:ℝ)+1))*N ≤ exp (2*log N))
    {x : Vec (n+1)} (hx : radius x ≤ minorConstant n + N) :
    ∀ i ∈ F.coeff.support, ‖(line x i:ℂ)‖ ≤ exp (2*log N) := by
  intro i hi
  rw [exponent_norm]
  refine (exponent_bound x i hi).trans (le_trans ?_ he)
  rw [mul_assoc,add_mul,one_mul]
  apply mul_le_mul_of_nonneg_left _ (lineSize_nonneg _)
  exact_mod_cast hx.trans (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hn) _)

private lemma make_chart (h : OmissionBasis a B C) (i : Fin n)
    (hr : ((supportFactor F ^ 2 * (2*minorConstant n) : ℕ):ℝ) ≤ R)
    (hR : 2 ≤ R) (hn : 1 ≤ radius a) (hl : 2 ≤ log (radius a))
    (hst : 1+log (25*R) ≤ log (radius a))
    (he : (lineSize F * ((minorConstant n:ℝ)+1))*radius a ≤ exp (2*log (radius a))) :
    Nonempty (OmissionChart F a (C.col i.succ) (B i.succ) R) := by
  obtain ⟨b,c,s,t,k,l,hu,hh,hd,hs⟩ := reduced_omission h.inv h.first h.lengths i
  have hb₀ : 0 < radius b := by
    apply Intermediate.radius_pos_of_ne_zero
    intro hz
    rw [hz,smul_zero,zero_add] at hu hh
    exact noncollinear h.inv i (h.first.trans hu) hh
  have hc₀ : 0 < radius c := by
    apply Intermediate.radius_pos_of_ne_zero
    intro hz
    rw [hz,smul_zero,add_zero] at hu hh
    exact noncollinear h.inv i (h.first.trans hu) hh
  obtain ⟨D,hp,hq⟩ := enlarged_chart F hu hh hd
  have ht : 0 < supportFactor F := Nat.succ_pos _
  refine ⟨b,c,_,_,D,hp,hq,Nat.le_mul_of_pos_left _ ht,Nat.le_mul_of_pos_left _ ht,
    ?_,?_,Nat.mul_pos ht hb₀,Nat.mul_pos ht hc₀,?_,hl,Nat.cast_pos.mpr hn,hst,
    frame_area h i hr hs,mul_le_mul_of_nonneg_right hR (by linarith),by linarith,
    frequency F hn he (Nat.le_add_left _ _),frequency F hn he (h.column i)⟩
  · rw [← h.first,line_col,h.inv,Matrix.one_apply_ne (Fin.succ_ne_zero i)]
  · rw [line_col,h.inv,Matrix.one_apply_eq]
  · exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast row_pos h.inv i.succ)

theorem omission_charts (F : Laurent ℚ (n+1)) :
    ∃ R : ℝ, 2 ≤ R ∧ ∀ᶠ N : ℕ in atTop, ∀ {a : Vec (n+1)} {B C : Mat (n+1)},
      OmissionBasis a B C → radius a = N → ∀ i : Fin n,
        Nonempty (OmissionChart F a (C.col i.succ) (B i.succ) R) := by
  let R : ℝ := max 2 ((supportFactor F ^ 2 * (2*minorConstant n) : ℕ):ℝ)
  have hR : 2 ≤ R := le_max_left _ _
  refine ⟨R,hR,?_⟩
  have ht : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,ht.eventually (eventually_ge_atTop 2),
    ht.eventually (eventually_ge_atTop (1+log (25*R))),
    eventually_linear (lineSize F*((minorConstant n:ℝ)+1)) le_rfl] with N hn hl hs he
  rintro a B C h rfl i
  exact make_chart h i (le_max_right _ _) hR hn hl hs he

end Schinzel.FiniteContact
