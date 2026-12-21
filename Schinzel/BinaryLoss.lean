module

public import Schinzel.PlaneSections
public import Schinzel.TransferRelations

@[expose] public section

/-!
# Passing from the radius of a direction to the degree of a plane model

The discriminant estimate need only be proved in terms of the original
direction. Its logarithm changes by at most an additive constant in
passing to the plane, and the coefficient heights stay bounded.
-/

namespace Schinzel
open Polynomial Filter Real

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem outside_radius {p : ℕ → Prop} (hn : 2 ≤ n) (hp : ∀ᶠ N in atTop, p N) :
    Outside (fun a : Vec n => p (radius a)) := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 hp
  refine (eventually_generic_iff _).mpr ⟨M+1, fun a ha => hM _ ?_⟩
  exact (Nat.le_succ M).trans (ha.lt_radius hn (Nat.succ_pos _)).le

/-- A lower bound for the discriminant of each irreducible factor of
the nontorsion part. The bound is uniform in the factor. -/
def LineDiscriminants (J : Laurent K n) : Prop :=
  ∀ δ : ℝ, 0 < δ → Outside (fun a => coordGcd a = 1 → StableAlong J a →
    ∀ H : K[X], Irreducible H → H.coeff 0 ≠ 0 → H.toLaurent ∣ core (spec a J) →
      (1 - δ) * (H.natDegree * log (radius a)) ≤ discriminantHeight H)

def planeLossConstant : ℝ := 25550 * 10^12 * 10000

theorem planeLossConstant_pos : 0 < planeLossConstant := by
  unfold planeLossConstant
  positivity

/-- The tolerance is fixed once the ground field is fixed. -/
noncomputable def planeTolerance (K : Type*) [Field K] [NumberField K] : ℝ :=
  1 / (2 * (Module.finrank ℚ K : ℝ) * planeLossConstant)

theorem planeTolerance_pos : 0 < planeTolerance K := by
  have := planeLossConstant_pos
  have hk : 0 < Module.finrank ℚ K := Module.finrank_pos
  unfold planeTolerance
  positivity

theorem section_loss {C : ℕ} (hC : 1 ≤ C) {T : ℝ} (hT : 0 < T) (A : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∃ U : ℝ, 1 ≤ U ∧
      (∀ Q : ℕ, log N ≤ T * log Q → 25550*10^12*U ≤ log Q) ∧
      (Module.finrank ℚ K : ℝ) * A ≤ U ∧
      ∀ (m B : ℕ) (H : K[X]), 0 < m → 0 < B → m*B ≤ C*N →
        (1 - 1 / (2 * (Module.finrank ℚ K : ℝ) * (25550*10^12*T))) *
            (H.natDegree * log N) ≤ discriminantHeight H →
        (Module.finrank ℚ K : ℝ) *
          (H.natDegree * log ((m:ℝ)*B) - discriminantHeight H + 2*H.natDegree*A) ≤
            H.natDegree * U := by
  let r := (Module.finrank ℚ K : ℝ)
  have hr : 0 < r := Nat.cast_pos.mpr Module.finrank_pos
  let W := 25550*10^12*T
  have hk : 0 < W := by unfold W; positivity
  have hU : Tendsto (fun N : ℕ => log N / W) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const hk
  filter_upwards [eventually_gt_atTop 0, hU.eventually (eventually_ge_atTop 1),
    hU.eventually (eventually_ge_atTop (r*A)),
    hU.eventually (eventually_ge_atTop (2*r*(log C + 2*A)))] with N hn h₁ h₂ h₃
  refine ⟨log N / W, h₁, ?_, h₂, ?_⟩
  · intro Q hQ
    apply le_of_mul_le_mul_left _ hT
    have h : T * (25550*10^12*(log N / W)) = log N := by
      unfold W
      field_simp
    rwa [h]
  · intro m B H hm hb hmb hd
    have hc : 0 < (C:ℝ) := Nat.cast_pos.mpr hC
    have hlog := log_le_log (by positivity : 0 < (m:ℝ)*B)
      (by exact_mod_cast hmb : (m:ℝ)*B ≤ (C:ℝ)*N)
    rw [log_mul hc.ne' (by positivity)] at hlog
    have hid : 2*r*(1/(2*r*W)) = 1/W := by
      field_simp
    have h₄ := congrArg (fun x => x * (H.natDegree * log N)) hid
    have hz : 0 ≤ (H.natDegree:ℝ) := by positivity
    change r * _ ≤ _
    change (1 - 1/(2*r*W)) * (H.natDegree * log N) ≤ _ at hd
    simp only [div_eq_mul_inv] at h₃ h₄ hd ⊢
    linarith only [h₄, mul_le_mul_of_nonneg_left hd hr.le, mul_le_mul_of_nonneg_left h₃ hz,
      mul_le_mul_of_nonneg_left hlog (mul_nonneg hr.le hz)]

theorem binary_loss {C : ℕ} (hC : 1 ≤ C) (A : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∃ U : ℝ, 1 ≤ U ∧
      (∀ Q : ℕ, log N ≤ 10000 * log Q → 25550*10^12*U ≤ log Q) ∧
      (Module.finrank ℚ K : ℝ) * A ≤ U ∧
      ∀ (m B : ℕ) (H : K[X]), 0 < m → 0 < B → m*B ≤ C*N →
        (1 - planeTolerance K) * (H.natDegree * log N) ≤ discriminantHeight H →
        (Module.finrank ℚ K : ℝ) *
          (H.natDegree * log ((m:ℝ)*B) - discriminantHeight H + 2*H.natDegree*A) ≤
            H.natDegree * U :=
  section_loss (K := K) hC (T := 10000) (by norm_num) A

end Schinzel
