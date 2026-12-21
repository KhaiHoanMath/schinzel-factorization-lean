module

public import Schinzel.WittHeight

@[expose] public section

/-!
# Numerical data at finite and infinite places

At a finite place we use the signed order of x and the positive part
of the order of x−1. An infinite place is specified by the two moduli
|x|, |x−1|. These data determine the local choices, the modulus of the
congruences at finite primes and the endpoints of the archimedean boxes.

The simultaneous approximation by an element u of the number field
and the arithmetic vanishing theorem remain explicit hypotheses.
-/

namespace Schinzel.Witt
noncomputable section

/-- The row condition in logarithmic coordinates. The input s is
the actual value of −log|u|. Row zero uses U=1 regardless of s. -/
inductive Admits (R L J s : ℝ) : ℝ → Prop where
  | zero (hl : 0 ≤ L) : Admits R L J s 0
  | pos (hs : 0 ≤ s) (hw : 2*R^2*s ≤ L) : Admits R L J s (posCost R s)
  | neg (hs : 0 ≤ s) (hw : -L ≤ 2*R^2*s) : Admits R L J s (negCost R s)
  | near (hs : 0 < s) (hw : 2*s ≤ J) : Admits R L J s (-R*s)

/-- The finite prescription is imposed only at primes occurring in
the congruence modulus. -/
theorem finite_admits {R L σ s : ℝ} {n : ℕ} (hR : 4 ≤ R) (hσ : 0 < σ)
    (hs : 0 < finiteOrder R L σ n → s = (finiteOrder R L σ n : ℝ)*σ) :
    Admits R L (n*σ) s (finiteCost R L σ n) := by
  have hK : 0 < 2 * R^2 * σ := by positivity
  by_cases ht : 0 < finiteOrder R L σ n
  · have hs' : 0 < s := by rw [hs ht]; positivity
    unfold finiteCost
    dsimp only
    rw [← hs ht]
    specialize hs ht
    unfold finiteOrder at hs
    split_ifs at hs ⊢ with h₁ h₂
    · apply Admits.pos hs'.le
      rw [hs]
      have h := (le_div_iff₀ hK).mp (Int.floor_le (L / (2*R^2*σ)))
      linarith only [h]
    · apply Admits.neg hs'.le
      rw [hs]
      have h := (div_le_iff₀ hK).mp (Int.le_ceil (-L / (2*R^2*σ)))
      linarith only [h]
    · apply Admits.near hs'
      rw [hs, Int.cast_natCast]
      have h : 2 * ((n/2 : ℕ) : ℝ) ≤ n := by
        exact_mod_cast (show 2 * (n/2) ≤ n by omega)
      linarith only [mul_le_mul_of_nonneg_right h hσ.le]
  · have hz := le_antisymm (le_of_not_gt ht) (finiteOrder_nonneg hR hσ L n)
    have hl : 0 ≤ L := by
      by_contra! hl
      simp only [finiteOrder, ite_eq_right (not_lt.mpr hl.le), ite_eq_left hl] at hz
      have hh := (div_le_iff₀ hK).mp (Int.le_ceil (-L / (2*R^2*σ)))
      rw [hz, Int.cast_zero, zero_mul] at hh
      linarith
    have hc : finiteCost R L σ n = 0 := by simp [finiteCost, hz, posCost, negCost]
    rw [hc]
    exact Admits.zero hl

theorem arch_admits {R L J s : ℝ} (hR : 4 ≤ R)
    (hslo : archTarget R L J < s) (hshi : s ≤ archTarget R L J + 1) :
    Admits R L J s (archCost R L J s) := by
  have hK : 0 < 2 * R^2 := by positivity
  unfold archTarget at hslo hshi
  unfold archCost
  split_ifs at * with h₁ h₂ h₃
  · exact Admits.near (by linarith) (by linarith)
  · have hlt : 1 < L/(2*R^2) := by rw [lt_div_iff₀ hK]; linarith
    apply Admits.pos (by linarith)
    rw [mul_comm]
    exact (le_div_iff₀ hK).mp (by linarith)
  · exact Admits.neg ((div_pos (neg_pos.mpr h₃) hK).trans hslo).le
      (by rw [mul_comm]; exact (div_lt_iff₀ hK).mp hslo |>.le)
  · exact Admits.zero (by linarith)


/-- At a finite place the rounded order multiplied by σ is at most
|L| + J. In the ceiling case use the integrality of −L/σ. -/
theorem finite_radius_le {R σ : ℝ} (hR : 4 ≤ R) (hσ : 0 < σ) (m : ℤ) (n : ℕ) :
    (finiteOrder R (m*σ) σ n : ℝ)*σ ≤ |(m : ℝ)*σ| + n*σ := by
  have hK : 0 < 2 * R^2 * σ := by positivity
  have hK' : σ ≤ 2 * R^2 * σ := le_mul_of_one_le_left hσ.le (by nlinarith)
  have hn : (0 : ℝ) ≤ n*σ := by positivity
  unfold finiteOrder
  split_ifs with h₁ h₂
  · rw [abs_of_pos h₁]
    have hh := (le_div_iff₀ hK).mp (Int.floor_le (m*σ / (2*R^2*σ)))
    have hn' : 0 ≤ (⌊m*σ / (2*R^2*σ)⌋ : ℝ) :=
      by exact_mod_cast Int.floor_nonneg.mpr (div_pos h₁ hK).le
    linarith only [hh, hn, mul_le_mul_of_nonneg_left hK' hn']
  · rw [abs_of_neg h₂]
    have hm : 0 ≤ -(m : ℝ) := by
      by_contra! hm
      exact (mul_pos (by linarith : (0 : ℝ) < m) hσ).asymm h₂
    have hh : ⌈-(m*σ) / (2*R^2*σ)⌉ ≤ -m := by
      rw [Int.ceil_le, div_le_iff₀ hK, Int.cast_neg]
      linarith only [mul_le_mul_of_nonneg_left hK' hm]
    have hhh := mul_le_mul_of_nonneg_right (Int.cast_le.mpr hh : (_ : ℝ) ≤ ↑(-m)) hσ.le
    rw [Int.cast_neg] at hhh
    linarith only [hn, hhh]
  · rw [Int.cast_natCast]
    have hh : ((n/2 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n 2
    exact (mul_le_mul_of_nonneg_right hh hσ.le).trans (le_add_of_nonneg_left (abs_nonneg _))

theorem archTarget_bounds {R J : ℝ} (hR : 4 ≤ R) (L : ℝ) (hj : 0 ≤ J) :
    0 ≤ archTarget R L J ∧ archTarget R L J ≤ |L| + J := by
  have hK : 0 < 2 * R^2 := by positivity
  have hK' : 1 ≤ 2 * R^2 := by nlinarith
  unfold archTarget
  split_ifs with h₁ h₂ h₃
  · constructor <;> linarith [abs_nonneg L]
  · have hlt : 1 < L/(2*R^2) := by rw [lt_div_iff₀ hK]; linarith
    have hu := div_le_self (hK.trans h₂).le hK'
    constructor <;> linarith [le_abs_self L]
  · exact ⟨(div_pos (neg_pos.mpr h₃) hK).le,
      (div_le_self (neg_nonneg.mpr h₃.le) hK').trans
        ((neg_le_abs L).trans (le_add_of_nonneg_right hj))⟩
  · exact ⟨le_rfl, add_nonneg (abs_nonneg _) hj⟩


/-- The relations imposed on signed orders or moduli are precisely
the local consequences of the triangle inequality needed below. -/
inductive Place where
  | finite (σ : ℝ) (m n : ℤ) (hσ : 0 < σ)
      (hy : min m 0 ≤ n) (hu : m ≠ 0 → n ≤ 0)
  | infinite (X Y : ℝ) (hx : 0 < X) (hy : 0 < Y) (hx' : 1 ≤ X+Y) (hy' : Y ≤ X+1)

namespace Place

def L : Place → ℝ
  | finite σ m _ _ _ _ => m * σ
  | infinite X _ _ _ _ _ => -Real.log X

def M : Place → ℝ
  | finite σ _ n _ _ _ => n * σ
  | infinite _ Y _ _ _ _ => -Real.log Y

def arch : Place → ℝ
  | finite .. => 0
  | infinite .. => 1

def step : Place → ℝ
  | finite σ _ _ _ _ _ => σ
  | infinite .. => 0

def J (v : Place) : ℝ := max v.M 0
def excess (v : Place) : ℝ := max (v.J - v.step) 0
def rad (v : Place) : ℝ := if v.L = 0 then 0 else v.step
def error (v : Place) : ℝ := v.arch + v.rad

def cost (v : Place) (R s : ℝ) : ℝ :=
  match v with
  | finite σ m n _ _ _ => finiteCost R (m*σ) σ n.toNat
  | infinite .. => archCost R v.L v.J s

def target (v : Place) (R : ℝ) : ℝ :=
  match v with
  | finite .. => 0
  | infinite .. => archTarget R v.L v.J

def ideal (v : Place) (R : ℝ) : ℝ :=
  match v with
  | finite σ m n _ _ _ =>
      let a := finiteOrder R (m*σ) σ n.toNat
      if 0 < a then ((a : ℝ)+1)*σ else 0
  | infinite .. => 0

/-- Exact orders in the modulus and one-unit intervals at infinity. -/
def realizes (v : Place) (R s : ℝ) : Prop :=
  match v with
  | finite σ m n _ _ _ =>
      let a := finiteOrder R (m*σ) σ n.toNat
      0 < a → s = (a : ℝ)*σ
  | infinite .. => v.target R < s ∧ s ≤ v.target R + 1

theorem step_nonneg (v : Place) : 0 ≤ v.step := by
  cases v with
  | finite _ _ _ h _ _ => exact h.le
  | infinite _ _ _ _ _ _ => exact le_rfl

theorem rad_nonneg (v : Place) : 0 ≤ v.rad := by
  unfold rad
  split
  · exact le_rfl
  exact v.step_nonneg

theorem error_nonneg (v : Place) : 0 ≤ v.error := by
  exact add_nonneg (by cases v <;> simp [arch]) v.rad_nonneg

theorem excess_le (v : Place) : v.excess ≤ v.J :=
  max_le (sub_le_self _ v.step_nonneg) (le_max_right _ _)

theorem finite_J {σ : ℝ} {m n : ℤ} {hσ : 0 < σ} {hy : min m 0 ≤ n}
    {hu : m ≠ 0 → n ≤ 0} : (finite σ m n hσ hy hu).J = n.toNat * σ := by
  unfold J M
  rcases le_total n 0 with h|h
  · rw [max_eq_right (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) hσ.le),
      Int.toNat_eq_zero.mpr h, Nat.cast_zero, zero_mul]
  · rw [max_eq_left (mul_nonneg (by exact_mod_cast h) hσ.le)]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg h).symm

theorem local_choice {v : Place} {R s : ℝ} (hR : 4 ≤ R) (hs : v.realizes R s) :
    Admits R v.L v.J s (v.cost R s) ∧ Choice R v.L v.excess v.error (v.cost R s) := by
  cases v with
  | finite σ m n hσ hy hu =>
    unfold excess
    rw [finite_J]
    refine ⟨finite_admits hR hσ hs, ?_⟩
    simp only [error, arch, rad, L, zero_add, step, cost]
    apply finite_choice hR hσ
    intro hm
    apply Int.toNat_eq_zero.mpr
    apply hu
    rintro rfl
    simp at hm
  | infinite X Y hx hy hx' hy' =>
    refine ⟨arch_admits hR hs.1 hs.2, ?_⟩
    have hj : (infinite X Y hx hy hx' hy').excess = (infinite X Y hx hy hx' hy').J := by
      simp only [excess, step, sub_zero, max_eq_left (show 0 ≤ (infinite X Y hx hy hx' hy').J
        from le_max_right _ _)]
    rw [hj]
    simp only [error, arch, rad, step, ite_self, add_zero]
    exact arch_choice hR (near_one hx hy hx') hs.1.le hs.2


theorem target_bound (v : Place) {R : ℝ} (hR : 4 ≤ R) :
    0 ≤ v.target R ∧ v.target R ≤ |v.L| + v.J := by
  have hj : 0 ≤ v.J := le_max_right _ _
  cases v with
  | finite _ _ _ _ _ _ => exact ⟨le_rfl, add_nonneg (abs_nonneg _) hj⟩
  | infinite _ _ _ _ _ _ => exact archTarget_bounds hR _ hj

theorem ideal_bound (v : Place) {R : ℝ} (hR : 4 ≤ R) :
    v.ideal R ≤ 2*(|v.L| + v.J) := by
  have hj : 0 ≤ v.J := le_max_right _ _
  cases v with
  | infinite _ _ _ _ _ _ => exact mul_nonneg (by norm_num) (add_nonneg (abs_nonneg _) hj)
  | finite σ m n hσ hy hu =>
    rw [finite_J]
    simp only [ideal, L]
    split
    · rename_i h
      have ht : 1 ≤ (finiteOrder R (m*σ) σ n.toNat : ℝ) := by
        exact_mod_cast (show 1 ≤ finiteOrder R (m*σ) σ n.toNat by omega)
      linarith only [mul_le_mul_of_nonneg_right ht hσ.le, finite_radius_le hR hσ m n.toNat]
    · positivity

/-- The local height of x−1 is bounded by that of x, up to log 2
at infinity. -/
theorem shift_bound (v : Place) : max (-v.M) 0 ≤ max (-v.L) 0 + v.arch * Real.log 2 := by
  cases v with
  | finite σ m n hσ hy hu =>
    simp only [L, M, arch, zero_mul, add_zero]
    apply max_le _ (le_max_right _ _)
    rcases le_total m 0 with h|h
    · rw [min_eq_left h] at hy
      exact (neg_le_neg (mul_le_mul_of_nonneg_right (by exact_mod_cast hy) hσ.le)).trans
        (le_max_left _ _)
    · rw [min_eq_right h] at hy
      exact (neg_nonpos.mpr (mul_nonneg (by exact_mod_cast hy) hσ.le)).trans (le_max_right _ _)
  | infinite X Y hx hy hx' hy' =>
    simp only [M, L, arch, one_mul, neg_neg]
    apply max_le _ (add_nonneg (le_max_right _ _) (Real.log_nonneg (by norm_num)))
    rcases le_total X 1 with h|h
    · exact (Real.log_le_log hy (show Y ≤ 2 by linarith)).trans
        (le_add_of_nonneg_left (le_max_right _ _))
    · have ht := Real.log_le_log hy (show Y ≤ X*2 by linarith)
      rw [Real.log_mul hx.ne' (by norm_num)] at ht
      exact ht.trans (add_le_add_left (le_max_left _ _) _)

end Place


/-- It suffices to retain the places where x or x−1 is not a unit,
together with all infinite places. The weights are normalized local
degrees, whose sum over infinite places is one. -/
structure Places (ι : Type*) [Fintype ι] where
  v : ι → Place
  w : ι → ℝ
  nonneg : ∀ i, 0 ≤ w i
  normalized : mean w (fun i => (v i).arch) = 1
  product : mean w (fun i => (v i).L) = 0
  product_shift : mean w (fun i => (v i).M) = 0

namespace Places

variable {ι : Type*} [Fintype ι] (P : Places ι)

def h : ℝ := mean P.w (fun i => max (-(P.v i).L) 0)
def E : ℝ := mean P.w (fun i => (P.v i).excess)
def ρ : ℝ := mean P.w (fun i => (P.v i).rad)
def T₀ (R : ℝ) : ℝ := mean P.w (fun i => (P.v i).target R)
def A₀ (R : ℝ) : ℝ := mean P.w (fun i => (P.v i).ideal R)

theorem mono {f g : ι → ℝ} (hfg : ∀ i, f i ≤ g i) :
    mean P.w f ≤ mean P.w g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hfg i) (P.nonneg i)

theorem h_nonneg : 0 ≤ P.h :=
  Finset.sum_nonneg fun i _ => mul_nonneg (P.nonneg i) (le_max_right _ _)

theorem ρ_nonneg : 0 ≤ P.ρ :=
  Finset.sum_nonneg fun i _ => mul_nonneg (P.nonneg i) (P.v i).rad_nonneg

theorem error_mean : mean P.w (fun i => (P.v i).error) = 1 + P.ρ := by
  rw [← P.normalized]
  simp only [mean, ρ, Place.error, mul_add, Finset.sum_add_distrib]

theorem abs_mean : mean P.w (fun i => |(P.v i).L|) = 2*P.h := by
  suffices mean P.w (fun i => |(P.v i).L|) =
      mean P.w (fun i => (P.v i).L) + 2*P.h by rw [this, P.product, zero_add]
  simp only [mean, h, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases le_total (P.v i).L 0 with hi|hi
  · rw [abs_of_nonpos hi, max_eq_left (neg_nonneg.mpr hi)]
    ring
  · rw [abs_of_nonneg hi, max_eq_right (neg_nonpos.mpr hi)]
    ring

theorem J_bound : mean P.w (fun i => (P.v i).J) ≤ P.h + Real.log 2 := by
  have he : mean P.w (fun i => (P.v i).J) =
      mean P.w (fun i => (P.v i).M) + mean P.w (fun i => max (-(P.v i).M) 0) := by
    simp only [mean, Place.J, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases le_total (P.v i).M 0 with hi|hi
    · rw [max_eq_right hi, max_eq_left (neg_nonneg.mpr hi)]
      ring
    · rw [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi)]
      ring
  rw [he, P.product_shift, zero_add]
  refine (P.mono fun i => (P.v i).shift_bound).trans ?_
  conv_rhs => rw [← one_mul (Real.log 2), ← P.normalized]
  simp only [mean, h, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc, le_refl]

theorem trivial_bound : P.E ≤ P.h + 1 := by
  have hl : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)).trans
    (by norm_num)
  exact (P.mono fun i => (P.v i).excess_le).trans (P.J_bound.trans (add_le_add_right hl _))

/-- The two parameters entering the lattice approximation lemma. -/
theorem approximation_bounds {R : ℝ} (hr : 4 ≤ R) :
    P.A₀ R ≤ 6*P.h + 2 ∧ P.T₀ R ≤ 3*P.h + 1 := by
  have h0 : mean P.w (fun i => |(P.v i).L| + (P.v i).J) ≤ 3*P.h + 1 := by
    have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    have he : mean P.w (fun i => |(P.v i).L| + (P.v i).J) =
        mean P.w (fun i => |(P.v i).L|) + mean P.w (fun i => (P.v i).J) := by
      simp only [mean, mul_add, Finset.sum_add_distrib]
    linarith only [hl, he, P.abs_mean, P.J_bound]
  refine ⟨(P.mono fun i => (P.v i).ideal_bound hr).trans ?_,
    (P.mono fun i => ((P.v i).target_bound hr).2).trans h0⟩
  have he : mean P.w (fun i => 2*(|(P.v i).L| + (P.v i).J)) =
      2*mean P.w (fun i => |(P.v i).L| + (P.v i).J) := by
    simp only [mean, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  linarith only [he, h0]


/-- Transfer for the first family can be tested on any admissible
choice of multipliers. Here s is the vector of −log|u| at the retained
places. -/
def Vanishing (R : ℕ) (base hu : ℝ) (s : ι → ℝ) : Prop :=
  ∀ cost : ι → ℝ, (∀ i, Admits R (P.v i).L (P.v i).J (s i) (cost i)) →
    Transfer R base P.h hu (-mean P.w cost)

/-- The asymmetric height estimate in terms of two arithmetic inputs.
The type α indexes the candidate auxiliary numbers. The hypotheses
approx and vanish concern the same candidates, with height hu and
local logarithms s. No choices of rows or estimates on their
multipliers are assumed. -/
theorem asymmetric {α : Type*} (hu : α → ℝ) (s : α → ι → ℝ)
    {R A : ℕ} {c ℒ δ : ℝ} (hR : 4 ≤ R) (hA : 3 ≤ A)
    (hc : 0 ≤ c) (hL : 1 ≤ ℒ) (hd : 0 ≤ δ)
    (approx : ∃ u, hu u ≤ c*(ℒ+δ+P.A₀ R+P.T₀ R) ∧
      ∀ i, (P.v i).realizes R (s u i))
    (vanish : ∀ u, P.Vanishing R ((R : ℝ)^A*(ℒ^A+δ)) (hu u) (s u)) :
    P.E ≤ (40+18*c)*(P.h/R + (R : ℝ)^3*P.ρ + (R : ℝ)^A*(ℒ^A+δ)) := by
  obtain ⟨u, hu', hs⟩ := approx
  have hr : (4 : ℝ) ≤ R := by exact_mod_cast hR
  obtain ⟨ha, ht⟩ := P.approximation_bounds hr
  have haux : hu u ≤ (9*c)*(P.h+ℒ+δ) := by
    have hh : ℒ+δ+P.A₀ R+P.T₀ R ≤ 9*(P.h+ℒ+δ) := by linarith
    linarith only [hu', mul_le_mul_of_nonneg_left hh hc]
  let cost (i : ι) := (P.v i).cost R (s u i)
  have hloc (i : ι) := Place.local_choice hr (hs i)
  rw [show (18:ℝ)*c = 2*(9*c) by ring]
  exact asymmetric_height hR hA (by positivity) P.h_nonneg P.ρ_nonneg hL hd
    P.trivial_bound haux P.nonneg (fun i => (P.v i).error_nonneg)
    (fun i => (hloc i).2) P.product rfl rfl P.error_mean
    (vanish u cost (fun i => (hloc i).1))

end Places

end
end Schinzel.Witt
