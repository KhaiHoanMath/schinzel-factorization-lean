module

public import Schinzel.BoxUpper

@[expose] public section

/-!
# Cutting a curve by one more equation

Suppose that the images of the Laurent windows modulo a prime ideal
have at most linear dimension growth. Multiplication by a nonzero class
of radius `D` embeds a smaller window in the kernel of any further
quotient killing this class. Summing the resulting inequalities over
successive windows bounds the dimension of the final image independently
of the initial radius.
-/

noncomputable section
namespace Schinzel
open Module

variable {K E : Type*} [Field K] [CommRing E] [Algebra K E] {n C D : ℕ}
  (P : Ideal (Laurent K n)) [P.IsPrime] (φ : Laurent K n →ₐ[K] E)

/-- The contribution of one increment in the window radius. -/
theorem curve_cut_step (hle : P ≤ RingHom.ker φ) {H : Laurent K n} (hne : H ∉ P)
    (hz : φ H = 0) (hh : H ∈ window K n D) (B : ℕ) :
    imageDim φ (B + D) + imageDim (Ideal.Quotient.mkₐ K P) B ≤
      imageDim (Ideal.Quotient.mkₐ K P) (B + D) := by
  let π := Ideal.Quotient.mkₐ K P
  let ψ := Ideal.Quotient.liftₐ P φ (fun _ hx => hle hx)
  let U := (window K n B).map π.toLinearMap
  let V := (window K n (B + D)).map π.toLinearMap
  have hn : π H ≠ 0 := fun h => hne (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hm : ∀ x ∈ U, π H * x ∈ V := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y * H, window_mul hy hh, by rw [AlgHom.toLinearMap_apply, map_mul, mul_comm]; rfl⟩
  let f := ψ.toLinearMap.domRestrict V
  let i : U →ₗ[K] V := (LinearMap.mulLeft K (π H)).restrict hm
  let j : U →ₗ[K] LinearMap.ker f := i.codRestrict _ (by
    intro x
    change ψ (π H * ↑x) = 0
    rw [map_mul, show ψ (π H) = 0 from hz, zero_mul])
  have hj : Function.Injective j := by
    intro x y h
    apply Subtype.ext
    apply mul_right_injective₀ hn
    exact congrArg (fun z : LinearMap.ker f => (↑(z.val) : Laurent K n ⧸ P)) h
  have hdim : finrank K (V.map ψ.toLinearMap) + finrank K U ≤ finrank K V := by
    rw [← LinearMap.range_domRestrict]
    exact (Nat.add_le_add_left (LinearMap.finrank_le_finrank_of_injective hj) _).trans_eq
      f.finrank_range_add_finrank_ker
  unfold V at hdim
  rw [← Submodule.map_comp] at hdim
  exact hdim

/-- The product of the growth constant and the radius of the extra
equation bounds the dimension after imposing that equation. -/
theorem curve_cut_sharp (hle : P ≤ RingHom.ker φ)
    (hb : ∀ B : ℕ, imageDim (Ideal.Quotient.mkₐ K P) B ≤ C * (B + 1))
    {H : Laurent K n} (hne : H ∉ P) (hz : φ H = 0) (hh : H ∈ window K n D)
    (B : ℕ) : imageDim φ B ≤ C * D := by
  let d := imageDim (Ideal.Quotient.mkₐ K P)
  have hi (k : ℕ) : imageDim φ B * k + d B ≤ d (B + D * k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hs : imageDim φ (B + D * k + D) + d (B + D * k) ≤ d (B + D * k + D) :=
        curve_cut_step P φ hle hne hz hh _
      have hm := imageDim_mono φ (show B ≤ B + D * k + D by omega)
      rw [Nat.mul_succ, Nat.mul_succ, ← Nat.add_assoc B]
      omega
  by_contra! h
  let k := C * (B + 1) + 1
  have hle' : (C * D + 1) * k ≤ C * D * k + C * (B + 1) := by
    calc
      _ ≤ imageDim φ B * k := Nat.mul_le_mul_right _ h
      _ ≤ d (B + D * k) := (Nat.le_add_right _ _).trans (hi k)
      _ ≤ C * (B + D * k + 1) := hb _
      _ = _ := by ring
  rw [add_mul, one_mul] at hle'
  exact Nat.not_succ_le_self _ (Nat.le_of_add_le_add_left hle')

theorem curve_cut (hle : P ≤ RingHom.ker φ)
    (hb : ∀ B : ℕ, imageDim (Ideal.Quotient.mkₐ K P) B ≤ C * (B + 1))
    {H : Laurent K n} (hne : H ∉ P) (hz : φ H = 0) (hh : H ∈ window K n D)
    (B : ℕ) : imageDim φ B ≤ C * (D + 1) :=
  (curve_cut_sharp P φ hle hb hne hz hh B).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))

end Schinzel
