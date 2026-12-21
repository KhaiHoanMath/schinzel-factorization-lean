module

public import Schinzel.OnePlace
public import Schinzel.DiscriminantMap

@[expose] public section

/-!
# Local estimates for a descended determinant

At a finite place an extension of the absolute value to a splitting
field suffices for the two-chart estimate. The square of the determinant
and the discriminant quotient both descend to the base field.
-/

noncomputable section
namespace Schinzel
open Polynomial Matrix NumberField Real

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {d : ℕ}

theorem one_place_arch_log {P : K[X]} (M : Matrix (Fin d) (Fin d) L)
    {Δ : K} (hΔ : algebraMap K L Δ = M.det ^ 2)
    (w : InfinitePlace K) (φ : L →+* ℂ) (hext : ∀ x, ‖φ (algebraMap K L x)‖ = w x) :
    log (w Δ / (archSum P w ^ d) ^ 2) = 2 * log (‖φ M.det‖ / archSum P w ^ d) := by
  rw [← hext, hΔ, _root_.map_pow, norm_pow, ← div_pow, log_pow, Nat.cast_ofNat]

theorem one_place_arch [NeZero d] {P : K[X]} (hp : P ≠ 0)
    (M : Matrix (Fin d) (Fin d) L) (hd : M.det ≠ 0)
    {Δ : K} (hΔ : algebraMap K L Δ = M.det ^ 2)
    (w : InfinitePlace K) (φ : L →+* ℂ) (hext : ∀ x, ‖φ (algebraMap K L x)‖ = w x)
    (hb : ∀ i j, ‖φ (M i j)‖ ≤ archSum P w) :
    log (w Δ / (archSum P w ^ d) ^ 2) ≤ d * log d := by
  have hne : (φ.mapMatrix M).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact (map_ne_zero φ).mpr hd
  have hs : ∀ i j, ‖φ.mapMatrix M i j‖ ≤ archSum P w := hb
  have h := infinite_det_log_bound _ (archSum_pos hp w) hs Fintype.card_pos hne
  rw [← RingHom.map_det, Fintype.card_fin] at h
  rw [one_place_arch_log M hΔ w φ hext]
  exact h

variable [NumberField K]

theorem one_place_finite [NeZero d] {P H : K[X]} (hp : P ≠ 0) {a : K} (ha : a ≠ 0)
    (z : Fin d → L) (he : H.map (algebraMap K L) = C (algebraMap K L a) * ∏ i, (X - C (z i)))
    (M : Matrix (Fin d) (Fin d) L) {Δ : K} (hΔ : algebraMap K L Δ = M.det ^ 2)
    (v : FinitePlace K) (t : AbsoluteValue L ℝ) (ht : IsNonarchimedean t)
    (hext : ∀ x, t (algebraMap K L x) = v x)
    (hl : ∀ i, ∃ f : K[X], (∀ k, v (f.coeff k) ≤ gauss v P) ∧
      ∀ j, f.eval₂ (algebraMap K L) (z j) = M i j)
    (hr : ∀ i, ∃ f : K[X], (∀ k, v (f.coeff k) ≤ gauss v P) ∧
      ∀ j, f.eval₂ (algebraMap K L) ((z j)⁻¹) = M i j) :
    v Δ / (gauss v P ^ d) ^ 2 ≤ v H.discr / gauss v H ^ (2 * (H.natDegree - 1)) := by
  obtain ⟨i, hi⟩ := exists_eq_gauss v P
  have hc : algebraMap K L (P.coeff i) ≠ 0 :=
    (_root_.map_ne_zero (algebraMap K L)).mpr (v.val.pos_iff.mp ((gauss_pos v hp).trans_eq hi))
  have aux (u : Fin d → L)
      (hu : ∀ r, ∃ f : K[X], (∀ k, v (f.coeff k) ≤ gauss v P) ∧
        ∀ j, f.eval₂ (algebraMap K L) (u j) = M r j) :
      ∀ r, ∃ g : L[X], (∀ k, t (g.coeff k) ≤ t (algebraMap K L (P.coeff i))) ∧
        ∀ j, g.eval (u j) = M r j := by
    intro r
    obtain ⟨f, hf, hrow⟩ := hu r
    refine ⟨f.map (algebraMap K L), fun k => ?_, fun j => ?_⟩
    · rw [coeff_map, hext, hext, ← hi]
      exact hf k
    · rw [eval_map, hrow]
  have h := chordal_det_bound t ht z M _ hc (aux z hl) (aux (fun j => (z j)⁻¹) hr)
  rw [Fintype.card_fin, div_pow, ← _root_.map_pow, ← hΔ, hext, hext, ← hi,
    chordalProduct_discr t ht z (H.map _) _ ((_root_.map_ne_zero (algebraMap K L)).mpr ha) he,
    discr_ratio_map _ v.val t hext] at h
  exact h

end Schinzel
