module

public import Schinzel.ToricVerticalEnds

@[expose] public section

/-!
# Reversal in the longitudinal coordinate

All reversals here have a prescribed length. This lets us make the
same change of the dependent variable on every transverse coefficient.
-/

noncomputable section
namespace Schinzel.Toric.Infinity
open Polynomial

variable {K L : Type*} [Field K] [Field L]

def adjust {R S : Type*} [CommRing R] [CommRing S]
    (p : R[X]) (f : ℕ → R → S) : S[X] :=
  ∑ j ∈ p.support, monomial j (f j (p.coeff j))

theorem coeff_adjust {R S : Type*} [CommRing R] [CommRing S]
    (p : R[X]) (f : ℕ → R → S) (hf : ∀ j, f j 0 = 0) (j : ℕ) :
    (adjust p f).coeff j = f j (p.coeff j) := by
  by_cases hj : j ∈ p.support
  · simp [adjust,Finsupp.single_apply,hj]
  · have h : p.coeff j = 0 := not_ne_iff.mp (mt mem_support_iff.mpr hj)
    simp [adjust,Finsupp.single_apply,hj,h,hf]

/-- The polynomial v^b D(1/v,t) when all y-degrees are at most b. -/
def rev (D : Polynomial (K[X])) (b : ℕ) : Polynomial (K[X]) :=
  adjust D (fun _ => reflect b)

theorem coeff_rev (D : Polynomial (K[X])) (b j : ℕ) :
    (rev D b).coeff j = reflect b (D.coeff j) :=
  coeff_adjust _ _ (fun _ => reflect_zero) _

@[simp] theorem rev_zero (b : ℕ) : rev (0 : Polynomial (K[X])) b = 0 := by
  ext j
  simp [coeff_rev]

@[simp] theorem rev_one : rev (1 : Polynomial (K[X])) 0 = 1 := by
  ext j
  rw [coeff_rev,coeff_one]
  split
  · rw [← C_1,reflect_C,pow_zero,mul_one]
  · rw [reflect_zero]

theorem localSeries_rev {D : Polynomial (K[X])} {b : ℕ}
    (hd : ∀ j, (D.coeff j).natDegree ≤ b) :
    localSeries (RingHom.id K) (rev D b) = atReciprocal D b := by
  ext n
  rw [localSeries_coeff,cornerBase_coeff,RingHom.id_apply,coeff_rev,coeff_reflect]
  change (D.coeff (n none)).coeff (revAt b (n (some ()))) =
    if n (some ()) ≤ b then (D.coeff (n none)).coeff (b - n (some ())) else 0
  split
  next h => rw [revAt_le h]
  next h =>
    have hx := Nat.lt_of_not_ge h
    rw [revAt_eq_self_of_lt hx]
    exact coeff_eq_zero_of_natDegree_lt ((hd _).trans_lt hx)

private theorem evalVia (φ : K[X] →+* L) (p : K[X]) :
    p.eval₂ (φ.comp C) (φ X) = φ p := by
  have h : eval₂RingHom (φ.comp C) (φ X) = φ := by
    apply Polynomial.ringHom_ext
    · intro c; rw [coe_eval₂RingHom,eval₂_C]; rfl
    · rw [coe_eval₂RingHom,eval₂_X]
  exact DFunLike.congr_fun h p

theorem reflect_at {b : ℕ} {p : K[X]} (hd : p.natDegree ≤ b)
    (φ ψ : K[X] →+* L) (hc : ∀ c : K, ψ (C c) = φ (C c))
    (hx : (ψ X)⁻¹ = φ X) (hn : ψ X ≠ 0) :
    φ (reflect b p) = ψ p * φ X ^ b := by
  let _ := invertibleOfNonzero hn
  have h := eval₂_reflect_mul_pow (ψ.comp C) (ψ X) b p hd
  rw [invOf_eq_inv,hx,evalVia ψ] at h
  have he : ψ.comp C = φ.comp C := RingHom.ext hc
  rw [he,evalVia φ] at h
  rw [← hx,inv_pow]
  exact (eq_mul_inv_iff_mul_eq₀ (pow_ne_zero b hn)).mpr h

theorem rev_map {D : Polynomial (K[X])} {b : ℕ}
    (hd : ∀ j, (D.coeff j).natDegree ≤ b)
    (φ ψ : K[X] →+* L) (hc : ∀ c : K, ψ (C c) = φ (C c))
    (hx : (ψ X)⁻¹ = φ X) (hn : ψ X ≠ 0) :
    (rev D b).map φ = D.map ψ * C (φ X) ^ b := by
  rw [← map_pow]
  ext j
  rw [coeff_map,coeff_rev,coeff_mul_C,coeff_map,reflect_at (hd j) φ ψ hc hx hn]

end Schinzel.Toric.Infinity
