module

public import Schinzel.ToricAJNorm
public import Schinzel.ToricAJDerivative

@[expose] public section

/-!
# Descent of the derivatives of a sheet

In each of two expansions every sheet has derivatives with no denominator
in its own series ring. A common formula for the derivative, cleared by
a power of the discriminant, gives a single norm polynomial over the
original ring. Divisibility tested in the two expansions descends its
coefficients. Scaling back gives a monic equation for the derivative.
-/

namespace Schinzel.Toric
open Polynomial
universe u

variable {R S : Type u} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    {p : R[X]} {φ ψ : R →+* S}

/-- Divide the roots of a monic polynomial by d, given the exact
coefficient divisibilities. -/
theorem unscale_monic {d : R} (hp : p.Monic)
    (h : ∀ j, d ^ (p.natDegree - j) ∣ p.coeff j) :
    ∃ g : R[X], g.Monic ∧ g.natDegree = p.natDegree ∧ g.scaleRoots d = p := by
  choose c hc using h
  let g := ∑ j ∈ Finset.range (p.natDegree + 1), monomial j (c j)
  have hz (j : ℕ) (hj : p.natDegree < j) : c j = 0 := by
    have he := hc j
    rw [Nat.sub_eq_zero_of_le hj.le,pow_zero,one_mul,coeff_eq_zero_of_natDegree_lt hj] at he
    exact he.symm
  have he (j : ℕ) : g.coeff j = c j := by
    by_cases hj : j < p.natDegree + 1
    · simp [g,Finsupp.single_apply,hj]
    · simp [g,Finsupp.single_apply,hj,hz j (by omega)]
  have hl := natDegree_le_iff_coeff_eq_zero.mpr
    (show ∀ j : ℕ, p.natDegree < j → g.coeff j = 0 from
      fun j hj => (he j).trans (hz j hj))
  have ht : g.coeff p.natDegree = 1 := by
    have htop := hc p.natDegree
    rw [Nat.sub_self,pow_zero,one_mul,hp.coeff_natDegree] at htop
    exact (he _).trans htop.symm
  have hd := natDegree_eq_of_le_of_coeff_ne_zero hl (ht.trans_ne one_ne_zero)
  refine ⟨g,monic_of_natDegree_le_of_coeff_eq_one _ hl ht,hd,?_⟩
  ext j
  rw [coeff_scaleRoots,hd,he,hc j,mul_comm]

/-- Divisibility of the coefficients of the norm is tested over both
target rings. Only the first embedding is used to transport roots. -/
theorem ajNorm_unscale (hp : p.Monic) (q : R[X]) (hs : (p.map φ).Splits)
    (ht : (p.map ψ).Splits) {d : R} (m : ℕ)
    (hφ : ∀ y : S, (p.map φ).IsRoot y → φ d ^ m ∣ (q.map φ).eval y)
    (hψ : ∀ y : S, (p.map ψ).IsRoot y → ψ d ^ m ∣ (q.map ψ).eval y)
    (hdes : ∀ (j : ℕ) (x : R), φ d ^ j ∣ φ x → ψ d ^ j ∣ ψ x → d ^ j ∣ x) :
    ∃ g : R[X], g.Monic ∧ g.natDegree = p.natDegree ∧
      g.scaleRoots (d ^ m) = ajNorm p q := by
  have h (j : ℕ) : (d ^ m) ^ ((ajNorm p q).natDegree - j) ∣ (ajNorm p q).coeff j := by
    rw [natDegree_ajNorm hp,← pow_mul]
    apply hdes
    · rw [pow_mul]
      exact ajNorm_dvd_of_dvd hp q hs hφ j
    · rw [pow_mul]
      exact ajNorm_dvd_of_dvd hp q ht hψ j
  obtain ⟨g,hg,hdeg,he⟩ := unscale_monic (ajNorm_monic hp q) h
  exact ⟨g,hg,hdeg.trans (natDegree_ajNorm hp q),he⟩

theorem derivative_integral_of_descent [CharZero R]
    (hp : p.Monic) (hd : 0 < p.natDegree) (hn : p.discr ≠ 0)
    (hi : Function.Injective φ) (hs : (p.map φ).Splits) (ht : (p.map ψ).Splits)
    (D : R → R) (δ ε : S → S)
    (ha : ∀ x y, δ (x+y) = δ x + δ y)
    (hm : ∀ x y, δ (x*y) = δ x*y + x*δ y)
    (hc : ∀ x, δ (φ x) = φ (D x))
    (ha' : ∀ x y, ε (x+y) = ε x + ε y)
    (hm' : ∀ x y, ε (x*y) = ε x*y + x*ε y)
    (hc' : ∀ x, ε (ψ x) = ψ (D x))
    (hdes : ∀ (j : ℕ) (x : R), φ p.discr ^ j ∣ φ x → ψ p.discr ^ j ∣ ψ x → p.discr ^ j ∣ x)
    {y : S} (hy : (p.map φ).IsRoot y) (n : ℕ) :
    ∃ g : R[X], g.Monic ∧ (g.map φ).IsRoot ((δ^[n]) y) := by
  obtain ⟨q,m,hq⟩ := exists_derivative_polynomial hp hd D n
  have hφ := hq S φ δ ha hm hc
  have hψ := hq S ψ ε ha' hm' hc'
  obtain ⟨g,hg,_,he⟩ := ajNorm_unscale hp q hs ht m
    (d := p.discr) (fun z hz => ⟨_,hφ z hz⟩) (fun z hz => ⟨_,hψ z hz⟩) hdes
  refine ⟨g,hg,?_⟩
  have hy' := ajNorm_isRoot hp q hs hy
  rw [← he,IsRoot.def,eval_map,hφ y hy,← map_pow,scaleRoots_eval₂_mul] at hy'
  rw [IsRoot.def,eval_map]
  exact (mul_eq_zero.mp hy').resolve_left
    (pow_ne_zero _ ((map_ne_zero_iff _ hi).mpr (pow_ne_zero _ hn)))

end Schinzel.Toric
