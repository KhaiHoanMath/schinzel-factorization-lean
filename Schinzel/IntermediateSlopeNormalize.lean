module

public import Schinzel.IntermediateFirstSlope

@[expose] public section

/-!
# Dividing the roots by the first monomial

After the common power substitution, the normalized coefficients are
integral. The coefficient attaining the first slope is a unit and the
penultimate coefficient is still zero.
-/

namespace Schinzel.Toric
open Polynomial

lemma exists_scale_down {R : Type*} [CommRing R] [Nontrivial R]
    {p : R[X]} {a : R} {c : ℕ → R} (hp : p.Monic)
    (hc : ∀ j, p.coeff j = c j * a^(p.natDegree-j)) :
    ∃ q : R[X], q.Monic ∧ q.natDegree = p.natDegree ∧
      (∀ j, q.coeff j = c j) ∧ p = q.scaleRoots a := by
  classical
  let q := ∑ i ∈ Finset.range (p.natDegree+1), monomial i (c i)
  have hz (j : ℕ) (hj : p.natDegree < j) : c j = 0 := by
    have h := hc j
    rwa [Nat.sub_eq_zero_of_le hj.le,pow_zero,mul_one,
      coeff_eq_zero_of_natDegree_lt hj,eq_comm] at h
  have hq (j : ℕ) : q.coeff j = c j := by
    unfold q
    rw [finsetSum_coeff]
    by_cases hj : j ≤ p.natDegree
    · rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega)),coeff_monomial]
      · simp
      · intro i _ hi
        simp [coeff_monomial,Ne.symm hi]
    rw [hz j (by omega)]
    apply Finset.sum_eq_zero
    intro i hi
    have he := Finset.mem_range.mp hi
    simp [coeff_monomial,show j ≠ i by omega]
  have hdeg : q.natDegree ≤ p.natDegree :=
    natDegree_le_iff_coeff_eq_zero.mpr fun j hj => (hq j).trans (hz j hj)
  have htop : q.coeff p.natDegree = 1 := by
    have h := hc p.natDegree
    rw [hp.coeff_natDegree,Nat.sub_self,pow_zero,mul_one] at h
    exact (hq _).trans h.symm
  have he := natDegree_eq_of_le_of_coeff_ne_zero hdeg (htop.trans_ne one_ne_zero)
  refine ⟨q,monic_of_natDegree_le_of_coeff_eq_one _ hdeg htop,he,hq,?_⟩
  ext j
  rw [coeff_scaleRoots,he,hq,hc]

variable {σ L : Type*} [Field L] {p : Polynomial (MvPowerSeries σ L)}

lemma LeastSlope.normalize (h : LeastSlope p) (hp : p.Monic) (hz : p.nextCoeff = 0) :
    ∃ m : ℕ, ∃ hm : m ≠ 0, ∃ q : Polynomial (MvPowerSeries σ L), ∃ a,
      q.Monic ∧ q.natDegree = p.natDegree ∧ q.nextCoeff = 0 ∧
      (∃ i < q.natDegree, IsUnit (q.coeff i)) ∧
      p.map (MvPowerSeries.expand m hm).toRingHom = q.scaleRoots a := by
  obtain ⟨i,hi,n,hn,h⟩ := h
  let m := p.natDegree-i
  have hm : m ≠ 0 := Nat.sub_ne_zero_of_lt hi
  let e := (MvPowerSeries.expand (σ := σ) (R := L) m hm).toRingHom
  let a := (MvPowerSeries.monomial n 1 : MvPowerSeries σ L)
  have ha : a ≠ 0 := by
    intro h0
    have hh : MvPowerSeries.coeff n a = 1 := MvPowerSeries.coeff_monomial_same n _
    rw [h0,map_zero] at hh
    exact zero_ne_one hh
  have h' (j) (k) (hk : MvPowerSeries.coeff k (p.coeff j) ≠ 0) :
      (p.natDegree-j) • n ≤ m • k := by
    by_cases hj : j < p.natDegree
    · exact h j hj k hk
    rw [Nat.sub_eq_zero_of_le (le_of_not_gt hj),zero_smul]
    exact zero_le
  choose c hc hu using fun j => divide_expanded hm (h' j)
  have he (j) : (p.map e).coeff j = c j * a^((p.map e).natDegree-j) := by
    rw [coeff_map,hp.natDegree_map]
    exact hc j
  obtain ⟨q,hq,hd,hc',heq⟩ := exists_scale_down (hp.map e) he
  rw [hp.natDegree_map] at hd
  refine ⟨m,hm,q,a,hq,hd,?_,⟨i,hd.symm ▸ hi,(hc' i).symm ▸ hu i rfl hn⟩,heq⟩
  rw [nextCoeff_of_natDegree_pos (by omega),hd,hc']
  rw [nextCoeff_of_natDegree_pos (by omega)] at hz
  have hh := hc (p.natDegree-1)
  rw [hz,map_zero,eq_comm] at hh
  exact (mul_eq_zero.mp hh).resolve_right (pow_ne_zero _ ha)

end Schinzel.Toric
