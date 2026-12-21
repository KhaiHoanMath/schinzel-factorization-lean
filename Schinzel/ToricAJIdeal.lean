module

public import Schinzel.IntermediateFirstSlope
public import Schinzel.ToricAJWeierstrass

@[expose] public section

/-!
# The coefficient ideal and the lowest projected exponent

This is the implication from the monomial ideal criterion to
the Newton polyhedron criterion in Parusiński and Rond,
*The Abhyankar–Jung theorem*, Theorem 1.1 and Lemma 3.1.
The index here is the power of the polynomial variable, so the
coefficient indexed by i has weight d-i. The term of weight one
is zero for a centered polynomial.
-/

namespace Schinzel.Toric
open MvPowerSeries

variable {L σ : Type*} [Field L]

/-- The coefficient ideal with the weights cleared by d!. -/
noncomputable def coefficientIdeal (p : Polynomial (MvPowerSeries σ L)) : Ideal (MvPowerSeries σ L) :=
  Ideal.span {f | ∃ i < p.natDegree, f = (p.coeff i)^(p.natDegree.factorial/(p.natDegree-i))}

/-- The monomial ideal assertion restricted to the centered
irreducible Weierstrass case in two variables. -/
def MonomialCoefficientIdeal (L : Type*) [Field L] : Prop :=
  ∀ p : Polynomial (MvPowerSeries (Option Unit) L), p.Monic → Irreducible p →
    3 ≤ p.natDegree → NormalCrossings p.discr → p.nextCoeff = 0 →
    p.map constantCoeff = Polynomial.X ^ p.natDegree →
      ∃ n, coefficientIdeal p = Ideal.span {monomial n 1}

/-- In a local ring, if a set generates a nonzero principal ideal,
some member generates it. -/
private lemma unit_multiple {s : Set (MvPowerSeries σ L)} {a : MvPowerSeries σ L}
    (ha : a ≠ 0) (he : Ideal.span s = Ideal.span {a}) :
    ∃ f ∈ s, ∃ u, IsUnit u ∧ f = a*u := by
  by_contra! h
  have hmem : a ∈ Ideal.span s := by rw [he]; exact Ideal.mem_span_singleton_self _
  have ht (x) (ht : x ∈ Ideal.span s) : ∃ b, constantCoeff b = 0 ∧ x = a*b := by
    induction ht using Submodule.span_induction with
    | mem x hx =>
      have hd : a ∣ x := Ideal.mem_span_singleton.mp (by rw [← he]; exact Ideal.subset_span hx)
      obtain ⟨u,hu⟩ := hd
      exact ⟨u,not_ne_iff.mp fun hn => h x hx u
        (isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hn)) hu,hu⟩
    | zero => exact ⟨0,map_zero _,(mul_zero _).symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨b,hb,hx⟩ := hx
      obtain ⟨c,hc,hy⟩ := hy
      exact ⟨b+c,by rw [map_add,hb,hc,zero_add],by rw [mul_add,← hx,← hy]⟩
    | smul r x _ hx =>
      obtain ⟨b,hb,hx⟩ := hx
      exact ⟨r*b,by rw [map_mul,hb,mul_zero],by rw [smul_eq_mul,hx,mul_left_comm]⟩
  obtain ⟨b,hb,h⟩ := ht a hmem
  have hb' : b = 1 := mul_left_cancel₀ ha (h.symm.trans (mul_one a).symm)
  exact one_ne_zero (by simpa only [hb',map_one] using hb : (1:L) = 0)

private lemma order_compare {f g : MvPowerSeries σ L} {n e : σ →₀ ℕ}
    {a b : ℕ} {u : MvPowerSeries σ L}
    (hf : f = monomial n 1 * u) (he : coeff e g ≠ 0) (hd : f^a ∣ g^b) :
    a • n ≤ b • e := by
  classical
  obtain ⟨r,hr⟩ := hd
  intro s
  let w : σ → ℕ := Pi.single s 1
  have hpow (k : ℕ) :
      weightedOrder w (g^k) ≤ ↑(Finsupp.weight w (k • e)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,weightedOrder_mul,add_nsmul,one_nsmul,map_add,Nat.cast_add]
      exact add_le_add ih (weightedOrder_le w he)
  have h := hpow b
  rw [hr,hf,mul_pow,monomial_pow,one_pow,weightedOrder_mul,weightedOrder_mul,
    weightedOrder_monomial_of_ne_zero w one_ne_zero] at h
  have h' := Nat.cast_le.mp (le_trans le_self_add (le_trans le_self_add h))
  simpa only [w,Finsupp.weight_single_one_apply] using h'

private lemma clear_weights {d i j n e : ℕ} (hi : i < d) (hj : j < d)
    (h : d.factorial/(d-i)*n ≤ d.factorial/(d-j)*e) :
    (d-j)*n ≤ (d-i)*e := by
  have hi' := Nat.mul_div_cancel' (Nat.dvd_factorial (show 0 < d-i by omega) (Nat.sub_le d i))
  have hj' := Nat.mul_div_cancel' (Nat.dvd_factorial (show 0 < d-j by omega) (Nat.sub_le d j))
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos d)
  calc
    d.factorial * ((d-j)*n) = ((d-i)*(d-j))*(d.factorial/(d-i)*n) := by
      rw [show ((d-i)*(d-j))*(d.factorial/(d-i)*n) =
        ((d-i)*(d.factorial/(d-i)))*((d-j)*n) by ring,hi']
    _ ≤ ((d-i)*(d-j))*(d.factorial/(d-j)*e) := Nat.mul_le_mul_left _ h
    _ = d.factorial * ((d-i)*e) := by
      rw [show ((d-i)*(d-j))*(d.factorial/(d-j)*e) =
        ((d-j)*(d.factorial/(d-j)))*((d-i)*e) by ring,hj']

theorem leastSlope_of_monomial_ideal {p : Polynomial (MvPowerSeries σ L)} {n : σ →₀ ℕ}
    (he : coefficientIdeal p = Ideal.span {monomial n 1}) : LeastSlope p := by
  have hn : (monomial n 1 : MvPowerSeries σ L) ≠ 0 := by
    intro h
    have := coeff_monomial_same n (1 : L)
    rw [h,map_zero] at this
    exact zero_ne_one this
  unfold coefficientIdeal at he
  obtain ⟨_,⟨i,hi,rfl⟩,u,hu,hg⟩ := unit_multiple hn he
  have hc : NormalCrossings ((p.coeff i)^(p.natDegree.factorial/(p.natDegree-i))) :=
    ⟨n,u,hu,hg⟩
  have hk : 0 < p.natDegree.factorial/(p.natDegree-i) :=
    Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) (Nat.dvd_factorial (by omega)
      (Nat.sub_le _ _))) (by omega)
  obtain ⟨a,v,hv,ha⟩ := hc.of_dvd (dvd_pow_self _ hk.ne')
  refine ⟨i,hi,a,?_,?_⟩
  · rw [ha,coeff_monomial_mul,ite_eq_left le_rfl,tsub_self,one_mul,
      coeff_zero_eq_constantCoeff_apply]
    exact (hv.map constantCoeff).ne_zero
  intro j hj e hj' s
  have hdiv : monomial n 1 ∣ (p.coeff j)^(p.natDegree.factorial/(p.natDegree-j)) := by
    rw [← Ideal.mem_span_singleton,← he]
    exact Ideal.subset_span ⟨j,hj,rfl⟩
  have hd : (p.coeff i)^(p.natDegree.factorial/(p.natDegree-i)) ∣
      (p.coeff j)^(p.natDegree.factorial/(p.natDegree-j)) := by
    rw [hg]
    exact (associated_mul_unit_left _ _ hu).dvd.trans hdiv
  have hle := order_compare ha hj' hd s
  simp only [Finsupp.smul_apply,smul_eq_mul] at hle ⊢
  exact clear_weights hi hj hle

theorem MonomialCoefficientIdeal.firstSlope [IsAlgClosed L] [CharZero L]
    (h : MonomialCoefficientIdeal L) : FirstSlope L := by
  intro p hp hi hd ho hz
  obtain ⟨_,he⟩ := h p hp hi hd ho hz (centered_closed p hp hi (by omega) hz)
  exact leastSlope_of_monomial_ideal he

end Schinzel.Toric
