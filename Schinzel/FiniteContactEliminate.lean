module

public import Schinzel.FiniteContactImplicit
public import Mathlib.Algebra.Polynomial.Bivariate

@[expose] public section

/-!
# Elimination on the smooth locus

Over a field of characteristic zero the equations F = F_X = 0,
F_Y ≠ 0 give only finitely many values of Y. A polynomial identity,
rather than just finiteness, is needed for approximate solutions.
We obtain it by pseudo-division. A relation of least positive degree
in X, modulo the critical equations and after inversion of F_Y and
nonzero polynomials in Y, would give another such relation on
differentiation. The argument also handles repeated components of F.
-/

noncomputable section
namespace Schinzel.FiniteContact

open Polynomial Polynomial.Bivariate

variable {K : Type*} [Field K]

theorem dx_mul (F G : Polynomial K[X]) : dx (F*G) = dx F * G + F * dx G := by
  ext i : 2
  simp only [dx_coeff,coeff_mul,coeff_add,derivative_sum,derivative_mul,Finset.sum_add_distrib]

theorem dx_add (F G : Polynomial K[X]) : dx (F+G) = dx F + dx G := by
  ext i : 2
  simp only [dx_coeff,coeff_add,map_add]

theorem dx_C (f : K[X]) : dx (C f) = C f.derivative := by
  ext i : 2
  rw [dx_coeff,coeff_C,coeff_C]
  split <;> simp

theorem dx_monomial (i : ℕ) (f : K[X]) :
    dx (monomial i f) = monomial i f.derivative := by
  ext j : 2
  rw [dx_coeff,coeff_monomial,coeff_monomial]
  simp only [Finsupp.single_apply]
  split <;> simp

theorem swap_dx (F : Polynomial K[X]) : swap (dx F) = (swap F).derivative := by
  induction F using Polynomial.induction_on' with
  | add F G hf hg => rw [dx_add,map_add,hf,hg,map_add,map_add]
  | monomial i f =>
    rw [dx_monomial,swap_monomial,swap_monomial,derivative_mul,derivative_C,mul_zero,
      add_zero,derivative_map]

theorem dx_swap (F : Polynomial K[X]) : dx (swap F) = swap F.derivative := by
  apply swap.injective
  rw [swap_dx,swap_swap_apply,swap_swap_apply]

private theorem pseudo_div {H : Polynomial K[X]} (hH : H ≠ 0) (P : Polynomial K[X]) :
    ∃ (A : K[X]) (Q R : Polynomial K[X]), A ≠ 0 ∧ C A * P = Q * H + R ∧
      (R = 0 ∨ R.natDegree < H.natDegree) := by
  by_cases hp : P = 0 ∨ P.natDegree < H.natDegree
  · exact ⟨1,0,P,one_ne_zero,by simp,hp⟩
  push Not at hp
  let B : Polynomial K[X] := C P.leadingCoeff * X ^ (P.natDegree-H.natDegree)
  have hH' := leadingCoeff_ne_zero.mpr hH
  have hp' := leadingCoeff_ne_zero.mpr hp.1
  have hb : B ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr hp') (pow_ne_zero _ X_ne_zero)
  have hl : C H.leadingCoeff * P ≠ 0 := mul_ne_zero (C_ne_zero.mpr hH') hp.1
  let D := C H.leadingCoeff * P - B * H
  have hdeg : D = 0 ∨ D.natDegree < P.natDegree := by
    by_cases hd : D = 0
    · exact Or.inl hd
    have he : (C H.leadingCoeff * P).degree = (B*H).degree := by
      rw [degree_eq_natDegree hl,degree_eq_natDegree (mul_ne_zero hb hH),
        natDegree_C_mul hH',natDegree_mul hb hH]
      unfold B
      rw [natDegree_C_mul hp',natDegree_X_pow,Nat.sub_add_cancel hp.2]
    have ht : D.degree < (C H.leadingCoeff * P).degree :=
      degree_sub_lt_left he hl (by
        unfold B
        rw [leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_X_pow,
          leadingCoeff_C,leadingCoeff_C,mul_one,mul_comm])
    rw [degree_eq_natDegree hd,degree_eq_natDegree hl,natDegree_C_mul hH'] at ht
    exact Or.inr (by exact_mod_cast ht)
  rcases hdeg with h|h
  · exact ⟨H.leadingCoeff,B,0,hH',by rw [add_zero]; exact sub_eq_zero.mp h,Or.inl rfl⟩
  · obtain ⟨A,Q,R,hA,he,hR⟩ := pseudo_div hH D
    refine ⟨A*H.leadingCoeff,Q+C A*B,R,mul_ne_zero hA hH',?_,hR⟩
    rw [map_mul]
    unfold D at he
    linear_combination he
termination_by P.natDegree

private def Relation (P H : Polynomial K[X]) : Prop :=
  ∃ (D : K[X]) (n : ℕ) (U V : Polynomial K[X]), D ≠ 0 ∧
    C D * dx P ^ n * H = U * P + V * P.derivative

private theorem relation_remainder {P H Q R : Polynomial K[X]} {A : K[X]}
    (h : Relation P H) (he : C A * P = Q * H + R) : Relation P R := by
  obtain ⟨D,n,U,V,hd,he'⟩ := h
  refine ⟨D,n,C D * dx P ^ n * C A - Q*U,-(Q*V),hd,?_⟩
  linear_combination -(C D * dx P ^ n) * he - Q * he'

private theorem relation_derivative {P H Q : Polynomial K[X]} {A : K[X]}
    (h : Relation P H) (ha : A ≠ 0) (he : C A * P = Q * H) :
    Relation P H.derivative := by
  have hx := congrArg derivative he
  rw [derivative_mul,derivative_C,zero_mul,zero_add,derivative_mul] at hx
  have hy := congrArg dx he
  rw [dx_mul,dx_C,dx_mul] at hy
  let L := dx Q * H.derivative - Q.derivative * dx H
  have hcross : C A * dx P * H.derivative =
      L * H - (C A.derivative * H.derivative) * P + (C A * dx H) * P.derivative := by
    unfold L
    linear_combination H.derivative * hy - dx H * hx
  obtain ⟨D,n,U,V,hd,he'⟩ := h
  let M := C D * dx P ^ n
  refine ⟨D*A,n+1,L*U - M*(C A.derivative * H.derivative),L*V + M*(C A * dx H),
    mul_ne_zero hd ha,?_⟩
  rw [map_mul,pow_succ]
  unfold M
  linear_combination (C D * dx P ^ n) * hcross + L * he'

/-- Here X is temporarily the outer variable. -/
private theorem relation_one [CharZero K] (P : Polynomial K[X]) (hp : P ≠ 0) :
    Relation P 1 := by
  classical
  have hex : ∃ m : ℕ, ∃ H : Polynomial K[X], H ≠ 0 ∧ Relation P H ∧ H.natDegree = m :=
    ⟨P.natDegree,P,hp,⟨1,0,1,0,one_ne_zero,by simp⟩,rfl⟩
  obtain ⟨H,hn,hr,he⟩ := Nat.find_spec hex
  have hmin (R : Polynomial K[X]) (hr' : Relation P R) (hl : R.natDegree < H.natDegree) :
      R = 0 := by
    by_contra h
    rw [he] at hl
    exact Nat.find_min hex hl ⟨R,h,hr',rfl⟩
  obtain ⟨A,Q,R,ha,he',hl⟩ := pseudo_div hn P
  have hz := hl.elim id (hmin R (relation_remainder hr he'))
  rw [hz,add_zero] at he'
  have hder := relation_derivative hr ha he'
  have hd : H.natDegree = 0 := by
    by_contra h
    exact h (derivative_eq_zero.mp (hmin _ hder ((natDegree_derivative_le H).trans_lt
      (by omega))))
  rw [eq_C_of_natDegree_eq_zero hd] at hr hn
  obtain ⟨D,n,U,V,hD,hr⟩ := hr
  refine ⟨D*H.coeff 0,n,U,V,mul_ne_zero hD (fun e => hn (by rw [e,map_zero])),?_⟩
  rw [map_mul,← hr]
  ring

/-- An eliminant for the second coordinate of critical points. -/
theorem critical_eliminant [CharZero K] (F : Polynomial K[X]) (hf : F ≠ 0) :
    ∃ (D : K[X]) (n : ℕ) (U V : Polynomial K[X]), D ≠ 0 ∧
      D.map C * F.derivative ^ n = U * F + V * dx F := by
  obtain ⟨D,n,U,V,hd,h⟩ := relation_one (swap F) (map_ne_zero_iff _ swap.injective |>.mpr hf)
  rw [mul_one,dx_swap,← swap_dx] at h
  refine ⟨D,n,swap U,swap V,hd,?_⟩
  simpa only [map_mul,map_add,map_pow,swap_C,swap_swap_apply] using congrArg swap h

end Schinzel.FiniteContact
