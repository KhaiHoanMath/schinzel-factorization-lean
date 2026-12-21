module

public import Schinzel.ToricBinary
public import Schinzel.FibreWidth

@[expose] public section

/-!
# Horizontal factors in a plane Laurent ring

The first coordinate represents the fibre. A vertical divisor has
constant first coordinate on its support. Keeping track of these
divisors in the Laurent ring lets us descend through finite covers
before passing to the function field.
-/

namespace Schinzel.Toric

open AddMonoidAlgebra Matrix Polynomial

variable {K : Type*} [Field K] {P Q : Laurent K 2}

def Vertical (P : Laurent K 2) : Prop :=
  ∀ v ∈ P.coeff.support, ∀ w ∈ P.coeff.support, v 0 = w 0

/-- Exactly one horizontal irreducible component, with multiplicity one. -/
def FibrePrime (P : Laurent K 2) : Prop :=
  ¬ Vertical P ∧ ∀ A B, P = A*B → Vertical A ∨ Vertical B

theorem Vertical.mul (hp : Vertical P) (hq : Vertical Q) : Vertical (P*Q) := by
  intro v hv w hw
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset P Q hv)
  obtain ⟨c,hc,d,hd,rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset P Q hw)
  rw [Pi.add_apply,Pi.add_apply,hp _ ha _ hc,hq _ hb _ hd]

theorem Vertical.of_dvd (h : Vertical P) (hp : P ≠ 0) (hd : Q ∣ P) : Vertical Q := by
  let l := Pi.evalAddMonoidHom (fun _ : Fin 2 => ℤ) 0
  have hx : ∀ v ∈ P.coeff.support, ∀ w ∈ P.coeff.support, (l v - l w).natAbs ≤ 0 := by
    intro v hv w hw
    change (v 0-w 0).natAbs ≤ 0
    rw [h _ hv _ hw,sub_self]
    exact le_rfl
  intro v hv w hw
  have h' : (v 0 - w 0).natAbs ≤ 0 := support_width_of_dvd hp hd hx v hv w hw
  omega

theorem vertical_zero : Vertical (0 : Laurent K 2) := by simp [Vertical]

theorem vertical_unit (h : IsUnit P) : Vertical P :=
  (show Vertical (1 : Laurent K 2) by simp [Vertical,support_coeff_one]).of_dvd one_ne_zero h.dvd

theorem exists_horizontal (h : ¬ Vertical P) :
    ∃ A, Irreducible A ∧ ¬ Vertical A ∧ A ∣ P := by
  let _ := laurent_ufd K 2
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (h vertical_zero).elim
  | unit u hu => exact (h (vertical_unit hu)).elim
  | mul a i _ hi ih =>
    by_cases he : Vertical i
    · obtain ⟨A,ha,hn,hd⟩ := ih (fun h' => h (he.mul h'))
      exact ⟨A,ha,hn,hd.trans (dvd_mul_left _ _)⟩
    exact ⟨i,hi,he,dvd_mul_right _ _⟩

private theorem vertical_shift (hp : P ≠ 0) (h : Vertical P) :
    ∃ F : Polynomial (K[X]), Associated (bivariateLaurent F) P ∧ F.coeff 0 ≠ 0 ∧
      F.natDegree = 0 := by
  let D := (collisionSet P).sup radius
  have hb : ∀ v ∈ P.coeff.support, ∀ w ∈ P.coeff.support,
      (v 0 - w 0).natAbs ≤ 0 ∧ (v 1 - w 1).natAbs ≤ D := by
    intro v hv w hw
    have hx : v-w ∈ collisionSet P :=
      Finset.mem_biUnion.mpr ⟨v,hv,Finset.mem_image.mpr ⟨w,hw,rfl⟩⟩
    exact ⟨by simp [h v hv w hw], (inBox_radius (v-w) 1).trans (Finset.le_sup (f := radius) hx)⟩
  obtain ⟨F,he,h0,_,_,hd,_⟩ := binary_normalize_bounds hp hb
  exact ⟨F,he,h0,Nat.eq_zero_of_le_zero hd⟩

theorem Vertical.unit (hp : P ≠ 0) (h : Vertical P) : IsUnit (genericFibre P) := by
  obtain ⟨F,he,h0,hd⟩ := vertical_shift hp h
  apply (he.map genericFibre).isUnit
  rw [genericFibre_eq,eq_C_of_natDegree_eq_zero hd,map_C]
  exact (isUnit_C.mpr (isUnit_iff_ne_zero.mpr
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr h0))).map _

private theorem vertical_constant (p : K[X]) : Vertical (bivariateLaurent (C p)) := by
  have h : ∀ v ∈ (bivariateLaurent (C p)).coeff.support, v 0 = 0 := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add,map_add,AddMonoidAlgebra.coeff_add]
      intro v hv
      exact (Finset.mem_union.mp (Finsupp.support_add hv)).elim (hp v) (hq v)
    | monomial k a =>
      rw [← C_mul_X_pow_eq_monomial]
      have he := bivariateLaurent_monomial (K := K) k 0 a
      simp only [pow_zero,mul_one,Nat.cast_zero] at he
      rw [he]
      intro v hv
      by_cases ha : a = 0
      · simp [ha] at hv
      rw [AddMonoidAlgebra.coeff_single,Finsupp.support_single _ ha,Finset.mem_singleton] at hv
      rw [hv]
      rfl
  exact fun v hv w hw => (h v hv).trans (h w hw).symm

theorem FibrePrime.irreducible (hp : FibrePrime P) : Irreducible (genericFibre P) := by
  obtain ⟨A,hi,hv,B,hB⟩ := exists_horizontal hp.1
  have hb := (hp.2 A B hB).resolve_left hv
  have hp0 : P ≠ 0 := fun e => hp.1 (e ▸ vertical_zero)
  rw [hB] at hp0 ⊢
  rw [map_mul, irreducible_mul_isUnit (hb.unit (right_ne_zero_of_mul hp0))]
  let D := (collisionSet A).sup radius
  have hb : ∀ v ∈ A.coeff.support, ∀ w ∈ A.coeff.support,
      (v 0 - w 0).natAbs ≤ D ∧ (v 1 - w 1).natAbs ≤ D := by
    intro v h w h'
    have hx : v-w ∈ collisionSet A :=
      Finset.mem_biUnion.mpr ⟨v,h,Finset.mem_image.mpr ⟨w,h',rfl⟩⟩
    have hy : radius (v-w) ≤ D := Finset.le_sup (f := radius) hx
    exact ⟨(inBox_radius (v-w) 0).trans hy,(inBox_radius (v-w) 1).trans hy⟩
  obtain ⟨F,he,h0,_⟩ := binary_normalize_bounds hi.ne_zero hb
  have hd : 0 < F.natDegree := by
    by_contra! hz
    have h : Vertical (bivariateLaurent F) := by
      rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hz)]
      exact vertical_constant _
    exact hv (h.of_dvd ((he.symm.irreducible hi).ne_zero) he.symm.dvd)
  exact (he.map genericFibre).irreducible ((genericFibre_irreducible_iff h0).mpr
    (cover_fraction_irreducible (he.symm.irreducible hi) h0 hd))

end Schinzel.Toric
