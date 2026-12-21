module

public import Schinzel.Laurent
public import Schinzel.FactorExistence
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Reduced pullbacks along isogenies

We prove squarefreeness directly in Laurent rings. Splitting the lattice
of exponents into cosets shows that a nonzero divisor modulo a prime
remains a nonzero divisor after the monomial substitution. Euler derivations
then exclude multiplicities in characteristic zero.
-/

noncomputable section
namespace Schinzel
open AddMonoidAlgebra
open scoped Matrix

variable {K : Type*} [Field K] {n : ℕ} {U : Mat n}

private theorem lt_support_of_kill {P Q : Laurent K n} {v : Vec n}
    (hv : v ∈ P.coeff.support) (hz : Q.coeff v = 0)
    (hsub : ∀ w, P.coeff w = 0 → Q.coeff w = 0) :
    Q.coeff.support.card < P.coeff.support.card := by
  apply Finset.card_lt_card
  constructor
  · intro w hw
    exact Finsupp.mem_support_iff.mpr fun h ↦ Finsupp.mem_support_iff.mp hw (hsub w h)
  · exact fun h ↦ Finsupp.mem_support_iff.mp (h hv) hz

private theorem exists_support {P : Laurent K n} (h : P ≠ 0) :
    ∃ v, v ∈ P.coeff.support := by
  by_contra! he
  apply h
  ext i
  simpa using he i

/-- Removing the component in the exponent coset of v strictly decreases support. -/
private theorem erase_coset_lt (hU : U.det ≠ 0) (X : Laurent K n) {v : Vec n}
    (hv : v ∈ X.coeff.support) :
    let H := comapDomain U.vecMulLinear.toAddMonoidHom (exponent_injective hU)
      (X * single (-v) 1)
    (X - pull U H * single v 1).coeff.support.card < X.coeff.support.card := by
  classical
  let f := U.vecMulLinear.toAddMonoidHom
  have hf : Function.Injective f := exponent_injective hU
  let H := comapDomain f hf (X * single (-v) 1)
  have hj : ∀ w, (pull U H * single v 1).coeff w =
      if w + -v ∈ Set.range f then X.coeff w else 0 := by
    intro w
    rw [coeff_mul_single_apply, mul_one]
    change (H.coeff.mapDomain f) (w + -v) = _
    split
    · rename_i h
      obtain ⟨a, ha⟩ := h
      rw [← ha, Finsupp.mapDomain_apply_of_injective hf]
      change (X * single (-v) 1).coeff (f a) = _
      rw [ha, coeff_mul_single_apply, mul_one, neg_neg, neg_add_cancel_right]
    · exact Finsupp.mapDomain_of_notMem_range _ _ ‹_›
  apply lt_support_of_kill hv
  · change (X - pull U H * single v 1).coeff v = _
    rw [coeff_sub, Finsupp.sub_apply, hj, ite_eq_left ⟨0, by simp⟩, sub_self]
  · intro w hw
    change (X - pull U H * single v 1).coeff w = _
    rw [coeff_sub, Finsupp.sub_apply, hj, hw, ite_self, sub_self]

/-- Multiplication by the image of G is injective modulo the image of F,
provided F is prime and does not divide G. -/
theorem pull_regular (hU : U.det ≠ 0) {F G : Laurent K n}
    (hF : Prime F) (hG : ¬ F ∣ G) (X : Laurent K n)
    (hX : pull U F ∣ pull U G * X) : pull U F ∣ X := by
  induction X using (measure (fun Z : Laurent K n ↦ Z.coeff.support.card)).wf.induction with
  | h X ih =>
    by_cases hz : X = 0
    · rw [hz]
      exact dvd_zero _
    obtain ⟨v, hv⟩ := exists_support hz
    let f := U.vecMulLinear.toAddMonoidHom
    have hf : Function.Injective f := exponent_injective hU
    let H := comapDomain f hf (X * single (-v) 1)
    have hmul : pull U F ∣ pull U G * (X * single (-v) 1) := by
      rw [← mul_assoc]
      exact dvd_mul_of_dvd_left hX _
    obtain ⟨Y, hY⟩ := hmul
    have hproj : F ∣ G * H := by
      refine ⟨comapDomain f hf Y, ?_⟩
      change mapDomain f G * (X * single (-v) 1) = mapDomain f F * Y at hY
      rw [← project_mul f hf G, hY, project_mul f hf]
    have hH := (hF.dvd_or_dvd hproj).resolve_left hG
    let B := pull U H * single v 1
    have hB : pull U F ∣ B := dvd_mul_of_dvd_left (map_dvd (pull U) hH) _
    have hsub : pull U F ∣ pull U G * (X - B) := by
      rw [mul_sub]
      exact dvd_sub hX (dvd_mul_of_dvd_right hB _)
    have hrest := ih (X - B) (erase_coset_lt hU X hv) hsub
    simpa only [sub_add_cancel] using dvd_add hrest hB

/-- The Euler derivation with integral weight function ℓ. -/
def euler (ℓ : Vec n →+ ℤ) (P : Laurent K n) : Laurent K n :=
  ofCoeff (Finsupp.onFinset P.coeff.support (fun v ↦ (ℓ v : K) * P.coeff v)
    (fun _ h ↦ Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul h)))

theorem euler_coeff (ℓ : Vec n →+ ℤ) (P : Laurent K n) (v : Vec n) :
    (euler ℓ P).coeff v = (ℓ v : K) * P.coeff v := rfl

theorem euler_add (ℓ : Vec n →+ ℤ) (P Q : Laurent K n) :
    euler ℓ (P + Q) = euler ℓ P + euler ℓ Q := by
  ext v
  simp [euler_coeff, mul_add]

theorem euler_zero (ℓ : Vec n →+ ℤ) : euler ℓ (0 : Laurent K n) = 0 := by
  ext v
  simp [euler_coeff]

theorem euler_single (ℓ : Vec n →+ ℤ) (v : Vec n) (a : K) :
    euler ℓ (single v a) = single v ((ℓ v : K) * a) := by
  ext w
  by_cases hw : v = w
  · subst w
    simp [euler_coeff]
  · simp [euler_coeff, hw]

theorem euler_mul (ℓ : Vec n →+ ℤ) (P Q : Laurent K n) :
    euler ℓ (P * Q) = euler ℓ P * Q + P * euler ℓ Q := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp [euler_zero]
  | add X Y hx hy => rw [add_mul, euler_add, hx, hy, euler_add, add_mul, add_mul]; ac_rfl
  | single v a =>
    induction Q using AddMonoidAlgebra.induction_linear with
    | zero => simp [euler_zero]
    | add X Y hx hy => rw [mul_add, euler_add, hx, hy, euler_add, mul_add, mul_add]; ac_rfl
    | single w b =>
      simp only [single_mul_single, euler_single, map_add, Int.cast_add, ← single_add]
      congr 1
      ring

theorem euler_pull (U : Mat n) (ℓ : Vec n →+ ℤ) (F : Laurent K n) :
    euler ℓ (pull U F) = pull U (euler (ℓ.comp U.vecMulLinear.toAddMonoidHom) F) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp [euler_zero]
  | add X Y hx hy => rw [map_add, euler_add, hx, hy, euler_add, map_add]
  | single v a => rw [pull_single, euler_single, euler_single, pull_single]; rfl

private theorem monomial_unit (v : Vec n) {a : K} (ha : a ≠ 0) :
    IsUnit (single v a) := by
  apply isUnit_iff_dvd_one.mpr
  refine ⟨single (-v) a⁻¹, ?_⟩
  rw [single_mul_single, add_neg_cancel, mul_inv_cancel₀ ha]
  rfl

private theorem euler_stable_dvd {F P : Laurent K n} {L : Vec n →+ ℤ}
    (hF : F ∣ euler L F) (hP : F ∣ P) : F ∣ euler L P := by
  obtain ⟨Q, rfl⟩ := hP
  rw [euler_mul]
  exact dvd_add (dvd_mul_of_dvd_left hF _) (dvd_mul_right ..)

variable [CharZero K]

/-- An ideal stable under the pulled-back Euler derivatives cannot be both
principal, nonzero and proper. Subtracting the weight of a chosen monomial
kills it, strictly decreasing support. -/
private theorem euler_stable_unit (hU : U.det ≠ 0) {F : Laurent K n}
    (hs : ∀ ℓ : Vec n →+ ℤ, F ∣ euler (ℓ.comp U.vecMulLinear.toAddMonoidHom) F)
    (P : Laurent K n) (hP : F ∣ P) (hp : P ≠ 0) : IsUnit F := by
  induction P using (measure (fun Z : Laurent K n ↦ Z.coeff.support.card)).wf.induction with
  | h P ih =>
    obtain ⟨v, hv⟩ := exists_support hp
    have ha := Finsupp.mem_support_iff.mp hv
    by_cases hall : ∀ w ∈ P.coeff.support, w = v
    · have hmono : P = single v (P.coeff v) := by
        ext w
        by_cases hw : w = v
        · subst w
          simp
        · have hw' := mt (hall w) hw
          simpa [Ne.symm hw] using hw'
      exact isUnit_of_dvd_unit hP (hmono.symm ▸ monomial_unit v ha)
    push Not at hall
    obtain ⟨w, hw, hwv⟩ := hall
    let f := U.vecMulLinear.toAddMonoidHom
    have hne : f w ≠ f v := fun heq ↦ hwv (exponent_injective hU heq)
    obtain ⟨i, hi⟩ : ∃ i, f w i ≠ f v i := by
      by_contra! heq
      exact hne (funext heq)
    let ℓ : Vec n →+ ℤ := { toFun := (· i), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    let L := ℓ.comp f
    let Q := euler L P - single 0 (L v : K) * P
    have hQ (t : Vec n) : Q.coeff t = ((L t : K) - (L v : K)) * P.coeff t := by
      simp [Q, euler_coeff, sub_mul]
    have hQ0 : Q ≠ 0 := by
      intro hz
      have hw0 := Finsupp.mem_support_iff.mp hw
      have hw1 : (L w : K) ≠ (L v : K) := Int.cast_injective.ne hi
      have hbad : Q.coeff w ≠ 0 := by rw [hQ]; exact mul_ne_zero (sub_ne_zero.mpr hw1) hw0
      exact hbad (by rw [hz]; rfl)
    have hlt : Q.coeff.support.card < P.coeff.support.card := by
      refine lt_support_of_kill hv ?_ ?_
      · rw [hQ, sub_self, zero_mul]
      · intro t ht
        rw [hQ, ht, mul_zero]
    exact ih Q hlt (dvd_sub (euler_stable_dvd (hs ℓ) hP) (dvd_mul_of_dvd_right hP _)) hQ0

/-- Over a field of characteristic zero, an isogeny pulls an irreducible
Laurent polynomial back to a squarefree Laurent polynomial. -/
theorem squarefree_pull (hU : U.det ≠ 0) {F : Laurent K n} (hF : Irreducible F) :
    Squarefree (pull U F) := by
  let _ := laurent_ufd K n
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Vec n →+ ℤ, ¬F ∣ euler (ℓ.comp U.vecMulLinear.toAddMonoidHom) F := by
    by_contra! hs
    exact hF.not_isUnit (euler_stable_unit hU hs F dvd_rfl hF.ne_zero)
  let G := euler (ℓ.comp U.vecMulLinear.toAddMonoidHom) F
  intro J hJ
  obtain ⟨A, hA⟩ := hJ
  let X := J * A
  have hX : pull U F = J * X := hA.trans (mul_assoc J J A)
  have hX0 : X ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hX
    exact hF.ne_zero (pull_injective hU (hX.trans (map_zero (pull U)).symm))
  have hD : J ∣ pull U G := by
    unfold G
    rw [← euler_pull, hX, euler_mul]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right J A) _) (dvd_mul_right ..)
  have hmul : pull U F ∣ pull U G * X := by
    rw [hX]
    exact mul_dvd_mul hD dvd_rfl
  have hreg := pull_regular hU hF.prime hℓ X hmul
  rw [hX] at hreg
  obtain ⟨W, hW⟩ := hreg
  apply isUnit_iff_dvd_one.mpr
  refine ⟨W, mul_left_cancel₀ hX0 ?_⟩
  rw [mul_one, ← mul_assoc, mul_comm X J]
  exact hW

end Schinzel
