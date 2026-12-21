module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Polynomial.ScaleRoots

@[expose] public section

/-!
# The norm of a polynomial expression on the sheets

For monic p, the norm of T-q(Z) in the finite free algebra R[Z]/(p)
is a polynomial in T defined over the original coefficient ring. Its
roots after a splitting substitution are the values of q on the sheets,
with multiplicity. A common divisor of these values contributes its
(d-j)-th power to the coefficient of T^j.
-/

noncomputable section
namespace Schinzel.Toric
open Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The resultant with respect to Z, with T in the coefficient ring. -/
def ajNorm (p q : R[X]) : R[X] :=
  (p.map C).resultant (C X - q.map C) p.natDegree q.natDegree

private theorem norm_product [IsDomain R] {p q : R[X]} (hp : p.Monic)
    (hs : p.Splits) {m : ℕ} (hm : q.natDegree ≤ m) :
    (p.map C).resultant (C X - q.map C) p.natDegree m =
      (p.roots.map fun y => X - C (q.eval y)).prod := by
  have hq : (C X - q.map C).natDegree ≤ m :=
    (natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_map_le.trans hm))
  have he := resultant_eq_prod_eval _ _ m hq (hs.map C)
  rw [hp.natDegree_map,(hp.map _).leadingCoeff,one_pow,one_mul,
    hs.roots_map_of_injective C_injective,Multiset.map_map] at he
  simpa only [Function.comp_apply,eval_sub,eval_C,eval_map_apply] using he

variable [IsDomain S] {p : R[X]} {φ : R →+* S}

theorem ajNorm_map (hp : p.Monic) (q : R[X]) (hs : (p.map φ).Splits) :
    (ajNorm p q).map φ =
      ((p.map φ).roots.map fun y => X - C ((q.map φ).eval y)).prod := by
  have he := norm_product (hp.map φ) hs (q := q.map φ) natDegree_map_le
  rw [hp.natDegree_map] at he
  rw [ajNorm,← coe_mapRingHom,← resultant_map_map,Polynomial.map_sub,map_C,
    coe_mapRingHom,map_X,Polynomial.map_map,Polynomial.map_map,mapRingHom_comp_C,
    ← Polynomial.map_map,← Polynomial.map_map]
  exact he

theorem ajNorm_monic [IsDomain R] (hp : p.Monic) (q : R[X]) : (ajNorm p q).Monic := by
  let F := FractionRing R
  let φ := (algebraMap F (AlgebraicClosure F)).comp (algebraMap R F)
  have hi : Function.Injective φ :=
    (algebraMap F (AlgebraicClosure F)).injective.comp (IsFractionRing.injective R F)
  apply monic_of_injective hi
  rw [ajNorm_map hp q (IsAlgClosed.splits _)]
  exact monic_multiset_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem natDegree_ajNorm [IsDomain R] (hp : p.Monic) (q : R[X]) :
    (ajNorm p q).natDegree = p.natDegree := by
  let F := FractionRing R
  let φ := (algebraMap F (AlgebraicClosure F)).comp (algebraMap R F)
  have hs := IsAlgClosed.splits (p.map φ)
  rw [← (ajNorm_monic hp q).natDegree_map φ,ajNorm_map hp q hs]
  rw [← hp.natDegree_map φ,hs.natDegree_eq_card_roots]
  simpa only [Multiset.map_map,Function.comp_apply,Multiset.card_map] using
    natDegree_multiset_prod_X_sub_C_eq_card ((p.map φ).roots.map (q.map φ).eval)

theorem ajNorm_isRoot (hp : p.Monic) (q : R[X]) (hs : (p.map φ).Splits)
    {y : S} (hy : (p.map φ).IsRoot y) :
    ((ajNorm p q).map φ).IsRoot ((q.map φ).eval y) := by
  rw [ajNorm_map hp q hs,← dvd_iff_isRoot]
  exact Multiset.dvd_prod (Multiset.mem_map.mpr
    ⟨y,(mem_roots (hp.map φ).ne_zero).mpr hy,rfl⟩)

private theorem scaled_product (s : Multiset S) (f : S → S) {a : S}
    (h : ∀ y ∈ s, a ∣ f y) :
    ∃ g : S[X], (s.map fun y => X - C (f y)).prod = g.scaleRoots a := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | cons y s ih =>
    obtain ⟨z,hz⟩ := h y (Multiset.mem_cons_self _ _)
    obtain ⟨g,hg⟩ := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    refine ⟨(X - C z) * g,?_⟩
    rw [Multiset.map_cons,Multiset.prod_cons,hg,mul_scaleRoots_of_noZeroDivisors,
      X_sub_C_scaleRoots,hz,mul_comm a z]

/-- The common divisor may belong to the target ring. -/
theorem ajNorm_dvd_of_dvd [IsDomain R] (hp : p.Monic) (q : R[X]) (hs : (p.map φ).Splits)
    {a : S} (h : ∀ y : S, (p.map φ).IsRoot y → a ∣ (q.map φ).eval y) (j : ℕ) :
    a ^ (p.natDegree - j) ∣ φ ((ajNorm p q).coeff j) := by
  obtain ⟨g,hg⟩ := scaled_product (p.map φ).roots (q.map φ).eval
    (a := a) (fun y hy => h y ((mem_roots (hp.map φ).ne_zero).mp hy))
  have he := (ajNorm_map hp q hs).trans hg
  have hd : g.natDegree = p.natDegree := by
    rw [← natDegree_scaleRoots g a,← he,(ajNorm_monic hp q).natDegree_map,natDegree_ajNorm hp]
  rw [← coeff_map φ,he,coeff_scaleRoots,hd]
  exact dvd_mul_left _ _

theorem ajNorm_dvd [IsDomain R] (hp : p.Monic) (q : R[X]) (hs : (p.map φ).Splits)
    {b : R} (h : ∀ y : S, (p.map φ).IsRoot y → φ b ∣ (q.map φ).eval y) (j : ℕ) :
    φ b ^ (p.natDegree - j) ∣ φ ((ajNorm p q).coeff j) :=
  ajNorm_dvd_of_dvd hp q hs h j

end Schinzel.Toric
