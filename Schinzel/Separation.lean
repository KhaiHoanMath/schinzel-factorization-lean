module

public import Schinzel.SparseRadical
public import Schinzel.BoxDivision
public import Schinzel.TorsionGalois

@[expose] public section

/-!
# Separation of the nontorsion factors of specializations

If the core of a specialization of `J` divides the specialization of `R`,
then each zero of the specialization of `J` lies on the specialization of
either `R` or the torsion detector `G`. By the sparse multiplicity bound,
the specialization of `J` then divides that of a fixed power of `G * R`.
The box estimate rules this out away from finitely many hyperplanes.
-/

namespace Schinzel
open LaurentPolynomial

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {J R : Laurent K n}

/-- A Laurent polynomial that does not contain `J` as a factor cannot
contain even the nontorsion part of its specialization for generic directions. -/
theorem outside_core_not_dvd (hn : 2 ≤ n) (hj : Irreducible J) (hr : FullRank J)
    (hR : ¬ J ∣ R) : Outside (fun a ↦ ¬ core (spec a J) ∣ spec a R) := by
  let _ := laurent_ufd K n
  obtain ⟨G, hg, haux⟩ := exists_torsion_detector hn hj hr
  have hn' : 0 < n := by omega
  have hnd : ¬ J ∣ (G * R) ^ J.coeff.support.card := by
    intro hd
    exact hR ((hj.prime.dvd_or_dvd (hj.prime.dvd_of_dvd_pow hd)).resolve_left hg)
  have hnz : Outside (fun a ↦ spec a J ≠ 0) :=
    ⟨collisionSet J, fun _ ↦ spec_ne_zero hj.ne_zero⟩
  apply (hnz.and (outside_not_dvd hn' hj hr hnd)).mono
  rintro a ⟨hz, h⟩ hd
  apply h
  rw [map_pow, map_mul]
  apply dvd_trans _ (pow_dvd_pow _ (Nat.sub_le _ 1))
  apply spec_sparse_radical hz dvd_rfl
  intro x hx
  rw [map_mul, mul_eq_zero]
  by_cases ht : ∃ k : ℕ, 0 < k ∧ x ^ k = 1
  · exact Or.inl (haux a x hx ht)
  · have hc := ((isCore_core hz).eval₂_eq_zero_iff x).mpr
      ⟨hx, ht⟩
    exact Or.inr (eval₂_zero_of_dvd hd hc)

/-- A generic specialization of a full-rank irreducible in dimension at
least two retains a nonunit nontorsion factor. -/
theorem outside_core_nonunit (hn : 2 ≤ n) (hj : Irreducible J) (hr : FullRank J) :
    Outside (fun a ↦ ¬ IsUnit (core (spec a J))) := by
  have hnd : ¬ J ∣ 1 := mt isUnit_iff_dvd_one.mpr hj.not_isUnit
  exact (outside_core_not_dvd hn hj hr hnd).mono (fun _ h hu ↦ h hu.dvd)

/-- Nonassociated irreducibles have nonassociated specialized cores outside
finitely many hyperplanes. Only the first equation must have full rank. -/
theorem outside_not_associated (hn : 2 ≤ n) (hj : Irreducible J) (hr : FullRank J)
    (hR : Irreducible R) (hna : ¬ Associated J R) :
    Outside (fun a ↦ ¬ Associated (core (spec a J)) (core (spec a R))) := by
  have hnd : ¬ J ∣ R := fun hd ↦ hna
    (dvd_dvd_iff_associated.mp ⟨hd, hj.dvd_symm hR hd⟩)
  apply (outside_core_not_dvd hn hj hr hnd).mono
  intro a h he
  apply h
  apply he.dvd.trans
  by_cases h0 : spec a R = 0
  · rw [h0]
    exact dvd_zero _
  · exact (isCore_core h0).dvd

/-- A common finite exceptional set separates the cores of every pair in
a fixed list of full-rank nonassociated irreducibles. -/
theorem separate_fullRank_list (hn : 2 ≤ n) {l : List (Laurent K n)}
    (hi : ∀ J ∈ l, Irreducible J) (hr : ∀ J ∈ l, FullRank J)
    (hd : l.Pairwise (fun J R ↦ ¬ Associated J R)) :
    Outside (fun a ↦ l.Pairwise (fun J R ↦
      ¬ Associated (core (spec a J)) (core (spec a R)))) := by
  induction l with
  | nil => exact ⟨∅, fun _ _ ↦ .nil⟩
  | cons J l ih =>
    obtain ⟨hj, hi'⟩ := List.forall_mem_cons.mp hi
    obtain ⟨hrj, hr'⟩ := List.forall_mem_cons.mp hr
    obtain ⟨hpair, hd'⟩ := List.pairwise_cons.mp hd
    have h : Outside (fun a ↦ ∀ R ∈ l,
        ¬ Associated (core (spec a J)) (core (spec a R))) :=
      Outside.list fun R hm ↦ outside_not_associated hn hj hrj (hi' R hm) (hpair R hm)
    exact (h.and (ih hi' hr' hd')).mono fun _ H ↦ List.pairwise_cons.mpr H

end Schinzel
