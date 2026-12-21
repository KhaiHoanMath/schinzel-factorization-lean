module

public import Schinzel.RankInductionCommonInputs
public import Schinzel.RankInductionConclusion
public import Schinzel.DetectBound

@[expose] public section

/-!
# Common visible components

On a saturated lattice the absence of common visible factors does not
depend on the chosen integral basis. One test direction suffices to
certify this absence if all its common zeros are torsion.
-/

namespace Schinzel.CommonDescent
open Matrix LaurentPolynomial
open scoped Matrix

variable {n r : ℕ} {K : Type*} [Field K] {J G : Laurent K n} {U : Rect n r}

/-- The two sections have no common visible irreducible divisor. -/
def Separated (J G : Laurent K n) (U : Rect n r) : Prop :=
  ∀ Q : Laurent K r, Irreducible Q → Visible Q → Q ∣ chartPull U J → ¬ Q ∣ chartPull U G

def SeparatedAt (J G : Laurent K n) (r H : ℕ) : Prop :=
  ∀ (U : Rect n r) (L : Rect r n) (u : Vec r), L*U = 1 →
    NoShortRelation H (U *ᵥ u) → Separated J G U

/-- No nontorsion common zero in the given direction. -/
def Clean (J G : Laurent K n) (a : Vec n) : Prop :=
  ∀ x : (AlgebraicClosure K)ˣ,
    eval₂ (algebraMap K (AlgebraicClosure K)) x (spec a J) = 0 →
    eval₂ (algebraMap K (AlgebraicClosure K)) x (spec a G) = 0 →
    ∃ k : ℕ, 0 < k ∧ x ^ k = 1

lemma Clean.smul {a : Vec n} (h : Clean J G a) {m : ℕ} (hm : 0 < m) :
    Clean J G ((m : ℤ) • a) := by
  intro x hj hg
  rw [eval₂_scaled_direction,zpow_natCast] at hj hg
  obtain ⟨k,hk,hx⟩ := h (x^m) hj hg
  exact ⟨m*k,Nat.mul_pos hm hk,by rwa [pow_mul]⟩

lemma separated_of_test {d : Vec r} (ht : Detects (chartPull U J) d)
    (hj : spec (U *ᵥ d) J ≠ 0) (h : Clean J G (U *ᵥ d)) : Separated J G U := by
  intro Q hi hv hdj hdg
  apply ht Q hi hdj hv
  have hj' := _root_.map_dvd (spec d) hdj
  have hg' := _root_.map_dvd (spec d) hdg
  rw [spec_chartPull] at hj' hg'
  apply (torsionOnly_iff (ne_zero_of_dvd_ne_zero hj hj')).mpr
  exact fun x hx => h x (eval₂_zero_of_dvd hj' hx) (eval₂_zero_of_dvd hg' hx)

lemma pull_unimodular {B C : Mat r} (hBC : B*C = 1) {Q : Laurent K r}
    (hi : Irreducible Q) : Irreducible (pull B Q) := by
  have hd := congrArg Matrix.det hBC
  rw [det_mul,det_one] at hd
  have hn : B.det*C.det ≠ 0 := by rw [hd]; exact one_ne_zero
  refine ⟨mt (isUnit_pull_iff (left_ne_zero_of_mul hn) Q).mp hi.not_isUnit,?_⟩
  intro P R he
  have h := congrArg (pull C) he
  rw [← pull_mul,hBC,pull_one,map_mul] at h
  exact (hi.isUnit_or_isUnit h).imp (isUnit_pull_iff (right_ne_zero_of_mul hn) P).mp
    (isUnit_pull_iff (right_ne_zero_of_mul hn) R).mp

lemma cancel_pull {B C : Mat r} (hBC : B*C = 1) {Q : Laurent K r}
    (hd : Q ∣ chartPull (U*B) J) : pull C Q ∣ chartPull U J := by
  rw [chartPull_mul] at hd
  have hh := _root_.map_dvd (pull C) hd
  change pull C Q ∣ pull C (pull B (chartPull U J)) at hh
  rwa [← pull_mul,hBC,pull_one] at hh

variable [NumberField K]

theorem Separated.mul (h : Separated J G U) {B C : Mat r} (hBC : B*C = 1) :
    Separated J G (U*B) := by
  intro Q hi hv hdj hdg
  have hir := pull_unimodular (mul_eq_one_comm.mp hBC) hi
  have hd := congrArg Matrix.det hBC
  rw [det_mul,det_one] at hd
  have hn : B.det*C.det ≠ 0 := by rw [hd]; exact one_ne_zero
  have hQ : Visible (pull C Q) :=
    Visible.factor (V := C) (G := pull C Q) hv hi (right_ne_zero_of_mul hn) hir dvd_rfl
  have hdj' : pull C Q ∣ chartPull U J := cancel_pull (U := U) (J := J) hBC hdj
  have hdg' : pull C Q ∣ chartPull U G := cancel_pull (U := U) (J := G) hBC hdg
  exact h (pull C Q) hir hQ hdj' hdg'

theorem separated_top (hj : Irreducible J) (hgj : ¬ J ∣ G) : SeparatedAt J G n 0 := by
  have h : Separated J G (1 : Mat n) := by
    intro Q hi _ hdj hdg
    change Q ∣ pull 1 J at hdj
    change Q ∣ pull 1 G at hdg
    rw [pull_one] at hdj hdg
    exact hgj ((hi.dvd_symm hj hdj).trans hdg)
  intro V L _ hl _
  simpa using h.mul (mul_eq_one_comm.mp hl)

end Schinzel.CommonDescent
