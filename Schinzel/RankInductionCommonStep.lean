module

public import Schinzel.RankInductionCommonUpper

@[expose] public section

/-!
# Descent for common components in positive codimension

The intermediate basis chosen along a sequence also controls the
saturated basis. We test the latter on a bounded line. Separation
of the two intermediate equations excludes nontorsion zeros on
that line, hence common visible factors on the smaller torus.
-/

namespace Schinzel.CommonDescent
open Matrix Intermediate RankInduction
open scoped Matrix

variable {K : Type*} [Field K] {n s r p H X Y A M T : ℕ} {J G : Laurent K n}

def DataAt (J G : Laurent K n) (A Y : ℕ) : Prop :=
  LowerAt J G A Y ∧ ∀ a, NoShortRelation Y a → spec a J ≠ 0 ∧ spec a G ≠ 0

lemma data_threshold (hj : J ≠ 0) (hg : G ≠ 0) (hl : CommonDegreeLower J G) (A : ℕ) :
    ∃ Y, DataAt J G A Y := by
  have h₀ : Outside (fun a => spec a J ≠ 0) := ⟨collisionSet J,fun _ => spec_ne_zero hj⟩
  have h₁ : Outside (fun a => spec a G ≠ 0) := ⟨collisionSet G,fun _ => spec_ne_zero hg⟩
  obtain ⟨Y,hY⟩ := (eventually_generic_iff _).mp
    ((hl (2*(A+1)) (by omega)).and (h₀.and h₁))
  exact ⟨Y,fun a ha => (hY a ha).1,fun a ha => (hY a ha).2⟩

lemma sizes {U : Rect n r} (f : Frame U s A T M) (hn : n ≤ M) (ht : T ≤ M) :
    entryBound (M^(cost n A)) f.P ∧ entryBound (M^(cost n A)) (f.L*f.P) := by
  have hp := f.large
  have hlow : M^A ≤ M^(cost n A) :=
    Nat.pow_le_pow_right (by omega) (by unfold cost; omega)
  refine ⟨f.sizeP.weaken (f.lower.trans hlow),(f.sizeL.product f.sizeP).weaken ?_⟩
  calc
    _ ≤ M*M*M^A := Nat.mul_le_mul (Nat.mul_le_mul hn ht) f.lower
    _ = M^(2+A) := by rw [pow_add,sq]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by unfold cost; omega)

lemma direction_bound {U : Rect n r} {d : Vec r} (hr : r ≤ M)
    (hu : entryBound (M^(cost n A)) U)
    (hd : radius d ≤ (M^(cost n A))^((p+1)*(n+3))) :
    radius (U *ᵥ d) ≤ M^(direction_cost n A p) := by
  apply (hu.radius_mulVec d).trans
  rw [direction_cost,pow_mul,pow_add _ 2,sq]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (hr.trans (pow_cost n A))) hd

variable [NumberField K]

theorem step (ht : DetectionAt J p H) (hp : 1 ≤ p)
    (hdata : DataAt J G (direction_cost n A p) Y)
    (hi : SeparatedAt J G s X)
    (hr : 2 ≤ r) (hrs : r < s) (hs : s ≤ n)
    {U : Rect n r} {L : Rect r n} {w : Vec r} (hlu : L*U = 1)
    (f : Frame U s A T M)
    (hm : 3 ≤ M) (hn : n ≤ M) (hd : 3^n ≤ M) (hh : H ≤ M)
    (ht₁ : T ≤ M) (hy : n*T*Y ≤ M) (he : loss n s (width J G) T ^ 2 < M)
    (ha : NoShortRelation (max X Y) (U *ᵥ w)) : Separated J G U := by
  let W := f.L*f.P
  let u := f.B₀ *ᵥ w
  have hu : f.P *ᵥ u = U *ᵥ w := by
    unfold u
    rw [mulVec_mulVec,f.original]
  have hv : f.V *ᵥ (W *ᵥ u) = U *ᵥ w := by rw [mulVec_mulVec,f.recovers,hu]
  have hsep := hi f.V f.L (W *ᵥ u) f.left
    (by rw [hv]; exact ha.weaken (le_max_left _ _))
  have hap : NoShortRelation Y (f.P *ᵥ u) := by rw [hu]; exact ha.weaken (le_max_right _ _)
  have hP := section_nonzero (hdata.2 _ hap).1
  have hD := pow_cost (M := M) n A
  have h₂ : 2 ≤ M^(cost n A) := by omega
  have hrn : r ≤ n := by omega
  obtain ⟨hp',hw⟩ := sizes f hn ht₁
  obtain ⟨d,_,hrel,hrad,hstrip⟩ := grid hrn (hm.trans hD) (hd.trans hD)
    (by decide : 0 < 1) (by omega) hp u
  have htest := ht r _ f.P hr hrn h₂ (hh.trans hD) hp' hP d
    (hrel.weaken (Nat.pow_le_pow_right (by omega) (Nat.le_succ p))) hrad hstrip
  have hbudget : s*M^(cost n A)*M ≤ (M^(cost n A))^(p+1) :=
    row_budget hp (hs.trans hn) (by omega)
  obtain ⟨hb,ha'⟩ := transfer_relations f.recovers.symm hw f.sizeV hbudget hy f.long hrel hap
  have hsize := direction_bound (hrn.trans hn) hp' hrad
  obtain ⟨hj,hg⟩ := hdata.2 _ ha'
  have hclean : Clean J G (f.P *ᵥ d) := by
    have hdc : f.V *ᵥ (W *ᵥ d) = f.P *ᵥ d := by rw [mulVec_mulVec,f.recovers]
    rw [← hdc] at ha' hj hg hsize ⊢
    exact clean_of_separated (by omega) (by omega) f.cost f.sizeV f.sizeL f.left hsep hb f.large
      he hsize hdata.1 ha' hj hg
  have hgood := separated_of_test htest hj hclean
  have hBC : f.B₀ * (L*f.P) = 1 := by
    apply mul_eq_one_comm.mp
    rw [Matrix.mul_assoc,f.original,hlu]
  have hall := hgood.mul hBC
  rwa [f.original] at hall

end Schinzel.CommonDescent
