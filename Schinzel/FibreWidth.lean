module

public import Schinzel.FibreFunctionField

@[expose] public section

/-!
# Widths of arbitrary Laurent factors

To rule out cancellation at the top weight, break ties by one more
integral linear form. It suffices that the second form separate the
support of one factor.
-/
namespace Schinzel
open AddMonoidAlgebra Matrix
open scoped Matrix
variable {K : Type*} [Field K] {n s : ℕ} {P Q : Laurent K n}

private theorem maximal_term (hp : P ≠ 0) (l m : Vec n →+ ℤ) :
    ∃ x ∈ P.coeff.support, ∀ a ∈ P.coeff.support,
      l a ≤ l x ∧ (l a = l x → m a ≤ m x) := by
  have h := Finsupp.support_nonempty_iff.mpr (coeff_eq_zero.not.mpr hp)
  obtain ⟨z,hz,hm⟩ := Finset.exists_max_image _ l h
  let S := P.coeff.support.filter fun x => l x = l z
  have hn : S.Nonempty := ⟨z,Finset.mem_filter.mpr ⟨hz,rfl⟩⟩
  obtain ⟨x,hx,hx'⟩ := Finset.exists_max_image _ m hn
  obtain ⟨hx₀,he⟩ := Finset.mem_filter.mp hx
  exact ⟨x,hx₀,fun a ha => ⟨(hm a ha).trans_eq he.symm,
    fun ht => hx' a (Finset.mem_filter.mpr ⟨ha,ht.trans he⟩)⟩⟩

theorem support_top_mul (hp : P ≠ 0) (hq : Q ≠ 0) (l : Vec n →+ ℤ) :
    ∃ x ∈ P.coeff.support, ∃ y ∈ Q.coeff.support, x+y ∈ (P*Q).coeff.support ∧
      (∀ a ∈ P.coeff.support, l a ≤ l x) ∧ (∀ b ∈ Q.coeff.support, l b ≤ l y) := by
  obtain ⟨u,hu⟩ := exists_generic (collisionSet P)
  let m := line u
  obtain ⟨x,hx,hmax⟩ := maximal_term hp l m
  obtain ⟨y,hy,hmay⟩ := maximal_term hq l m
  have unique : UniqueAdd P.coeff.support Q.coeff.support x y := by
    intro a b ha hb he
    have he₁ := congrArg l he
    have he₂ := congrArg m he
    rw [map_add,map_add] at he₁ he₂
    obtain ⟨h₁,h₂⟩ := hmax a ha
    obtain ⟨h₃,h₄⟩ := hmay b hb
    have ma := h₂ (by omega)
    have mb := h₄ (by omega)
    have ha' : a = x := support_separated P hu ha hx (show m a = m x by omega)
    subst a
    exact ⟨rfl,add_left_cancel he⟩
  refine ⟨x,hx,y,hy,?_,fun a h => (hmax a h).1,fun b h => (hmay b h).1⟩
  rw [Finsupp.mem_support_iff, coeff_mul_add_of_uniqueAdd unique]
  exact mul_ne_zero (Finsupp.mem_support_iff.mp hx) (Finsupp.mem_support_iff.mp hy)

theorem support_width_of_dvd (hp : P ≠ 0) (hd : Q ∣ P) {l : Vec n →+ ℤ} {B : ℕ}
    (h : ∀ a ∈ P.coeff.support, ∀ b ∈ P.coeff.support, (l a - l b).natAbs ≤ B) :
    ∀ a ∈ Q.coeff.support, ∀ b ∈ Q.coeff.support, (l a - l b).natAbs ≤ B := by
  obtain ⟨R,rfl⟩ := hd
  have hq := left_ne_zero_of_mul hp
  have hr := right_ne_zero_of_mul hp
  obtain ⟨x,hx,y,hy,hu,h₁,h₂⟩ := support_top_mul hq hr l
  obtain ⟨z,hz,t,ht,hv,h₃,h₄⟩ := support_top_mul hq hr (-l)
  have hl := h _ hu _ hv
  rw [map_add,map_add] at hl
  intro a ha b hb
  have hya := h₂ _ ht
  have hxa := h₁ _ ha
  have hxb := h₁ _ hb
  have hza : -l a ≤ -l z := h₃ _ ha
  have hzb : -l b ≤ -l z := h₃ _ hb
  omega

theorem support_radius_of_dvd (hp : P ≠ 0) (hd : Q ∣ P) {B : ℕ}
    (h : ∀ a ∈ P.coeff.support, ∀ b ∈ P.coeff.support, radius (a-b) ≤ B) :
    ∀ a ∈ Q.coeff.support, ∀ b ∈ Q.coeff.support, radius (a-b) ≤ B := by
  intro a ha b hb
  refine Finset.sup_le fun i _ => ?_
  let l : Vec n →+ ℤ := ⟨⟨fun v => v i, rfl⟩,fun _ _ => rfl⟩
  exact support_width_of_dvd hp hd (l := l)
    (fun x hx y hy => (inBox_radius (x-y) i).trans (h x hx y hy)) a ha b hb

def sectionConstant (P : Laurent K n) : ℕ := n * (collisionSet P).sup radius + 1

theorem sectionConstant_pos (P : Laurent K n) : 1 ≤ sectionConstant P := Nat.succ_pos _

theorem chartPull_width (P : Laurent K n) (V : Rect n s)
    (u : Vec s) (hu : u ∈ (chartPull V P).coeff.support)
    (v : Vec s) (hv : v ∈ (chartPull V P).coeff.support)
    (i : Fin s) : (u i - v i).natAbs ≤ sectionConstant P * radius (fun j => V j i) := by
  have pre {x : Vec s} (h : x ∈ (chartPull V P).coeff.support) :
      ∃ y ∈ P.coeff.support, y ᵥ* V = x := by
    change x ∈ (P.coeff.mapDomain V.vecMulLinear.toAddMonoidHom).support at h
    exact Finset.mem_image.mp (Finsupp.mapDomain_support h)
  obtain ⟨a,ha,rfl⟩ := pre hu
  obtain ⟨b,hb,rfl⟩ := pre hv
  let d : Vec n := fun j => V j i
  have hmem : a-b ∈ collisionSet P :=
    Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_image.mpr ⟨b,hb,rfl⟩⟩
  have hbound := dotProduct_bound (inBox_radius (a-b)) (inBox_radius d)
  rw [← Nat.mul_assoc] at hbound
  change (a ⬝ᵥ d - b ⬝ᵥ d).natAbs ≤ _
  rw [← sub_dotProduct]
  exact hbound.trans (Nat.mul_le_mul_right _
    ((Nat.mul_le_mul_left _ (Finset.le_sup (f := radius) hmem)).trans (Nat.le_succ _)))

theorem chartPull_factor_radius {V : Rect n s} {G : Laurent K s} {D : ℕ}
    (hv : entryBound D V) (hD : sectionConstant P ≤ D)
    (h : chartPull V P ≠ 0) (hd : G ∣ chartPull V P) :
    ∀ u ∈ G.coeff.support, ∀ v ∈ G.coeff.support, radius (u-v) ≤ D^2 := by
  apply support_radius_of_dvd h hd
  intro u hu v hv'
  refine Finset.sup_le fun i _ => ?_
  rw [sq]
  exact (chartPull_width P V u hu v hv' i).trans
    (Nat.mul_le_mul hD (Finset.sup_le fun j _ => hv j i))

theorem section_preimage (P : Laurent K n) (c r : Vec n)
    (hp : chartPull (planeColumns c r) P ≠ 0) :
    ∃ G : Polynomial (Polynomial K), Associated (bivariateLaurent G)
        (chartPull (planeColumns c r) P) ∧
      G.coeff 0 ≠ 0 ∧ ¬ Polynomial.C Polynomial.X ∣ G ∧
      G.natDegree ≤ sectionConstant P * radius c ∧
      ∀ j, (G.coeff j).natDegree ≤ sectionConstant P * (radius r + 1) := by
  have h (u) (hu : u ∈ (chartPull (planeColumns c r) P).coeff.support) (v)
      (hv : v ∈ (chartPull (planeColumns c r) P).coeff.support) :
      (u 0 - v 0).natAbs ≤ sectionConstant P * radius c ∧
      (u 1 - v 1).natAbs ≤ sectionConstant P * radius r :=
    ⟨chartPull_width P _ _ hu _ hv 0, chartPull_width P _ _ hu _ hv 1⟩
  obtain ⟨G,he,h0,hx,_,hb,hl⟩ := binary_normalize_bounds hp h
  exact ⟨G,he,h0,hx,hb,fun j => (hl j).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))⟩

end Schinzel
