module

public import Schinzel.ToricDiscriminant
public import Schinzel.IntermediateCone

@[expose] public section

/-!
# Ordering the branch divisor by a small monomial substitution

The support of the derivative resultant lies in a quadratic box.
Ordering every difference in that box makes its pullback totally
ordered for the coordinatewise partial order. No irreducibility or
separability is needed for this change of variables.
-/

namespace Schinzel.Toric
open Matrix Polynomial
open scoped Matrix

variable {K : Type*} [Field K] {s D B T : ℕ} {V : Mat s} {c : Vec s} {Δ : Laurent K s}

def Ordered (Δ : Laurent K s) : Prop :=
  ∀ v ∈ Δ.coeff.support, ∀ u ∈ Δ.coeff.support, v ≤ u ∨ u ≤ v

lemma branch_pull (p : Polynomial (Laurent K s)) (hdet : V.det ≠ 0) :
    branch (p.map (pull V)) = pull V (branch p) := by
  unfold branch
  rw [derivative_map,natDegree_map_eq_of_injective (pull_injective hdet),
    natDegree_map_eq_of_injective (pull_injective hdet),resultant_map_map]

private lemma pull_preimage {x : Vec s} (hx : x ∈ (pull V Δ).coeff.support) :
    ∃ v ∈ Δ.coeff.support, v ᵥ* V = x := by
  change x ∈ (Δ.coeff.mapDomain V.vecMulLinear.toAddMonoidHom).support at hx
  exact Finset.mem_image.mp (Finsupp.mapDomain_support hx)

lemma pull_window (hv : entryBound B V) (hd : Δ ∈ window K s D) :
    pull V Δ ∈ window K s (s*B*D) := by
  apply mem_window.mpr
  intro x hx
  obtain ⟨v,hv',rfl⟩ := pull_preimage hx
  exact hv.restrict (mem_window.mp hd v hv')

lemma ordered_of_cone (hd : Δ ∈ window K s D) (ht : D+D ≤ T) (hc : NoShortRelation T c)
    (h : ∀ v ∈ shortNormals s T, 0 < v ⬝ᵥ c → ∀ i, 0 ≤ (v ᵥ* V) i) :
    Ordered (pull V Δ) := by
  have hi {v u : Vec s} (hv : v ∈ Δ.coeff.support) (hu : u ∈ Δ.coeff.support)
      (hle : v ⬝ᵥ c ≤ u ⬝ᵥ c) : v ᵥ* V ≤ u ᵥ* V := by
    by_cases heq : u = v
    · rw [heq]
    have hb : inBox T (u-v) := fun i => (Int.natAbs_sub_le _ _).trans
      ((Nat.add_le_add (mem_window.mp hd u hu i) (mem_window.mp hd v hv i)).trans ht)
    have hp : 0 < (u-v) ⬝ᵥ c := lt_of_le_of_ne
      (by rw [sub_dotProduct]; exact sub_nonneg.mpr hle) (hc _ (sub_ne_zero.mpr heq) hb).symm
    intro i
    have h' := h _ (mem_shortNormals.mpr hb) hp i
    rwa [Matrix.sub_vecMul,Pi.sub_apply,sub_nonneg] at h'
  intro x hx y hy
  obtain ⟨v,hv,rfl⟩ := pull_preimage hx
  obtain ⟨u,hu,rfl⟩ := pull_preimage hy
  exact (le_total (v ⬝ᵥ c) (u ⬝ᵥ c)).imp (hi hv hu) (hi hu hv)

private lemma quadratic_box (hd : 2 ≤ D) :
    2*D*D + 2*D*D ≤ D^(s+4) := by
  have h₂ : 4 ≤ D^2 := by simpa using Nat.pow_le_pow_left hd 2
  calc
    _ = 4 * D^2 := by ring
    _ ≤ D^2 * D^2 := Nat.mul_le_mul_right _ h₂
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)

theorem exists_ordered_branch (s : ℕ) :
    ∃ E : ℕ, 1 ≤ E ∧ ∀ {D H : ℕ} (p : Polynomial (Laurent K s)) (c : Vec s),
      2 ≤ D → p.natDegree ≤ D → (∀ i, p.coeff i ∈ window K s D) →
      NoShortRelation (D^E*H) c → 1 ≤ H →
      ∃ (V : Mat s) (w : Vec s) (k : ℕ), V.det ≠ 0 ∧
        (∀ i, (p.map (pull V)).coeff i ∈ window K s (D^E)) ∧ 1 ≤ k ∧
        V *ᵥ w = (k:ℤ) • c ∧ (∀ i, 0 < w i) ∧ NoShortRelation H w ∧
        Ordered (branch (p.map (pull V))) := by
  obtain ⟨A,ha,hA⟩ := exists_order_cone s
  let E := s+(s+4)*A+1
  refine ⟨E,by unfold E; omega,?_⟩
  intro D H p c hd hp hw hc hh
  let T := D^(s+4)
  have hd' : 0 < D := by omega
  have ht : s+2 ≤ T := le_trans (show s+2 ≤ s+4 by omega) (Nat.lt_pow_self hd).le
  have hgen : NoShortRelation (T^A*H) c := by
    apply hc.weaken
    unfold T
    rw [← pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hd' (by unfold E; omega))
  obtain ⟨V,w,k,hdet,hv,hk,he,hpos,hgen',hcone⟩ := hA (shortNormals s T) c ht
    (fun _ h => mem_shortNormals.mp h) hgen hh
  refine ⟨V,w,k,hdet,?_,hk,he,hpos,hgen',?_⟩
  · intro i
    rw [coeff_map]
    apply window_mono _ (pull_window hv (hw i))
    unfold E T
    rw [pow_succ D (s+(s+4)*A),pow_add D s ((s+4)*A),← pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.lt_pow_self hd).le)
  · rw [branch_pull p hdet]
    exact ordered_of_cone (branch_window hp hw) (quadratic_box hd)
      (hgen.weaken ((Nat.le_self_pow (by omega) T).trans (Nat.le_mul_of_pos_right _ hh))) hcone

end Schinzel.Toric
