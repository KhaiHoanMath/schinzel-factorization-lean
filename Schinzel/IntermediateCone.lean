module

public import Schinzel.IntermediateConeGeneric

@[expose] public section

/-!
# A polynomially bounded change of variables preserving an order

Include every short normal that is nonnegative at the given vector.
The coordinate normals, with signs chosen according to the orthant,
make this cone pointed. The construction works even on a wall.
For generic vectors its bounding columns are independent, and the
new coordinates have the required positivity and genericity.
-/

namespace Schinzel
open Matrix Cone
open scoped Matrix

namespace Cone

variable {n D : ℕ}

def chamber (D : ℕ) (c : Vec n) : Finset (Vec n) :=
  (shortNormals n D).filter fun v => 0 ≤ v ⬝ᵥ c

lemma chamber_pointed (hd : 1 ≤ D) (c : Vec n) : Pointed (chamber D c) := by
  intro x h
  funext i
  let e : Vec n := Pi.single i 1
  have hb : inBox D e := by
    intro j
    by_cases hj : j = i
    · simpa [hj,e] using hd
    simp [hj,e]
  have he : e ⬝ᵥ x = 0 := by
    rcases le_total 0 (e ⬝ᵥ c) with hc|hc
    · exact h e (Finset.mem_filter.mpr ⟨mem_shortNormals.mpr hb,hc⟩)
    have he' := h (-e) (Finset.mem_filter.mpr ⟨mem_shortNormals.mpr
      (fun j => by simpa using hb j),by rw [neg_dotProduct,neg_nonneg]; exact hc⟩)
    rwa [neg_dotProduct,neg_eq_zero] at he'
  simpa [e,single_dotProduct] using he

lemma span_chamber {A : ℕ} (hA : Spans n A) (hd : n+2 ≤ D) (c : Vec n) :
    ∃ (V : Mat n) (w : Vec n) (k : ℕ), entryBound (D^A) V ∧
      Columns (chamber D c) V ∧ (∀ i, 0 ≤ w i) ∧ 1 ≤ k ∧ V *ᵥ w = (k:ℤ) • c :=
  hA _ _ _ hd (fun _ h => mem_shortNormals.mp (Finset.mem_filter.mp h).1)
    (chamber_pointed (by omega) c) (fun _ h => (Finset.mem_filter.mp h).2)

end Cone

theorem exists_order_cone (n : ℕ) :
    ∃ E : ℕ, 1 ≤ E ∧ ∀ {D H : ℕ} (S : Finset (Vec n)) (c : Vec n),
      n+2 ≤ D → (∀ v ∈ S, inBox D v) → NoShortRelation (D^E*H) c → 1 ≤ H →
      ∃ (V : Mat n) (w : Vec n) (k : ℕ), V.det ≠ 0 ∧ entryBound (D^E) V ∧ 1 ≤ k ∧
        V *ᵥ w = (k:ℤ) • c ∧ (∀ i, 0 < w i) ∧ NoShortRelation H w ∧
        ∀ v ∈ S, 0 < v ⬝ᵥ c → ∀ i, 0 ≤ (v ᵥ* V) i := by
  obtain ⟨A,ha,hA⟩ := span_cone n
  obtain ⟨R,_,hR⟩ := short_ray n
  let E := A + A*R + ((A+1)*n+1)
  refine ⟨E,by unfold E; omega,?_⟩
  intro D H S c hd hs hc hh
  obtain ⟨V,w,k,hv,hcol,hw,hk,he⟩ := span_chamber hA hd c
  have hd' : 0 < D := by omega
  have hdet := nonsingular hR hd ha hv he hk (hc.weaken
    ((Nat.pow_le_pow_right hd' (show A*R ≤ E by unfold E; omega)).trans
      (Nat.le_mul_of_pos_right _ hh)))
  have hgen := transfer hd hv he hk hdet (hc.weaken
    (Nat.mul_le_mul_right H (Nat.pow_le_pow_right hd' (by unfold E; omega))))
  refine ⟨V,w,k,hdet,hv.weaken (Nat.pow_le_pow_right hd' (by unfold E; omega)),hk,he,
    positive hgen hh hw,hgen,?_⟩
  intro v hvs hvc i
  exact hcol i v (Finset.mem_filter.mpr ⟨mem_shortNormals.mpr (hs v hvs),hvc.le⟩)

end Schinzel
