module

public import Schinzel.ToricSurfaceMap

@[expose] public section

/-!
# The contact divisor over the coefficient field

For induction the coefficient field may be a rational function field.
The divisor of contacts is allowed to contain closed points of higher
degree. Its degree counts every geometric root with its multiplicity.
-/

namespace Schinzel.Toric
open Polynomial Matrix

def SurfaceContact (K : Type*) [Field K] : Prop :=
  ∀ (q : Polynomial (Laurent K 2)) (B : ℕ), 0 < B → q.Monic → 2 ≤ q.natDegree →
    Ordered (branch q) → spec (slope B) (branch q) ≠ 0 →
    (∀ j : ℕ, 1 ≤ j → j ≤ q.natDegree → Irreducible (q.map (powerField K 2 j))) →
    ¬ Irreducible (q.map (lineField (slope B))) →
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ q.natDegree ∧
      let Δ := branch (q.map (pull (scale 2 j)))
      ∀ A : Laurent K 2, A ∣ Δ → (∃ k : ℕ, Δ ∣ A^k) →
        ∃ f : K[X], ContactFactor Δ A (slope B) f ∧ B ≤ 128*q.natDegree^5 * f.natDegree

variable {K : Type*} [Field K] {s : ℕ}

theorem SurfaceIntersections.closed (h : SurfaceIntersections K) : SurfaceContact K := by
  intro q B hB hm hd ho hn hp hs
  obtain ⟨j,hj,hj',hh⟩ := h q B hB hm hd ho hn hp hs
  refine ⟨j,hj,hj',?_⟩
  intro Δ A hA hΔ
  obtain ⟨f,S,hf,hS,hpair⟩ := hh A hA hΔ
  obtain ⟨g,hg,hg'⟩ := select_contacts hf S hS
  refine ⟨g,hg',?_⟩
  rw [hg]
  have h' : q.natDegree * (q.natDegree-1) ≤ 128*q.natDegree^5 := by
    refine (Nat.mul_le_mul_left _ (Nat.sub_le _ 1)).trans ?_
    rw [← pow_two]
    exact (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 5)).trans
      (Nat.le_mul_of_pos_left _ (by decide))
  exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
    (hpair.bound.trans (Nat.mul_le_mul_right _ h'))

theorem ContactFactor.pullback {Δ A : Laurent K s} {w : Vec s} {U : Rect s 2}
    {u : Vec 2} {p : K[X]} (h : ContactFactor (chartPull U Δ) (chartPull U A) u p)
    (he : U *ᵥ u = w) : ContactFactor Δ A w p := by
  have hh : spec u (euler (line u) (chartPull U A)) = spec w (euler (line w) A) := by
    apply RankOne.collapse.symm.injective
    rw [← euler_spec_collapse,← euler_spec_collapse,spec_chartPull,he]
  unfold ContactFactor at h
  rwa [hh,spec_chartPull,spec_chartPull,he] at h

end Schinzel.Toric
