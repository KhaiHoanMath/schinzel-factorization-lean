module

public import Schinzel.GridEquation

@[expose] public section

/-!
# Patches inside a coarse partition

Each of the J coarse intervals is subdivided into K patches, with
K e = d. The open windows are disjoint and we retain only the grid
angles at least 4η from their endpoints.
-/

noncomputable section
namespace Schinzel.Grid
open Real Set
variable {J K : ℕ} {d e η : ℝ}

def patchLeft (d e : ℝ) (p : Fin J × Fin K) : ℝ := p.1.val*d + p.2.val*e

def patchWindow (d e : ℝ) (p : Fin J × Fin K) : Set ℝ :=
  Ioo (patchLeft d e p) (patchLeft d e p + e)

def patchInterior (d e η : ℝ) (p : Fin J × Fin K) : Set ℝ :=
  Icc (patchLeft d e p + 4*η) (patchLeft d e p + e - 4*η)

theorem patchLeft_bounds (he : 0 < e) (hde : K*e = d) (p : Fin J × Fin K) :
    p.1.val * d ≤ patchLeft d e p ∧ patchLeft d e p + e ≤ (p.1.val + (1:ℝ))*d := by
  have h : (p.2.val:ℝ) + 1 ≤ K := by exact_mod_cast p.2.isLt
  have he' := mul_le_mul_of_nonneg_right h he.le
  unfold patchLeft
  exact ⟨le_add_of_nonneg_right (by positivity), by linarith⟩

theorem patchWindow_subset (he : 0 < e) (hde : K*e = d) (hd : J*d = 2*π)
    (p : Fin J × Fin K) : patchWindow d e p ⊆ Ioc 0 (2*π) := by
  have hd' : 0 ≤ d := hde ▸ (by positivity : 0 ≤ (K:ℝ) * e)
  obtain ⟨hl, hu⟩ := patchLeft_bounds he hde p
  have h : (p.1.val:ℝ) + 1 ≤ J := by exact_mod_cast p.1.isLt
  intro t ht
  exact ⟨lt_of_le_of_lt ((by positivity : 0 ≤ p.1.val * d).trans hl) ht.1,
    ht.2.le.trans (hu.trans ((mul_le_mul_of_nonneg_right h hd').trans_eq hd))⟩

private theorem interval_id {m n : ℕ} {x : ℝ} (hd : 0 ≤ d)
    (h₁ : m*d < x) (h₂ : x < ((m:ℝ)+1)*d)
    (h₃ : n*d < x) (h₄ : x < ((n:ℝ)+1)*d) : m = n := by
  rcases lt_trichotomy m n with h | h | h
  · have h' : (m:ℝ)+1 ≤ n := by exact_mod_cast h
    exact False.elim ((h₂.trans_le (mul_le_mul_of_nonneg_right h' hd)).not_ge h₃.le)
  · exact h
  · have h' : (n:ℝ)+1 ≤ m := by exact_mod_cast h
    exact False.elim ((h₄.trans_le (mul_le_mul_of_nonneg_right h' hd)).not_ge h₁.le)

theorem patchWindow_disjoint (he : 0 < e) (hde : K*e = d) :
    Pairwise (Function.onFun Disjoint (patchWindow (J := J) (K := K) d e)) := by
  have hd : 0 ≤ d := hde ▸ (by positivity : 0 ≤ (K:ℝ) * e)
  intro p q hpq
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨hl, hu⟩ := patchLeft_bounds he hde p
  obtain ⟨hl', hu'⟩ := patchLeft_bounds he hde q
  have h := interval_id hd (hl.trans_lt hx.1) (hx.2.trans_le hu)
    (hl'.trans_lt hy.1) (hy.2.trans_le hu')
  apply hpq
  refine Prod.ext (Fin.ext h) (Fin.ext ?_)
  rcases hx with ⟨ha, hb⟩
  rcases hy with ⟨ha', hb'⟩
  unfold patchLeft at ha hb ha' hb'
  rw [h] at ha hb
  exact interval_id (m := p.2.val) (n := q.2.val) (x := x - q.1.val*d)
    he.le (by linarith) (by linarith) (by linarith) (by linarith)

end Schinzel.Grid
