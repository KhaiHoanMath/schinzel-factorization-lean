module

public import Schinzel.IntermediateHeight

@[expose] public section

/-!
# Growth estimates for integral sequences

All powers used for the intermediate lattice can be kept integral.
The assertion that `T` grows more slowly than every positive power
of `N` is expressed by comparing `T^k` with `N` for each fixed `k`.
-/

namespace Schinzel.Intermediate
open Filter

variable {N M T R φ : ℕ → ℕ} {A : ℕ}

/-- A bound of size `N^{o(1)}` when `N` tends to infinity. -/
def Subpower (N T : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, ∀ᶠ i in atTop, T i ^ k ≤ N i

lemma Subpower.const (hN : Tendsto N atTop atTop) (c : ℕ) :
    Subpower N (fun _ => c) :=
  fun k => tendsto_atTop.mp hN (c^k)

lemma Subpower.comp (h : Subpower N T) (hφ : StrictMono φ) :
    Subpower (N ∘ φ) (T ∘ φ) := fun k => hφ.tendsto_atTop.eventually (h k)

lemma Subpower.mono (h : Subpower N T) (hR : ∀ᶠ i in atTop, R i ≤ T i) :
    Subpower N R := by
  intro k
  filter_upwards [h k,hR] with i hi hr
  exact (Nat.pow_le_pow_left hr k).trans hi

lemma Subpower.pow (h : Subpower N T) (a : ℕ) :
    Subpower N (fun i => T i ^ a) := by
  intro k
  simpa only [pow_mul] using h (a*k)

lemma Subpower.max (ht : Subpower N T) (hr : Subpower N R) :
    Subpower N (fun i => max (T i) (R i)) := by
  intro k
  filter_upwards [ht k,hr k] with i hit hir
  rcases le_total (T i) (R i) with h|h
  · exact (max_eq_right h).symm ▸ hir
  · exact (max_eq_left h).symm ▸ hit

lemma Subpower.mul (ht : Subpower N T) (hr : Subpower N R) :
    Subpower N (fun i => T i * R i) := by
  apply ((ht.max hr).pow 2).mono
  filter_upwards with i
  rw [sq]
  exact Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)

lemma Subpower.transfer (ht : Subpower N T) (ha : 1 ≤ A) (hm : ∀ᶠ i in atTop, N i ≤ M i ^ A) :
    Subpower M T := by
  intro k
  filter_upwards [ht (k*A),hm] with i hit him
  apply (Nat.pow_le_pow_iff_left (show A ≠ 0 by omega)).mp
  rw [← pow_mul]
  exact hit.trans him

lemma Subpower.strict (ht : Subpower N T) (hN : Tendsto N atTop atTop) (k : ℕ) :
    ∀ᶠ i in atTop, T i ^ k < N i := by
  filter_upwards [ht (k*2),tendsto_atTop.mp hN 2] with i hit hin
  rw [pow_mul] at hit
  by_contra! h
  have hlt : N i < N i ^ 2 := by
    simpa only [pow_one] using Nat.pow_lt_pow_right (show 1 < N i by omega) (by decide : 1 < 2)
  exact hlt.not_ge ((Nat.pow_le_pow_left h 2).trans hit)

lemma tendsto_of_pow_bound (hN : Tendsto N atTop atTop) (hm : ∀ᶠ i in atTop, N i ≤ M i ^ A) :
    Tendsto M atTop atTop := by
  apply tendsto_atTop.mpr
  intro c
  filter_upwards [tendsto_atTop.mp hN (c^A+1),hm] with i hin him
  by_contra! h
  exact (show c^A < N i from hin).not_ge (him.trans (Nat.pow_le_pow_left h.le _))

lemma subpower_diagonal (ht : ∀ i, 1 ≤ T i) (h : ∀ i, T i ^ (i+1) ≤ N i) :
    Subpower N T := by
  intro k
  filter_upwards [eventually_ge_atTop k] with i hi
  exact (Nat.pow_le_pow_right (ht i) (by omega)).trans (h i)

/-- Successive choices may depend on the exponent, while the
indices can still be taken strictly increasing. -/
lemma diagonal {P : ℕ → ℕ → Prop} (h : ∀ k, ∃ᶠ i in atTop, P k i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, P k (φ k) := by
  choose f hf using fun k => frequently_atTop'.mp (h k)
  let φ := Nat.rec (motive := fun _ => ℕ) (f 0 0) (fun k v => f (k+1) v)
  refine ⟨φ,strictMono_nat_of_lt_succ (fun k => (hf (k+1) (φ k)).1),?_⟩
  rintro (_|k)
  · exact (hf 0 0).2
  exact (hf (k+1) (φ k)).2

end Schinzel.Intermediate
