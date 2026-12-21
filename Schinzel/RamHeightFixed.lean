module

public import Schinzel.RamHeightCoordinates
public import Schinzel.PencilHeight

@[expose] public section

/-!
# Height estimate for a fixed jet

The determinant bound applies to a pencil whose entries are drawn
from the two equations. The factor B in the conclusion comes from
using x^B as parameter.
-/

noncomputable section
namespace Schinzel.Critical.Pencil
open Polynomial Finset Matrix NumberField Real
open scoped Classical

variable {K ι α : Type*} [Field K] [NumberField K] [Fintype α] {B D : ℕ}
  {s : Finset ι} {p q : ι → ℕ} {a b : ι → ℤ} {c d : ι → K}
  {x y : α → K} {u : InfinitePlace K → ℝ} {v : FinitePlace K → ℝ}

/-- The cost of a pencil with at most n rows and coefficient height at most R. -/
def cost (n : ℕ) (R : ℝ) := (n:ℝ) * (log ((n:ℝ)+1) + log 2 + R)

theorem cost_mono {n m : ℕ} {R S : ℝ} (hn : n ≤ m) (h : 0 ≤ R) (hs : R ≤ S) :
    cost n R ≤ cost m S := by
  refine mul_le_mul (Nat.cast_le.mpr hn) (add_le_add (add_le_add_left ?_ _) hs) ?_
    (Nat.cast_nonneg _)
  · exact log_le_log (by positivity) (add_le_add_left (Nat.cast_le.mpr hn) _)
  · exact add_nonneg (add_nonneg (log_nonneg (by simp)) (log_nonneg (by norm_num))) h

theorem fixed_height
    (ha : AffineWeight s p q a) (hb : AffineWeight s p q b)
    (hp : ∀ i ∈ s, p i ≤ B) (hq : ∀ i ∈ s, q i ≤ D)
    (hinj : Set.InjOn a s) (hxy : Function.Injective (fun r => (x r,y r)))
    (h : ∀ r, Point s p q a b c (x r) (y r))
    (hz : ∀ r, value s p q d (x r) (y r) = 0)
    (he : ∀ r, ∑ i ∈ s, term p q d (x r) (y r) i * (a i:K) ≠ 0)
    (hu : ∀ w, 1 ≤ u w) (hv : ∀ w, 1 ≤ v w) (hs : Function.HasFiniteMulSupport v)
    (hcu : ∀ w : InfinitePlace K, ∀ i ∈ s, w (c i) ≤ u w)
    (hcv : ∀ w : FinitePlace K, ∀ i ∈ s, w (c i) ≤ v w)
    (hdu : ∀ w : InfinitePlace K, ∀ i ∈ s, w (d i) ≤ u w)
    (hdv : ∀ w : FinitePlace K, ∀ i ∈ s, w (d i) ≤ v w) :
    ∑ r, (B:ℝ) * pointHeight (x r) ≤ cost ((4*B+1)*(4*D+1)) (pencilHeight u v) := by
  obtain ⟨n,r,j,hn,hdet,hdiv⟩ := minor ha hb hp hq hxy h hz he
  simp only [← pointHeight_pow]
  let P := (pencil B D s p q c d).submatrix r j
  refine (sum_pointHeight_le_pencil P (fun t => x t ^ B) u v hu hv hs hdet hdiv
    (fun i k => linear ha hinj hp hq c d (r i) (j k)) ?_ ?_).trans ?_
  · intro w i k n
    exact bounded ha hinj hp hq w (fun z => w.val.map_neg z)
      (by simpa using zero_le_one.trans (hu w)) (by simpa using hu w) (hcu w) (hdu w) (r i) (j k) n
  · intro w i k n
    exact bounded ha hinj hp hq w (fun z => w.val.map_neg z)
      (by simpa using zero_le_one.trans (hv w)) (by simpa using hv w) (hcv w) (hdv w) (r i) (j k) n
  · exact cost_mono ((Fintype.card_fin _).trans_le hn) (pencilHeight_nonneg u v hu hv) le_rfl

end Schinzel.Critical.Pencil
