module

public import Schinzel.DiscriminantComparison
public import Schinzel.TruncationBasis
public import Schinzel.TruncationPair

@[expose] public section

/-!
# The discriminant of a squarefree divisor

The ambient polynomial supplies all the rows. The coefficient height is
therefore that of P, while the number of rows is the degree of the
divisor H. The finite sums may be taken over any sufficiently large
finite set of places. We work over a number field containing the roots
of H and leave all sums unnormalized.
-/

namespace Schinzel
open Polynomial Matrix NumberField Filter Real

variable {K : Type*} [Field K] [NumberField K]

/-- The upper bound in §4.1 for any divisor with distinct nonzero roots,
listed in a splitting field. No integrality or monicity is required. -/
theorem factor_discriminant_bound {d : ℕ} [NeZero d] (P H : K[X]) (hp : P ≠ 0)
    (hdv : H ∣ P) (z : Fin d → K) (hz : Function.Injective z) (hn : ∀ i, z i ≠ 0)
    (a : K) (ha : a ≠ 0) (he : H = C a * ∏ i, (X - C (z i))) :
    ∀ᶠ S : Finset (FinitePlace K) in atTop,
      -(∑ v ∈ S, log (v H.discr / gauss v H ^ (2 * (d - 1)))) -
        2 * (d : ℝ) * ((∑ v ∈ S, log (gauss v P)) +
          ∑ w : InfinitePlace K, (w.mult : ℝ) * log (∑ i ∈ P.support, w (P.coeff i))) ≤
        (Module.finrank ℚ K : ℝ) * ((d : ℝ) * log d) := by
  classical
  have hd : H.natDegree = d := by
    rw [he, natDegree_C_mul ha, root_product_degree, Fintype.card_fin]
  have hle : d ≤ P.natDegree := hd ▸ natDegree_le_of_dvd hdv hp
  have hr (j : Fin d) : P.eval (z j) = 0 := by
    obtain ⟨Q, hQ⟩ := hdv
    rw [hQ, he, eval_mul, eval_mul, eval_prod, Finset.prod_eq_zero (Finset.mem_univ j)
      (by rw [eval_sub, eval_X, eval_C, sub_self]), mul_zero, zero_mul]
  let k (i : Fin d) := P.natDegree - i.val
  let f (i : Fin d) := upperCut P (k i)
  let M := Matrix.of (fun i j => (f i).eval (z j))
  have hdet : M.det ≠ 0 :=
    truncation_det_ne_zero z hz f (fun i => by
      rw [show f i = upperCut P (k i) from rfl, upperCut_natDegree]
      exact Nat.sub_sub_self (i.isLt.le.trans hle)) (fun i => upperCut_ne_zero hp (Nat.sub_le ..))
  let A := fun w : InfinitePlace K => ∑ i ∈ P.support, w (P.coeff i)
  have hA (w : InfinitePlace K) : 0 < A w :=
    Finset.sum_pos (fun i hi => w.val.pos (mem_support_iff.mp hi)) (support_nonempty.mpr hp)
  have hb (w : InfinitePlace K) (i j : Fin d) : w (M i j) ≤ A w :=
    truncation_eval_bound w.val (hn j) (hr j) (k i)
  choose r hmax using fun v : FinitePlace K => exists_eq_gauss v P
  let c (v : FinitePlace K) := P.coeff (r v)
  have hc (v : FinitePlace K) (i : ℕ) : v (P.coeff i) ≤ v (c v) :=
    (le_gauss v P i).trans_eq (hmax v)
  have hne (v : FinitePlace K) : c v ≠ 0 :=
    v.val.pos_iff.mp ((v.val.pos (leadingCoeff_ne_zero.mpr hp)).trans_le (hc v P.natDegree))
  filter_upwards [eventually_ge_atTop (FinitePlace.hasFiniteMulSupport hdet).toFinset] with S hS
  have h := discriminant_upper z M hdet H a ha he S hS c (fun v _ => hne v) A hA hb
    (fun v _ i => ⟨f i, fun j => by rw [show f i = upperCut P (k i) from rfl, upperCut_coeff]; exact hc v _,
      fun _ => rfl⟩)
    (fun v _ i => ⟨lowerCut P (k i), lowerCut_bound v.val (hc v) (k i),
      fun j => truncation_at_root (hn j) (hr j) (k i)⟩)
  have heq (v : FinitePlace K) : v (c v) = gauss v P := (hmax v).symm
  simp only [hd, Fintype.card_fin, heq] at h
  exact h

end Schinzel
