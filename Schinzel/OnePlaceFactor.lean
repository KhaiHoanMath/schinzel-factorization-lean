module

public import Schinzel.OnePlaceTruncation

@[expose] public section

/-!
# Discriminant bound without adjoining roots to the base field

The successive truncations give one admissible square system. Its
Hadamard upper bound and the one-place lower bound imply the desired
estimate for the discriminant.
-/

noncomputable section
namespace Schinzel
open Polynomial Matrix NumberField Real

variable {K L : Type*} [Field K] [NumberField K] [Field L] [Algebra K L]
  [Algebra.IsAlgebraic K L] {P H : K[X]} {d : ℕ} [NeZero d]

/-- The discriminant estimate for a divisor, with both heights taken in
the original field. The splitting field appears only in the hypotheses. -/
theorem discriminantHeight_le_descent (hp : P ≠ 0) (hdv : H ∣ P) {a : K} (ha : a ≠ 0)
    (z : Fin d → L) (hz : ∀ i, z i ≠ 0)
    (he : H.map (algebraMap K L) = C (algebraMap K L a) * ∏ i, (X - C (z i)))
    (hinj : Function.Injective z) :
    discriminantHeight H ≤ d * log d + 2 * d * coefficientHeight P := by
  have hdeg : H.natDegree = d := by
    rw [← natDegree_map_eq_of_injective (algebraMap K L).injective H, he,
      natDegree_C_mul ((_root_.map_ne_zero (algebraMap K L)).mpr ha),
      root_product_degree, Fintype.card_fin]
  have hle : d ≤ P.natDegree := hdeg ▸ natDegree_le_of_dvd hdv hp
  let k (i : Fin d) := P.natDegree - i.val
  let f (i : Fin d) := (upperCut P (k i)).map (algebraMap K L)
  let M := Matrix.of fun i j => (upperCut P (k i)).eval₂ (algebraMap K L) (z j)
  have hdet : M.det ≠ 0 := by
    have hf : ∀ i, (f i).natDegree = i.val := by
      intro i
      unfold f
      rw [natDegree_map_eq_of_injective (algebraMap K L).injective,
        upperCut_natDegree]
      exact Nat.sub_sub_self (i.isLt.le.trans hle)
    have hne : ∀ i, f i ≠ 0 := fun i =>
      Polynomial.map_ne_zero (upperCut_ne_zero hp (Nat.sub_le _ _))
    have heval : (Matrix.of fun i j => (f i).eval (z j)) = M := by
      ext i j
      unfold M f
      rw [Matrix.of_apply, Matrix.of_apply, eval_map]
    rw [← heval]
    exact truncation_det_ne_zero z hinj f hf hne
  obtain ⟨w⟩ : Nonempty (InfinitePlace K) := inferInstance
  obtain ⟨φ, hext⟩ := one_place_extend_arch L w
  have hlo := one_place_upperCut hp hdv ha z hz he k hdet (le_refl d) w φ hext
  have hne : (φ.mapMatrix M).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact (map_ne_zero φ).mpr hdet
  have hs : ∀ i j, ‖φ.mapMatrix M i j‖ ≤ archSum P w := fun i j =>
    upperCut_place_bound _ (hz j) (upperCut_root_of_dvd _ hdv z he j) (k i) w φ hext
  have hhi := infinite_det_log_bound _ (archSum_pos hp w) hs Fintype.card_pos hne
  rw [← RingHom.map_det, Fintype.card_fin] at hhi
  have hb := hlo.trans hhi
  have hpos : 0 < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  apply le_of_mul_le_mul_left _ hpos
  linarith only [hb]

omit [NumberField K] in
/-- List the roots of a separable divisor in any splitting field,
with none at the origin. -/
theorem one_place_roots_of_splits (E : Type*) [Field E] [Algebra K E]
    (H : K[X]) (hs : H.Separable) (h0 : H.coeff 0 ≠ 0)
    (hsplit : (H.map (algebraMap K E)).Splits) :
    ∃ z : Fin H.natDegree → E, Function.Injective z ∧
      (∀ i, z i ≠ 0) ∧ H.map (algebraMap K E) =
        C (algebraMap K E H.leadingCoeff) * ∏ i, (X - C (z i)) := by
  classical
  let ψ := algebraMap K E
  let s := (H.map ψ).roots.toFinset
  have hnodup : (H.map ψ).roots.Nodup := nodup_roots hs.map
  have hc : Fintype.card s = H.natDegree := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup hnodup,
      ← hsplit.natDegree_eq_card_roots, natDegree_map_eq_of_injective ψ.injective]
  let e := (Fintype.equivFinOfCardEq hc).symm
  let z : Fin H.natDegree → E := fun i => (e i).val
  refine ⟨z, Subtype.val_injective.comp e.injective, ?_, ?_⟩
  · intro i hi
    have hmem : z i ∈ (H.map ψ).roots := Multiset.mem_toFinset.mp (e i).property
    have hh : H ≠ 0 := fun h => h0 (by rw [h, coeff_zero])
    rw [hi, mem_roots (Polynomial.map_ne_zero hh), IsRoot,
      ← coeff_zero_eq_eval_zero, coeff_map] at hmem
    exact ((_root_.map_ne_zero ψ).mpr h0) hmem
  · have hprod : (∏ i, (X - C (z i))) =
        ((H.map ψ).roots.map (fun c => X - C c)).prod := by
      rw [Fintype.prod_equiv e _ (fun c : s => X - C c.val) (fun _ => rfl),
        Finset.prod_coe_sort s (fun c => X - C c)]
      change (s.val.map (fun c => X - C c)).prod = _
      rw [show s.val = (H.map ψ).roots from Multiset.dedup_eq_self.mpr hnodup]
    have h := hsplit.eq_prod_roots
    rw [leadingCoeff_map_of_injective ψ.injective, ← hprod] at h
    exact h

omit [NumberField K] in
/-- List the roots of a separable divisor once in an algebraic closure,
with none at the origin. -/
theorem one_place_roots (H : K[X]) (hs : H.Separable) (h0 : H.coeff 0 ≠ 0) :
    ∃ z : Fin H.natDegree → AlgebraicClosure K, Function.Injective z ∧
      (∀ i, z i ≠ 0) ∧ H.map (algebraMap K (AlgebraicClosure K)) =
        C (algebraMap K (AlgebraicClosure K) H.leadingCoeff) * ∏ i, (X - C (z i)) :=
  one_place_roots_of_splits _ H hs h0 (IsAlgClosed.splits _)

/-- The upper bound for a separable divisor with nonzero constant term.
No roots, splitting field or valuation extensions are additional data. -/
theorem discriminantHeight_le_factor (hp : P ≠ 0) (hdv : H ∣ P)
    (hs : H.Separable) (h0 : H.coeff 0 ≠ 0) (hd : 0 < H.natDegree) :
    discriminantHeight H ≤ H.natDegree * log H.natDegree +
      2 * H.natDegree * coefficientHeight P := by
  have : NeZero H.natDegree := ⟨hd.ne'⟩
  obtain ⟨z, hi, hz, he⟩ := one_place_roots H hs h0
  exact discriminantHeight_le_descent hp hdv
    (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hd)) z hz he hi

end Schinzel
