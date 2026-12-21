module

public import Schinzel.FibreResultantMatrix
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

/-!
# A determinantal eliminant with multiplicities

The columns of a polynomial matrix give relations in a finite
rectangle of monomials. Each selected point supplies a functional
annihilating the specialized relations and a dual vector in the
generic column space. Adjoining the dual vectors does not increase
the maximum rank. At a repeated parameter their residues force a
rank drop of at least the cardinality of the fibre. Thus one
nonzero minor of the original matrix accounts for all points.
-/

namespace Schinzel.Pencil
open Polynomial Matrix Module
open scoped Classical
variable {K μ ι α : Type*} [Field K] [Fintype μ] [Fintype ι] [Fintype α]

private theorem independent_cols (M : Matrix μ ι K) :
    ∃ c : Fin M.rank → ι, LinearIndependent K (M.col ∘ c) := by
  obtain ⟨κ, f, _, hs, hi⟩ := exists_linearIndependent' K M.col
  have : Finite κ := hi.finite
  let _ : Fintype κ := Fintype.ofFinite κ
  have he : Fintype.card (Fin M.rank) = Fintype.card κ := by
    rw [Fintype.card_fin, linearIndependent_iff_card_eq_finrank_span.mp hi,
      Set.finrank, hs, M.rank_eq_finrank_span_cols]
  let e := Fintype.equivOfCardEq he
  exact ⟨f ∘ e, hi.comp e e.injective⟩

private theorem full_minor (M : Matrix μ ι K) :
    ∃ (r : Fin M.rank → μ) (c : Fin M.rank → ι), (M.submatrix r c).det ≠ 0 := by
  obtain ⟨c,hc⟩ := independent_cols M
  let B := M.submatrix id c
  have hb : Bᵀ.rank = M.rank := by
    rw [rank_transpose, B.rank_eq_finrank_span_cols, ← Set.finrank,
      ← linearIndependent_iff_card_eq_finrank_span.mp
        (show LinearIndependent K B.col from hc), Fintype.card_fin]
  obtain ⟨r,hr⟩ := independent_cols Bᵀ
  let e := finCongr hb.symm
  refine ⟨r ∘ e,c,?_⟩
  rw [← Matrix.nonsingular_iff_det_ne_zero, ← Matrix.linearIndependent_row_iff]
  exact hr.comp e e.injective

private theorem max_rank (M : Matrix μ ι K[X]) :
    ∃ y : K, ∀ x : K, (M.map (evalRingHom x)).rank ≤ (M.map (evalRingHom y)).rank := by
  let P (d : ℕ) := ∃ z : K, (M.map (evalRingHom z)).rank = d
  obtain ⟨z,hz⟩ : P (Nat.findGreatest P (Fintype.card μ)) :=
    Nat.findGreatest_spec (M.map (evalRingHom 0)).rank_le_card_height ⟨0,rfl⟩
  refine ⟨z, fun x => ?_⟩
  rw [hz]
  exact Nat.le_findGreatest (M.map (evalRingHom x)).rank_le_card_height ⟨x,rfl⟩

private theorem nonzero_minor (M : Matrix μ ι K[X]) (x : K) :
    ∃ (r : Fin (M.map (evalRingHom x)).rank → μ)
      (c : Fin (M.map (evalRingHom x)).rank → ι), (M.submatrix r c).det ≠ 0 := by
  obtain ⟨r,c,h⟩ := full_minor (M.map (evalRingHom x))
  refine ⟨r,c,fun he => h ?_⟩
  change ((evalRingHom x).mapMatrix (M.submatrix r c)).det = 0
  rw [← RingHom.map_det, he, map_zero]

variable [Infinite K]

/-- A rank bound outside the roots of a nonzero polynomial holds everywhere. -/
private theorem rank_specialize (M : Matrix μ ι K[X]) (p : K[X]) (hp : p ≠ 0)
    {n : ℕ} (h : ∀ z : K, p.eval z ≠ 0 → (M.map (evalRingHom z)).rank ≤ n) (x : K) :
    (M.map (evalRingHom x)).rank ≤ n := by
  obtain ⟨r,c,hd⟩ := nonzero_minor M x
  obtain ⟨z,hz⟩ : ∃ z, (p * (M.submatrix r c).det).eval z ≠ 0 := by
    by_contra! he
    apply mul_ne_zero hp hd
    exact Polynomial.funext fun z => by rw [he,eval_zero]
  rw [eval_mul, mul_ne_zero_iff] at hz
  have hd' : ((M.map (evalRingHom z)).submatrix r c).det ≠ 0 := by
    change ((evalRingHom z).mapMatrix (M.submatrix r c)).det ≠ 0
    rw [← RingHom.map_det]
    exact hz.2
  have hs := (M.map (evalRingHom z)).rank_submatrix_le r c
  rw [Matrix.rank_of_det_ne_zero hd', Fintype.card_fin] at hs
  exact hs.trans (h z hz.1)
/-- Add dual columns on one fibre. They are already in the column
span off that fibre, so the dimension stays bounded by the same maximum. -/
private theorem enlarged_rank (M : Matrix μ ι K[X]) (x : K) (H : α → μ → K)
    (hH : ∀ a, ∃ u : ι → K[X], M *ᵥ u = fun i => (X - C x) * C (H a i))
    {n : ℕ} (hn : ∀ z : K, (M.map (evalRingHom z)).rank ≤ n) :
    finrank K ↥(LinearMap.range (M.map (evalRingHom x)).mulVecLin ⊔
      Submodule.span K (Set.range H)) ≤ n := by
  let T : Matrix μ (ι ⊕ α) K[X] := Matrix.of fun i j =>
    Sum.elim (M i) (fun a => C (H a i)) j
  have he (z : K) : (T.map (evalRingHom z)).rank =
      finrank K ↥(LinearMap.range (M.map (evalRingHom z)).mulVecLin ⊔
        Submodule.span K (Set.range H)) := by
    have ht : (T.map (evalRingHom z)).col =
        Sum.elim (M.map (evalRingHom z)).col H := by
      funext j i
      cases j with
      | inl => rfl
      | inr a => exact eval_C
    rw [rank_eq_finrank_span_cols, ht, Set.Sum.elim_range, Submodule.span_union,
      Matrix.range_mulVecLin]
  rw [← he]
  refine rank_specialize T (X - C x) (X_sub_C_ne_zero _) ?_ x
  intro z hz
  rw [eval_sub,eval_X,eval_C] at hz
  rw [he]
  refine le_trans ?_ (hn z)
  apply Submodule.finrank_mono
  refine sup_le le_rfl (Submodule.span_le.mpr ?_)
  rintro _ ⟨a,rfl⟩
  obtain ⟨u,hu⟩ := hH a
  refine ⟨(z-x)⁻¹ • ((evalRingHom z) ∘ u),?_⟩
  rw [map_smul, mulVecLin_apply]
  funext i
  rw [Pi.smul_apply, ← RingHom.map_mulVec, hu]
  change (z - x)⁻¹ * eval z ((X - C x) * C (H a i)) = H a i
  rw [eval_mul,eval_sub,eval_X,eval_C,eval_C,inv_mul_cancel_left₀ hz]
omit [Infinite K] in
private theorem direct_sum (M : Matrix μ ι K) (L H : α → μ → K)
    (hL : ∀ a j, L a ⬝ᵥ M.col j = 0)
    (hd : ∀ a, L a ⬝ᵥ H a ≠ 0) (ho : ∀ a b, a ≠ b → L a ⬝ᵥ H b = 0) :
    M.rank + Fintype.card α =
    finrank K ↥(LinearMap.range M.mulVecLin ⊔ Submodule.span K (Set.range H)) := by
  let A := Matrix.of L
  let B := (Matrix.of H)ᵀ
  have hzero : A * M = 0 := Matrix.ext hL
  have hdiag : A * B = Matrix.diagonal (fun a => L a ⬝ᵥ H a) := by
    ext a b
    rw [diagonal_apply]
    change L a ⬝ᵥ H b = _
    split
    · subst b
      rfl
    · exact ho a b ‹_›
  have hinj : Function.Injective (A * B).mulVec := by
    intro v w he
    funext a
    have h := congrFun he a
    rw [hdiag,mulVec_diagonal,mulVec_diagonal] at h
    exact mul_left_cancel₀ (hd a) h
  have hB : Function.Injective B.mulVecLin := by
    intro v w h
    apply hinj
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact congrArg A.mulVec h
  have hb : LinearMap.range M.mulVecLin ⊓ LinearMap.range B.mulVecLin = ⊥ := by
    refine eq_bot_iff.mpr ?_
    rintro z ⟨⟨v,hv⟩,⟨w,hw⟩⟩
    have hw₀ : w = 0 := by
      apply hinj
      rw [← mulVec_mulVec, mulVec_zero]
      change A *ᵥ B.mulVecLin w = _
      rw [hw,← hv, mulVecLin_apply, mulVec_mulVec, hzero, zero_mulVec]
    rw [hw₀, map_zero] at hw
    exact hw.symm
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range M.mulVecLin) (LinearMap.range B.mulVecLin)
  rw [hb,finrank_bot,add_zero,LinearMap.finrank_range_of_inj hB,
    Module.finrank_pi, Matrix.range_mulVecLin B] at h
  exact h.symm

private theorem rank_drop (M : Matrix μ ι K[X]) (x : K) (L H : α → μ → K)
    (hL : ∀ a j, L a ⬝ᵥ (fun i => (M i j).eval x) = 0)
    (hd : ∀ a, L a ⬝ᵥ H a ≠ 0) (ho : ∀ a b, a ≠ b → L a ⬝ᵥ H b = 0)
    (hH : ∀ a, ∃ u : ι → K[X], M *ᵥ u = fun i => (X - C x) * C (H a i))
    {n : ℕ} (hn : ∀ z : K, (M.map (evalRingHom z)).rank ≤ n) :
    (M.map (evalRingHom x)).rank + Fintype.card α ≤ n := by
  rw [direct_sum (M.map (evalRingHom x)) L H hL hd ho]
  exact enlarged_rank M x H hH hn
/-- A single nonzero minor captures the selected parameters, with
one linear factor per point even when parameters coincide. Its
entries involve none of the coefficients of the dual vectors. -/
theorem exists_minor (M : Matrix μ ι K[X]) (t : α → K) (L H : α → μ → K)
    (hL : ∀ a j, L a ⬝ᵥ (fun i => (M i j).eval (t a)) = 0)
    (hd : ∀ a, L a ⬝ᵥ H a ≠ 0) (ho : ∀ a b, a ≠ b → L a ⬝ᵥ H b = 0)
    (hH : ∀ a, ∃ u : ι → K[X], M *ᵥ u = fun i => (X - C (t a)) * C (H a i)) :
    ∃ (n : ℕ) (r : Fin n → μ) (c : Fin n → ι), n ≤ Fintype.card μ ∧
      (M.submatrix r c).det ≠ 0 ∧ (∏ a, (X - C (t a))) ∣ (M.submatrix r c).det := by
  obtain ⟨y,hy⟩ := max_rank M
  obtain ⟨r,c,hdet⟩ := nonzero_minor M y
  refine ⟨_,r,c,(M.map (evalRingHom y)).rank_le_card_height,hdet,?_⟩
  have he : (∏ a, (X - C (t a))) = ∏ x ∈ Finset.univ.image t,
      (X - C x)^Fintype.card {a // t a = x} := by
    rw [← Finset.prod_fiberwise_of_maps_to
      (show ∀ a ∈ Finset.univ, t a ∈ Finset.univ.image t from
        fun a ha => Finset.mem_image_of_mem t ha)]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [Fintype.card_subtype, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
  rw [he]
  apply Finset.prod_dvd_of_coprime
  · intro x _ z _ hx
    exact (pairwise_coprime_X_sub_C (Function.injective_id (α := K)) hx).pow
  intro x _
  let β := {a // t a = x}
  have hf := rank_drop M x (fun a : β => L a.val) (fun a : β => H a.val)
    (fun a j => by simpa only [a.property] using hL a.val j)
    (fun a => hd a.val)
    (fun a b hab => ho a.val b.val (fun he => hab (Subtype.ext he)))
    (fun a => by simpa only [a.property] using hH a.val) hy
  apply det_dvd_of_specialized_rank
  rw [Fintype.card_fin]
  exact le_trans (Nat.add_le_add_right
    ((M.map (evalRingHom x)).rank_submatrix_le r c) _) hf

end Schinzel.Pencil
