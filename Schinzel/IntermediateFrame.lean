module

public import Schinzel.IntermediateSequence

@[expose] public section

/-!
# Strict increase of rank and uniformity over finite-index sublattices

We choose the intermediate lattice for the original sequence of
column lattices. The same split frame works for every finite-index
sublattice of each saturation. Its shortest-relation threshold is
unchanged, and the new coordinates of a bounded representative are
controlled by the left inverse.
-/

namespace Schinzel
open Filter Matrix
open scoped Matrix

variable {n r s A : ℕ} {U : Rect n r} {V : Rect n s} {L : Rect s n} {W : Rect s r}

namespace Intermediate

/-- Cancellation on the right uses only nonsingularity, without
an integral inverse for `B`. -/
lemma cancel_right {B : Mat r} (hB : B.det ≠ 0) {Y Z : Rect n r}
    (h : Y*B = Z*B) : Y = Z := by
  ext i j
  have he : (Y-Z) i ᵥ* B = 0 := by
    change ((Y-Z)*B) i = 0
    rw [Matrix.sub_mul,h,sub_self]
    rfl
  exact sub_eq_zero.mp (congrFun (Matrix.eq_zero_of_vecMul_eq_zero hB he) j)

lemma recover_saturation {B : Mat r} {P : Rect n r}
    (hB : B.det ≠ 0) (hLV : L*V = 1) (h : V*W = P*B) :
    V * (L*P) = P ∧ (L*P)*B = W := by
  have hw : (L*P)*B = W := by rw [Matrix.mul_assoc,lift_columns hLV h]
  exact ⟨cancel_right hB (by rw [Matrix.mul_assoc,hw,h]),hw⟩

lemma tendsto_height {U : ℕ → Rect n r} (hr : r < n)
    (h : ∀ H, ∀ᶠ i in atTop, NoShortRows H (U i)) :
    Tendsto (fun i => frameHeight (U i)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro c
  filter_upwards [h (2*(n*c+1)^r)] with i hi
  by_contra! hlt
  exact (hi.frameHeight_limit hr).not_ge (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left _ hlt.le) _) _))

/-- One intermediate frame together with a small basis `P` of
the saturation. The matrices `B` describe arbitrary finite-index
sublattices in this basis. -/
structure Frame (U : Rect n r) (s A T M : ℕ) where
  V : Rect n s
  L : Rect s n
  P : Rect n r
  D : Rect r n
  B₀ : Mat r
  left : L * V = 1
  basis : D * P = 1
  det : B₀.det ≠ 0
  original : P * B₀ = U
  cost : 1 ≤ T
  sizeV : entryBound T V
  sizeL : entryBound T L
  sizeP : entryBound (frameHeight U) P
  sizeD : entryBound (frameHeight U) D
  large : 2 ≤ M
  upper : M < frameHeight U
  lower : frameHeight U ≤ M^A
  recovers : V * (L*P) = P
  long : NoShortRows M (L*P)

variable {T M : ℕ}

/-- A single choice of intermediate lattice suffices before and
after a bounded-index replacement. -/
theorem Frame.transfer (f : Frame U s A T M) {B : Mat r} {E : ℕ}
    (hB : B.det ≠ 0) (hb : entryBound E B) :
    f.V * (f.L * (f.P*B)) = f.P*B ∧ NoShortRows M (f.L * (f.P*B)) ∧
    entryBound (r*frameHeight U*E) (f.P*B) ∧
    entryBound (n*T*(r*frameHeight U*E)) (f.L*(f.P*B)) := by
  refine ⟨?_,?_,f.sizeP.product hb,f.sizeL.product (f.sizeP.product hb)⟩
  · rw [← Matrix.mul_assoc f.L, ← Matrix.mul_assoc f.V,f.recovers]
  intro v hv hbox hzero
  rw [← Matrix.mul_assoc,← vecMul_vecMul] at hzero
  exact f.long v hv hbox (Matrix.eq_zero_of_vecMul_eq_zero hB hzero)

lemma make_frame (hinj : Function.Injective U.mulVec) (hLV : L*V = 1) (hW : V*W = U)
    (ht : 1 ≤ T) (hv : entryBound T V) (hl : entryBound T L)
    (hm : LongRows (frameHeight U) A W) :
    ∃ M, Nonempty (Frame U s A T M) := by
  obtain ⟨P,D,B,hDP,hU,hB,hP,hD⟩ := exists_split_basis hinj
  obtain ⟨hr,he⟩ := recover_saturation hB hLV (hW.trans hU.symm)
  obtain ⟨M,h₂,hup,hlo,hw⟩ := hm
  rw [← he] at hw
  exact ⟨M,⟨V,L,P,D,B,hLV,hDP,hB,hU,ht,hv,hl,hP,hD,h₂,hup,hlo,hr,hw.factor⟩⟩

end Intermediate

open Intermediate

/-- The intermediate lattice of §7.5, using the height of a split
basis as the diverging parameter. The rank and the exponent are
fixed on a strictly increasing subsequence. -/
theorem exists_intermediate_subsequence {U : ℕ → Rect n r} (hr : r < n)
    (hi : ∀ i, Function.Injective (U i).mulVec)
    (h : ∀ H, ∀ᶠ i in atTop, NoShortRows H (U i)) :
    ∃ (φ : ℕ → ℕ) (s A : ℕ) (T M : ℕ → ℕ), StrictMono φ ∧ r < s ∧ s ≤ n ∧ 1 ≤ A ∧
      Tendsto M atTop atTop ∧ Subpower M T ∧
      ∀ i, Nonempty (Frame (U (φ i)) s A (T i) (M i)) := by
  let N := fun i => frameHeight (U i)
  have hN : Tendsto N atTop atTop := tendsto_height hr h
  obtain ⟨φ,s,A,T,V,L,W,hφ,hs,hA,hT,ht⟩ := sequence_frames hN U
  have hNφ := hN.comp hφ.tendsto_atTop
  have hsr : r < s := by
    by_contra! hle
    obtain ⟨i,hlt⟩ := (hT.strict hNφ 1).exists
    rw [pow_one] at hlt
    obtain ⟨hit,hLV,hW,hV,hL,_⟩ := ht i
    exact hlt.not_ge (frameHeight.le ⟨hit,s,V i,L i,W i,hle,hLV,hW,hV,hL⟩)
  have hf (i : ℕ) : ∃ M, Nonempty (Frame (U (φ i)) s A (T i) M) := by
    obtain ⟨hit,hLV,hW,hV,hL,hm⟩ := ht i
    exact make_frame (hi _) hLV hW hit hV hL hm
  choose M hM using hf
  have hu : ∀ᶠ i in atTop, (N ∘ φ) i ≤ M i ^ A :=
    Eventually.of_forall fun i => (hM i).some.lower
  exact ⟨φ,s,A,T,M,hφ,hsr,hs,hA,tendsto_of_pow_bound hNφ hu,hT.transfer hA hu,hM⟩

end Schinzel
