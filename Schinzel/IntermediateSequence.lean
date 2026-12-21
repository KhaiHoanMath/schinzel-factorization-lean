module

public import Schinzel.IntermediateGrowth

@[expose] public section

/-!
# The intermediate lattice along a subsequence

At a fixed ambient dimension either one can already take the full
lattice on infinitely many indices, or a diagonal choice yields
nonzero row relations of subpower size. In the latter case the
kernel splitting lowers the dimension. This avoids choosing limits
of the successive minima or identifying dual covolumes.
-/

namespace Schinzel
open Filter Matrix
open scoped Matrix

variable {n r : ℕ} {N : ℕ → ℕ}

namespace Intermediate

/-- A shortest-relation threshold between two fixed powers. -/
def LongRows (N A : ℕ) (U : Rect n r) : Prop :=
  ∃ M : ℕ, 2 ≤ M ∧ M < N ∧ N ≤ M^A ∧ NoShortRows M U

/-- The current dimension is already sufficient on a subsequence. -/
def Stop (N : ℕ → ℕ) (U : ℕ → Rect n r) : Prop :=
  ∃ A : ℕ, 1 ≤ A ∧ ∃ᶠ i in atTop, LongRows (N i) A (U i)

def SequenceFrames (N : ℕ → ℕ) (U : ℕ → Rect n r) : Prop :=
  ∃ (φ : ℕ → ℕ) (s A : ℕ) (T : ℕ → ℕ) (V : ℕ → Rect n s)
      (L : ℕ → Rect s n) (W : ℕ → Rect s r),
    StrictMono φ ∧ s ≤ n ∧ 1 ≤ A ∧ Subpower (N ∘ φ) T ∧
    ∀ i, 1 ≤ T i ∧ L i * V i = 1 ∧ V i * W i = U (φ i) ∧ entryBound (T i) (V i) ∧
      entryBound (T i) (L i) ∧ LongRows (N (φ i)) A (W i)

lemma Stop.frames {U : ℕ → Rect n r} (h : Stop N U) (hN : Tendsto N atTop atTop) :
    SequenceFrames N U := by
  obtain ⟨A,hA,ht⟩ := h
  obtain ⟨φ,hφ,hrows⟩ := extraction_of_frequently_atTop ht
  exact ⟨φ,n,A,fun _ => 1,fun _ => 1,fun _ => 1,U ∘ φ,hφ,le_rfl,hA,
    Subpower.const (hN.comp hφ.tendsto_atTop) 1,fun i =>
      ⟨le_rfl,one_mul _,Matrix.one_mul _,entryBound.identity le_rfl,
        entryBound.identity le_rfl,hrows i⟩⟩

lemma short_subsequence {U : ℕ → Rect n r} (h : ¬ Stop N U) (hN : Tendsto N atTop atTop) :
    ∃ φ X : ℕ → ℕ, StrictMono φ ∧ Subpower (N ∘ φ) X ∧
      ∀ i, n+2 ≤ X i ∧ ¬ NoShortRows (X i) (U (φ i)) := by
  have hf : ∀ k : ℕ, ∃ᶠ i in atTop,
      ∃ X : ℕ, n+2 ≤ X ∧ X^(k+1) ≤ N i ∧ ¬ NoShortRows X (U i) := by
    intro k
    have hh : ∀ᶠ i in atTop, ¬ LongRows (N i) (2*(k+1)) (U i) :=
      not_frequently.mp (fun hg => h ⟨2*(k+1),by omega,hg⟩)
    apply Eventually.frequently
    filter_upwards [hh,tendsto_atTop.mp hN ((n+2)^(k+1)+1)] with i hi hin
    obtain ⟨X,hx,hX,hM⟩ := choose_scale (b := n+2) (D := k+1) (R := N i)
      (by omega) (by omega) hin
    refine ⟨X,hx,hX.le,fun hr => hi ⟨X,by omega,?_,hM,hr⟩⟩
    exact (Nat.le_self_pow (Nat.succ_ne_zero k) X).trans_lt hX
  obtain ⟨φ,hφ,hx⟩ := diagonal hf
  choose X hb he hr using hx
  exact ⟨φ,X,hφ,subpower_diagonal (fun i => by have := hb i; omega) he,fun i => ⟨hb i,hr i⟩⟩

/-- All ranks and exponents are fixed on the resulting subsequence.
No restriction on the original rate of growth of the entries is used. -/
theorem sequence_frames (hN : Tendsto N atTop atTop) (U : ℕ → Rect n r) :
    SequenceFrames N U := by
  induction n generalizing N with
  | zero =>
    apply Stop.frames _ hN
    refine ⟨2,by decide,Eventually.frequently ?_⟩
    filter_upwards [tendsto_atTop.mp hN 3] with i hi
    obtain ⟨X,hx,hX,hM⟩ := choose_scale (b := 2) (D := 1) (R := N i)
      le_rfl le_rfl (by rw [pow_one]; omega)
    refine ⟨X,hx,by simpa using hX,hM,?_⟩
    intro v hv
    exact (hv (funext fun i => Fin.elim0 i)).elim
  | succ n ih =>
    by_cases h : Stop N U
    · exact h.frames hN
    obtain ⟨φ,X,hφ,hX,hshort⟩ := short_subsequence h hN
    have hNφ := hN.comp hφ.tendsto_atTop
    choose V₀ L₀ U₀ hLV₀ hV₀ hL₀ hU₀ using fun i =>
      split_short_row (by have := (hshort i).1; omega) (by have := (hshort i).1; omega)
        (hshort i).2
    obtain ⟨ψ,s,A,T,V,L,W,hψ,hs,hA,hT,ht⟩ := ih hNφ U₀
    let B := fun i => (X (ψ i))^(4*n)
    have hB : Subpower (N ∘ φ ∘ ψ) B := (hX.comp hψ).pow (4*n)
    refine ⟨φ ∘ ψ,s,A,fun i => (n+1)*B i*T i,fun i => V₀ (ψ i)*V i,
      fun i => L i*L₀ (ψ i),W,hφ.comp hψ,by omega,hA,
      ((Subpower.const (hNφ.comp hψ.tendsto_atTop) (n+1)).mul hB).mul hT,?_⟩
    intro i
    obtain ⟨ht₁,hLV,hw,hV,hL,hr⟩ := ht i
    have hb : 1 ≤ B i := Nat.one_le_pow _ _ (by have := (hshort (ψ i)).1; omega)
    refine ⟨Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) hb) ht₁,?_,?_,?_,?_,hr⟩
    · rw [Matrix.mul_assoc,← Matrix.mul_assoc (L₀ (ψ i)),hLV₀,Matrix.one_mul,hLV]
    · rw [Matrix.mul_assoc,hw,← hU₀]
      rfl
    · exact ((hV₀ (ψ i)).product hV).weaken
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _)))
    · apply (hL.product (hL₀ (ψ i))).weaken
      rw [mul_right_comm]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))

end Intermediate

end Schinzel
