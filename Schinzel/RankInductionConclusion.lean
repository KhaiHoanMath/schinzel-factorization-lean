module

public import Schinzel.RankInduction

@[expose] public section

/-!
# The rank-one case and the factorization rule

Use the radius of the primitive part as the external scale for a
sequence of directions. This permits unrestricted common divisors.
The same intermediate-lattice argument now supplies a restricted
direction to which the strong line estimate applies directly.
-/

namespace Schinzel
open Filter Matrix Intermediate
open scoped Matrix

variable {n s T : ℕ}

lemma primitive_radius_rank_one {V : Rect n s} {L : Rect s n} (hs : s ≤ 1)
    (hLV : L*V = 1) (hV : entryBound T V) (w : Vec s) :
    radius (primitivePart (V *ᵥ w)) ≤ T := by
  rw [primitivePart_mulVec hLV]
  by_cases hw : w = 0
  · simp [hw,radius]
  calc
    _ ≤ s*T*radius (primitivePart w) := hV.radius_mulVec _
    _ ≤ 1*T*1 := Nat.mul_le_mul (Nat.mul_le_mul_right _ hs)
      (radius_rank_one hs (primitivePart_coprime hw))
    _ = _ := by simp

theorem intermediate_line_subsequence {a : ℕ → Vec n}
    (hN : Tendsto (fun i => radius (primitivePart (a i))) atTop atTop) :
    ∃ (φ : ℕ → ℕ) (s A : ℕ) (T M : ℕ → ℕ) (V : ℕ → Rect n s)
      (L : ℕ → Rect s n) (w : ℕ → Vec s),
    StrictMono φ ∧ 2 ≤ s ∧ s ≤ n ∧ Subpower M T ∧
    ∀ i, 1 ≤ T i ∧ 2 ≤ M i ∧ L i * V i = 1 ∧ V i *ᵥ w i = a (φ i) ∧
      entryBound (T i) (V i) ∧ entryBound (T i) (L i) ∧ NoShortRelation (M i) (w i) ∧
      radius (primitivePart (a (φ i))) ≤ M i ^ A := by
  let U := fun j => (Matrix.of fun i (_ : Fin 1) => a j i : Rect n 1)
  obtain ⟨φ,s,A,T,V,L,W,hφ,hs,hA,hT,hf⟩ := sequence_frames hN U
  let w := fun i => (W i).col 0
  have hw (i : ℕ) : V i *ᵥ w i = a (φ i) :=
    column_factor _ _ _ (hf i).2.2.1
  have hs' : 2 ≤ s := by
    by_contra! hs₁
    obtain ⟨i,hi⟩ := (hT.strict (hN.comp hφ.tendsto_atTop) 1).exists
    rw [pow_one] at hi
    obtain ⟨_,hlv,_,hv,_⟩ := hf i
    have hr := primitive_radius_rank_one (by omega) hlv hv (w i)
    rw [hw] at hr
    exact hi.not_ge hr
  choose M hM using fun i => (hf i).2.2.2.2.2
  refine ⟨φ,s,A,T,M,V,L,w,hφ,hs',hs,hT.transfer hA
    (Eventually.of_forall fun i => (hM i).2.2.1),?_⟩
  intro i
  obtain ⟨ht,hlv,_,hv,hl,_⟩ := hf i
  obtain ⟨hm,_,hsize,hrows⟩ := hM i
  exact ⟨ht,hm,hlv,hw i,hv,hl,column_relations hrows,hsize⟩

variable {K : Type*} [Field K] [NumberField K] {J : Laurent K n}

/-- Stable lines in full generality from the strong line and
detection estimates. No bound on coordinate gcds is imposed. -/
theorem stable_lines_of_strong (hn : 2 ≤ n) (hj : Irreducible J) (hr : FullRank J)
    (hline : StrongSectionLines J) (hdet : TestDetects J) :
    Outside (fun a => StableAlong J a → Irreducible (core (spec a J))) := by
  obtain ⟨X,hX⟩ := (eventually_generic_iff _).mp
    (stable_sections_of_lines hn hj hr hline hdet)
  obtain ⟨Y,hY⟩ := RankInduction.regular_threshold hn hj hr
  apply (eventually_generic_iff _).mpr
  by_contra h
  push Not at h
  choose a hgen hstable hbad using fun i => h (i+1)
  have hN : Tendsto (fun i => radius (primitivePart (a i))) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro i
    exact (Nat.le_succ i).trans ((hgen i).lt_radius_primitivePart hn (Nat.succ_pos _)).le
  obtain ⟨φ,s,A,T,M,V,L,w,hφ,hs,hsn,hT,hf⟩ := intermediate_line_subsequence hN
  obtain ⟨k,H,hℓ⟩ := hline A
  obtain ⟨i,hi,hk⟩ :=
    ((tendsto_atTop.mp hφ.tendsto_atTop (max X (max Y H))).and (hT k)).exists
  obtain ⟨ht,hm,hlv,hw,hv,hl,hrel,hsize⟩ := hf i
  have hinj := split_injective hlv
  have hst := hstable (φ i)
  obtain ⟨G,hc,hg⟩ := hX _ ((hgen (φ i)).weaken (by omega)) hst s hs hsn (V i) (w i) hinj hw
  have ha := hgen (φ i)
  rw [← hw] at ha hsize hst
  have hgr := hY.2 s (V i) (w i) G hinj (ha.weaken (by omega)) hc
  apply hbad (φ i)
  rw [← hw]
  exact hℓ s (T i) (M i) (V i) (L i) (w i) G hs hsn ht hm hlv hv hl hk hrel hsize
    (ha.weaken (by omega)) hgr hc hg hst

/-- Both assertions of Theorem A, conditional only on the strong
line and detection estimates in ranks two through `n`. -/
theorem theoremA_of_strong_sections
    (hline : ∀ r, 2 ≤ r → r ≤ n → ∀ J : Laurent K r, Irreducible J → FullRank J →
      StrongSectionLines J)
    (hdet : ∀ r, 2 ≤ r → r ≤ n → ∀ J : Laurent K r, Irreducible J → FullRank J →
      TestDetects J) : TheoremA K n :=
  theoremA_of_lines_only fun r h₂ hr J hj hJ => stable_lines_of_strong h₂ hj hJ
    (hline r h₂ hr J hj hJ) (hdet r h₂ hr J hj hJ)

end Schinzel
