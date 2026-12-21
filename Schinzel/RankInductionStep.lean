module

public import Schinzel.RankInductionCompare

@[expose] public section

/-!
# A single downward step in rank

A putative failure descends first to a bounded-index lattice in
the saturation. The old direction remains in this lattice. The
higher-rank hypothesis therefore gives a stable carrier on the
intermediate lattice, and the comparison on a new line excludes
the failure. Primitivity of the old direction is unnecessary.
-/

namespace Schinzel.RankInduction
open Matrix Intermediate
open scoped Matrix

variable {n r s A p k H X Y M T : ℕ} {K : Type*} [Field K] {J : Laurent K n}

/-- Stability on all rectangular sections of rank `r`. -/
def RankAt (J : Laurent K n) (r X : ℕ) : Prop :=
  ∀ (U : Rect n r) (w : Vec r), Function.Injective U.mulVec →
    NoShortRelation X (U *ᵥ w) → StableAlong J (U *ᵥ w) →
    ∃ G, CarriesCore J U G ∧ StableAlong G w

def Regular (J : Laurent K n) (Y : ℕ) : Prop :=
  (∀ x, NoShortRelation Y x → spec x J ≠ 0) ∧
  ∀ (s : ℕ) (V : Rect n s) (b : Vec s) (G : Laurent K s),
    Function.Injective V.mulVec → NoShortRelation Y (V *ᵥ b) → CarriesCore J V G → FullRank G

variable [NumberField K]

lemma regular_threshold (hn : 2 ≤ n) (hj : Irreducible J) (hr : FullRank J) :
    ∃ Y, Regular J Y := by
  have hnz : Outside (fun a => spec a J ≠ 0) :=
    ⟨collisionSet J,fun _ => spec_ne_zero hj.ne_zero⟩
  obtain ⟨Y,hY⟩ := (eventually_generic_iff _).mp (hnz.and (hr.section_factor hn hj))
  exact ⟨Y,fun a ha => (hY a ha).1,
    fun s V b G hv ha hc => (hY _ ha).2 s V b G hv rfl hc.1 hc.2⟩

omit [NumberField K] in
lemma Regular.weaken (h : Regular J Y) (hle : Y ≤ X) : Regular J X :=
  ⟨fun a ha => h.1 a (ha.weaken hle),
    fun s V b G hv ha => h.2 s V b G hv (ha.weaken hle)⟩

omit [NumberField K] in
lemma LinesAt.weaken (h : LinesAt J A k Y) (hle : Y ≤ X) : LinesAt J A k X :=
  fun s T M V L w G hs hsn ht hm hlv hv hl htk hw hr hy =>
    h s T M V L w G hs hsn ht hm hlv hv hl htk hw hr (hy.weaken hle)

/-- The comparison supplies stability on the entire saturation.
Pulling back then supplies a stable carrier on the input lattice. -/
theorem step (hj : Irreducible J) (hjr : FullRank J)
    (ht : DetectionAt J p H) (hp : 1 ≤ p)
    (hl : LinesAt J (direction_cost n A p) k Y) (hreg : Regular J Y)
    (hi : RankAt J s X)
    (hr : 2 ≤ r) (hrs : r < s) (hs : s ≤ n)
    {U : Rect n r} {w : Vec r} (f : Frame U s A T M)
    (hm : 3 ≤ M) (hn : n ≤ M) (hd : 3^n ≤ M) (hh : H ≤ M)
    (hf : n.factorial ≤ M) (hc : sectionConstant J ≤ M) (he : modulus hjr ≤ M)
    (ht₁ : T ≤ M) (htk : T^k ≤ M) (hy : n*T*Y ≤ M)
    (ha : NoShortRelation (max X Y) (U *ᵥ w)) (hsta : StableAlong J (U *ᵥ w)) :
    ∃ G, CarriesCore J U G ∧ StableAlong G w := by
  let b := f.B₀ *ᵥ w
  have hb : f.P *ᵥ b = U *ᵥ w := by rw [show b = f.B₀ *ᵥ w from rfl,mulVec_mulVec,f.original]
  have haP : NoShortRelation Y (f.P *ᵥ b) := hb.symm ▸ ha.weaken (le_max_right X Y)
  have hP := section_nonzero (hreg.1 _ haP)
  obtain ⟨G,hG,hvis⟩ := exists_visible_carrier hP
  have hg := hreg.2 r f.P b G (split_injective f.basis) haP hG
  suffices hstable : StableAlong G b by
    refine ⟨pull f.B₀ G,?_,hstable.pullback f.det⟩
    have hcarrier := hG.pull f.B₀
    rwa [f.original] at hcarrier
  intro B hB hbB
  by_contra hbad
  obtain ⟨C,D,hC,_,hCD,hc',hfail⟩ := bounded_failed_section hr f.sizeP hP hG.1 hg hB hbad
  obtain ⟨u,hu⟩ := hbB
  change B *ᵥ u = b at hu
  let Z := f.P*C
  let d := D *ᵥ u
  have hz : Z *ᵥ d = U *ᵥ w := by
    unfold Z d
    rw [← mulVec_mulVec,mulVec_mulVec u,← hCD,hu,hb]
  obtain ⟨hrec,hrows,hZ,hW⟩ := f.transfer hC hc'
  let W := f.L*Z
  have hla : f.V *ᵥ (W *ᵥ d) = U *ᵥ w := by rw [mulVec_mulVec,hrec,hz]
  have haV : NoShortRelation (max X Y) (f.V *ᵥ (W *ᵥ d)) := hla.symm ▸ ha
  obtain ⟨Q,hQ,hstable⟩ := hi f.V (W *ᵥ d) (split_injective f.left)
    (haV.weaken (le_max_left _ _)) (by rwa [hla])
  have hq := hreg.2 s f.V _ Q (split_injective f.left) (haV.weaken (le_max_right _ _)) hQ
  obtain ⟨hU',hW'⟩ := replacement_size (show r ≤ n by omega) f.large hn hf ht₁ hc f.lower
  apply hfail
  exact compare ht hp hl hreg.1 hj hjr hr (by omega) (by omega) hs hm hn hd hh hf hc he
    f.cost ht₁ htk hy hrec.symm (hZ.weaken hU') f.left f.sizeV f.sizeL (hW.weaken hW') hrows
    (u := d) (by rw [hz]; exact ha.weaken (le_max_right _ _)) (by rwa [hz]) hq hQ hstable
    (hvis.pull (ne_zero_of_dvd_ne_zero hP hG.1) hC) (hG.pull C)

end Schinzel.RankInduction
