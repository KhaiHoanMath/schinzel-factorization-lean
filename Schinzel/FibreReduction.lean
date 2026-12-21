module

public import Schinzel.FibrePlane
public import Schinzel.LiftSectionRank
public import Schinzel.LiftSectionUniform
public import Schinzel.ToricBertini

@[expose] public section

/-!
# The geometry needed for the arithmetic factorization theorem

Only proper intermediate tori enter the induction. There is no choice
of a plane, no height condition, and no constraint on the size of a
basis in the induction hypothesis. The stable factor need only carry
the nontorsion part on each line where the restriction is nonzero.
-/
namespace Schinzel
open Matrix
open scoped Matrix
variable {K : Type*} [Field K] {n s : ℕ} {J : Laurent K n}

def CarriesCore (J : Laurent K n) (V : Rect n s) (H : Laurent K s) : Prop :=
  H ∣ chartPull V J ∧
    ∀ x : Vec s, spec (V *ᵥ x) J ≠ 0 → core (spec (V *ᵥ x) J) ∣ spec x H

def IntermediateFactors (J : Laurent K n) : Prop :=
  Outside (fun a => coordGcd a = 1 → StableAlong J a →
    ∀ s : ℕ, 2 ≤ s → s < n → ∀ (V : Rect n s) (L : Rect s n) (w : Vec s),
      L * V = 1 → V *ᵥ w = a →
      ∃ H : Laurent K s, CarriesCore J V H ∧ StableAlong H w)

theorem intermediate_top {V : Mat n} {w : Vec n} (hv : V.det ≠ 0)
    (hs : StableAlong J (V *ᵥ w)) :
    ∃ H : Laurent K n, CarriesCore J V H ∧ StableAlong H w := by
  refine ⟨pull V J,⟨dvd_rfl,?_⟩,hs.pullback hv⟩
  intro x hx
  rw [spec_pull]
  exact (isCore_core hx).dvd

theorem intermediate_injective {V : Rect n s} {L : Rect s n} (hl : L * V = 1) :
    Function.Injective V.mulVecLin := by
  intro x y he
  have e := congrArg (fun a => L *ᵥ a) (show V *ᵥ x = V *ᵥ y from he)
  simpa only [mulVec_mulVec, hl, one_mulVec] using e

variable [NumberField K]

theorem IntermediateFactors.generic {A : ℕ} (hn : 2 ≤ n) (hj : Irreducible J)
    (hr : FullRank J) (hb : ToricBertiniBound K n A) (h : IntermediateFactors J) :
    GenericSections J := by
  let C := sectionConstant J
  have hC : 1 ≤ C := sectionConstant_pos _
  obtain ⟨T,hT,N,hN⟩ := uniform_section (n := n) ((2+1003*n+1)*A) C (C+2) hC
  have hnz : Outside (fun a => spec a J ≠ 0) :=
    ⟨collisionSet J, fun _ => spec_ne_zero hj.ne_zero⟩
  have hl := outside_radius hn (Filter.eventually_gt_atTop N)
  refine ⟨2*C,T,by omega,hT,(h.and (hnz.and (hl.and (hr.section_factor hn hj)))).mono ?_⟩
  rintro a ⟨ha,hne,hlarge,hfull⟩ hg hs
  obtain ⟨s,Q,B,V,L,w,c,r,hs₀,hs₁,hQ,hQ',_,hL,hw,_,hV,_,he,hc,hc',hrq,hlog,hmb⟩ :=
    hN a hlarge hg
  obtain ⟨H,hcar,hst⟩ : ∃ H : Laurent K s, CarriesCore J V H ∧ StableAlong H w := by
    rcases hs₁.eq_or_lt with hsn | hsn
    · subst s
      have hv : V.det ≠ 0 := by
        have hd := congrArg Matrix.det hL
        rw [det_mul, det_one] at hd
        exact right_ne_zero_of_mul (hd ▸ one_ne_zero)
      exact intermediate_top hv (hw.symm ▸ hs)
    · exact ha hg hs s hs₀ hsn V L w hL hw
  have hf := hfull s V w H (intermediate_injective hL) hw hcar.1 hcar.2
  have hp : spec (V *ᵥ w) J ≠ 0 := hw.symm ▸ hne
  have hp' : chartPull V J ≠ 0 := by
    intro hz
    exact hp (by rw [← spec_chartPull, hz, map_zero])
  have hwid := chartPull_factor_radius hV (show sectionConstant J ≤ Q by unfold C at hQ; omega)
    hp' hcar.1
  have hir := hb.cyclic hs₀ hs₁ (by omega) hf hst he hc hc' hwid hrq
  obtain ⟨F,G,hG,hf',h0,hd,hnG,hm,hbound,hcov,hsize⟩ :=
    section_equations hQ' he hp hcar.1 (hcar.2 w hp) hir
  rw [hw] at hG hf'
  obtain ⟨R,hB⟩ := hmb _ hm hsize
  exact ⟨F,G,B,_,Q,hG,hf',h0,hd,hnG,hm,hbound,hcov,R,hB,hlog⟩

omit [NumberField K] in
theorem ToricBertiniBound.restrict {A : ℕ} (hb : ToricBertiniBound K n A)
    (hs : s ≤ n) : ToricBertiniBound K s A :=
  fun r D hr hrs => hb r D hr (hrs.trans hs)

/-- With the arithmetic input and effective specialization in hand,
only descent to proper intermediate tori remains. -/
theorem theoremA_of_ramification_bertini_intermediate
    (harith : ∀ r : ℕ, 2 ≤ r → r ≤ n →
      ∀ R : Laurent ℚ r, Irreducible R → FullRank R → RationalRamification R)
    {A : ℕ} (hb : ToricBertiniBound K n A)
    (hint : ∀ r : ℕ, 3 ≤ r → r ≤ n →
      ∀ F : Laurent K r, Irreducible F → FullRank F → IntermediateFactors F) :
    TheoremA K n := by
  apply theoremA_of_ramification_and_sections harith
  intro r hr hs F hi hf
  have hn : 2 ≤ r := by omega
  have hd := (lineRamification_of_rational (harith r hn hs) hi hf).discriminants hn hi.ne_zero
  exact ((hint r hr hs F hi hf).generic hn hi hf (hb.restrict hs)).geometric hn hi hf hd

end Schinzel
