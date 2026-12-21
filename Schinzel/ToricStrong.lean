module

public import Schinzel.ToricStrongPlane
public import Schinzel.RamSimpleScale

@[expose] public section

/-!
# Primitive lines on varying intermediate tori

The chart and its retained polynomial can vary. The ambient arithmetic
bound and the effective toric specialization exponent are the only
inputs. We choose the exceptional set before the chart, and require
a polynomial gap between its entry bound and the shortest relation
of the direction inside the chart.
-/

namespace Schinzel

open Matrix Real SectionLift

variable {K : Type*} [Field K] [NumberField K] {n A : ℕ} {J : Laurent K n}

/-- Primitive form of the line assertion of Section 7.4. -/
theorem LineDiscriminants.strongPrimitiveLines (hd : LineDiscriminants J)
    (hn : 2 ≤ n) (hj : Irreducible J) (hr : FullRank J) (hb : ToricBertiniBound K n A) :
    StrongPrimitiveLines J := by
  intro P
  let C := sectionConstant J
  have hC : 1 ≤ C := sectionConstant_pos J
  let R := (2+1003*n+1)*A
  let k := cost n R
  have hk : 0 < k := cost_pos n R
  let E := 2*k*P+1
  obtain ⟨q,hq⟩ := volume_cutoff E
  let q₀ := 240+q+4*C+8*C*n
  have h₀ : 2 ≤ q₀ := by unfold q₀; omega
  have hnz : Outside (fun a => spec a J ≠ 0) :=
    ⟨collisionSet J,fun _ => spec_ne_zero hj.ne_zero⟩
  have htest := hd.plane_criterion hn hj hr (show 1 ≤ 2*C by omega)
    (show (0:ℝ) < E by unfold E; positivity)
  obtain ⟨N,hN⟩ := (eventually_generic_iff _).mp (hnz.and htest)
  let H := N+(q₀^k)^P+1
  refine ⟨k,H,?_⟩
  intro s T M V L w G hs hs' _ _ _ hv _ hT hrel hsize ha hf hcar hsw hst hg
  have hlarge := ha.lt_radius hn (by unfold H; omega)
  have hrel' : NoShortRelation N (V *ᵥ w) :=
    fun v hne h => ha v hne fun i => (h i).trans (by unfold H; omega)
  obtain ⟨hp,hcriterion⟩ := hN _ hrel'
  have he : primitivePart (V *ᵥ w) = V *ᵥ w := by
    simpa only [hg,Nat.cast_one,one_smul] using coordGcd_smul_primitivePart (V *ᵥ w)
  rw [he] at hsize
  have hM : q₀^k ≤ M := by
    by_contra! h
    have := hsize.trans (Nat.pow_le_pow_left h.le P)
    unfold H at hlarge
    omega
  obtain ⟨Q,hQ,hT',hM₁,hM₂⟩ := choose_order hk hT h₀ hM
  unfold q₀ at hQ
  have hpos : 0 < Q := by omega
  have hV : entryBound Q V := fun i j => (hv i j).trans hT'
  obtain ⟨hl,hvol⟩ := hq Q (by omega)
  have hpow : radius (V *ᵥ w) ≤ Q^E := by
    unfold E
    exact (hsize.trans (Nat.pow_le_pow_left hM₂ _)).trans
      (by rw [← pow_mul]; exact Nat.pow_le_pow_right hpos (by omega))
  obtain ⟨B,c,r,_,her,hc,hc',hrq,hplane⟩ :=
    section_at_scale (A := R) hs hs' hC (by omega) (by omega) (by omega)
      hV rfl hl hvol hpow hM₁ hrel
  have hneq : chartPull V J ≠ 0 := by
    intro hz
    exact hp (by rw [← spec_chartPull,hz,map_zero])
  have hwid := chartPull_factor_radius hV
    (show sectionConstant J ≤ Q from show C ≤ Q by omega) hneq hcar.1
  have hir := hb.cyclic hs hs' (by omega) hf hsw her hc hc' hwid hrq
  obtain ⟨F,G',hG,hcore,h0,hdiv,hg',hm,hbound,hcov,hmb⟩ :=
    section_equations hpos her hp hcar.1 (hcar.2 w hp) hir
  obtain ⟨hR,hB⟩ := hplane _ hm hmb
  apply hcriterion hg hst _ _ B _ Q hG hcore h0 hdiv hg' hm hbound hcov hR hB
  rw [← log_pow]
  have hpa : 0 < radius (V *ᵥ w) := Nat.zero_le H |>.trans_lt hlarge
  exact log_le_log (by positivity) (by exact_mod_cast hpow)

end Schinzel
