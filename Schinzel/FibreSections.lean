module

public import Schinzel.FibrePrimitiveCover
public import Schinzel.FibreDegree

@[expose] public section

/-!
# From the generic fibres of a section to the plane criterion

The distinguished equation need not be primitive in y. A factor
depending only on x has degree at most L and is coprime to the entire
nontorsion part. In particular no multiplicity is lost on passing
to the primitive part.
-/

namespace Schinzel
open Polynomial Real
variable {K : Type*} [Field K] {n : ℕ} {J : Laurent K n}

theorem PlaneData.primitive [NormalizedGCDMonoid K[X]] {f : K[X]} {F G : Polynomial (K[X])}
    {B L m d : ℕ} (D : PlaneData F G f B L m d)
    (hf : f.coeff 0 ≠ 0)
    (hdeg : ∀ H : K[X], Irreducible H → H ∣ f → L < H.natDegree) :
    PlaneData F.primPart G f B L m d ∧ ¬ C X ∣ F.primPart := by
  have hprim : F.primPart.coeff 0 ≠ 0 := fun h =>
    D.constant (X_dvd_iff.mp ((X_dvd_iff.mpr h).trans F.primPart_dvd))
  have hcop : IsCoprime f F.content := by
    apply isCoprime_of_irreducible_dvd
    · rintro ⟨h,_⟩
      exact hf (by rw [h, coeff_zero])
    intro H hi hdiv hcontent
    exact (hdeg H hi hdiv).not_ge ((natDegree_le_of_dvd
      (hcontent.trans (content_dvd_coeff 0)) D.constant).trans (innerDegree_of_dvd D.ambient D.factor D.bound 0))
  refine ⟨⟨hprim,F.primPart_dvd.trans D.factor,D.ambient,
    (natDegree_primPart _).trans D.degree,D.pos,D.bound,D.gap,?_,D.size⟩,?_⟩
  · have hdiv := D.divisor
    rw [F.eq_C_content_mul_primPart, planeSpecialize, eval_mul, eval_C] at hdiv
    exact hcop.dvd_of_dvd_mul_left hdiv
  · intro h
    exact not_isUnit_X (F.isPrimitive_primPart X h)



/-- Only irreducibility over the function field is required here.
The factor F may carry nontrivial x-content. -/
def GenericSections (J : Laurent K n) : Prop :=
  ∃ (C : ℕ) (T : ℝ), 1 ≤ C ∧ 0 < T ∧
    Outside (fun a => coordGcd a = 1 → StableAlong J a →
      ∃ (F G : Polynomial (K[X])) (B L Q : ℕ),
        Associated (spec a J) (planeSpecialize B G).toLaurent ∧
        core (spec a J) ∣ (planeSpecialize B F).toLaurent ∧
        F.coeff 0 ≠ 0 ∧ F ∣ G ∧ G ≠ 0 ∧ 0 < F.natDegree ∧
        (∀ j, (G.coeff j).natDegree ≤ L) ∧
        (∀ q, 0 < q → q ≤ Q → Irreducible
          ((coverPoly (B%q) q F).map (algebraMap K[X] (FractionRing K[X])))) ∧
        PlaneRange F.natDegree B L Q ∧ F.natDegree*B ≤ C*radius a ∧
        log (radius a) ≤ T * log Q)

variable [NumberField K]

theorem GenericSections.geometric (hr : 2 ≤ n) (hi : Irreducible J) (hf : FullRank J)
    (hd : LineDiscriminants J) (h : GenericSections J) : GeometricSections J := by
  let _ : NormalizedGCDMonoid K[X] := Classical.choice inferInstance
  obtain ⟨C,T,hC,hT,h⟩ := h
  obtain ⟨_, _, hw⟩ := hf.core_width hr hi
  refine ⟨C,T,hC,hT,(h.and (hw.and (hd.degree hr hC hT hi.ne_zero))).mono ?_⟩
  rintro a ⟨ha,⟨f,h0,he,_⟩,hdeg⟩ hg hs
  obtain ⟨F,G,B,L,Q,hg',hdv,hF,hFG,hG,hm,hb,hq,R,hmb,hl⟩ := ha hg hs
  have hB : 0 < B :=
    (Nat.mul_pos R.L_pos (pow_pos (by have := R.Q_min; omega) _)).trans_le R.gap
  have hgap : L < B := lt_of_lt_of_le (show L < 2*L by have := R.L_pos; omega)
    (R.scale hm hB).gap
  have D : PlaneData F G f B L F.natDegree f.natDegree :=
    ⟨hF,hFG,hG,rfl,hm,hb,hgap,(RankOne.toLaurent_dvd_iff h0).mp (he.symm.dvd.trans hdv),rfl⟩
  have hlower (H : K[X]) (hir : Irreducible H) (hdiv : H ∣ f) : L < H.natDegree := by
    have hz : H.coeff 0 ≠ 0 := fun e => h0 (X_dvd_iff.mp ((X_dvd_iff.mpr e).trans hdiv))
    have hu := hdeg hg hs _ H Q hg' hir hz ((_root_.map_dvd toLaurent hdiv).trans he.symm.dvd)
      (by have := R.Q_min; omega) hl
    by_contra! hle
    exact hu.not_ge ((Nat.mul_le_mul_right _ hle).trans
      (R.gap.trans ((Nat.le_mul_of_pos_left _ hm).trans hmb)))
  obtain ⟨D',hx⟩ := D.primitive h0 hlower
  refine ⟨f,F.primPart,G,B,L,F.natDegree,Q,h0,he,hg',D',hx,?_,R,hmb,hl⟩
  intro q hpos hq'
  exact cover_irreducible_of_fraction hpos F.isPrimitive_primPart D'.constant
    (by rwa [D'.degree]) (cover_primPart_irreducible (ne_zero_of_natDegree_gt hm)
      (hq q hpos hq'))

end Schinzel
