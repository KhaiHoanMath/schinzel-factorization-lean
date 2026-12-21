module

public import Schinzel.FibreReduction

@[expose] public section

/-!
# A uniform threshold for individual plane sections

For descending rank induction the intermediate chart need not exist on
all lines. We first bound the exceptional set in terms of the fixed
ambient polynomial and two scale constants. On each remaining line any
one section with irreducible generic fibres suffices.
-/

namespace Schinzel

open Polynomial Real

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {J : Laurent K n}

/-- Pointwise version of the generic-fibre criterion. -/
theorem LineDiscriminants.plane_criterion (hd : LineDiscriminants J) (hn : 2 ≤ n)
    (hi : Irreducible J) (hr : FullRank J) {C : ℕ} {T : ℝ} (hC : 1 ≤ C) (hT : 0 < T) :
    Outside (fun a => coordGcd a = 1 → StableAlong J a →
      ∀ (F G : Polynomial (K[X])) (B L Q : ℕ),
        Associated (spec a J) (planeSpecialize B G).toLaurent →
        core (spec a J) ∣ (planeSpecialize B F).toLaurent →
        F.coeff 0 ≠ 0 → F ∣ G → G ≠ 0 → 0 < F.natDegree →
        (∀ j, (G.coeff j).natDegree ≤ L) →
        (∀ q, 0 < q → q ≤ Q → Irreducible
          ((coverPoly (B%q) q F).map (algebraMap K[X] (FractionRing K[X])))) →
        PlaneRange F.natDegree B L Q → F.natDegree*B ≤ C*radius a →
        log (radius a) ≤ T * log Q → Irreducible (core (spec a J))) := by
  let _ : NormalizedGCDMonoid K[X] := Classical.choice inferInstance
  obtain ⟨_,_,hw⟩ := hr.core_width hn hi
  obtain ⟨A,_,hA⟩ := spec_coefficientHeight_bound J
  have hk : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hδ := hd (1 / (2 * (Module.finrank ℚ K : ℝ) * (25550*10^12*T))) (by positivity)
  have hl := outside_radius hn (section_loss (K := K) hC hT A)
  have hdeg := hd.degree hn hC hT hi.ne_zero
  refine (hw.and ((outside_core_nonunit hn hi hr).and
    (hdeg.and (hl.and hδ)))).mono ?_
  rintro a ⟨⟨f,h0,he,_⟩,hu,hdegree,⟨U,hU,hq,hheight,hbound⟩,hD⟩ hg hs
    F G B L Q hspec hdv hF hFG hG hm hb hcov R hmb hlog
  have hB : 0 < B :=
    (Nat.mul_pos R.L_pos (pow_pos (by have := R.Q_min; omega) _)).trans_le R.gap
  have hgap : L < B := lt_of_lt_of_le (show L < 2*L by have := R.L_pos; omega)
    (R.scale hm hB).gap
  have D : PlaneData F G f B L F.natDegree f.natDegree :=
    ⟨hF,hFG,hG,rfl,hm,hb,hgap,(RankOne.toLaurent_dvd_iff h0).mp (he.symm.dvd.trans hdv),rfl⟩
  have hlower (H : K[X]) (hir : Irreducible H) (hdiv : H ∣ f) : L < H.natDegree := by
    have hz : H.coeff 0 ≠ 0 := fun e => h0 (X_dvd_iff.mp ((X_dvd_iff.mpr e).trans hdiv))
    have hlarge := hdegree hg hs _ H Q hspec hir hz ((_root_.map_dvd toLaurent hdiv).trans
      he.symm.dvd) (by have := R.Q_min; omega) hlog
    by_contra! hle
    exact hlarge.not_ge ((Nat.mul_le_mul_right _ hle).trans
      (R.gap.trans ((Nat.le_mul_of_pos_left _ hm).trans hmb)))
  obtain ⟨D',hx⟩ := D.primitive h0 hlower
  have hcoef := hA a _ hspec (planeSpecialize_ne_zero hgap hb hG)
  rw [coefficientHeight_planeSpecialize hgap hb] at hcoef
  have hplane : PlaneSection f L := by
    refine ⟨_,_,_,_,_,Q,U,D',hx,?_,R,hU,hq Q hlog,
      (mul_le_mul_of_nonneg_left hcoef (by positivity)).trans hheight,?_⟩
    · intro q hpos hq'
      exact cover_irreducible_of_fraction hpos F.isPrimitive_primPart D'.constant
        (by rwa [D'.degree]) (cover_primPart_irreducible (ne_zero_of_natDegree_gt hm)
          (hcov q hpos hq'))
    · intro H hH hdiv _ _
      have hz : H.coeff 0 ≠ 0 := fun e => h0 (X_dvd_iff.mp ((X_dvd_iff.mpr e).trans hdiv))
      have hdisc := hD hg hs H hH hz ((_root_.map_dvd toLaurent hdiv).trans he.symm.dvd)
      refine le_trans ?_ (hbound _ _ H hm hB hmb hdisc)
      gcongr
  exact he.symm.irreducible (hplane.irreducible h0 (fun h => hu (he.symm.isUnit h)) hlower)

end Schinzel
