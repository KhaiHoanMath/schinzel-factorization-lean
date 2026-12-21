module

public import Schinzel.RankInductionLine

@[expose] public section

/-!
# Irreducibility by comparison with the intermediate equation

The old direction supplies a stable equation on the intermediate
lattice. We preserve its stability and that of the original equation
simultaneously, using the product of their two isogeny moduli.
-/

namespace Schinzel.RankInduction
open Matrix
open scoped Matrix

variable {n r s A p k H Y M T : ℕ} {K : Type*} [Field K] {J : Laurent K n}

lemma section_nonzero {U : Rect n r} {u : Vec r} (h : spec (U *ᵥ u) J ≠ 0) :
    chartPull U J ≠ 0 := fun hz => h (by rw [← spec_chartPull,hz,map_zero])

lemma stable_irreducible {G : Laurent K s} {w : Vec s} (h : StableAlong G w) :
    Irreducible G := by
  simpa using h 1 (by simp) ⟨w,by simp⟩

variable [CharZero K]

theorem compare (ht : DetectionAt J p H) (hp : 1 ≤ p)
    (hl : LinesAt J (direction_cost n A p) k Y)
    (hne : ∀ x, NoShortRelation Y x → spec x J ≠ 0)
    (hj : Irreducible J) (hjr : FullRank J)
    {U : Rect n r} {V : Rect n s} {W : Rect s r} {L : Rect s n} {u : Vec r}
    {G : Laurent K s} {Q : Laurent K r}
    (hr : 2 ≤ r) (hrn : r ≤ n) (hs : 2 ≤ s) (hsn : s ≤ n)
    (hm : 3 ≤ M) (hn : n ≤ M) (hd : 3^n ≤ M) (hh : H ≤ M)
    (hf : n.factorial ≤ M) (hc : sectionConstant J ≤ M) (he : modulus hjr ≤ M)
    (ht₀ : 1 ≤ T) (ht₁ : T ≤ M) (htk : T^k ≤ M) (hy : n*T*Y ≤ M)
    (hu : U = V*W) (hu' : entryBound (M^(cost n A)) U)
    (hLV : L*V = 1) (hv : entryBound T V) (hL : entryBound T L)
    (hw : entryBound (M^(cost n A)) W) (hrows : NoShortRows M W)
    (ha : NoShortRelation Y (U *ᵥ u)) (hsta : StableAlong J (U *ᵥ u))
    (hg : FullRank G) (hcg : CarriesCore J V G) (hstg : StableAlong G (W *ᵥ u))
    (hq : AllVisible Q) (hcq : CarriesCore J U Q) : Irreducible Q := by
  let e := modulus hjr * modulus hg
  have hej : 0 < modulus hjr :=
    (Smith.uniform_list_second.{_,0,0} (F := J) (by omega) hjr).1
  have heg : 0 < modulus hg :=
    (Smith.uniform_list_second.{_,0,0} (F := G) hs hg).1
  have hu₀ := hne _ ha
  have hv₀ : chartPull V J ≠ 0 :=
    section_nonzero (u := W *ᵥ u) (by rwa [mulVec_mulVec,← hu])
  have hbound : e ≤ M^(cost n A) :=
    (Nat.mul_le_mul_left _ (chartPull_modulus_bound hs hv hv₀ hcg.1 hg)).trans
      (joint_modulus_size hsn (by omega) hf ht₁ hc he)
  obtain ⟨d,hcong,htest,hb,ha',hsize⟩ := choose_line ht hp hr hrn hsn hm hn hd hh
    (show 0 < e from Nat.mul_pos hej heg) hbound hu hu' hv hw hrows hy ha (section_nonzero hu₀)
  have hJ : StableAlong J (U *ᵥ d) := stableAlong_congr hj hjr
    (fun i => congruent_of_dvd (dvd_mul_right _ _) (mulVec_congruent U hcong i).symm) hsta
  have hG : StableAlong G (W *ᵥ d) := stableAlong_congr (stable_irreducible hstg) hg
    (fun i => congruent_of_dvd (dvd_mul_left _ _) (mulVec_congruent W hcong i).symm) hstg
  apply htest.carrier hq hcq (hne _ ha')
  rw [hu,← mulVec_mulVec] at hJ ha' hsize ⊢
  exact hl s T M V L (W *ᵥ d) G hs hsn ht₀ (by omega) hLV hv hL htk hb hsize
    ha' hg hcg hG hJ

end Schinzel.RankInduction
