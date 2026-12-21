module

public import Schinzel.DetectWindow
public import Schinzel.RankInductionInputs
public import Schinzel.PowerFlip

@[expose] public section

/-!
# Upper and lower degrees on a separated test line

A lower bound on the projections of short vectors forces every
nonunit factor to retain large width. The upper bound is applied
after translating the support, so it too depends only on differences.
-/
namespace Schinzel
open LaurentPolynomial Matrix Module
open scoped Polynomial Matrix
variable {K : Type*} [Field K] [NumberField K] {r n D b p : ℕ}
    {R : Laurent K r} {d : Vec r}

theorem test_degree_lower (hi : Irreducible R)
    (hw : ∀ u ∈ R.coeff.support, ∀ v ∈ R.coeff.support, radius (u-v) ≤ D^2)
    (hs : ∀ v : Vec r, v ≠ 0 → radius v ≤ D^2 → radius d ≤ D^b * (v ⬝ᵥ d).natAbs)
    (hd : 0 < radius d) :
    spec d R ≠ 0 ∧ ∃ f : K[X], f.coeff 0 ≠ 0 ∧ Associated f.toLaurent (spec d R) ∧
      radius d ≤ D^b * f.natDegree := by
  have hg : Generic (collisionSet R) d := by
    intro v hv hn he
    obtain ⟨x,hx,hxy⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hxy
    have h := hs _ hn (hw x hx y hy)
    rw [he,Int.natAbs_zero,mul_zero] at h
    exact hd.not_ge h
  have hn := spec_ne_zero hi.ne_zero hg
  obtain ⟨f,z,hf,he⟩ := exists_ordinary_shift hn
  refine ⟨hn,f,hf,by rw [he]; exact associated_mul_unit_right _ _ (isUnit_T _),?_⟩
  have hpair := pow_dvd_lt_support (m := 1) hi.ne_zero hi.not_isUnit (by rw [pow_one])
  obtain ⟨u,hu,v,hv,hne⟩ := Finset.one_lt_card.mp hpair
  have hdeg (w : Vec r) (h : w ∈ R.coeff.support) :
      z ≤ line d w ∧ line d w ≤ f.natDegree + z := by
    have hm : line d w ∈ (spec d R).coeff.support := by
      rw [spec_support_eq_image hg]
      exact Finset.mem_image_of_mem _ h
    rw [he,Finsupp.mem_support_iff,T,AddMonoidAlgebra.coeff_mul_single_apply,
      mul_one,← Finsupp.mem_support_iff,support_coeff_toLaurent] at hm
    obtain ⟨j,hj,hj'⟩ := Finset.mem_map.mp hm
    rw [Nat.castEmbedding_apply] at hj'
    have := Polynomial.le_natDegree_of_mem_supp j hj
    omega
  refine (hs _ (sub_ne_zero.mpr hne) (hw u hu v hv)).trans (Nat.mul_le_mul_left _ ?_)
  rw [sub_dotProduct]
  change (line d u - line d v).natAbs ≤ _
  have := hdeg _ hu
  have := hdeg _ hv
  omega

theorem test_degree_upper {L : ℕ} (hr : r ≤ n) (hD : 2 ≤ D)
    (hK : 2 * finrank ℚ K * n ≤ D) (hl : radius d ≤ D^L)
    (hR : R ∈ window K r (D^2)) (hn : spec d R ≠ 0)
    {f : K[X]} (hf : f.coeff 0 ≠ 0) (he : Associated f.toLaurent (spec d R)) :
    finrank ℚ K * f.natDegree < D^(L+4) := by
  have hb : R.coeff.support.sup radius ≤ D^2 :=
    Finset.sup_le fun v hv => Finset.sup_le fun i _ => mem_window.mp hR _ hv i
  calc
    _ ≤ finrank ℚ K * (2 * (r * R.coeff.support.sup radius) * radius d) :=
      Nat.mul_le_mul_left _ (natDegree_le_spec_width hn hf he.dvd)
    _ = 2 * finrank ℚ K * r * R.coeff.support.sup radius * radius d := by ring
    _ ≤ D * D^2 * D^L :=
      Nat.mul_le_mul (Nat.mul_le_mul ((Nat.mul_le_mul_left _ hr).trans hK) hb) hl
    _ = D^(L+3) := by rw [pow_add]; ring
    _ < D^(L+4) := Nat.pow_lt_pow_right hD (by omega)

end Schinzel
