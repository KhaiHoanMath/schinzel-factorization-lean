module

public import Schinzel.Equivalence
public import Schinzel.GaussLine
public import Schinzel.GaussPower
public import Schinzel.IntegralUnit
public import Schinzel.SmythThreshold

@[expose] public section

/-!
# The exceptional prime and the absolute minimal polynomial

The finite places give a uniform integrality threshold on every nonzero
line. At the infinite places a uniform bound on the measure of a factor
becomes a bound tending to one on a power root. The two arguments apply
to the same element of the root field.
-/

noncomputable section
namespace Schinzel
open Polynomial NumberField

universe u
variable {K : Type u} [Field K] [NumberField K] {n : ℕ} {J : Laurent K n}

/-- Above a single cutoff depending on J, a power root in the root
field of a factor of any nonzero specialization is an algebraic integer. -/
theorem integral_cutoff (J : Laurent K n) :
    ∃ N : ℕ, ∀ {a : Vec n}, spec a J ≠ 0 →
      ∀ {f : K[X]} [Fact (Irreducible f)], f.coeff 0 ≠ 0 → f.toLaurent ∣ spec a J →
      ∀ {p : ℕ} {z : AdjoinRoot f}, N < p → z ^ p = AdjoinRoot.root f → IsIntegral ℤ z := by
  obtain ⟨B, _, hb⟩ := gauss_divisor_bound J
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt B (by norm_num : (1 : ℝ) < 2)
  refine ⟨N, ?_⟩
  intro a ha f hf hc hd p z hp hz
  let _ : Module.Finite K (AdjoinRoot f) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis hf.out.ne_zero).basis
  refine isIntegral_of_finite_coeff (minpoly.monic (IsIntegral.of_finite K z)) ?_ (minpoly.aeval K z)
  intro v i
  by_contra! hi
  have ht := (two_le_finitePlace hi).trans (le_gauss v (minpoly K z) i)
  have h := hb a ha f hc hd v
  rw [gauss_root_pow_general hz, mul_comm B] at h
  have hv := v.val.pos (leadingCoeff_ne_zero.mpr hf.out.ne_zero)
  exact hN.not_ge ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hp.le).trans
    ((pow_le_pow_left₀ (by norm_num) ht p).trans ((mul_le_mul_iff_right₀ hv).mp h)))

omit [NumberField K] in
theorem core_power_injective {a : Vec n} (hs : spec a J ≠ 0)
    {f : K[X]} [hf : Fact (Irreducible f)] (h0 : f.coeff 0 ≠ 0)
    (hfa : Associated (core (spec a J)) f.toLaurent) {p : ℕ} {z : AdjoinRoot f}
    (hz : z ^ p = AdjoinRoot.root f) : Function.Injective (fun k : ℕ => z ^ k) := by
  have hn : RankOne.NonTorsion f := by
    apply RankOne.ordinary_nontorsion hfa
    rintro (_ | j) h
    · omega
    · intro hdiv
      exact (hfa.symm.irreducible (RankOne.toLaurent_irreducible hf.out h0)).not_isUnit
        (((isCore_core hs).free j).isUnit_of_dvd hdiv)
  have hinj : Function.Injective (fun k : ℕ => z ^ k) := by
    intro i j he
    apply RankOne.root_powers_injective hf.out h0 hn
    change z ^ i = z ^ j at he
    dsimp only
    rw [← hz, pow_right_comm z p i, he, pow_right_comm]
  exact hinj

/-- A power root whose absolute minimal polynomial is reciprocal and has
Mahler measure strictly below δ. The injectivity clause excludes torsion. -/
structure SmallReciprocalUnit {L : Type*} [Field L] (z : L) (δ : ℝ) : Prop where
  ne : z ≠ 0
  powers : Function.Injective (fun k : ℕ => z ^ k)
  integral : IsIntegral ℤ z
  inv_integral : IsIntegral ℤ z⁻¹
  reciprocal : Associated (minpoly ℤ z) (minpoly ℤ z).reverse
  small : ((minpoly ℤ z).map (algebraMap ℤ ℂ)).mahlerMeasure < δ

theorem large_prime_shape (hJ : J ≠ 0) {δ : ℝ} (hδ : 1 < δ) :
    ∃ N : ℕ, Outside (fun a => ∀ (f : K[X]) [Fact (Irreducible f)], f.coeff 0 ≠ 0 →
      Associated (core (spec a J)) f.toLaurent → IsOfFinOrder (f.coeff 0 / f.leadingCoeff) →
      ∀ (p : ℕ) (z : AdjoinRoot f), p.Prime → N < p →
        z ^ p = AdjoinRoot.root f → SmallReciprocalUnit z δ) := by
  obtain ⟨B, hb⟩ := integral_cutoff J
  obtain ⟨M, hm⟩ := mahler_prime_cutoff hJ 2 (by norm_num : (1 : ℝ) < 5 / 4)
  obtain ⟨R, hr⟩ := mahler_prime_cutoff hJ 1 hδ
  refine ⟨max B (max M R), collisionSet J, ?_⟩
  intro a ha f hf h0 hfa ht p z hp hN hz
  simp only [max_lt_iff] at hN
  have hs := spec_ne_zero hJ ha
  have hd := hfa.symm.dvd.trans (isCore_core hs).dvd
  have hi := hb hs h0 hd hN.1 hz
  have hx : IsIntegral ℤ (AdjoinRoot.root f) := hz ▸ hi.pow p
  have hu := (integral_pair_of_root_power ht hx hp.pos hz).2
  have hinj := core_power_injective hs h0 hfa hz
  have hnz : z ≠ 0 := by
    intro h
    have he : (1 : ℕ) = 2 := hinj (by simp [h])
    omega
  let _ := charZero_of_injective_algebraMap (algebraMap K (AdjoinRoot f)).injective
  refine ⟨hnz, hinj, hi, hu, ?_, ?_⟩
  · by_contra h
    exact hN.2.1.not_ge (hm ha h0 hd hz hi (integral_unit_nonreciprocal_mahler hnz hi hu h))
  · by_contra! h
    exact hN.2.2.not_ge (hr ha h0 hd hz hi (by rwa [pow_one]))

/-- Uniformity is needed only for power roots of arbitrarily small
measure. The permitted neighbourhood of 1 may depend on J. -/
def SmallUnitBound (J : Laurent K n) : Prop :=
  ∃ δ : ℝ, 1 < δ ∧ ∃ N : ℕ, Outside (fun a => coordGcd a = 1 → StableAlong J a →
    ∀ (f : K[X]) [Fact (Irreducible f)], f.coeff 0 ≠ 0 →
      Associated (core (spec a J)) f.toLaurent →
      IsOfFinOrder (f.coeff 0 / f.leadingCoeff) →
      ∀ (p : ℕ) (z : AdjoinRoot f), p.Prime → z ^ p = AdjoinRoot.root f →
        SmallReciprocalUnit z δ → p ≤ N)

theorem torsion_iff_small_units (hJ : J ≠ 0) :
    TorsionRatioBound J ↔ SmallUnitBound J := by
  constructor
  · rintro ⟨N, h⟩
    exact ⟨2, by norm_num, N, h.mono fun _ ha hg hs f hf h0 he ht p z hp hz _ =>
      ha hg hs f hf.out h0 he ht p hp z hz⟩
  rintro ⟨δ, hδ, N, h⟩
  obtain ⟨M, hm⟩ := large_prime_shape hJ hδ
  refine ⟨max N M, (h.and hm).mono ?_⟩
  rintro a ⟨ha, hb⟩ hg hs f hf h0 he ht p hp z hz
  let _ : Fact (Irreducible f) := ⟨hf⟩
  rcases le_or_gt p M with hle | hlt
  · exact hle.trans (le_max_right _ _)
  exact (ha hg hs f h0 he ht p z hp hz (hb f h0 he ht p z hp hlt hz)).trans (le_max_left _ _)

/-- A restricted form of Lehmer's lower bound, used only as an
explicit hypothesis in the conditional implication below. -/
def ReciprocalLehmer : Prop :=
  ∃ δ : ℝ, 1 < δ ∧ ∀ (L : Type u) [Field L] [CharZero L] (z : L),
    ¬ SmallReciprocalUnit z δ

theorem theoremA_of_primitive_and_lehmer (hl : ∀ r : ℕ, 2 ≤ r → r ≤ n → PrimitiveLines K r)
    (hh : ReciprocalLehmer.{u}) : TheoremA K n := by
  obtain ⟨δ, hδ, h⟩ := hh
  apply theoremA_of_primitive_and_torsion hl
  intro r _ _ J hj _
  apply (torsion_iff_small_units hj.ne_zero).mpr
  refine ⟨δ, hδ, 0, ∅, ?_⟩
  intro a _ _ _ f hf _ _ _ p z _ _ hu
  let _ := charZero_of_injective_algebraMap (algebraMap K (AdjoinRoot f)).injective
  exact (h _ z hu).elim

end Schinzel
