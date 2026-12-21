module

public import Schinzel.IntermediatePuiseux

@[expose] public section

/-!
# The finite orbit of a Puiseux root

Coordinate rescalings by m-th roots of unity preserve the polynomial
after m-th power substitution. Their orbit on any chosen formal root
is a nonempty set of cardinality at most the polynomial degree.
-/

namespace Schinzel.Toric.FormalSheet
open MvPowerSeries Finset

variable {σ K : Type*} [Field K] {m : ℕ} {f : MvPowerSeries σ K}
    {a : σ → K} {P : Polynomial (MvPowerSeries σ K)}

def deck (m : ℕ) (a : σ → K) : Prop := ∀ i, a i ^ m = 1

lemma deck.nonzero (ha : deck m a) (hm : m ≠ 0) (i : σ) : a i ≠ 0 := by
  intro he
  have h := ha i
  simp [he,hm] at h

lemma deck.injective (ha : deck m a) (hm : m ≠ 0) : Function.Injective (rescale a) := by
  intro f g h
  have hh := congrArg (rescale a⁻¹) h
  have he : a * a⁻¹ = 1 := funext fun i => mul_inv_cancel₀ (ha.nonzero hm i)
  simpa only [rescale_rescale,he,rescale_one,RingHom.id_apply] using hh

lemma deck.coeff_ne (ha : deck m a) (hm : m ≠ 0) {n : σ →₀ ℕ} (h : coeff n f ≠ 0) :
    coeff n (rescale a f) ≠ 0 := by
  rw [coeff_rescale]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (ha.nonzero hm i)) h

lemma deck.fixed (ha : deck m a) (hm : m ≠ 0) (f : MvPowerSeries σ K) :
    rescale a (expand m hm f) = expand m hm f := by
  apply MvPowerSeries.ext
  intro n
  rw [coeff_rescale]
  by_cases hn : coeff n (expand m hm f) = 0
  · rw [hn,mul_zero]
  refine (congrArg (· * coeff n (expand m hm f)) ?_).trans (one_mul _)
  apply Finset.prod_eq_one
  intro i _
  have hd : m ∣ n i := by
    by_contra h
    exact hn (coeff_expand_of_not_dvd m hm f h)
  obtain ⟨k,hk⟩ := hd
  change a i ^ n i = 1
  rw [hk,pow_mul,ha i,one_pow]

lemma deck.root (ha : deck m a) (hm : m ≠ 0)
    (hf : (P.map (expand m hm).toRingHom).IsRoot f) :
    (P.map (expand m hm).toRingHom).IsRoot (rescale a f) := by
  have he : (rescale a).comp (expand m hm).toRingHom = (expand m hm).toRingHom :=
    RingHom.ext fun g => ha.fixed hm g
  have hh := congrArg (rescale a) hf
  unfold Polynomial.IsRoot at *
  rwa [map_zero,← Polynomial.eval_map_apply,Polynomial.map_map,he] at hh

def orbit (m : ℕ) (f : MvPowerSeries σ K) (S : Finset (MvPowerSeries σ K)) : Prop :=
  ∀ g, g ∈ S ↔ ∃ a : σ → K, deck m a ∧ rescale a f = g

theorem exists_orbit (hP : P ≠ 0) (hm : m ≠ 0)
    (hf : (P.map (expand m hm).toRingHom).IsRoot f) :
    ∃ S, orbit m f S ∧ 0 < S.card ∧ S.card ≤ P.natDegree := by
  classical
  let _ : IsDomain (MvPowerSeries σ K) := NoZeroDivisors.to_isDomain _
  let Q := P.map (expand m hm).toRingHom
  let S := Q.roots.toFinset.filter fun g => ∃ a : σ → K, deck m a ∧ rescale a f = g
  have hi : Q ≠ 0 := (Polynomial.map_ne_zero_iff (expand_injective hm)).mpr hP
  have hs : orbit m f S := by
    intro g
    unfold S
    rw [mem_filter]
    refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
    obtain ⟨a,ha,rfl⟩ := h
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hi).mpr (ha.root hm hf))
  refine ⟨S,hs,Finset.card_pos.mpr ⟨f,(hs f).mpr ⟨1,fun i => one_pow _,by simp⟩⟩,?_⟩
  exact (card_le_card (filter_subset _ _)).trans
    ((Multiset.toFinset_card_le Q.roots).trans ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le))

end Schinzel.Toric.FormalSheet
