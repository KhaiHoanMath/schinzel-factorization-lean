module

public import Schinzel.SaturatedLines
public import Schinzel.DegreeEscape
public import Schinzel.ReciprocalFactors

@[expose] public section

/-!
# A necessary and sufficient obstruction with growing degrees

If the line assertion fails, one fixed absolutely irreducible equation
with full support lattice suffices. Both sides of a split have unbounded
degree, even when the content is held fixed at one, a prime, or four.
-/

noncomputable section
namespace Schinzel
open Polynomial

universe u
variable {K : Type u} [Field K] [NumberField K] {n : ℕ} {Q : Laurent K n}

/-- The same equation and the same content work for every threshold.
Stability is imposed over the algebraic closure.
The shorter factor is irreducible. The complementary degree is at least
as large, and both hence tend to infinity. -/
def GrowingSplits (Q : Laurent K n) (m : ℕ) : Prop :=
  ∀ D : ℕ, ∃ a : Vec n, NoShortRelation D a ∧ coordGcd a = m ∧ StableAlong (geometric Q) a ∧
    ∃ f q : K[X], f.coeff 0 ≠ 0 ∧ Associated (core (spec a Q)) f.toLaurent ∧
      Irreducible q ∧ q ∣ f ∧ D < q.natDegree ∧ 2 * q.natDegree ≤ f.natDegree

theorem no_growing_splits_iff (hn : 2 ≤ n) (hi : Irreducible Q) (hr : FullRank Q) (m : ℕ) :
    ¬ GrowingSplits Q m ↔ Outside (fun a => coordGcd a = m → StableAlong (geometric Q) a →
      Irreducible (core (spec a Q))) := by
  constructor
  · intro h
    unfold GrowingSplits at h
    push Not at h
    obtain ⟨D, h⟩ := h
    obtain ⟨_, _, hw⟩ := hr.core_width hn hi
    have hd : Outside (fun a : Vec n => NoShortRelation D a) :=
      (eventually_generic_iff _).mpr ⟨D, fun _ ha => ha⟩
    refine ((hd.and hw).and ((outside_core_nonunit hn hi hr).and
      (outside_factor_degree hn hi hr D))).mono ?_
    rintro a ⟨⟨ha, f, hf, he, _⟩, hu, hdeg⟩ hm hs
    by_contra hbad
    obtain ⟨q, hq, hdq, hsmall⟩ := small_ordinary_factor hf (fun h => hu (he.symm.isUnit h))
      (fun h => hbad (he.symm.irreducible h))
    have h0 : q.coeff 0 ≠ 0 := by
      obtain ⟨g, rfl⟩ := hdq
      rw [coeff_zero_eq_eval_zero, eval_mul, ← coeff_zero_eq_eval_zero] at hf
      exact left_ne_zero_of_mul hf
    have hl := hdeg q hq h0 ((_root_.map_dvd toLaurent hdq).trans he.symm.dvd)
    exact (h a ha hm hs f q hf he hq hdq hl).not_ge hsmall
  · intro h hs
    obtain ⟨D, hD⟩ := (eventually_generic_iff _).mp h
    obtain ⟨a, ha, hm, ht, f, q, h0, he, hq, hdq, _, hsmall⟩ := hs D
    have hf := (RankOne.toLaurent_irreducible_iff h0).mp (he.irreducible (hD a ha hm ht))
    have hle := natDegree_le_of_dvd (hq.dvd_symm hf hdq) hq.ne_zero
    have hh := hq.natDegree_pos
    omega

theorem coordGcd_nat_smul (t : ℕ) (a : Vec n) :
    coordGcd ((t : ℤ) • a) = t * coordGcd a := by
  simp only [coordGcd, Pi.smul_apply, smul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast,
    Finset.gcd_mul_left, normalize_eq]

/-- For bounded contents the one-variable test only needs the scales
one, prime, and four. The exceptional set is taken before choosing
the direction. -/
theorem bounded_of_no_growing_splits (hn : 2 ≤ n) (hi : Irreducible Q) (hr : FullRank Q)
    (h : ∀ m : ℕ, m = 1 ∨ m.Prime ∨ m = 4 → ¬ GrowingSplits Q m) (M : ℕ) :
    Outside (fun a => coordGcd a ≤ M → StableAlong (geometric Q) a → Irreducible (core (spec a Q))) := by
  have hall : Outside (fun a => ∀ t ∈ Finset.Icc 1 M, (t = 1 ∨ t.Prime ∨ t = 4) →
      coordGcd a = 1 → StableAlong (geometric Q) ((t : ℤ) • a) →
      Irreducible (core (spec ((t : ℤ) • a) Q))) := by
    apply Outside.all
    intro t ht
    by_cases hc : t = 1 ∨ t.Prime ∨ t = 4
    · obtain ⟨S, hS⟩ := (no_growing_splits_iff hn hi hr t).mp (h t hc)
      have ht0 : t ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp ht).1
      refine ⟨S, fun a ha _ ha1 => hS _ ((generic_smul_iff
        (Int.natCast_ne_zero.mpr ht0)).mpr ha) ?_⟩
      rw [coordGcd_nat_smul, ha1, mul_one]
    exact ⟨∅, fun _ _ hh => (hc hh).elim⟩
  have hz : Outside (fun a => spec a Q ≠ 0) :=
    ⟨collisionSet Q, fun _ => spec_ne_zero hi.ne_zero⟩
  obtain ⟨S, hS⟩ := hall.and hz
  let v : Vec n := fun _ => 1
  have hv : v ≠ 0 := fun he => one_ne_zero (congrFun he ⟨0, by omega⟩)
  refine ⟨insert v S, fun a ha hm hs => ?_⟩
  have ha0 : a ≠ 0 := by
    intro he
    apply ha v (Finset.mem_insert_self ..) hv
    rw [he, dotProduct_zero]
  obtain ⟨hg, b, hb, he⟩ := primitive_decomposition ha0
  have hgb : Generic S b := (generic_smul_iff (Int.natCast_ne_zero.mpr hg.ne')).mp
    (by rw [← he]; exact fun _ hw => ha _ (Finset.mem_insert_of_mem hw))
  obtain ⟨ht, hne⟩ := hS b hgb
  rw [he] at hs ⊢
  have h1 := ht 1 (Finset.mem_Icc.mpr ⟨le_rfl, hg.trans_le hm⟩) (.inl rfl) hb
    (hs.of_dvd (one_dvd _))
  simp only [Nat.cast_one, one_smul] at h1
  obtain ⟨N, _, hN⟩ := finite_core_test hne h1
  exact (hN _ hg).mpr fun t hd _ hc =>
    ht t (Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd hg, (Nat.le_of_dvd hg hd).trans hm⟩)
      hc hb (hs.of_dvd hd)

/-- A criterion for Theorem A in all number fields through dimension n.
The test equation is absolutely irreducible, with support differences
generating the lattice. The content does not vary with the threshold. -/
theorem theoremA_iff_no_growing_splits :
    (∀ (K : Type u) [Field K] [NumberField K], TheoremA K n) ↔
      (∀ (K : Type u) [Field K] [NumberField K], ∀ r : ℕ, 2 ≤ r → r ≤ n →
        ∀ Q : Laurent K r, Irreducible (geometric Q) → SaturatedSupport Q →
          ∀ m : ℕ, m = 1 ∨ m.Prime ∨ m = 4 → ¬ GrowingSplits Q m) := by
  rw [theoremA_iff_saturated_lines]
  constructor
  · intro h E _ _ r h2 hr Q hi hs m _
    apply (no_growing_splits_iff h2 (irreducible_of_geometric hi) hs.fullRank m).mpr
    exact (h E r h2 hr Q hi hs m).mono fun _ ha he => ha he.le
  intro h E _ _ r h2 hr Q hi hs
  exact bounded_of_no_growing_splits h2 (irreducible_of_geometric hi) hs.fullRank
    (h E r h2 hr Q hi hs)

end Schinzel
