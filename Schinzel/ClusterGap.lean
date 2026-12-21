module

public import Schinzel.RootGap
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

/-!
# Separation of clusters at a fixed place

For a fixed base of absolute value greater than one, a vanishing sum
of powers has two terms at bounded distance in the exponent. Merging
these terms gives only finitely many new coefficient vectors. Induction
therefore gives a uniform bound even when some partial sums vanish.
-/

noncomputable section
namespace Schinzel
open scoped Classical
variable {E : Type*} [Field E] {n : ℕ} {z : Eˣ}

namespace ClusterGap

/-- Choose a common upper bound on witnesses drawn from a finite family. -/
private theorem uniform {ι : Type*} (s : Finset ι) {P : ι → ℕ → Prop}
    (h : ∀ i ∈ s, ∃ N, P i N) :
    ∃ M : ℕ, ∀ i ∈ s, ∃ N ≤ M, P i N := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨N, hN⟩ := h i (Finset.mem_insert_self ..)
    obtain ⟨M, hM⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    refine ⟨max N M, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ⟨N, le_max_left .., hN⟩
    obtain ⟨k, hk, hp⟩ := hM j hj
    exact ⟨k, hk.trans (le_max_right ..), hp⟩

theorem close_pair (ν : AbsoluteValue E ℝ) (hν : 1 < ν (z : E))
    (s : Finset (Vec n)) (hs : s.Nonempty) (c : Vec n → E) (hc : ∀ v ∈ s, c v ≠ 0) :
    ∃ M : ℕ, ∀ a : Vec n, (∑ v ∈ s, c v * (z : E) ^ line a v) = 0 →
      ∃ v ∈ s, ∃ w ∈ s, v ≠ w ∧ (line a v - line a w).natAbs ≤ M := by
  let f := fun v => if v ∈ s then c v else 0
  let J : Laurent E n := AddMonoidAlgebra.ofCoeff
    (Finsupp.onFinset s f (by intro v hv; by_contra h; simp [f, h] at hv))
  have hcoeff (v : Vec n) : J.coeff v = f v := rfl
  have hsupport : J.coeff.support = s := by
    ext v
    rw [Finsupp.mem_support_iff, hcoeff]
    by_cases hv : v ∈ s
    · simp [f, hv, hc v hv]
    · simp [f, hv]
  have hJ : J ≠ 0 := by
    intro h
    simp [h] at hsupport
    exact hs.ne_empty hsupport.symm
  obtain ⟨B, hB⟩ := ((s ×ˢ s).finite_toSet.image
    (fun p => ν (c p.1 / c p.2))).bddAbove
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (s.card * max 1 B) hν
  refine ⟨M, fun a ha => ?_⟩
  by_contra! hsep
  apply hM.not_ge
  rw [← hsupport]
  apply root_gap_bound (a := a) (φ := RingHom.id E) hJ _ _ (le_max_left _ _)
  · intro v hv w hw
    rw [hsupport] at hv hw
    simp only [RingHom.id_apply, hcoeff, f, ite_eq_left hv, ite_eq_left hw]
    exact (hB ⟨(v,w), Finset.mem_product.mpr ⟨hv, hw⟩, rfl⟩).trans (le_max_right ..)
  · rw [hsupport]
    exact fun v hv w hw h => (hsep v hv w hw h).le
  · rw [eval₂_spec_sum, hsupport, ← ha]
    exact Finset.sum_congr rfl fun v hv => by simp [hcoeff, f, hv]

def merge (z : Eˣ) (c : Vec n → E) (v w : Vec n) (k : ℤ) (x : Vec n) : E :=
  c x + if x = w then c v * (z : E) ^ k else 0

theorem sum_merge {s : Finset (Vec n)} {v w : Vec n}
    (hv : v ∈ s) (hw : w ∈ s) (hne : v ≠ w) (z : Eˣ) (c : Vec n → E) (a : Vec n)
    (d : Vec n → E) (hd : d v = d w) :
    (∑ x ∈ s.erase v, d x * (merge z c v w (line a v - line a w) x * (z : E) ^ line a x)) =
      ∑ x ∈ s, d x * (c x * (z : E) ^ line a x) := by
  simp only [merge, add_mul, mul_add, ite_mul, mul_ite, zero_mul, mul_zero,
    Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_erase.mpr ⟨hne.symm, hw⟩)]
  rw [← Finset.add_sum_erase s _ hv, hd, mul_assoc (c v),
    ← zpow_add₀ z.ne_zero, sub_add_cancel, add_comm]


/-- Reweighting a vanishing sum preserves its vanishing if close terms
always carry equal weights. -/
def Respects (z : Eˣ) (s : Finset (Vec n)) (c : Vec n → E) (M : ℕ) : Prop :=
  ∀ (a : Vec n) (d : Vec n → E),
    (∀ v ∈ s, ∀ w ∈ s, (line a v - line a w).natAbs ≤ M → d v = d w) →
    (∑ v ∈ s, c v * (z : E) ^ line a v) = 0 →
    (∑ v ∈ s, d v * (c v * (z : E) ^ line a v)) = 0

theorem reweight (ν : AbsoluteValue E ℝ) (hν : 1 < ν (z : E))
    (s : Finset (Vec n)) (c : Vec n → E) : ∃ M, Respects z s c M := by
  induction s using Finset.strongInductionOn generalizing c with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨0, fun _ _ _ _ => Finset.sum_empty⟩
    by_cases hc : ∀ v ∈ s, c v ≠ 0
    · obtain ⟨M, hM⟩ := close_pair ν hν s hs c hc
      let I := s ×ˢ (s ×ˢ Finset.Icc (-(M : ℤ)) M)
      let P (i : Vec n × Vec n × ℤ) := Respects z (s.erase i.1) (merge z c i.1 i.2.1 i.2.2)
      have hi : ∀ i ∈ I, ∃ N, P i N := by
        intro i hi
        exact ih _ (Finset.erase_ssubset (Finset.mem_product.mp hi).1) _
      obtain ⟨N, hN⟩ := uniform I hi
      refine ⟨max M N, fun a d hd ha => ?_⟩
      obtain ⟨v, hv, w, hw, hne, hdist⟩ := hM a ha
      have he := hd v hv w hw (hdist.trans (le_max_left ..))
      have hidx : (v, w, line a v - line a w) ∈ I :=
        Finset.mem_product.mpr ⟨hv, Finset.mem_product.mpr
          ⟨hw, Finset.mem_Icc.mpr (by dsimp only; omega)⟩⟩
      obtain ⟨k, hk, hp⟩ := hN _ hidx
      rw [← sum_merge hv hw hne z c a d he]
      apply hp
      · intro i hi j hj hgap
        exact hd i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj)
          (hgap.trans (hk.trans (le_max_right ..)))
      · have hh := sum_merge hv hw hne z c a (fun _ => 1) rfl
        simp only [one_mul] at hh
        exact hh.trans ha
    · push Not at hc
      obtain ⟨v, hv, hv0⟩ := hc
      obtain ⟨M, hM⟩ := ih _ (Finset.erase_ssubset hv) c
      refine ⟨M, fun a d hd ha => ?_⟩
      rw [← Finset.add_sum_erase _ _ hv, hv0, zero_mul, mul_zero, zero_add]
      apply hM
      · exact fun i hi j hj => hd i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj)
      · rwa [← Finset.add_sum_erase _ _ hv, hv0, zero_mul, zero_add] at ha

end ClusterGap

/-- If every short exponent gap comes from one integral direction, each
coset of that direction contributes zero to the original sum. -/
theorem cluster_gap (ν : AbsoluteValue E ℝ) (hν : 1 < ν (z : E))
    (s : Finset (Vec n)) (c : Vec n → E) :
    ∃ M : ℕ, ∀ (a : Vec n) (u : Vec n),
      (∀ v ∈ s, ∀ w ∈ s, (line a v - line a w).natAbs ≤ M → ∃ k : ℤ, v - w = k • u) →
      (∑ v ∈ s, c v * (z : E) ^ line a v) = 0 →
      ∀ v ∈ s, (∑ w ∈ s with ∃ k : ℤ, w - v = k • u, c w * (z : E) ^ line a w) = 0 := by
  obtain ⟨M, hM⟩ := ClusterGap.reweight ν hν s c
  refine ⟨M, fun a u hu ha v _ => ?_⟩
  let d (x : Vec n) : E := if ∃ k : ℤ, x - v = k • u then 1 else 0
  have hd (x) (hx : x ∈ s) (y) (hy : y ∈ s) (h : (line a x - line a y).natAbs ≤ M) :
      d x = d y := by
    obtain ⟨k, hk⟩ := hu x hx y hy h
    have he : (∃ i : ℤ, x - v = i • u) ↔ ∃ j : ℤ, y - v = j • u := by
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨i - k, by rw [sub_smul, ← hk, ← hi]; abel⟩
      · rintro ⟨j, hj⟩
        exact ⟨k + j, by rw [add_smul, ← hk, ← hj]; abel⟩
    simp only [d, he]
  simpa only [d, ite_mul, one_mul, zero_mul, Finset.sum_filter] using hM a d hd ha

end Schinzel
