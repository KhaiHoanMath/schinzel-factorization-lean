module

public import Schinzel.AffineLine
public import Schinzel.Normal
public import Mathlib.Algebra.Ring.Periodic

@[expose] public section

/-!
# Vanishing on cosets of a cyclic exponent lattice

Modulo the binomial Xᵘ − z^⟨u,a⟩ the normalized monomial
Xʷ z^(-⟨w,a⟩) depends only on the class of w modulo ℤu. Thus a vanishing
sum on each such class makes the entire polynomial divisible by the
binomial. In dimension at least two this cannot happen for an
irreducible equation of full affine rank.
-/

noncomputable section
namespace Schinzel
open AddMonoidAlgebra
open scoped Classical

variable {E : Type*} [Field E] {n : ℕ} {a u : Vec n} {z : Eˣ} {P : Laurent E n}

/-- A single cluster in a coset of ℤu can be evaluated before summing.
The target ring may be any quotient imposing the binomial relation. -/
theorem vanishing_cluster {R : Type*} [CommRing R] (q : Laurent E n →+* R)
    (hq : q (single u 1) = q (single 0 ((z : E) ^ line a u)))
    {s : Finset (Vec n)} {v : Vec n} {c : Vec n → E}
    (hs : ∀ w ∈ s, ∃ k : ℤ, w - v = k • u)
    (hz : (∑ w ∈ s, c w * (z : E) ^ line a w) = 0) :
    (∑ w ∈ s, q (single w (c w))) = 0 := by
  let f (w : Vec n) := q (single w ((z : E) ^ line a w)⁻¹)
  have hper : Function.Periodic f u := by
    intro w
    unfold f
    rw [map_add, zpow_add₀ z.ne_zero, mul_inv,
      ← mul_one (((z : E) ^ line a w)⁻¹ * ((z : E) ^ line a u)⁻¹),
      ← single_mul_single, map_mul, hq, ← map_mul, single_mul_single, add_zero,
      mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ z.ne_zero), mul_one]
  have hf (w) (hw : w ∈ s) : f w = f v := by
    obtain ⟨k,hk⟩ := hs w hw
    have he : w = v + k • u := by rw [← hk,add_sub_cancel]
    rw [he]
    exact hper.zsmul k v
  let C : E →+ Laurent E n := singleAddHom 0
  calc
    _ = ∑ w ∈ s, q (C (c w * (z : E) ^ line a w)) * f v := by
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [← hf w hw]
      change q _ = q (single 0 _) * q (single w _)
      rw [← map_mul,single_mul_single,zero_add,mul_assoc,
        mul_inv_cancel₀ (zpow_ne_zero _ z.ne_zero),mul_one]
    _ = 0 := by rw [← Finset.sum_mul, ← map_sum, ← map_sum, hz, map_zero, map_zero, zero_mul]

/-- Partition the support by its image in the quotient lattice. -/
theorem binomial_dvd_of_clusters
    (h : ∀ v ∈ P.coeff.support, (∑ w ∈ P.coeff.support with ∃ k : ℤ, w - v = k • u,
        P.coeff w * (z : E) ^ line a w) = 0) :
    single u (1 : E) - single 0 ((z : E) ^ line a u) ∣ P := by
  classical
  let I : Ideal (Laurent E n) := Ideal.span {single u (1 : E) - single 0 ((z : E) ^ line a u)}
  let q := Ideal.Quotient.mk I
  have hq : q (single u 1) = q (single 0 ((z : E) ^ line a u)) :=
    Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_singleton _))
  let π : Vec n → Vec n ⧸ AddSubgroup.zmultiples u := QuotientAddGroup.mk
  have he (w v : Vec n) : π w = π v ↔ ∃ k : ℤ, w - v = k • u := by
    rw [show π w = π v ↔ w - v ∈ AddSubgroup.zmultiples u from
      QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
    exact exists_congr fun _ => eq_comm
  have hs : ∀ w ∈ P.coeff.support, π w ∈ P.coeff.support.image π :=
    fun _ hw => Finset.mem_image_of_mem _ hw
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q P = 0
  have hP : P = ∑ w ∈ P.coeff.support, single w (P.coeff w) := (sum_coeff_single P).symm
  calc
    _ = ∑ w ∈ P.coeff.support, q (single w (P.coeff w)) := (congrArg q hP).trans (map_sum ..)
    _ = 0 := by
      rw [← Finset.sum_fiberwise_of_maps_to hs]
      apply Finset.sum_eq_zero
      intro t ht
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ht
      refine vanishing_cluster q hq (v := v) (c := P.coeff)
        (fun w hw => (he w v).mp (Finset.mem_filter.mp hw).2) ?_
      have hf : (P.coeff.support.filter fun w => π w = π v) =
          (P.coeff.support.filter fun w => ∃ k : ℤ, w - v = k • u) :=
        Finset.filter_congr (fun w _ => he w v)
      rw [hf]
      exact h v hv

/-- A binomial with two distinct exponents has no place in an
irreducible full-rank equation of dimension at least two. -/
theorem not_dvd_binomial_cluster (hn : 2 ≤ n) (hi : Irreducible P) (hr : FullRank P)
    (hu : u ≠ 0) {c : E} (hc : c ≠ 0) :
    ¬single u (1 : E) - single 0 c ∣ P := by
  let B : Laurent E n := single u 1 - single 0 c
  have hnu : ¬IsUnit B := by
    intro h
    obtain ⟨v,r,_,he⟩ := unit_single h
    have h₁ : B.coeff u ≠ 0 := by simp [B, coeff_sub, coeff_single, Ne.symm hu]
    have h₂ : B.coeff 0 ≠ 0 := by simp [B, coeff_sub, coeff_single, hu, hc]
    have hs (w) (hw : B.coeff w ≠ 0) : v = w := by
      by_contra hne
      rw [he, coeff_single, Finsupp.single_apply, ite_eq_right hne] at hw
      exact hw rfl
    exact hu ((hs _ h₁).symm.trans (hs _ h₂))
  intro hd
  have ha : Associated P B := (hi.dvd_iff.mp hd).resolve_left hnu
  obtain ⟨d,r,_,he⟩ := associated_single ha.symm
  apply OnLine.not_full _ hn hr
  refine ⟨d,u,fun w hw => ?_⟩
  by_cases h₀ : d = w
  · exact ⟨0, by rw [zero_smul, add_zero, h₀]⟩
  by_cases h₁ : d + u = w
  · exact ⟨1, by rw [one_smul,h₁]⟩
  apply (Finsupp.mem_support_iff.mp hw).elim
  rw [he]
  simp [B, mul_sub, single_mul_single, coeff_sub, coeff_single, h₀, h₁]

theorem not_vanishing_clusters (hn : 2 ≤ n) (hi : Irreducible P) (hr : FullRank P)
    (hu : u ≠ 0) :
    ¬ (∀ v ∈ P.coeff.support, (∑ w ∈ P.coeff.support with ∃ k : ℤ, w - v = k • u,
        P.coeff w * (z : E) ^ line a w) = 0) :=
  fun h => not_dvd_binomial_cluster hn hi hr hu (zpow_ne_zero _ z.ne_zero)
    (binomial_dvd_of_clusters h)

end Schinzel
