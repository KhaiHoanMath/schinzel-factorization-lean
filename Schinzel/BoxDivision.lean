module

public import Schinzel.BoxUpper
public import Schinzel.BoxLower
public import Schinzel.BoxEstimate
public import Schinzel.BoxWidth

@[expose] public section

/-!
# Divisibility after restriction to a line

A common divisor p of the two specializations provides a quotient K[X]/(p)
in which both equations vanish. If p has degree comparable to the size of
the direction, the image of a sufficiently large box in this quotient has
dimension greater than the bound for two independent equations. The quotient
need not be reduced, so the argument counts multiplicities.
-/

namespace Schinzel
open scoped Polynomial

variable {K : Type*} [Field K] {n B C D : ℕ} {F G : Laurent K n} {a : Vec n}

/-- An explicit cutoff for the degree of a common divisor. The constant
coefficient condition just strips off invertible powers of X. -/
theorem common_degree_lt (hn : 0 < n) (hf : Irreducible F) (hg : ¬ F ∣ G)
    (hF : F ∈ window K n C) (hG : G ∈ window K n C)
    (hC : 0 < C) (hD : 0 < D) (hB : 2 * C * n * 3 ^ (n - 1) * (n * D) < B)
    (ha : NoShortRelation (2 * (C * B)) a) {p : K[X]} (hc : p.coeff 0 ≠ 0)
    (hdF : p.toLaurent ∣ spec a F) (hdG : p.toLaurent ∣ spec a G) :
    D * p.natDegree < radius a := by
  by_contra! hm
  have hb : 0 < B := Nat.zero_lt_of_lt hB
  have hr := radius_pos hn (Nat.mul_pos (by decide : 0 < 2) (Nat.mul_pos hC hb)) ha
  have hl := box_lower_radius hc ha hr hm
  have hu := imageDim_bound hf hg hF hG
    (lineEvalPoly_eq_zero_of_dvd hc hdF) (lineEvalPoly_eq_zero_of_dvd hc hdG) B
  exact hB.not_ge (box_cutoff_bound n C D B _ _ hn hD hb hl le_rfl hu)

/-- For each fixed D, the degree of every common divisor is less than
the sup norm of the direction divided by D, off finitely many hyperplanes. -/
theorem outside_common_degree (hn : 0 < n) (hf : Irreducible F) (hg : ¬ F ∣ G)
    (hD : 0 < D) :
    Outside (fun a ↦ ∀ p : K[X], p.coeff 0 ≠ 0 → p.toLaurent ∣ spec a F →
      p.toLaurent ∣ spec a G → D * p.natDegree < radius a) := by
  obtain ⟨b, hb⟩ := exists_window F
  obtain ⟨c, hc⟩ := exists_window G
  let C := b + c + 1
  have hF : F ∈ window K n C := window_mono (by unfold C; omega : b ≤ C) hb
  have hG : G ∈ window K n C := window_mono (by unfold C; omega : c ≤ C) hc
  let B := 2 * C * n * 3 ^ (n - 1) * (n * D) + 1
  apply (eventually_generic_iff _).mpr
  refine ⟨2 * (C * B), fun a ha p ↦ ?_⟩
  exact common_degree_lt hn hf hg hF hG (Nat.succ_pos _) hD (Nat.lt_succ_self _) ha

/-- A full-rank irreducible Laurent polynomial that does not divide G
cannot divide it after a sufficiently generic specialization. -/
theorem outside_not_dvd (hn : 0 < n) (hf : Irreducible F) (hr : FullRank F)
    (hg : ¬ F ∣ G) : Outside (fun a ↦ ¬ spec a F ∣ spec a G) := by
  obtain ⟨D, hD, hwidth⟩ := hr.box_width hn
  apply (hwidth.and (outside_common_degree hn hf hg hD)).mono
  rintro a ⟨⟨p, hc, h, hw⟩, hsmall⟩ hd
  exact hw.not_gt (hsmall p hc h.symm.dvd (h.symm.dvd.trans hd))

end Schinzel
