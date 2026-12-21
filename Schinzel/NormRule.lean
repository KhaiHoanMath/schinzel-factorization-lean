module

public import Schinzel.NormFlip
public import Schinzel.NormDisjoint
public import Schinzel.StableReciprocal

@[expose] public section

/-!
# The specialization rule for a simple factor of the absolute norm

Let N denote the absolute norm followed by extension of scalars back to K.
When F divides N(F) simply and is disjoint from its inverse, one can
separate F from both N(F)/F and N(F)(X⁻¹). On a stable line the partial
reciprocal of the norm then identifies the unique nontorsion factor.
-/

noncomputable section
namespace Schinzel
variable {K : Type*} [Field K] [NumberField K]
variable {n : ℕ} {F : Laurent K n}

namespace NormFlip
variable {P A B R : LaurentPolynomial K}

/-- Cancel the distinguished copy of A. All the other factors on the
right are coprime to the nontorsion part of P, so B is torsion. -/
theorem unit_of_divisor (hp : P ≠ 0) (he : P = A * B) (hr : orbit P = P * R)
    (hc : IsCoprime (core P) R) (hi : IsCoprime (core P) (RankOne.power (-1) (orbit P)))
    (hd : P ∣ orbit A * RankOne.power (-1) (orbit B))
    {D : LaurentPolynomial K} (hD : D ∣ B) (hD' : D ∣ core P) : IsUnit D := by
  obtain ⟨X, hx⟩ := dvd_orbit A
  obtain ⟨Y, hy⟩ := dvd_orbit B
  have hxy : R = X * Y := by
    apply mul_left_cancel₀ hp
    rw [← hr, he, orbit_mul, hx, hy, mul_mul_mul_comm]
  have h₁ := hc.of_isCoprime_of_dvd_right (show X ∣ R by rw [hxy]; exact dvd_mul_right ..)
  have h₂ := hi.of_isCoprime_of_dvd_right (map_dvd (RankOne.power (-1))
    (show orbit B ∣ orbit P by rw [he, orbit_mul]; exact dvd_mul_left ..))
  rw [he] at hp
  rw [he, hx, mul_assoc] at hd
  exact (h₁.mul_right h₂).isUnit_of_dvd' hD'
    (hD.trans ((mul_dvd_mul_iff_left (left_ne_zero_of_mul hp)).mp hd))

theorem irreducible (hp : P ≠ 0) (hu : ¬IsUnit (core P)) (hr : orbit P = P * R)
    (hc : IsCoprime (core P) R) (hi : IsCoprime (core P) (RankOne.power (-1) (orbit P)))
    (hd : ∀ A B, P = A * B → P ∣ orbit A * RankOne.power (-1) (orbit B) ∨
      P ∣ orbit B * RankOne.power (-1) (orbit A)) : Irreducible (core P) := by
  refine ⟨hu, fun A B he => ?_⟩
  obtain ⟨T, ht⟩ := (isCore_core hp).dvd
  rw [he, mul_assoc] at ht
  rcases hd A _ ht with h | h
  · exact Or.inr (unit_of_divisor hp ht hr hc hi h (dvd_mul_right B T)
      (by rw [he]; exact dvd_mul_left ..))
  · exact Or.inl (unit_of_divisor hp (ht.trans (mul_comm ..)) hr hc hi h (dvd_refl A)
      (by rw [he]; exact dvd_mul_right ..))

end NormFlip
open NormFlip

theorem NormDisjoint.stable (h : NormDisjoint F) (hn : 2 ≤ n) (hz : CommonZeros K n)
    (hf : Irreducible F) (hr : FullRank F) :
    Outside (fun a => StableAlong F a → Irreducible (core (spec a F))) := by
  obtain ⟨G, hg⟩ := dvd_rationalNorm F
  have hfg : ¬F ∣ G := fun hd => h.1 (by rw [hg, sq]; exact mul_dvd_mul dvd_rfl hd)
  have hfi : ¬F ∣ mirror (orbit F) := by rw [mirror_orbit]; exact h.2
  have hne : Outside (fun a => spec a F ≠ 0) :=
    ⟨collisionSet F, fun _ => spec_ne_zero hf.ne_zero⟩
  refine ((hne.and (outside_core_nonunit hn hf hr)).and
    (((hz.coprime hf hfg).and (hz.coprime hf hfi)).and
      (outside_divisor (by omega) F))).mono ?_
  rintro a ⟨⟨hp, hu⟩, ⟨hc, hi⟩, hd⟩ hs
  rw [spec_mirror, spec_orbit] at hi
  have he : orbit (spec a F) = spec a F * spec a G := by
    rw [← spec_orbit, orbit, hg, map_mul]
  exact NormFlip.irreducible hp hu he hc hi (hd hs)

/-- The finite rule for any number field, under the common-zero input
and the two separation conditions on the norm. -/
theorem NormDisjoint.finite_rule (h : NormDisjoint F) (hn : 2 ≤ n) (hz : CommonZeros K n)
    (hf : Irreducible F) (hr : FullRank F) : FiniteRule F (modulus hr) := by
  apply finite_rule_of_inputs hf (Smith.uniform_list_second.{_,0,0} (F := F) hn hr).1
    (countComparison_second hf hr) hz
  intro U hu J hj hd
  exact (h.factor hu hf hj hd).stable hn hz hj (fullRank_factor hu hf hr hj hd)

/-- Theorem A in dimension two for a simple factor of the absolute norm
that does not divide the inverted norm. No normality assumption on K. -/
theorem theoremA_plane_normDisjoint {P : Laurent K 2}
    (hp : Irreducible P) (ht : NonTorsion P) (h : NormDisjoint P) : Conclusion P := by
  by_cases hr : FullRank P
  · have hf := h.finite_rule le_rfl (commonZeros_plane K) hp hr
    exact ⟨hf.forget, fun _ _ => hf⟩
  · exact conclusion_plane_of_rank_drop hp ht hr

end Schinzel
