module

public import Schinzel.SupportClasses
public import Schinzel.DeckIndex
public import Schinzel.FromCovers

@[expose] public section

/-!
# The isogeny comparison over the ground field

In the count argument of §7.6 it suffices to descend the individual
ground-field factors. This avoids having to identify two sets of
geometric components with simultaneous Galois actions.
-/

noncomputable section
namespace Schinzel
variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {F : Laurent K n}

/-- Over an algebraic closure, every divisor on every power cover has
its support in a coset of the lattice of v such that m divides d₂ v. -/
theorem geometric_concentration (hf : Irreducible F) (hr : FullRank F)
    {m : ℕ} (hm : m ≠ 0) (P : Laurent (AlgebraicClosure K) n)
    (hd : P ∣ pull ((m : ℤ) • (1 : Mat n)) (geometric F)) :
    Concentrated P m (modulus hr) := by
  obtain ⟨ζ, hζ⟩ := root_of_order (K := K) hm
  have hu : ((m : ℤ) • (1 : Mat n)).det ≠ 0 := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ (Int.natCast_ne_zero.mpr hm)
  have hn : geometric F ≠ 0 := mt (geometric_eq_zero_iff _).mp hf.ne_zero
  obtain ⟨l, hl⟩ := exists_factoring (pull_ne_zero hu hn)
  have hR : FullRank (geometric F) := by simpa [FullRank] using hr
  have he : modulus hR = modulus hr := by unfold modulus; simp
  rw [← he]
  exact concentrated_of_same_support hR hm hζ hl (common_support hf hm hζ hl) P hd

/-- The numerical comparison in §7.2 needs only irreducibility and
full affine rank over a field of characteristic zero. -/
theorem countComparison_second (hf : Irreducible F) (hr : FullRank F) :
    CountComparison F (modulus hr) := by
  apply countComparison_of_concentrated hf
  intro m hm P hd
  have hg := (geometric_dvd_geometric_iff _ _).mpr hd
  rw [geometric_pull] at hg
  simpa only [Concentrated, support_geometric] using
    geometric_concentration hf hr hm (geometric P) hg

theorem fullRank_of_line (hn : 2 ≤ n) (hf : Irreducible F) (hr : FullRank F)
    (hz : CommonZeros K n) (hl : LineTheorem K n) : FiniteRule F (modulus hr) := by
  apply finite_rule_of_inputs hf (Smith.uniform_list_second.{_,0,0} (F := F) hn hr).1
    (countComparison_second hf hr) hz
  intro U hU J hj hd
  exact hl J hj (fullRank_factor hU hf hr hj hd)

variable [NumberField K]

/-- The statement of Theorem A, including the prescribed modulus, now
requires the common-zero theorem only in dimension at least three. -/
theorem theoremA_of_lines (hz : ∀ r : ℕ, 3 ≤ r → r ≤ n → CommonZeros K r)
    (hl : ∀ r : ℕ, 2 ≤ r → r ≤ n → LineTheorem K r) : TheoremA K n := by
  have full (r : ℕ) (h2 : 2 ≤ r) (hr : r ≤ n) (P : Laurent K r)
      (hp : Irreducible P) (hs : FullRank P) : FiniteRule P (modulus hs) := by
    refine fullRank_of_line h2 hp hs ?_ (hl r h2 hr)
    rcases h2.eq_or_lt with h | h
    · subst r
      exact commonZeros_plane K
    · exact hz r h hr
  intro F hf ht
  refine ⟨reduce_to_full_rank hf ht ?_, fun hn => full n hn le_rfl F hf⟩
  exact fun r h2 hr P hp _ hs => (full r h2 hr P hp hs).forget

theorem theoremA_plane_of_line (hl : LineTheorem K 2) : TheoremA K 2 := by
  apply theoremA_of_lines (fun r h2 hr => by omega)
  intro r h2 hr
  obtain rfl := le_antisymm hr h2
  exact hl

theorem theoremA_of_cover_estimates (hz : ∀ r : ℕ, 3 ≤ r → r ≤ n → CommonZeros K r)
    (hc : ∀ r : ℕ, 2 ≤ r → r ≤ n → CoverInput K r) : TheoremA K n :=
  theoremA_of_lines hz fun r h2 hr => (hc r h2 hr).line

end Schinzel
