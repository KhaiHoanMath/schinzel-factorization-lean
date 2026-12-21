module

public import Schinzel.ToricFibre

@[expose] public section

/-!
# The effective Laurent specialization required from Section 5

The input is stated over the ground field and contains no reference to
a cyclic cover, a weight B or the original polynomial. Stability in
the base variables is supplied separately by the argument over the
enlarged torus. The power in the simultaneous exclusion radius is
then obtained by multiplying exponents.
-/

namespace Schinzel

open Matrix

/-- The specialization bound in the form needed for the plane argument.
Here d gives the exponents on the fibre variable. The variables on the
base may be changed by every lattice through which r factors. -/
def ToricBertiniBound (K : Type*) [Field K] (n A : ℕ) : Prop :=
  ∀ (s D : ℕ), 2 ≤ s → s ≤ n → 2 ≤ D → ∀ (G : Laurent K s) (r d : Vec s),
    FullRank G → d ≠ 0 → radius d ≤ D →
    (∀ u ∈ G.coeff.support, ∀ v ∈ G.coeff.support, radius (u-v) ≤ D) →
    (∀ V : Mat s, V.det ≠ 0 → r ∈ V.mulVecLin.range →
      Irreducible (chartPull (fibreColumns d V) G)) →
    NoShortRelation (D^A) r → Irreducible (genericFibre (chartPull (planeColumns d r) G))

variable {K : Type*} [Field K] {n s A k B Q : ℕ} {G : Laurent K s} {w r c : Vec s}

theorem cyclic_direction (hw : w = r + (B:ℤ) • c) (q : ℕ) :
    w = (r + ((B%q:ℕ):ℤ) • c) + ((B/q:ℕ):ℤ) • ((q:ℤ) • c) := by
  rw [hw,add_assoc, smul_smul, ← add_smul, ← Nat.cast_mul, ← Nat.cast_add,
    mul_comm (B/q), Nat.mod_add_div]

/-- Every order up to Q works for the same pair of columns. -/
theorem ToricBertiniBound.cyclic (h : ToricBertiniBound K n A) (hs : 2 ≤ s)
    (hs' : s ≤ n) (hQ : 2 ≤ Q) (hf : FullRank G) (hG : StableAlong G w)
    (hw : w = r + (B:ℤ) • c) (hc : 0 < radius c) (hc' : radius c ≤ Q^(1003*n))
    (hD : ∀ u ∈ G.coeff.support, ∀ v ∈ G.coeff.support, radius (u-v) ≤ Q^k)
    (hrq : ∀ q : ℕ, 0 < q → q ≤ Q →
      NoShortRelation (Q^((k+1003*n+1)*A)) (r + ((B%q:ℕ):ℤ) • c))
    (q : ℕ) (hq : 0 < q) (hq' : q ≤ Q) :
    Irreducible
      (genericFibre (chartPull (planeColumns ((q:ℤ) • c) (r + ((B%q:ℕ):ℤ) • c)) G)) := by
  have hpos : 0 < Q := by omega
  have hsize : 2 ≤ Q^(k+1003*n+1) := hQ.trans (Nat.le_self_pow (by omega) Q)
  refine h _ _ hs hs' hsize G _ _ hf ?_ ?_ ?_ (hG.fibre (cyclic_direction hw q)) ?_
  · intro he
    have hz : c = 0 := by
      funext i
      have hi : (q:ℤ)*c i = 0 := congrFun he i
      exact (mul_eq_zero.mp hi).resolve_left (by positivity)
    simp [hz, radius] at hc
  · refine Finset.sup_le fun i _ => ?_
    simp only [Pi.smul_apply,smul_eq_mul,Int.natAbs_mul,Int.natAbs_natCast]
    rw [pow_succ,mul_comm (Q^(k+1003*n))]
    exact Nat.mul_le_mul hq' (((inBox_radius c i).trans hc').trans
      (Nat.pow_le_pow_right hpos (by omega)))
  · intro u hu v hv
    exact (hD u hu v hv).trans (Nat.pow_le_pow_right hpos (by omega))
  · rw [← pow_mul]
    exact hrq q hq hq'

end Schinzel
