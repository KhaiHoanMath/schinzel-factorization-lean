module

public import Schinzel.StarCorrelation

@[expose] public section

/-!
# The ordinary reciprocal as a special case of the conjugate reciprocal

Here the coefficient automorphism is the identity.
-/

noncomputable section
namespace Schinzel
open Matrix AddMonoidAlgebra
open scoped Matrix

variable {K : Type*} [Field K] {n m : ℕ} {F G : Laurent K n}

/-- Simultaneous inversion of the variables in a Laurent polynomial. -/
def mirror : Laurent K n →+* Laurent K n := pull (-1 : Mat n)

@[simp] theorem mirror_mirror (F : Laurent K n) : mirror (mirror F) = F := by
  unfold mirror
  rw [← pull_mul, neg_mul_neg, one_mul, pull_one]

theorem mirror_pull (U : Mat n) (F : Laurent K n) :
    mirror (pull U F) = pull U (mirror F) := by
  unfold mirror
  rw [← pull_mul, ← pull_mul, neg_mul, mul_neg, one_mul, mul_one]

theorem spec_mirror (a : Vec n) (F : Laurent K n) :
    spec a (mirror F) = RankOne.power (-1) (spec a F) := by
  rw [mirror, spec_pull, neg_mulVec, one_mulVec, ← spec_smul, neg_one_smul]

/-- Every exponent in the autocorrelation is a difference of exponents. -/
theorem mem_support_autocorrelation {x : Vec n} (hx : x ∈ (F * mirror F).coeff.support) :
    ∃ v ∈ F.coeff.support, ∃ w ∈ F.coeff.support, x = v - w := by
  apply mem_support_star_correlation (RingEquiv.refl K)
  simpa only [starMirror_refl, mirror] using hx

/-- A lift preserving equal differences of exponents, both within H and
between H and the source F, preserves the autocorrelation identity. -/
theorem lift_autocorrelation {H : LaurentPolynomial K} {a c : Vec n} {b : Vec m}
    {r : Fin m → K} {U : Mat n} {V : Matrix (Fin m) (Fin n) ℤ}
    (hgen : Generic (collisionSet (F * mirror F)) a)
    (hcorr : spec a F * RankOne.power (-1) (spec a F) = H * RankOne.power (-1) H)
    (hh : H = ∑ i, single (b i) (r i))
    (hu : U *ᵥ c = a) (hv : V *ᵥ c = b)
    (hbb : ∀ i j k l, b i - b j = b k - b l → V i - V j = V k - V l)
    (hbf : ∀ i j v w, v ∈ F.coeff.support → w ∈ F.coeff.support →
      b i - b j = dotProduct (v-w) a → V i - V j = (v-w) ᵥ* U) :
    ∃ G : Laurent K n, spec c G = H ∧ G * mirror G = pull U F * mirror (pull U F) := by
  have ha : Generic (collisionSet (F * starMirror (RingEquiv.refl K) F)) a := by
    simpa only [starMirror_refl, mirror] using hgen
  have he : spec a F * Hermitian.rev (RingEquiv.refl K) (spec a F) =
      H * Hermitian.rev (RingEquiv.refl K) H := by simpa only [rev_refl] using hcorr
  simpa only [starMirror_refl, mirror] using
    lift_star_correlation (RingEquiv.refl K) ha he hh hu hv hbb hbf

/-- An irreducible Laurent polynomial is determined up to associates
and inversion by its autocorrelation. -/
theorem associated_of_autocorrelation (hf : Irreducible F)
    (he : G * mirror G = F * mirror F) :
    Associated G F ∨ Associated G (mirror F) := by
  have h : G * starMirror (RingEquiv.refl K) G = F * starMirror (RingEquiv.refl K) F := by
    simpa only [starMirror_refl, mirror] using he
  simpa only [starMirror_refl, mirror] using
    associated_of_star_correlation (RingEquiv.refl K) (fun _ => rfl) hf h

end Schinzel
