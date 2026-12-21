module

public import Schinzel.CMRule

@[expose] public section

/-!
# Prime divisibility for conjugate nonreciprocal equations

Coprimality of the two cores survives every simultaneous power
substitution. This turns irreducibility on one generic stable line
into irreducibility on all its stable multiples.
-/

noncomputable section
namespace Schinzel.Hermitian
open Polynomial
open scoped ComplexConjugate

variable {K : Type*} [Field K] [NumberField K] (σ : K ≃+* K) {n : ℕ} {J : Laurent K n}
variable (hσ : ∀ (φ : K →+* ℂ) (x : K), φ (σ x) = conj (φ x))
include hσ

/-- The same exceptional hyperplanes work for all nonzero multiples. -/
theorem stable_multiples (hn : 2 ≤ n)
    (hj : Irreducible J) (hr : FullRank J) (hne : ¬Associated J (starMirror σ J)) :
    Outside (fun a => StableAlong J a → Irreducible (core (spec a J)) →
      ∀ t : ℤ, t ≠ 0 → StableAlong J (t • a) →
        Irreducible (core (spec (t • a) J))) := by
  have hi := irreducible_starMirror σ (involutive_of_embeddings σ hσ) hj
  have hJ : Outside (fun a => spec a J ≠ 0) :=
    ⟨collisionSet J, fun _ => spec_ne_zero hj.ne_zero⟩
  have hM : Outside (fun a => spec a (starMirror σ J) ≠ 0) :=
    ⟨collisionSet _, fun _ => spec_ne_zero hi.ne_zero⟩
  obtain ⟨S,hS⟩ := criterion σ hσ hn hj hr hne
  have hgen : Outside (Generic S) := ⟨S, fun _ ha => ha⟩
  refine (hgen.and (hJ.and hM)).mono ?_
  rintro a ⟨ha, h₁, h₂⟩ hs hirr t ht hs'
  have hc := ((hS _ ha hs).mp hirr).map (RankOne.power t)
  apply (hS _ ((generic_smul_iff ht).mpr ha) hs').mpr
  exact (hc.of_isCoprime_of_dvd_left (core_spec_smul h₁ ht).dvd).of_isCoprime_of_dvd_right
    (core_spec_smul h₂ ht).dvd

/-- Every obstructing prime in a root field divides the prescribed
Smith invariant, with no common-zero hypothesis in any dimension. -/
theorem prime_dvd_modulus (hn : 2 ≤ n)
    (hj : Irreducible J) (hr : FullRank J) (hne : ¬Associated J (starMirror σ J)) :
    Outside (fun a => StableAlong J a → ∀ f : K[X], Irreducible f →
      f.coeff 0 ≠ 0 → Associated (core (spec a J)) f.toLaurent →
      ∀ p : ℕ, p.Prime → ∀ z : AdjoinRoot f, z ^ p = AdjoinRoot.root f →
        p ∣ modulus hr) := by
  have hz : Outside (fun a => spec a J ≠ 0) :=
    ⟨collisionSet J, fun _ => spec_ne_zero hj.ne_zero⟩
  refine (hz.and (stable_multiples σ hσ hn hj hr hne)).mono ?_
  rintro a ⟨ha,hl⟩ hs f hf hc hfa p hp z hz
  have hi := hfa.symm.irreducible (RankOne.toLaurent_irreducible hf hc)
  exact root_prime_dvd_modulus hj hr ha hs
    (fun t ht => hl hs hi _ (Int.natCast_ne_zero.mpr ht.ne')) hfa hc hp hz

theorem uniform (hn : 2 ≤ n)
    (hj : Irreducible J) (hr : FullRank J) (hne : ¬Associated J (starMirror σ J)) :
    UniformRootBound J := by
  have he := (Smith.uniform_list_second.{_,0,0} (F := J) hn hr).1
  refine ⟨max 4 (modulus hr), le_max_left _ _, (prime_dvd_modulus σ hσ hn hj hr hne).mono ?_⟩
  intro a ha _ hs f hf hc hfa p hp z hz
  exact (Nat.le_of_dvd he (ha hs f hf hc hfa p hp z hz)).trans (le_max_right _ _)

end Schinzel.Hermitian
