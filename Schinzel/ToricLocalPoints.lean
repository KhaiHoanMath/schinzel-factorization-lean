module

public import Schinzel.ToricSheetChoice

@[expose] public section

/-!
# From regularity at geometric points to a contact divisor

Split the central resultant over the ground field, retaining a prime
factor when the lifted coefficients may have a pole there. If even
one geometric root is regular, the prime can be discarded with all
its multiplicity. Taking a Bézout combination of two denominators
combines the corresponding regularity assertions.
-/

namespace Schinzel.Toric
open Polynomial Hensel
open scoped Classical

variable {K : Type*} [Field K] {Δ A : Laurent K 2} {w : Vec 2}
  {F G : GraphFactor K} {β : K[X]} {k : ℕ}

def PointRegular (F : GraphFactor K) (x : AlgebraicClosure K) : Prop :=
  ∀ r j, ∃ b u : K[X], aeval x b ≠ 0 ∧
    algebraMap K[X] _ b * (layer F r).coeff j = algebraMap K[X] _ u

private def RegularAlong (F : GraphFactor K) (g : K[X]) : Prop :=
  ∀ r j, ∃ b u : K[X], IsCoprime b g ∧
    algebraMap K[X] _ b * (layer F r).coeff j = algebraMap K[X] _ u

private theorem unit_regular (F : GraphFactor K) {g : K[X]} (h : IsUnit g) :
    RegularAlong F g := by
  intro r j
  obtain ⟨u,b,hb,he⟩ := IsFractionRing.div_surjective K[X] ((layer F r).coeff j)
  refine ⟨b,u,IsCoprime.of_isCoprime_of_dvd_right isCoprime_one_right h.dvd,?_⟩
  rw [← he,mul_div_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
    (nonZeroDivisors.ne_zero hb))]

private theorem prime_regular {p : K[X]} (hp : Prime p) {x : AlgebraicClosure K}
    (hx : aeval x p = 0) (h : PointRegular F x) : RegularAlong F p := by
  intro r j
  obtain ⟨b,u,hb,he⟩ := h r j
  refine ⟨b,u,(hp.irreducible.coprime_iff_not_dvd.mpr ?_).symm,he⟩
  rintro ⟨z,rfl⟩
  exact hb (by rw [map_mul,hx,zero_mul])

private theorem mul_regular {p q : K[X]} (hp : RegularAlong F p)
    (hq : RegularAlong F q) : RegularAlong F (p*q) := by
  intro r j
  obtain ⟨b,u,hb,he⟩ := hp r j
  obtain ⟨c,v,hc,hf⟩ := hq r j
  refine ⟨EuclideanDomain.gcd b c,
    u * EuclideanDomain.gcdA b c + v * EuclideanDomain.gcdB b c,
    (hb.of_isCoprime_of_dvd_left (EuclideanDomain.gcd_dvd_left b c)).mul_right
      (hc.of_isCoprime_of_dvd_left (EuclideanDomain.gcd_dvd_right b c)),?_⟩
  rw [EuclideanDomain.gcd_eq_gcd_ab,map_add,map_add,map_mul,map_mul,map_mul,map_mul,
    ← he,← hf]
  ring

private theorem one_contact (Δ A : Laurent K 2) (w : Vec 2) :
    ContactFactor Δ A w 1 := by
  refine ⟨by simp,by simp,?_⟩
  intro x hx
  simp at hx

private theorem mul_contact {p f : K[X]} (hp : ContactFactor Δ A w p)
    (hf : ContactFactor Δ A w f) (hd : (p*f).toLaurent ∣ spec w Δ) :
    ContactFactor Δ A w (p*f) := by
  refine ⟨by rw [mul_coeff_zero];exact mul_ne_zero hp.1 hf.1,hd,?_⟩
  intro x hx
  rw [map_mul,map_mul,mul_eq_zero] at hx
  exact hx.elim (hp.2.2 x) (hf.2.2 x)


private theorem contact_or_regular (hd : β.toLaurent ∣ spec w Δ) (ha : Δ ∣ A^k)
    (hz : PointRegular F 0)
    (hr : ∀ x : (AlgebraicClosure K)ˣ, aeval (x:AlgebraicClosure K) β = 0 →
      LaurentPolynomial.eval₂ (algebraMap K _) x (spec w (euler (line w) A)) ≠ 0 →
        PointRegular F x)
    (p : K[X]) (hp : Prime p) (hpb : p ∣ β) :
    ContactFactor Δ A w p ∨ RegularAlong F p := by
  by_cases hreg : RegularAlong F p
  · exact .inr hreg
  have hh : p.toLaurent ∣ spec w Δ := (_root_.map_dvd toLaurent hpb).trans hd
  refine Or.inl ⟨?_,hh,?_⟩
  · intro h0
    exact hreg (prime_regular hp (by rw [aeval_def,eval₂_at_zero,h0,map_zero]) hz)
  intro x hx
  constructor
  · have hv := eval₂_zero_of_dvd (hh.trans (_root_.map_dvd (spec w) ha)) hx
    rw [map_pow,map_pow] at hv
    exact eq_zero_of_pow_eq_zero hv
  · by_contra hn
    rw [LaurentPolynomial.eval₂_toLaurent,← aeval_def] at hx
    apply hreg
    apply prime_regular hp hx
    refine hr x ?_ hn
    obtain ⟨y,rfl⟩ := hpb
    rw [map_mul,hx,zero_mul]

private theorem contact_split (hβ : β ≠ 0) (hd : β.toLaurent ∣ spec w Δ)
    (hr : ∀ p : K[X], Prime p → p ∣ β → ContactFactor Δ A w p ∨ RegularAlong F p) :
    ∃ f g : K[X], β = f*g ∧ ContactFactor Δ A w f ∧ RegularAlong F g := by
  induction β using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hβ rfl).elim
  | h₂ u hu => exact ⟨1,u,(one_mul _).symm,one_contact _ _ _,unit_regular _ hu⟩
  | h₃ a p ha hp ih =>
    have had : a ∣ p*a := dvd_mul_left _ _
    obtain ⟨f,g,he,hf,hg⟩ := ih ha ((_root_.map_dvd toLaurent had).trans hd)
      (fun q hq hqa => hr q hq (hqa.trans had))
    rcases hr p hp (dvd_mul_right _ _) with h|h
    · refine ⟨p*f,g,by rw [he,mul_assoc],mul_contact h hf ?_,hg⟩
      exact (_root_.map_dvd toLaurent (show p*f ∣ p*a from by
        rw [he,← mul_assoc];exact dvd_mul_right _ _)).trans hd
    · exact ⟨f,p*g,by rw [he,mul_left_comm],hf,mul_regular h hg⟩


/-- A regular coefficient at the origin, and at every transverse
intersection of the graph with the reduced branch locus, can only have
poles on a divisor of contacts. The same divisor works at every order. -/
theorem regularOff_of_points (hβ : β ≠ 0) (he : divisor F G = algebraMap K[X] _ β)
    (hd : β.toLaurent ∣ spec w Δ) (ha : Δ ∣ A^k)
    (hz : PointRegular F 0)
    (hr : ∀ x : (AlgebraicClosure K)ˣ, aeval (x:AlgebraicClosure K) β = 0 →
      LaurentPolynomial.eval₂ (algebraMap K _) x (spec w (euler (line w) A)) ≠ 0 →
        PointRegular F x) :
    ∃ f : K[X], ContactFactor Δ A w f ∧ RegularOff F G f := by
  obtain ⟨f,g,hfg,hf,hg⟩ := contact_split hβ hd (contact_or_regular hd ha hz hr)
  exact ⟨f,hf,β,g,he,hfg.dvd,hg⟩

end Schinzel.Toric
