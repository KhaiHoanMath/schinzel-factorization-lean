module

public import Schinzel.StripIntersection
public import Schinzel.CoverBandSum
public import Schinzel.CoverCut
public import Schinzel.CoverLaurent
public import Schinzel.EvaluationDescent

@[expose] public section

/-!
# Independent evaluations on the cyclic cover

The evaluation points are arbitrary distinct nonzero roots of the
specialization of F. The rows come from a multiple G, whose coefficient
bounds may be better. We first rule out a relation over the field of
definition. If the nodes are a complete set of roots of a divisor H,
reduction modulo H then rules out relations over the splitting field.
-/

namespace Schinzel
open Polynomial

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
  {F G : Polynomial (K[X])} {a q d L n h B t : ℕ}

abbrev RowIndex (n q h : ℕ) := Fin n × Fin q × Fin h

/-- The evaluation rows written as polynomials in the line parameter. -/
noncomputable def cyclicTest (a t : ℕ) (G : Polynomial (K[X])) (i : RowIndex n q h) : K[X] :=
  planeSpecialize t (cyclicRow a G i)

/-- On a fixed cover the coefficients of all relations occupy a common
strip, even after the row monomials have been introduced. -/
theorem cyclicRow_strip (a : ℕ) (hG : ∀ i, (G.coeff i).natDegree ≤ L)
    (c : RowIndex n q h → K) :
    CoverBand q a (-↑(a*(q-1) : ℕ)) (↑(q*(h-1+L) : ℕ))
      (∑ i, C (C (c i)) * cyclicRow a G i) := by
  apply CoverBand.sum
  intro i _
  apply CoverBand.C_mul
  apply coverRow_band a i.2.1.isLt i.2.2.isLt
  intro j
  rw [upperCut_coeff]
  exact hG _

private theorem test_eval (a t : ℕ) (c : RowIndex n q h → K) (x : E) :
    (planeSpecialize t (∑ i, C (C (c i)) * cyclicRow a G i)).eval₂ (algebraMap K E) x =
      ∑ i, algebraMap K E (c i) * (cyclicTest a t G i).eval₂ (algebraMap K E) x := by
  let φ := (eval₂RingHom (algebraMap K E) x).comp (evalRingHom ((X : K[X]) ^ t))
  change φ _ = ∑ i, algebraMap K E (c i) * φ (cyclicRow a G i)
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_mul, show φ (C (C (c i))) = algebraMap K E (c i) by
      simp only [φ, RingHom.comp_apply, coe_evalRingHom, eval_C, coe_eval₂RingHom, eval₂_C]]

/-- A relation over K would give a nonzero polynomial of outer degree
less than nq on the cover. The intersection bound forbids it. -/
theorem cyclic_test_relation (he : F.natDegree = n) (hn : 0 < n) (hq : 0 < q)
    (ha : a < q) (hdef : h = d / (n*q) - 4*(L+q+1)) (hB : B = q*t+a)
    (hF : ∀ i, (F.coeff i).natDegree ≤ L) (hG : ∀ i, (G.coeff i).natDegree ≤ L)
    (hg : G ≠ 0) (hdv : F ∣ G) (h0 : F.coeff 0 ≠ 0)
    (hi : Irreducible (bivariateLaurent (coverPoly a q F)))
    (x : Fin d → E) (hx : Function.Injective x) (hx' : ∀ i, x i ≠ 0)
    (hfz : ∀ i, (planeSpecialize B F).eval₂ (algebraMap K E) (x i) = 0)
    (c : RowIndex n q h → K)
    (hrel : ∀ j, (∑ i, algebraMap K E (c i) *
      (cyclicTest a t G i).eval₂ (algebraMap K E) (x j)) = 0) :
    ∀ i, c i = 0 := by
  by_contra! hc
  have hh : 0 < h := by obtain ⟨i, _⟩ := hc; exact Nat.zero_lt_of_lt i.2.2.isLt
  have hng : n ≤ G.natDegree := he.symm.trans_le (natDegree_le_of_dvd hdv hg)
  exact separate_strip he hn hq ha hh hdef hB hF
    (cyclic_cover_irreducible hq hi h0 (hn.trans_eq he.symm))
    (cyclicRow_independent a hg hng hq c hc) (cyclicRow_degree_lt a hg hng hq hn c)
    (cyclicRow_strip a hG c) x hx hx' hfz (fun i => by rw [test_eval, hrel])

end Schinzel
