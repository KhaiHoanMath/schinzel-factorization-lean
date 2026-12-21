module

public import Schinzel.WittNonzero

@[expose] public section

/-!
# The algebraic obstruction to a two-step vanishing chain

Theorems in this file have no resultant or elimination assumption.
The annihilator argument for the derivative matrix replaces the use of
a generic linear combination and its Sylvester matrix in the manuscript.
The final theorem excludes the two transfer laws of §2.2 on the specified
four charts. Obtaining those laws from number-field data is a separate
arithmetic question.
-/

namespace Schinzel.Witt
noncomputable section

open MvPolynomial Schinzel.Auxiliary

variable {k S Γ : Type*} [Field k] [CommRing S] [Algebra k S]
  [LinearOrderedCommGroupWithZero Γ] {p B R : ℕ} [CharP k p]

/-- Lemma 2.5. Eliminate Z with coefficients depending only on X.
The determinant proof works already for p > B. -/
theorem elimination_lemma (hp : p.Prime) (hB : B < p)
    {P : MvPolynomial Bool k} (hne : P ≠ 0)
    (hwt : Bounded (coordWeight p) (B * p) P) : Eliminates B p P :=
  eliminates_of_det_ne_zero hp.pos hwt
    (jetMatrix_ne hp hne ((zDegree_le hp.pos hwt).trans_lt hB))

/-- Simultaneous certificate consisting of an elimination identity and
a polynomial for each cleared derivative on each chart. -/
theorem exists_certificate (k : Type*) [Field k] [CharP k p] (hR : 4 ≤ R)
    (hprime : p.Prime) (hp : (2 * R^2 + 1) * R^2 < p) :
    ∃ E : Elimination k Bool (Fin (R^2 + 1)) (coordWeight p) (budget R p) false,
      ∀ (S : Type*) [CommRing S] [Algebra k S] (x : Bool → S) (r : ChartData S),
        r.Represents R p k x → ∀ i j,
          Cleared p (budget R p) x (r.charts R p x j) (E.G i) := by
  obtain ⟨P, hn, hs, hc⟩ := exists_clearing_auxiliary k hR hprime hp
  have hB : R^2 < p := by
    rw [Nat.add_mul, Nat.one_mul] at hp
    omega
  obtain ⟨L, A, hnL, hA, hL⟩ := elimination_lemma hprime hB hn (hs 0).bounded
  have hD := (pole_lt_budget hR hprime.pos).le
  let E : Elimination k Bool (Fin (R^2 + 1)) (coordWeight p) (budget R p) false :=
    { L := L
      nonzero := hnL
      A := A
      G := fun i => (deriv k p)^[i.val] P
      strict := fun i d hd => (hA i d hd).trans_lt (cofactor_lt_budget hR hprime.pos)
      bounded := fun i => (hs i.val).bounded.mono ((base_le_poleBound R p).trans hD)
      identity := hL }
  refine ⟨E, ?_⟩
  intro S _ _ x r hr i j
  obtain ⟨Q, hQ, heq⟩ := hc S x r hr i.val (Nat.le_of_lt_succ i.isLt) j
  exact ⟨Q, hQ.mono hD, heq⟩


/-- There is no two-step chain with the prescribed chart identities and
the two transfer properties. In particular the auxiliary polynomial
does not need to depend on the ring S, the point, or the valuations. -/
theorem no_two_step_chain (hR : 4 ≤ R) (hprime : p.Prime)
    (hp : (2 * R^2 + 1) * R^2 < p) {x : Bool → S} {r : ChartData S}
    (hr : r.Represents R p k x) :
    ¬ Nonempty (TwoSteps k Γ p (budget R p) x (r.charts R p x)) := by
  rintro ⟨T⟩
  obtain ⟨E, h⟩ := exists_certificate k hR hprime hp
  exact twoStep_obstruction T E (h S x r hr)

end
end Schinzel.Witt

