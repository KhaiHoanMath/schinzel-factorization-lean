module

public import Mathlib.FieldTheory.IsAlgClosed.Classification

@[expose] public section

/-!
# A finite orbit criterion for algebraicity

If an element is transcendental over the rationals, include it in a
transcendence basis. Translating all the basis elements by an integer
gives an automorphism of the polynomial algebra, and hence an
automorphism of the ambient algebraically closed field.
-/

noncomputable section
namespace Schinzel.Critical
open MvPolynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

private def translate (ι : Type*) (n : ℕ) :
    MvPolynomial ι ℚ ≃ₐ[ℚ] MvPolynomial ι ℚ :=
  AlgEquiv.ofAlgHom (aeval (fun i ↦ X i + (n : MvPolynomial ι ℚ))) (aeval (fun i ↦ X i - (n : MvPolynomial ι ℚ)))
    (by ext i : 1; simp) (by ext i : 1; simp)

private theorem translate_basis {ι : Type*} {v : ι → K}
    (hv : IsTranscendenceBasis ℚ v) (i : ι) (n : ℕ) :
    ∃ e : K ≃+* K, e (v i) = v i + n := by
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis v hv
  let f := hv.1.aevalEquiv
  let g := (f.symm.trans ((translate ι n).trans f)).toRingEquiv
  refine ⟨IsAlgClosure.equivOfEquiv K K g, ?_⟩
  have he := IsAlgClosure.equivOfEquiv_algebraMap K K g (f (X i))
  have h : g (f (X i)) = f (X i + (n : MvPolynomial ι ℚ)) := by
    change f (translate ι n (f.symm (f _))) = _
    rw [f.symm_apply_apply]
    change f (aeval (fun j ↦ X j + (n : MvPolynomial ι ℚ)) (X i)) = _
    rw [aeval_X]
  rw [h] at he
  simpa only [f, hv.1.algebraMap_aevalEquiv, aeval_X, map_add, map_natCast] using he

theorem algebraic_of_finite_orbit {x : K} {S : Set K} (hS : S.Finite)
    (hx : ∀ e : K ≃+* K, e x ∈ S) : IsAlgebraic ℚ x := by
  by_contra h
  have h₀ : AlgebraicIndepOn ℚ id {x} :=
    (algebraicIndependent_singleton_iff (⟨x,rfl⟩ : ({x} : Set K))).mpr h
  obtain ⟨U, hU, hv⟩ := exists_isTranscendenceBasis_superset h₀
  let i : U := ⟨x, hU rfl⟩
  have h₁ : Set.range (fun n : ℕ ↦ x + n) ⊆ S := by
    rintro _ ⟨n, rfl⟩
    obtain ⟨e, he⟩ := translate_basis hv i n
    change x + n ∈ S
    rw [← show e x = x + n from he]
    exact hx e
  exact (Set.infinite_range_of_injective (f := fun n : ℕ ↦ x + n)
    (fun _ _ he ↦ Nat.cast_injective (add_left_cancel he))) (hS.subset h₁)

end Schinzel.Critical
