module

public import Schinzel.BoxDivision

@[expose] public section

/-!
# Common divisors of relatively prime equations on a torus

The two-equation box argument does not require either equation to
be irreducible. It is enough that the second equation act injectively
on the quotient by the first. We will apply this to the critical locus
of a reduced discriminant, which can have many irreducible components.
-/

namespace Schinzel.Toric

open Module
open scoped Polynomial

variable {K : Type*} [Field K] {n C B D : ℕ} {F G : Laurent K n}
    {E : Type*} [CommRing E] [Algebra K E] {φ : Laurent K n →ₐ[K] E}

private lemma mul_dimension {A : Type*} [CommRing A] [Algebra K A]
    (U V : Submodule K A) [Module.Finite K V] (ψ : A →ₐ[K] E) (a : A)
    (ha : Function.Injective (a * ·)) (hψ : ψ a = 0) (hUV : ∀ x ∈ U, a * x ∈ V) :
    finrank K (V.map ψ.toLinearMap) + finrank K U ≤ finrank K V := by
  let f := ψ.toLinearMap.domRestrict V
  let i : U →ₗ[K] V := (LinearMap.mulLeft K a).restrict hUV
  let j : U →ₗ[K] LinearMap.ker f := i.codRestrict _ (by
    intro x
    change ψ (a * ↑x) = 0
    rw [map_mul, hψ, zero_mul])
  have hj : Function.Injective j := by
    intro x y he
    apply Subtype.ext
    apply ha
    exact congrArg (fun z : LinearMap.ker f => (↑(z.val) : A)) he
  have hk := LinearMap.finrank_le_finrank_of_injective hj
  rw [← LinearMap.range_domRestrict]
  exact (Nat.add_le_add_left hk _).trans_eq f.finrank_range_add_finrank_ker

private theorem quotient_step (hc : IsRelPrime F G)
    (hg : G ∈ window K n C) (hfφ : φ F = 0) (hgφ : φ G = 0) (B : ℕ) :
    imageDim φ (B+C) + quotDim F B ≤ quotDim F (B+C) := by
  let _ := laurent_ufd K n
  let I : Ideal (Laurent K n) := Ideal.span {F}
  let π := Ideal.Quotient.mkₐ K I
  have hπ : Function.Injective (π G * ·) := by
    intro x y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
    change π G * π x = π G * π y → π x = π y
    rw [← map_mul, ← map_mul]
    intro h
    apply Ideal.Quotient.eq.mpr
    apply Ideal.mem_span_singleton.mpr
    apply hc.dvd_of_dvd_mul_left
    rw [mul_sub]
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)
  have hI : ∀ x ∈ I, φ x = 0 := by
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul, hfφ, zero_mul]
  let ψ := Ideal.Quotient.liftₐ I φ hI
  have hm : ∀ x ∈ (window K n B).map π.toLinearMap,
      π G * x ∈ (window K n (B+C)).map π.toLinearMap := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y * G, window_mul hy hg, by rw [AlgHom.toLinearMap_apply, map_mul, mul_comm]; rfl⟩
  have h := mul_dimension ((window K n B).map π.toLinearMap)
    ((window K n (B+C)).map π.toLinearMap) ψ (π G) hπ hgφ hm
  rw [← Submodule.map_comp] at h
  exact h

private theorem quotient_estimate (hf : F ≠ 0) (hc : IsRelPrime F G)
    (hF : F ∈ window K n C) (hG : G ∈ window K n C)
    (hfφ : φ F = 0) (hgφ : φ G = 0) (B : ℕ) :
    imageDim φ (C*B) * B + (2*(2*C*B)+1)^n ≤ (2*(2*C*B+C)+1)^n := by
  have h (k : ℕ) : imageDim φ (C*B) * k ≤ quotDim F (C*B + C*k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hi := quotient_step hc hG hfφ hgφ (C*B + C*k)
      have hm := imageDim_mono φ (show C*B ≤ C*B + C*k + C by omega)
      rw [Nat.mul_succ, Nat.mul_succ, ← Nat.add_assoc (C*B)]
      omega
  have hm : quotDim F (C*B + C*B) ≤ quotDim F (2*C*B+C) :=
    imageDim_mono _ (by rw [Nat.mul_assoc,two_mul]; omega)
  exact (Nat.add_le_add_right ((h B).trans hm) _).trans (quotDim_bound hf hF _)

theorem common_degree_relprime {a : Vec n} (hn : 0 < n) (hf : F ≠ 0) (hg : IsRelPrime F G)
    (hF : F ∈ window K n C) (hG : G ∈ window K n C)
    (hC : 0 < C) (hD : 0 < D) (hB : 2 * C * n * 3 ^ (n - 1) * (n * D) < B)
    (ha : NoShortRelation (2 * (C * B)) a) {p : K[X]} (hc : p.coeff 0 ≠ 0)
    (hdF : p.toLaurent ∣ spec a F) (hdG : p.toLaurent ∣ spec a G) :
    D * p.natDegree < radius a := by
  by_contra! hm
  have hb : 0 < B := Nat.zero_lt_of_lt hB
  have hr := radius_pos hn (Nat.mul_pos (by decide : 0 < 2) (Nat.mul_pos hC hb)) ha
  have hl := box_lower_radius hc ha hr hm
  have hu := quotient_estimate hf hg hF hG
    (lineEvalPoly_eq_zero_of_dvd hc hdF) (lineEvalPoly_eq_zero_of_dvd hc hdG) B
  exact hB.not_ge (box_cutoff_bound n C D B _ _ hn hD hb hl le_rfl hu)

end Schinzel.Toric
