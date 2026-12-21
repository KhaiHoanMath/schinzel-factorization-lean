module

public import Schinzel.RankOneLaurent
public import Schinzel.Specialization

@[expose] public section

/-!
# The factorization rule in one variable

Transport the signed power-substitution theorem through the equivalence
between the Laurent ring on one generator and `LaurentPolynomial K`. Every
nonzero direction is admissible. No specialized factor loses a torsion part.
-/

noncomputable section
namespace Schinzel

open Matrix AddMonoidAlgebra LaurentPolynomial

variable {K : Type*} [Field K]

namespace RankOne

/-- Recording a one-coordinate vector by its only entry. -/
def coordinate : Vec 1 ≃+ ℤ where
  toFun v := v 0
  invFun z _ := z
  left_inv v := funext fun i ↦ congrArg v (Subsingleton.elim 0 i)
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- The standard one-variable identification. -/
def collapse : Laurent K 1 ≃+* LaurentPolynomial K :=
  mapDomainRingEquiv K coordinate

def matrix (u : ℤ) : Mat 1 := Matrix.of fun _ _ ↦ u

@[simp] theorem det_matrix (u : ℤ) : (matrix u).det = u :=
  Matrix.det_fin_one _

theorem matrix_direction {a : Vec 1} {u b : ℤ} (he : a 0 = u * b) :
    (matrix u).mulVec (coordinate.symm b) = a := by
  apply coordinate.injective
  change dotProduct ((matrix u) 0) (coordinate.symm b) = a 0
  rw [dotProduct, Fin.sum_univ_one, he]
  rfl

theorem spec_eq_power (a : Vec 1) (F : Laurent K 1) :
    spec a F = power (a 0) (collapse F) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => rw [map_add, h₁, h₂, map_add, map_add]
  | single v c =>
    rw [spec_single, dotProduct, Fin.sum_univ_one, collapse,
      mapDomainRingEquiv_single, mul_comm]
    exact AddMonoidAlgebra.mapDomain_single.symm

theorem collapse_pull (u : ℤ) (F : Laurent K 1) :
    collapse (pull (matrix u) F) = power u (collapse F) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add, map_add]
  | single v c =>
    rw [pull_single, collapse, mapDomainRingEquiv_single, mapDomainRingEquiv_single]
    have he : coordinate (v ᵥ* matrix u) = u * coordinate v := by
      change dotProduct v (fun i ↦ matrix u i 0) = u * v 0
      rw [dotProduct, Fin.sum_univ_one, mul_comm]
      rfl
    rw [he]
    exact AddMonoidAlgebra.mapDomain_single.symm

theorem spec_expand (b : ℤ) (P : LaurentPolynomial K) :
    spec (coordinate.symm b) (collapse.symm P) = power b P := by
  rw [spec_eq_power, RingEquiv.apply_symm_apply]
  rfl

theorem collapse_nontorsion {F : Laurent K 1} (ht : Schinzel.NonTorsion F) :
    ∀ m : ℕ, 0 < m → ¬collapse F ∣ T (m : ℤ) - 1 := by
  intro m hm hd
  have hx := map_dvd collapse.symm hd
  rw [RingEquiv.symm_apply_apply, map_sub, map_one, T, collapse, symm_mapDomainRingEquiv,
    mapDomainRingEquiv_single] at hx
  apply ht _ _ hx
  exact fun he ↦ (Int.natCast_ne_zero.mpr hm.ne') (congrFun he 0)

/-- Transport a list of ordinary Laurent factors, using that a torsion-free
specialization is associated to its own core. -/
theorem induces_of_power {F : Laurent K 1} {a : Vec 1} {u b : ℤ}
    {l : List (LaurentPolynomial K)}
    (he : a 0 = u * b) (hn : power (a 0) (collapse F) ≠ 0)
    (hl : Associated (power u (collapse F)) l.prod)
    (hi : ∀ Q ∈ l, Irreducible Q ∧ Irreducible (power b Q) ∧
      ∀ m : ℕ, 0 < m → IsCoprime (power b Q) (T (m : ℤ) - 1))
    (hd : l.Pairwise (fun Q R ↦ ¬Associated (power b Q) (power b R))) :
    Schinzel.Induces F a (matrix u) (coordinate.symm b) (l.map collapse.symm) := by
  have hs := hl.map collapse.symm
  rw [← collapse_pull, RingEquiv.symm_apply_apply, map_list_prod] at hs
  have hz : spec a F ≠ 0 := by rwa [spec_eq_power]
  have hc (Q) (hq : Q ∈ l) : Associated (power b Q) (core (power b Q)) := by
    have ht : TorsionFreePart (power b Q) := fun j ↦ (hi Q hq).2.2 (j + 1) (Nat.succ_pos _)
    exact (core_self ht).unique (isCore_core (hi Q hq).2.1.ne_zero)
  refine ⟨matrix_direction he, hz, hs, ?_, ?_, ?_, ?_⟩
  · intro J hj
    obtain ⟨Q, hq, rfl⟩ := List.mem_map.mp hj
    exact (hi Q hq).1.map _
  · intro J hj
    obtain ⟨Q, hq, rfl⟩ := List.mem_map.mp hj
    rw [spec_expand]
    exact ⟨(hi Q hq).2.1.ne_zero, (hc Q hq).irreducible (hi Q hq).2.1⟩
  · rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ hd
    intro Q R hq hr hqr h
    rw [spec_expand, spec_expand] at h
    exact hqr ((hc Q hq).trans (h.trans (hc R hr).symm))
  · have hp := hs.map (spec (coordinate.symm b))
    rw [spec_pull, matrix_direction he, map_list_prod] at hp
    exact core_prod _ hz hp

end RankOne

/-- The finite factorization rule of Theorem A for one variable, in the
same matrix and core notation as the higher-dimensional statement.
The bound for short relations is `1`. -/
theorem finite_rule_one [NumberField K] {F : Laurent K 1}
    (hf : Irreducible F) (ht : NonTorsion F) : FactorizationRule F := by
  classical
  obtain ⟨s, hs, hall⟩ := RankOne.laurent_theoremA
    (hf.map RankOne.collapse) (RankOne.collapse_nontorsion ht)
  refine ⟨s.image RankOne.matrix, ?_, 1, fun a ha ↦ ?_⟩
  · intro U hu
    obtain ⟨u, hus, rfl⟩ := Finset.mem_image.mp hu
    rw [RankOne.det_matrix]
    exact hs u hus
  · have hne : a 0 ≠ 0 := by
      have hv : (fun _ : Fin 1 ↦ (1 : ℤ)) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
      simpa [dotProduct, Fin.sum_univ_one] using ha _ hv (by simp)
    obtain ⟨hn, u, hu, b, _, he, l, hl, _, hi, hd⟩ := hall _ hne
    exact ⟨_, Finset.mem_image_of_mem _ hu, _, _, RankOne.induces_of_power he hn hl hi hd⟩

end Schinzel
