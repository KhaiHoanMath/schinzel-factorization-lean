module

public import Schinzel.Uniformity

@[expose] public section

/-!
# Primitive lifts through an unused variable

A direction of any content can be made primitive by adding one
coordinate. The new coordinate can avoid all the finitely many
exceptional hyperplanes which involve it.
-/

namespace Schinzel
open AddMonoidAlgebra Matrix
variable {K : Type*} [Field K] {n : ℕ} {F : Laurent K n}

theorem primitive_lifts (hn : 0 < n) (S : Finset (Vec (n+1))) :
    Outside (fun a : Vec n => ∃ t : ℤ, Generic S (Fin.cons t a) ∧
      coordGcd (Fin.cons t a) = 1) := by
  classical
  let i : Fin n := ⟨0, hn⟩
  let e : Vec n := Pi.single i 1
  have he : e ≠ 0 := by
    intro h
    simpa [e] using congrFun h i
  refine ⟨insert e (S.image (fun v => Fin.tail v)), ?_⟩
  intro a ha
  have hne : a ≠ 0 := by
    rintro rfl
    exact ha e (Finset.mem_insert_self ..) he (dotProduct_zero _)
  let M := S.sup fun v => (dotProduct (Fin.tail v) a).natAbs
  let t : ℤ := (M : ℤ) * (coordGcd a : ℤ) + 1
  have ht : (M : ℤ) < t := by
    have hg : (1 : ℤ) ≤ coordGcd a := by exact_mod_cast coordGcd_pos hne
    have h := mul_le_mul_of_nonneg_left hg (Int.natCast_nonneg M)
    unfold t
    omega
  refine ⟨t, ?_, ?_⟩
  · intro v hv hv0 hz
    have ht' : v 0 * t + dotProduct (Fin.tail v) a = 0 := by
      simpa only [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail] using hz
    by_cases h0 : v 0 = 0
    · have hv' : Fin.tail v ≠ 0 := by
        intro h
        apply hv0
        ext j
        cases j using Fin.cases with
        | zero => exact h0
        | succ j => exact congrFun h j
      apply ha _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hv)) hv'
      simpa [h0] using ht'
    have hm : (dotProduct (Fin.tail v) a).natAbs ≤ M :=
      Finset.le_sup (f := fun w => (dotProduct (Fin.tail w) a).natAbs) hv
    rw [show dotProduct (Fin.tail v) a = -(v 0 * t) by omega,
      Int.natAbs_neg, Int.natAbs_mul] at hm
    have hle := Nat.le_mul_of_pos_left t.natAbs (Int.natAbs_pos.mpr h0)
    omega
  · let b : Vec (n+1) := Fin.cons t a
    have hd : coordGcd b ∣ coordGcd a := by
      apply Finset.dvd_gcd
      intro j _
      apply Int.natCast_dvd.mp
      simpa [b] using coordGcd_dvd b j.succ
    have hh : (coordGcd b : ℤ) ∣ t := by simpa [b] using coordGcd_dvd b 0
    have hi : (coordGcd b : ℤ) ∣ 1 := by
      have hmul : (coordGcd b : ℤ) ∣ (M : ℤ) * (coordGcd a : ℤ) :=
        dvd_mul_of_dvd_right (by exact_mod_cast hd) _
      simpa [t] using dvd_sub hh hmul
    exact Nat.eq_one_of_dvd_one (by exact_mod_cast hi)

theorem NonTorsion.extend (hn : 0 < n) (hF : NonTorsion F) : NonTorsion (Schinzel.extend F) := by
  intro v hv hd
  let π (w : Vec n) : Vec (n+1) →+ Vec n := {
    toFun := fun x => Fin.tail x + x 0 • w
    map_zero' := by ext j; simp [Fin.tail]
    map_add' := by
      intro x y
      ext j
      simp [Fin.tail, add_mul]
      ring }
  have hπ (w : Vec n) (x : Vec (n+1)) (c : K) :
      mapDomainRingHom K (π w) (single x c) = single (π w x) c := mapDomain_single
  have he (w : Vec n) : mapDomainRingHom K (π w) (Schinzel.extend F) = F := by
    clear hF hd
    induction F using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ h k => rw [map_add, map_add, h, k]
    | single x c =>
      have h : π w (pad n x) = x := by ext j; simp [π, Fin.tail]
      rw [extend_single, hπ, h]
  have hz (w : Vec n) : π w v = 0 := by
    by_contra h
    apply hF _ h
    have h' := map_dvd (mapDomainRingHom K (π w)) hd
    rwa [he, map_sub, map_one, hπ] at h'
  have ht : Fin.tail v = 0 := by simpa [π] using hz 0
  have h0 := congrFun (hz (fun _ => 1)) (⟨0, hn⟩ : Fin n)
  simp only [π, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ht, zero_add, Pi.smul_apply,
    smul_eq_mul, mul_one, Pi.zero_apply] at h0
  apply hv
  ext i
  cases i using Fin.cases with
  | zero => exact h0
  | succ i => exact congrFun ht i

end Schinzel
