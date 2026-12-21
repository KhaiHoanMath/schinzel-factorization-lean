module

public import Schinzel.IntermediateHeight

@[expose] public section

/-!
# A bounded basis for a lattice containing the modulus lattice

Choose the least positive first coordinate and reduce the remaining
coordinates of its representative modulo `e`. Induction in the first
coordinate hyperplane gives a triangular basis whose entries all have
absolute value at most `e`. This applies even when the original finite
index is arbitrarily large.
-/

namespace Schinzel
open Matrix
open scoped Matrix

variable {n e : ℕ}

namespace Intermediate

def prepend : Vec n →ₗ[ℤ] Vec (n+1) where
  toFun v := Fin.cons 0 v
  map_add' x y := by funext i; cases i using Fin.cases <;> simp
  map_smul' a x := by funext i; cases i using Fin.cases <;> simp

@[simp] lemma prepend_zero (v : Vec n) : prepend v 0 = 0 := rfl
@[simp] lemma prepend_succ (v : Vec n) (i : Fin n) : prepend v i.succ = v i :=
  Fin.cons_succ (α := fun _ => ℤ) 0 v i

lemma prepend_tail {x : Vec (n+1)} (h : x 0 = 0) : prepend (tail x) = x := by
  funext i
  cases i using Fin.cases <;> simp [h]

lemma first_generator {L : Submodule ℤ (Vec (n+1))} (he : 0 < e)
    (h : multiples (n+1) e ≤ L) :
    ∃ p ∈ L, 0 < p 0 ∧ inBox e p ∧ ∀ x ∈ L, p 0 ∣ x 0 := by
  classical
  let P (d : ℕ) := 0 < d ∧ ∃ x ∈ L, x 0 = (d : ℤ)
  have he' : P e := ⟨he,_,h (smul_mem_multiples e (Pi.single 0 1)),by simp⟩
  have hh : ∃ d, P d := ⟨e,he'⟩
  let d := Nat.find hh
  have hd : d ≤ e := Nat.find_min' hh he'
  obtain ⟨hd₀,x,hx,hx₀⟩ := (show P d from Nat.find_spec hh)
  have hdpos : 0 < (d : ℤ) := by omega
  let t : Vec n := fun i => x i.succ / (e : ℤ)
  let p := x - (e : ℤ) • prepend t
  have hp : p ∈ L := L.sub_mem hx (h (smul_mem_multiples _ _))
  have hp₀ : p 0 = d := by simp [p,hx₀]
  refine ⟨p,hp,by omega,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => omega
    | succ j =>
      have hpos : 0 < (e : ℤ) := by omega
      have hn := Int.emod_nonneg (x j.succ) hpos.ne'
      have hl := Int.emod_lt_of_pos (x j.succ) hpos
      have ha := Int.emod_add_mul_ediv (x j.succ) (e : ℤ)
      simp only [p,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,prepend_succ,t]
      omega
  intro y hy
  rw [hp₀]
  apply Int.dvd_of_emod_eq_zero
  let r := y 0 % d
  have hn : 0 ≤ r := Int.emod_nonneg _ hdpos.ne'
  have hl : r < d := Int.emod_lt_of_pos _ hdpos
  by_contra hz
  have hr : P r.toNat := by
    refine ⟨by unfold r at *; omega,_,L.sub_mem hy (L.smul_mem (y 0 / d) hp),?_⟩
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hp₀,mul_comm,Int.toNat_of_nonneg hn]
    exact sub_eq_of_eq_add (Int.emod_add_mul_ediv (y 0) (d : ℤ)).symm
  have hle : d ≤ r.toNat := Nat.find_min' hh hr
  omega

def triangular (p : Vec (n+1)) (M : Mat n) := block (p 0) 0 (tail p) M

theorem triangular_apply (p : Vec (n+1)) (M : Mat n) (x : Vec (n+1)) :
    triangular p M *ᵥ x = x 0 • p + prepend (M *ᵥ tail x) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [triangular,block_first,mul_comm]
  | succ i => simp [triangular,block_rest,mul_comm]

theorem triangular_det {p : Vec (n+1)} {M : Mat n} (hp : 0 < p 0) (hm : M.det ≠ 0) :
    (triangular p M).det ≠ 0 := by
  intro h
  obtain ⟨x,hx,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  rw [triangular_apply] at he
  have hx₀ : x 0 = 0 := by
    have h' := congrFun he 0
    simpa [hp.ne'] using h'
  rw [hx₀,zero_smul,zero_add] at he
  have htail : M *ᵥ tail x = 0 := by
    funext i
    simpa using congrFun he i.succ
  have ht := Matrix.mulVec_injective_of_det_ne_zero hm (htail.trans (Matrix.mulVec_zero _).symm)
  exact hx (by rw [← prepend_tail hx₀,ht,map_zero])

theorem triangular_range {L : Submodule ℤ (Vec (n+1))} {p : Vec (n+1)} {M : Mat n}
    (hp : p ∈ L) (hd : ∀ x ∈ L, p 0 ∣ x 0) (hm : M.mulVecLin.range = L.comap prepend) :
    (triangular p M).mulVecLin.range = L := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    rw [mulVecLin_apply,triangular_apply]
    apply L.add_mem (L.smul_mem _ hp)
    exact (show M *ᵥ tail y ∈ L.comap prepend by rw [← hm]; exact ⟨tail y,rfl⟩)
  intro hx
  obtain ⟨c,hc⟩ := hd x hx
  let y := x - c • p
  have hy₀ : y 0 = 0 := by simp [y,hc,mul_comm]
  have hy : tail y ∈ L.comap prepend := by
    rw [Submodule.mem_comap,prepend_tail hy₀]
    exact L.sub_mem hx (L.smul_mem c hp)
  rw [← hm] at hy
  obtain ⟨z,hz⟩ := hy
  refine ⟨Fin.cons c z,?_⟩
  rw [mulVecLin_apply,triangular_apply,Fin.cons_zero,
    show tail (Fin.cons c z) = z from funext fun i => Fin.cons_succ _ _ _,
    show M *ᵥ z = tail y from hz,prepend_tail hy₀]
  exact add_sub_cancel _ _

end Intermediate

open Intermediate

theorem bounded_modulus_basis {L : Submodule ℤ (Vec n)}
    (he : 0 < e) (h : multiples n e ≤ L) :
    ∃ B : Mat n, B.det ≠ 0 ∧ B.mulVecLin.range = L ∧ entryBound e B := by
  induction n with
  | zero =>
    refine ⟨1,by simp,?_,entryBound.identity he⟩
    ext x
    have hz : x = 0 := funext fun i => Fin.elim0 i
    rw [hz]
    exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
  | succ n ih =>
    obtain ⟨p,hp,hp₀,hb,hd⟩ := first_generator he h
    have h' : multiples n e ≤ L.comap prepend := by
      rintro _ ⟨y,rfl⟩
      change prepend ((e : ℤ) • y) ∈ L
      rw [map_smul]
      exact h (smul_mem_multiples _ _)
    obtain ⟨M,hm,hl,hM⟩ := ih h'
    exact ⟨triangular p M,triangular_det hp₀ hm,triangular_range hp hd hl,
      block_bound (hb 0) (fun _ => by simp) (fun i => hb i.succ) hM⟩

end Schinzel
