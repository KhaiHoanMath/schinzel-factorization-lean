module

public import Schinzel.ToricCritical

@[expose] public section

/-!
# Counting tangencies with their discriminant multiplicities

The contact set on the graph can be studied before passing to a
surface. At a contact the reduced equation and its logarithmic
derivative vanish on the line. The sparse multiplicity bound followed
by a two-equation box estimate controls the part of the discriminant
supported at these points. This avoids any degree estimate in terms
of a chosen basis of the relation lattice.
-/

namespace Schinzel.Toric
open LaurentPolynomial
open scoped Polynomial

variable {K : Type*} [Field K] [CharZero K] {s D : ℕ}
    {Δ A : Laurent K s} {w : Vec s} {p : K[X]}

/-- A divisor of the specialized discriminant whose zeros are
contacts with the reduced equation A. The divisor may have multiple
zeros, even if A is squarefree before specialization. -/
def ContactFactor (Δ A : Laurent K s) (w : Vec s) (p : K[X]) : Prop :=
  p.coeff 0 ≠ 0 ∧ p.toLaurent ∣ spec w Δ ∧
    ∀ x : (AlgebraicClosure K)ˣ,
      eval₂ (algebraMap K (AlgebraicClosure K)) x p.toLaurent = 0 →
        eval₂ (algebraMap K (AlgebraicClosure K)) x (spec w A) = 0 ∧
        eval₂ (algebraMap K (AlgebraicClosure K)) x (spec w (euler (line w) A)) = 0

private theorem contact_sizes (s : ℕ) (hD : 2 ≤ D) :
    (2*D+1)^s ≤ D^(3*s) ∧
    2*D^(3*s+1)*s*3^(s-1)*(s*D) < D^(7*s+4) ∧
    2*(D^(3*s+1)*D^(7*s+4)) ≤ D^(10*s+6) ∧
    2*D ≤ D^(10*s+6) := by
  have hd : 0 < D := by omega
  have hs : s ≤ D^s := (Nat.lt_pow_self hD).le
  have ht : 3^(s-1) ≤ D^(2*s) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (show 3 ≤ D^2 by nlinarith) _).trans
      (Nat.pow_le_pow_right (by positivity) (Nat.sub_le _ _))
  refine ⟨?_,?_,?_,?_⟩
  · rw [pow_mul]
    exact Nat.pow_le_pow_left (by nlinarith [Nat.pow_le_pow_left hD 2]) _
  · calc
      _ ≤ D*D^(3*s+1)*D^s*D^(2*s)*(D^s*D) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ hD) hs) ht)
          (Nat.mul_le_mul_right _ hs)
      _ = D^(7*s+3) := by
        rw [← pow_succ', ← pow_add, ← pow_add, ← pow_succ, ← pow_add]
        congr 1
        omega
      _ < _ := Nat.pow_lt_pow_right (by omega) (by omega)
  · refine (Nat.mul_le_mul_right _ hD).trans_eq ?_
    rw [← pow_add, ← pow_succ']
    congr 1
    omega
  · rw [show 10*s+6 = 10*s+5+1 by omega, pow_succ]
    exact Nat.mul_le_mul_right _ (hD.trans (Nat.le_self_pow (by omega) _))

theorem contact_degree_lt (hs : 0 < s) (hD : 2 ≤ D)
    (hΔ : Δ ≠ 0) (hwΔ : Δ ∈ window K s D)
    (ha : A ≠ 0) (hsq : Squarefree A) (hwa : A ∈ window K s D)
    (hr : NoShortRelation (D^(10*s+6)) w) (hp : ContactFactor Δ A w p) :
    D*p.natDegree < radius w := by
  let _ := laurent_ufd K s
  obtain ⟨hc,hB,hbig,hsm⟩ := contact_sizes s hD
  have hsmall : NoShortRelation (2*D) w :=
    fun v hv hb => hr _ hv fun i => (hb i).trans hsm
  have hne : spec w Δ ≠ 0 := by
    apply spec_ne_zero hΔ
    intro v hv hn
    obtain ⟨x,hx,hv⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
    exact hsmall _ hn fun i => (inBox_radius _ i).trans (width_of_window hwΔ x hx y hy)
  let e := Δ.coeff.support.card - 1
  have he : e ≤ D^(3*s) := by
    refine (Nat.sub_le _ _).trans (le_trans ?_ hc)
    rw [← card_shortNormals]
    exact Finset.card_le_card fun v hv => mem_shortNormals.mpr (mem_window.mp hwΔ _ hv)
  have hb (P : Laurent K s) (hP : P ∈ window K s D) : P^e ∈ window K s (D^(3*s+1)) := by
    rw [pow_succ]
    exact window_mono (Nat.mul_le_mul_right _ he) (window_power hP _)
  have hd : 0 < D := by omega
  have hrel := critical_relprime ha hsq (width_of_window hwa) hsmall
  refine common_degree_relprime hs (pow_ne_zero e ha) hrel.pow (hb A hwa)
    (hb _ (euler_window hwa)) (by positivity) hd hB
    (fun v hv hx => hr _ hv fun i => (hx i).trans hbig) hp.1 ?_ ?_
  · rw [map_pow]
    exact spec_sparse_radical hne hp.2.1 fun x hx => (hp.2.2 x hx).1
  · rw [map_pow]
    exact spec_sparse_radical hne hp.2.1 fun x hx => (hp.2.2 x hx).2

end Schinzel.Toric
