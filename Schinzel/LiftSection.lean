module

public import Schinzel.LiftSectionAvoid

@[expose] public section

/-!
# Finite form of the simultaneous approximation in Section 6

All estimates are over the integers. D is the number of subdivisions,
R the excluded radius of relations, and Q the greatest order of the
covers. The error estimates hold even after adding any residue less
than Q. No primitivity assumption on the original vector is needed.
-/

namespace Schinzel
namespace SectionLift

variable {m A B D T Q : ℕ}

private theorem move_bound (hm : 0 < m) (hD : 0 < D)
    (hA : (T+Q+2)*m^2*D ≤ A) (hB : A/m ≤ B) (hB' : B ≤ A/m+T) :
    0 < B ∧ A ≤ 2*m*B ∧ m*B ≤ 2*A ∧
    ∀ b : ℕ, b ≤ Q → ((A:ℤ) - (m:ℤ)*B + (m:ℤ)*b).natAbs*m*D ≤ A := by
  have hsize : T*m+Q*m+2*m ≤ A := by
    calc
      _ = (T+Q+2)*m := by ring
      _ ≤ (T+Q+2)*m^2*D :=
        (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)).trans
          (Nat.le_mul_of_pos_right _ hD)
      _ ≤ _ := hA
  have hp : 0 < A/m := Nat.div_pos (by omega) hm
  have hlo : A ≤ 2*m*B := calc
    A ≤ m*(A/m+1) := (Nat.lt_mul_div_succ A hm).le
    _ ≤ m*(B+B) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*m*B := by ring
  have hhi : m*B ≤ A+T*m := calc
    m*B ≤ m*(A/m+T) := Nat.mul_le_mul_left _ hB'
    _ ≤ A+T*m := by
      rw [mul_add, mul_comm m T]
      exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  refine ⟨hp.trans_le hB,hlo,by omega,?_⟩
  intro b hb
  have hlo' : A < m*B + m := by
    rw [← Nat.mul_succ]
    exact (Nat.lt_mul_div_succ A hm).trans_le (Nat.mul_le_mul_left _ (by omega))
  have hb' := Nat.mul_le_mul_left m hb
  rw [mul_comm m Q] at hb'
  have h : ((A:ℤ) - (m:ℤ)*B + (m:ℤ)*b).natAbs ≤ (T+Q+2)*m := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, add_mul, add_mul]
    omega
  exact (Nat.mul_le_mul_right D (Nat.mul_le_mul_right m h)).trans
    (by rwa [mul_assoc (T+Q+2), ← sq])

private theorem remainder_bound {x y : ℤ} (hm : 0 < m)
    (hlo : A ≤ 2*m*B) (hy : y.natAbs ≤ m)
    {b : ℕ} (hb : ((A:ℤ) - (m:ℤ)*B + (m:ℤ)*b).natAbs*m*D ≤ A)
    (he : ((m:ℤ)*x - (A:ℤ)*y).natAbs * D < A) :
    (x - (B:ℤ)*y + (b:ℤ)*y).natAbs*D ≤ 4*B := by
  apply Nat.le_of_mul_le_mul_left _ hm
  calc
    _ = ((m:ℤ)*(x - (B:ℤ)*y + (b:ℤ)*y)).natAbs*D := by
      rw [Int.natAbs_mul, Int.natAbs_natCast, mul_assoc]
    _ = ((m*x - (A:ℤ)*y) + ((A:ℤ) - m*B + m*b)*y).natAbs*D := by ring_nf
    _ ≤ (((m:ℤ)*x - A*y).natAbs + ((A:ℤ) - m*B + m*b).natAbs*y.natAbs)*D :=
      Nat.mul_le_mul_right _ (by rw [← Int.natAbs_mul]; exact Int.natAbs_add_le ..)
    _ ≤ A + A := by
      rw [add_mul]
      exact Nat.add_le_add he.le ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hy)).trans hb)
    _ ≤ 2*m*B + 2*m*B := Nat.add_le_add hlo hlo
    _ = _ := by ring

end SectionLift

open SectionLift

/-- One pair of columns works for every cyclic cover up to order Q. -/
theorem section_approx {s D Q R : ℕ} (w : Vec s) (hs : 2 ≤ s) (hD : 2 ≤ D)
    (hQ : 0 < Q) (hR : NoShortRelation R w)
    (hN : (Q*(2*R+1)^s+Q+2)*(D^s)^2*D ≤ radius w) :
    ∃ (c r : Vec s) (B : ℕ), w = r + (B:ℤ) • c ∧
      0 < radius c ∧ radius c ≤ D^s ∧ 0 < B ∧
      radius w ≤ 2*radius c*B ∧ radius c*B ≤ 2*radius w ∧ radius r*D ≤ 4*B ∧
      ∀ q : ℕ, 0 < q → q ≤ Q → NoShortRelation R (r + ((B%q:ℕ):ℤ) • c) ∧
        radius (r + ((B%q:ℕ):ℤ) • c)*D ≤ 4*B := by
  have hd : 0 < D := by omega
  have ha : 0 < radius w := lt_of_lt_of_le (by positivity) hN
  obtain ⟨c,hc,hM,hap⟩ := simultaneous_dirichlet w (by omega) ha hd
  obtain ⟨B,hB,hB',hgood⟩ := avoid_short w c hR (radius w / radius c) Q
  have hN' : (Q*(2*R+1)^s+Q+2)*(radius c)^2*D ≤ radius w :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM _))).trans hN
  obtain ⟨hBp,hlo,hhi,hres⟩ := move_bound hc hd hN' hB hB'
  let r := w - (B:ℤ) • c
  have hbound (b : ℕ) (hb : b < Q) : radius (r + (b:ℤ) • c)*D ≤ 4*B := by
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup Finset.univ
      (show (Finset.univ : Finset (Fin s)).Nonempty from ⟨⟨0,by omega⟩,Finset.mem_univ _⟩)
      (fun i => ((r + (b:ℤ) • c) i).natAbs)
    unfold radius
    rw [hi]
    exact remainder_bound hc hlo (inBox_radius c i) (hres b hb.le) (hap i)
  refine ⟨c,r,B,(sub_add_cancel _ _).symm,hc,hM,hBp,hlo,hhi,?_,?_⟩
  · simpa only [Nat.cast_zero, zero_smul, add_zero] using hbound 0 hQ
  · exact fun q hq hu => ⟨hgood q hq hu, hbound _ ((Nat.mod_lt _ hq).trans_le hu)⟩

end Schinzel
