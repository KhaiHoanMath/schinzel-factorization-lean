module

public import Schinzel.IntermediateHeight
public import Schinzel.StripTest

@[expose] public section

/-!
# A congruent test direction for the detection estimate

The exponent in the strip separation is independent of the exponent
in the no-relation condition. This order of quantifiers allows the
detection estimate to choose its own exponent.
-/

namespace Schinzel.RankInduction
open Matrix
open scoped Matrix

variable {n r D p e : ℕ}

private lemma triple {a : ℕ} (hd : 3 ≤ D) (ha : 1 ≤ a) : 2*a+1 ≤ D*a :=
  (show 2*a+1 ≤ 3*a by omega).trans (Nat.mul_le_mul_right _ hd)

private lemma sum_budget {a b c z : ℕ} (hd : 3 ≤ D)
    (ha : D*a ≤ z) (hb : D*b ≤ z) (hc : D*c ≤ z) : a+b+c ≤ z := by
  have h₁ := (Nat.mul_le_mul_right _ hd).trans ha
  have h₂ := (Nat.mul_le_mul_right _ hd).trans hb
  have h₃ := (Nat.mul_le_mul_right _ hd).trans hc
  omega

private lemma budget {L : ℕ} (hr : r ≤ n) (hd : 3 ≤ D) (hdn : 3^n ≤ D)
    (he : e ≤ D) (hp : 1 ≤ p) (hl : 1 ≤ L)
    (hL : D^(2*n+4)*L = D^((p+1)*(n+3))) :
    ((2*D^(p+1)+1)^r + (2*D^2+1)^r * (2*L+1))*e + e ≤ D^((p+1)*(n+3)) := by
  let H := D^(p+1)
  have hd' : 0 < D := by omega
  have hH : D ≤ H := Nat.le_self_pow (Nat.succ_ne_zero _) D
  have haux (X : ℕ) (hx : 1 ≤ X) : (2*X+1)^r ≤ D*X^n := calc
    _ ≤ (3*X)^r := Nat.pow_le_pow_left (triple le_rfl hx) _
    _ ≤ (3*X)^n := Nat.pow_le_pow_right (Nat.mul_pos (by decide) hx) hr
    _ ≤ D*X^n := by rw [mul_pow]; exact Nat.mul_le_mul_right _ hdn
  rw [add_mul]
  apply sum_budget hd
  · calc
      _ ≤ D * ((D*H^n)*D) := Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (haux H (by omega)) he)
      _ = H^n*D^3 := by ring
      _ ≤ H^n*H^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hH _)
      _ = _ := by rw [← pow_add,pow_mul]
  · calc
      _ ≤ D * (D*(D^2)^n * (D*L) * D) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul (Nat.mul_le_mul (haux _ (Nat.one_le_pow _ _ hd')) (triple hd hl)) he)
      _ = D^(2*n+4)*L := by rw [pow_add,pow_mul]; ring
      _ = _ := hL
  · calc
      _ ≤ D^2 := by rw [sq]; exact Nat.mul_le_mul_left _ he
      _ ≤ _ := Nat.pow_le_pow_right hd' (by
        have hh := Nat.mul_le_mul (show 2 ≤ p+1 by omega) (show 1 ≤ n+3 by omega)
        omega)

theorem grid (hr : r ≤ n) (hd : 3 ≤ D) (hdn : 3^n ≤ D)
    (he : 0 < e) (he' : e ≤ D) (hp : 1 ≤ p) (u : Vec r) :
    ∃ d : Vec r, (∀ i, (d i : ZMod e) = (u i : ZMod e)) ∧
      NoShortRelation (D^(p+1)) d ∧ radius d ≤ D^((p+1)*(n+3)) ∧
      ∀ v : Vec r, v ≠ 0 → radius v ≤ D^2 → radius d ≤ D^(2*n+4) * (v ⬝ᵥ d).natAbs := by
  let L := D^((p+1)*(n+3) - (2*n+4))
  have hl : 1 ≤ L := Nat.one_le_pow _ _ (by omega)
  have hL : D^(2*n+4)*L = D^((p+1)*(n+3)) := by
    have hh : 2*n+4 ≤ (p+1)*(n+3) :=
      (show 2*n+4 ≤ 2*(n+3) by omega).trans (Nat.mul_le_mul_right _ (by omega))
    rw [show L = D^((p+1)*(n+3) - (2*n+4)) from rfl,← pow_add,Nat.add_sub_of_le hh]
  obtain ⟨d,hcong,hbox,hrel,hstrip⟩ := exists_strip_test he
    (budget hr hd hdn he' hp hl hL) u
  have hrad : radius d ≤ D^((p+1)*(n+3)) := Finset.sup_le fun i _ => hbox i
  refine ⟨d,hcong,hrel,hrad,?_⟩
  intro v hv hb
  exact (hrad.trans_eq hL.symm).trans (Nat.mul_le_mul_left _
    (hstrip v hv fun i => (inBox_radius v i).trans hb).le)

end Schinzel.RankInduction
