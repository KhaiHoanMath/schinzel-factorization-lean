module

public import Schinzel.TheoremA

@[expose] public section

/-! # The action of translations by torsion points on Laurent equations -/

noncomputable section
namespace Schinzel
open AddMonoidAlgebra
variable {K : Type*} [Field K] {n : ℕ}

def translate (ζ : Kˣ) (a : Vec n) (P : Laurent K n) : Laurent K n :=
  coeffEquiv.symm (Finsupp.onFinset P.coeff.support
    (fun v => (ζ ^ dotProduct v a).val * P.coeff v)
    fun _ h => Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul h))

theorem translate_twist (ζ : Kˣ) (a : Vec n) (P : Laurent K n) :
    Smith.Twist ζ a P (translate ζ a P) := fun _ => rfl

theorem translate_zero (ζ : Kˣ) (P : Laurent K n) : translate ζ 0 P = P := by
  ext v
  rw [← translate_twist, dotProduct_zero, zpow_zero, Units.val_one, one_mul]

theorem translate_add (ζ : Kˣ) (a b : Vec n) (P : Laurent K n) :
    translate ζ (a + b) P = translate ζ a (translate ζ b P) := by
  ext v
  rw [← translate_twist, ← translate_twist, ← translate_twist,
    dotProduct_add, zpow_add, Units.val_mul, mul_assoc]

def deck (ζ : Kˣ) (a : Vec n) : Laurent K n ≃+* Laurent K n where
  toFun := translate ζ a
  invFun := translate ζ (-a)
  left_inv P := by rw [← translate_add, neg_add_cancel, translate_zero]
  right_inv P := by rw [← translate_add, add_neg_cancel, translate_zero]
  map_add' P Q := by
    ext v
    rw [← translate_twist, coeff_add, coeff_add, Finsupp.add_apply, Finsupp.add_apply,
      ← translate_twist, ← translate_twist, mul_add]
  map_mul' P Q := by
    ext v
    exact ((translate_twist ζ a (P * Q)) v).symm.trans
      (((translate_twist ζ a P).mul (translate_twist ζ a Q)) v)

theorem deck_twist (ζ : Kˣ) (a : Vec n) (P : Laurent K n) :
    Smith.Twist ζ a P (deck ζ a P) := translate_twist ζ a P

@[instance_reducible] def deckAction (ζ : Kˣ) : AddAction (Vec n) (Laurent K n) where
  vadd := fun a P => deck ζ a P
  zero_vadd := translate_zero ζ
  add_vadd := translate_add ζ

theorem deck_pull (ζ : Kˣ) (a : Vec n) {m : ℕ} (hζ : orderOf ζ = m)
    (F : Laurent K n) :
    deck ζ a (pull ((m : ℤ) • (1 : Mat n)) F) = pull ((m : ℤ) • (1 : Mat n)) F := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | single v c =>
    rw [pull_single, Matrix.vecMul_smul, Matrix.vecMul_one]
    ext w
    rw [← deck_twist, coeff_single, Finsupp.single_apply]
    split
    · next h =>
      subst w
      rw [smul_dotProduct, smul_eq_mul, zpow_mul, zpow_natCast, ← hζ,
        pow_orderOf_eq_one, one_zpow, Units.val_one, one_mul]
    · exact mul_zero _

end Schinzel
