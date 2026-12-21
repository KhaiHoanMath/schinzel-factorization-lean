module

public import Schinzel.Laurent
public import Schinzel.FactorExistence
public import Mathlib.Algebra.Squarefree.Basic

@[expose] public section

/-! # Descent of irreducibility by counting factors over the base field -/

noncomputable section
namespace Schinzel
open UniqueFactorizationMonoid Matrix
variable {K : Type*} [Field K] {n : ℕ} {U : Mat n}

attribute [local instance] laurent_ufd

def factorCount (P : Laurent K n) : ℕ := (factors P).card

variable {P Q : Laurent K n}

theorem factorCount_mul (hp : P ≠ 0) (hq : Q ≠ 0) :
    factorCount (P * Q) = factorCount P + factorCount Q := by
  unfold factorCount
  rw [Multiset.card_eq_card_of_rel (factors_mul hp hq), Multiset.card_add]

theorem factorCount_pos (h : P ≠ 0) (hn : ¬ IsUnit P) : 0 < factorCount P := by
  unfold factorCount
  exact Nat.pos_of_ne_zero (fun hz => hn ((factors_eq_zero h).mp
    (Multiset.card_eq_zero.mp hz)))

theorem factorCount_one (hp : Irreducible P) : factorCount P = 1 :=
  card_factors_of_irreducible hp

theorem irreducible_of_count_one (hp : P ≠ 0) (hn : ¬ IsUnit P)
    (he : factorCount P = 1) : Irreducible P := by
  refine ⟨hn, ?_⟩
  rintro X Y rfl
  by_contra! h
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hp
  rw [factorCount_mul hx hy] at he
  have h₁ := factorCount_pos hx h.1
  have h₂ := factorCount_pos hy h.2
  omega

theorem pull_ne_zero (hU : U.det ≠ 0) (hp : P ≠ 0) : pull U P ≠ 0 :=
  fun h => hp (pull_injective hU (h.trans (map_zero _).symm))

theorem factorCount_mono (hU : U.det ≠ 0) (hp : P ≠ 0) :
    factorCount P ≤ factorCount (pull U P) := by
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hp rfl).elim
  | unit u hu =>
    have h : factors u = 0 := (factors_eq_zero hp).mpr hu
    simp [factorCount,h]
  | mul a i ha hi ih =>
    rw [factorCount_mul hi.ne_zero ha, map_mul, factorCount_mul
      (pull_ne_zero hU hi.ne_zero) (pull_ne_zero hU ha), factorCount_one hi]
    exact Nat.add_le_add (factorCount_pos (pull_ne_zero hU hi.ne_zero)
      (mt (isUnit_pull_iff hU i).mp hi.not_isUnit)) (ih ha)

/-- A proper splitting of any one factor would strictly increase the count. -/
theorem irreducible_pull_of_count (hU : U.det ≠ 0) (hp : P ≠ 0)
    (he : factorCount (pull U P) ≤ factorCount P)
    (hq : Irreducible Q) (hd : Q ∣ P) : Irreducible (pull U Q) := by
  obtain ⟨D,rfl⟩ := hd
  obtain ⟨hQ,hD⟩ := mul_ne_zero_iff.mp hp
  apply irreducible_of_count_one (pull_ne_zero hU hQ)
    (mt (isUnit_pull_iff hU Q).mp hq.not_isUnit)
  rw [map_mul, factorCount_mul (pull_ne_zero hU hQ) (pull_ne_zero hU hD),
    factorCount_mul hQ hD, factorCount_one hq] at he
  have h₁ := factorCount_mono hU hD
  have h₂ := factorCount_mono hU hQ
  rw [factorCount_one hq] at h₂
  omega


/-- Irreducibility under every isogeny through which b factors. -/
def StableAlong (P : Laurent K n) (b : Vec n) : Prop :=
  ∀ V : Mat n, V.det ≠ 0 → b ∈ V.mulVecLin.range → Irreducible (pull V P)

/-- Numerical consequence of the geometric comparison in Lemma 7.1. -/
def CountComparison (P : Laurent K n) (e : ℕ) : Prop :=
  ∀ U V : Mat n, U.det ≠ 0 → V.det ≠ 0 →
    (U * V).mulVecLin.range ⊔ multiples n e = U.mulVecLin.range →
    factorCount (pull (U * V) P) ≤ factorCount (pull U P)

theorem stable_of_lattice {a b : Vec n} {e : ℕ} (hp : P ≠ 0)
    (hc : CountComparison P e) (hU : U.det ≠ 0)
    (he : U.mulVecLin.range = lattice e a) (hb : U.mulVec b = a)
    (hq : Irreducible Q) (hd : Q ∣ pull U P) : StableAlong Q b := by
  intro V hv hV
  apply irreducible_pull_of_count hv (pull_ne_zero hU hp) _ hq hd
  rw [← pull_mul]
  apply hc U V hU hv
  rw [mulVecLin_mul, LinearMap.range_comp]
  exact map_sup_multiples he hb hV

end Schinzel
