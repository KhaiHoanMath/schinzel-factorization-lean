module

public import Schinzel.IntermediatePair

@[expose] public section

/-! # Bounded block operations for eliminating one integral row -/

namespace Schinzel.Intermediate
open Matrix
open scoped Matrix

variable {n A : ℕ}

def tail (x : Vec (n+1)) : Vec n := fun i => x i.succ

@[simp] theorem tail_apply (x : Vec (n+1)) (i : Fin n) : tail x i = x i.succ := rfl

def block (d : ℤ) (v w : Vec n) (M : Mat n) : Mat (n+1) :=
  Matrix.of (Fin.cons (Fin.cons d v : Vec (n+1)) fun i => (Fin.cons (w i) (M i) : Vec (n+1)))

theorem block_bound {M : Mat n} {d : ℤ} {v w : Vec n}
    (hd : d.natAbs ≤ A) (hv : inBox A v) (hw : inBox A w) (hM : entryBound A M) :
    entryBound A (block d v w M) := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [block, of_apply, Fin.cons_zero, Fin.cons_succ]
  · exact hd
  · exact hv _
  · exact hw _
  · exact hM _ _

theorem dot_cons (v x : Vec (n+1)) :
    v ⬝ᵥ x = v 0 * x 0 + tail v ⬝ᵥ tail x := by
  rw [dotProduct, Fin.sum_univ_succ]
  rfl

theorem block_first (d : ℤ) (v w : Vec n) (M : Mat n) (x : Vec (n+1)) :
    (block d v w M *ᵥ x) 0 = d*x 0 + v ⬝ᵥ tail x := by
  simp [mulVec, block, dotProduct, Fin.sum_univ_succ]

theorem block_rest (d : ℤ) (v w : Vec n) (M : Mat n) (x : Vec (n+1)) (i : Fin n) :
    (block d v w M *ᵥ x) i.succ = w i*x 0 + (M *ᵥ tail x) i := by
  simp [mulVec, block, dotProduct, Fin.sum_univ_succ]

def keepFirst (M : Mat n) : Mat (n+1) := block 1 0 0 M

theorem keepFirst_bound {M : Mat n} (hA : 1 ≤ A) (hM : entryBound A M) :
    entryBound A (keepFirst M) :=
  block_bound (by simpa using hA) (fun _ => by simp) (fun _ => by simp) hM

@[simp] theorem keepFirst_zero (M : Mat n) (x : Vec (n+1)) :
    (keepFirst M *ᵥ x) 0 = x 0 := by simp [keepFirst, block_first]

@[simp] theorem keepFirst_tail (M : Mat n) (x : Vec (n+1)) :
    tail (keepFirst M *ᵥ x) = M *ᵥ tail x := by
  funext i
  simp [keepFirst, block_rest]

theorem keepFirst_inverse {M N : Mat n} (h : M * N = 1) :
    keepFirst M * keepFirst N = 1 := by
  apply Matrix.mulVec_injective
  funext x
  rw [← mulVec_mulVec, one_mulVec]
  funext i
  cases i using Fin.cases with
  | zero => simp
  | succ i =>
    change tail (keepFirst M *ᵥ keepFirst N *ᵥ x) i = _
    rw [keepFirst_tail, keepFirst_tail, mulVec_mulVec, h, one_mulVec]
    rfl

def pair (n : ℕ) (p q r s : ℤ) : Mat (n+2) :=
  block p (Pi.single 0 r) (Pi.single 0 q) (block s 0 0 1)

private theorem single_bound {z : ℤ} (hz : z.natAbs ≤ A) :
    inBox A (Pi.single 0 z : Vec (n+1)) := by
  intro i
  rw [Pi.single_apply]
  split
  · exact hz
  simp

theorem pair_bound {p q r s : ℤ} (hA : 1 ≤ A)
    (hp : p.natAbs ≤ A) (hq : q.natAbs ≤ A)
    (hr : r.natAbs ≤ A) (hs : s.natAbs ≤ A) :
    entryBound A (pair n p q r s) :=
  block_bound hp (single_bound hr) (single_bound hq)
    (block_bound hs (fun _ => by simp) (fun _ => by simp) (entryBound.identity hA))

@[simp] theorem pair_zero (p q r s : ℤ) (x : Vec (n+2)) :
    (pair n p q r s *ᵥ x) 0 = p*x 0 + r*x (Fin.succ 0) := by
  simp [pair, block_first, single_dotProduct]

@[simp] theorem pair_one (p q r s : ℤ) (x : Vec (n+2)) :
    (pair n p q r s *ᵥ x) (Fin.succ 0) = q*x 0 + s*x (Fin.succ 0) := by
  rw [pair, block_rest, block_first]
  simp

@[simp] theorem pair_rest (p q r s : ℤ) (x : Vec (n+2)) (i : Fin n) :
    (pair n p q r s *ᵥ x) i.succ.succ = x i.succ.succ := by
  simp [pair, block_rest]

theorem pair_inverse {p q r s : ℤ} (h : p*s-r*q = 1) :
    pair n s (-q) (-r) p * pair n p q r s = 1 := by
  apply Matrix.mulVec_injective
  funext x
  rw [← mulVec_mulVec, one_mulVec]
  funext i
  cases i using Fin.cases with
  | zero =>
    simp only [pair_zero, pair_one]
    linear_combination x 0*h
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      simp only [pair_zero, pair_one]
      linear_combination x (Fin.succ 0)*h
    | succ _ => simp

end Schinzel.Intermediate
