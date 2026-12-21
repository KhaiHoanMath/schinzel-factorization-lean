module

public import Schinzel.ToricSurface

@[expose] public section

/-!
# The two-column chart through a direction of positive weight

At a maximal coordinate, keep its variable free and specialize all
others with the remaining exponents. The projection preserves the
same exclusion radius since relations lift by inserting a zero.
-/

namespace Schinzel.Toric
open Matrix
open scoped Matrix

variable {s H : ℕ} {w : Vec (s+1)}

def columnChart (w : Vec (s+1)) (i : Fin (s+1)) : Rect (s+1) 2 :=
  Matrix.of fun j => ![if j = i then 0 else w j, if j = i then 1 else 0]

theorem columnChart_exp (w v : Vec (s+1)) (i : Fin (s+1)) :
    v ᵥ* columnChart w i = ![(v ∘ i.succAbove) ⬝ᵥ (w ∘ i.succAbove), v i] := by
  funext j
  rw [vecMul_apply,dotProduct,Fin.sum_univ_succAbove _ i]
  fin_cases j <;> simp [columnChart,Fin.succAbove_ne,dotProduct]

theorem projected_generic (hr : NoShortRelation H w) (i : Fin (s+1)) :
    NoShortRelation H (w ∘ i.succAbove) := by
  intro v hv hb hz
  let x : Vec (s+1) := i.insertNth 0 v
  apply hr x
  · intro he
    apply hv
    funext j
    simpa [x] using congrFun he (i.succAbove j)
  · intro j
    by_cases hj : j = i
    · simp [hj,x]
    obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hj
    rw [← hk]
    simpa [x] using hb k
  rw [dotProduct,Fin.sum_univ_succAbove _ i]
  simpa [x,dotProduct] using hz

theorem exists_columnChart (hp : ∀ i, 0 < w i) (hr : NoShortRelation H w) :
    ∃ i : Fin (s+1), (∀ j k, 0 ≤ columnChart w i j k) ∧
      columnChart w i *ᵥ slope (radius w) = w ∧ NoShortRelation H (w ∘ i.succAbove) := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun j => (w j).natAbs)
  have he : (radius w:ℤ) = w i := by
    change radius w = (w i).natAbs at hi
    rw [hi,Int.natCast_natAbs,abs_of_pos (hp _)]
  refine ⟨i,?_,?_,projected_generic hr _⟩
  · intro j k
    by_cases hj : j = i
    · fin_cases k <;> simp [columnChart,hj]
    fin_cases k <;> simp [columnChart,hj,(hp j).le]
  · funext j
    by_cases hj : j = i <;> simp [mulVec,columnChart,dotProduct,Fin.sum_univ_two,slope,hj,he]

end Schinzel.Toric
