module

public import Schinzel.MonomialLine

@[expose] public section

/-!
# Independent differences in the two supports

If every cross pair of differences were proportional, the differences
from both supports would lie on the same line. A nonzero integral
linear form annihilating that line would be constant on the support
of the product.
-/

namespace Schinzel
open AddMonoidAlgebra

private theorem support_coordinate {n : ℕ} {s : Finset (Vec n)} {v : Vec n}
    (hs : 2 ≤ s.card) (hv : v ∈ s) : ∃ x ∈ s, ∃ i, (x - v) i ≠ 0 := by
  have hp : 0 < (s.erase v).card := by rw [Finset.card_erase_of_mem hv]; omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hp
  obtain ⟨hne,hx⟩ := Finset.mem_erase.mp hx
  refine ⟨x,hx,?_⟩
  by_contra! h
  exact hne (sub_eq_zero.mp (funext h))

/-- Independently of the choice of the two origins, one difference
from each factor gives a nonzero two-by-two minor. -/
theorem independent_supports {n : ℕ} {A B : Laurent ℤ n} (hn : 2 ≤ n)
    (hr : FullRank (rational (A * B))) (ha : 2 ≤ A.coeff.support.card)
    (hb : 2 ≤ B.coeff.support.card) {v w : Vec n} (hv : v ∈ A.coeff.support)
    (hw : w ∈ B.coeff.support) :
    ∃ x ∈ A.coeff.support, ∃ y ∈ B.coeff.support, ∃ i j,
      (x - v) i * (y - w) j ≠ (x - v) j * (y - w) i := by
  by_contra! h
  obtain ⟨x,hx,i,hi⟩ := support_coordinate ha hv
  obtain ⟨y,hy,k,hk⟩ := support_coordinate hb hw
  have he : (y - w) i ≠ 0 := by
    intro hz
    exact mul_ne_zero hi hk ((h x hx y hy i k).trans (by rw [hz,mul_zero]))
  obtain ⟨j,hj⟩ := Fintype.exists_ne_of_one_lt_card
    (show 1 < Fintype.card (Fin n) by rw [Fintype.card_fin]; omega) i
  let e (l : Fin n) := Pi.evalAddMonoidHom (fun _ : Fin n => ℤ) l
  let ℓ := (x - v) i • e j - (x - v) j • e i
  have hnz : ℓ ≠ 0 := by
    intro hz
    have he' := DFunLike.congr_fun hz (Pi.single j 1)
    simp [ℓ,e,hj] at he'
    exact hi he'
  have hA (t) (ht : t ∈ A.coeff.support) : ℓ t = ℓ v := by
    rw [← sub_eq_zero,← map_sub]
    change (x - v) i * (t - v) j - (x - v) j * (t - v) i = 0
    apply mul_left_cancel₀ he
    linear_combination (t - v) i * h x hx y hy i j - (x - v) i * h t ht y hy i j
  have hB (t) (ht : t ∈ B.coeff.support) : ℓ t = ℓ w := by
    rw [← sub_eq_zero,← map_sub]
    exact sub_eq_zero.mpr (h x hx t ht i j)
  have hprod (t) (ht : t ∈ (rational (A * B)).coeff.support) : ℓ t = ℓ v + ℓ w := by
    rw [support_rational] at ht
    obtain ⟨a,ha',b,hb',rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset A B ht)
    rw [map_add,hA a ha',hB b hb']
  obtain ⟨r,hr',s,hs',hrs⟩ := hr ℓ hnz
  exact hrs ((hprod r hr').trans (hprod s hs').symm)

end Schinzel
