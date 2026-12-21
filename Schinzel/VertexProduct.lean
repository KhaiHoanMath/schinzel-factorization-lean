module

public import Schinzel.MonomialLine
public import Mathlib.Algebra.MonoidAlgebra.Support

@[expose] public section

/-!
# Extremal coefficients in a product

In a direction separating each support, the sum of the two maximizers
is an exposed vertex of the product. Only one pair of terms contributes
to its coefficient. Thus if no vertex coefficient is divisible by p²,
the two maximizers cannot both have coefficients divisible by p.
-/

namespace Schinzel

open AddMonoidAlgebra
variable {n p : ℕ} {A B : Laurent ℤ n}

/-- If the distinguished exponent in each factor is the only possible
exception to divisibility by p, at least one distinguished exponent must
maximize the weight in any common separating direction. -/
theorem vertex_product_contra (h : MonomialAt (A * B) p) {v w : Vec n}
    (hv : ∀ u ∈ A.coeff.support, u ≠ v → (p : ℤ) ∣ A.coeff u)
    (hw : ∀ u ∈ B.coeff.support, u ≠ w → (p : ℤ) ∣ B.coeff u)
    {a x y : Vec n} (ha : Generic (collisionSet (rational A)) a)
    (hb : Generic (collisionSet (rational B)) a)
    (hx : x ∈ A.coeff.support) (hy : y ∈ B.coeff.support)
    (hd : 0 < line a (x - v)) (he : 0 < line a (y - w)) : False := by
  have hi := support_separated _ ha
  have hj := support_separated _ hb
  rw [support_rational] at hi hj
  obtain ⟨r, hr, hrmax⟩ := Finset.exists_max_image A.coeff.support (line a) ⟨x, hx⟩
  obtain ⟨s, hs, hsmax⟩ := Finset.exists_max_image B.coeff.support (line a) ⟨y, hy⟩
  have htop (u) (hu : u ∈ A.coeff.support) (t) (ht : t ∈ B.coeff.support)
      (hle : line a (r + s) ≤ line a (u + t)) : u = r ∧ t = s := by
    rw [map_add, map_add] at hle
    have h₁ := hrmax u hu
    have h₂ := hsmax t ht
    exact ⟨hi hu hr (by omega), hj ht hs (by omega)⟩
  have hunique : UniqueAdd A.coeff.support B.coeff.support r s := by
    intro u t hu ht hut
    exact htop u hu t ht (by rw [hut])
  have hc : (A * B).coeff (r + s) = A.coeff r * B.coeff s :=
    coeff_mul_add_of_uniqueAdd hunique
  have hvertex : Smith.Vertex (A * B).coeff.support (r + s) := by
    refine ⟨Finsupp.mem_support_iff.mpr ?_, line a, ?_⟩
    · rw [hc]
      exact mul_ne_zero (Finsupp.mem_support_iff.mp hr) (Finsupp.mem_support_iff.mp hs)
    · intro z hz hne
      obtain ⟨u, hu, t, ht, rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset A B hz)
      apply lt_of_not_ge
      intro hle
      obtain ⟨rfl, rfl⟩ := htop u hu t ht hle
      exact hne rfl
  rw [map_sub, sub_pos] at hd he
  have hr' : r ≠ v := (hd.trans_le (hrmax x hx)).ne' ∘ congrArg (line a)
  have hs' : s ≠ w := (he.trans_le (hsmax y hy)).ne' ∘ congrArg (line a)
  apply h.vertices _ hvertex
  rw [hc, sq]
  exact mul_dvd_mul (hv r hr hr') (hw s hs hs')

end Schinzel
