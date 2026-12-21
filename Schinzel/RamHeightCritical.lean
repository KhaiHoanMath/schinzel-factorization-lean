module

public import Schinzel.RamHeightDifferences

@[expose] public section

/-!
# Separating the critical points

Take the determinant of the divided differences of F and of its last
vanishing jet at the chosen point. This polynomial vanishes at every
other critical point of at least the same order. Its value on the
diagonal is a nonzero Jacobian. The construction does not require F
and its Euler derivative to have no common component.
-/

noncomputable section
namespace Schinzel.Critical
open Finset FiniteJet
open scoped Classical

variable {K ι α : Type*} [Field K] {s : Finset ι} {p q : ι → ℕ} {a b : ι → ℤ}
  {c : ι → K} {X Y : α → K} {r t : α} {B C : ℕ}

/-- The three conditions F = R = 0, A ≠ 0 in plane coordinates. -/
structure Point (s : Finset ι) (p q : ι → ℕ) (a b : ι → ℤ) (c : ι → K) (x y : K) : Prop where
  nonzero_x : x ≠ 0
  nonzero_y : y ≠ 0
  on_curve : value s p q c x y = 0
  critical : ∑ i ∈ s, term p q c x y i * (a i:K) = 0
  transverse : ∑ i ∈ s, term p q c x y i * (b i:K) ≠ 0

def jetCoeff (a : ι → ℤ) (c : ι → K) (k : ℕ) (i : ι) :=
  c i * ((Ring.choose (a i) k : ℤ):K)

theorem jet_value (s : Finset ι) (p q : ι → ℕ) (a : ι → ℤ) (c : ι → K) (x y : K) (k : ℕ) :
    value s p q (jetCoeff a c k) x y = jet s a (term p q c x y) k := by
  rw [value,jet]
  refine sum_congr rfl fun i _ => ?_
  unfold term jetCoeff
  ring

theorem Point.order [CharZero K] {x y : K} (h : Point s p q a b c x y)
    (ha : Set.InjOn a s) (hc : ∀ i ∈ s, c i ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ k+1 < s.card ∧ (∀ j ≤ k, value s p q (jetCoeff a c j) x y = 0) ∧
      value s p q (jetCoeff a c (k+1)) x y ≠ 0 ∧
      ∑ i ∈ s, term p q (jetCoeff a c k) x y i * (a i:K) ≠ 0 := by
  have hs : s.Nonempty := by
    by_contra! he
    exact h.transverse (by rw [he,sum_empty])
  have ht (i : ι) (hi : i ∈ s) : term p q c x y i ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hc i hi) (pow_ne_zero _ h.nonzero_x))
      (pow_ne_zero _ h.nonzero_y)
  obtain ⟨k,hk,hsize,hvan,hord,hder⟩ := first_jet hs ha ht h.on_curve h.critical
  refine ⟨k,hk,hsize,fun j hj => (jet_value _ _ _ _ _ _ _ _).trans (hvan _ hj),
    (jet_value _ _ _ _ _ _ _ _).trans_ne hord,?_⟩
  refine ne_of_eq_of_ne (sum_congr rfl fun i _ => ?_) hder
  unfold term jetCoeff
  ring

/-- The determinant of the two divided-difference rows. -/
def separator (s : Finset ι) (p q : ι → ℕ) (c d : ι → K) (X Y : α → K) (r : α) : α → K :=
  dx s p q c X Y r * dy s p q d X Y r - dy s p q c X Y r * dx s p q d X Y r

variable {d : ι → K}

theorem separator_mem (hp : ∀ i ∈ s, p i ≤ B) (hq : ∀ i ∈ s, q i ≤ C) :
    separator s p q c d X Y r ∈ rect (2*B) (2*C) X Y :=
  Submodule.sub_mem _ (rect_mul (dx_mem _ _ _ _ hp hq) (dy_mem _ _ _ _ hq))
    (rect_mul (dy_mem _ _ _ _ hq) (dx_mem _ _ _ _ hp hq))

theorem separator_off (hne : (X r,Y r) ≠ (X t,Y t))
    (hcr : value s p q c (X r) (Y r) = 0) (hct : value s p q c (X t) (Y t) = 0)
    (hdr : value s p q d (X r) (Y r) = 0) (hdt : value s p q d (X t) (Y t) = 0) :
    separator s p q c d X Y r t = 0 := by
  have h := difference s p q c X Y r t
  have h' := difference s p q d X Y r t
  rw [hcr,hct,sub_zero] at h
  rw [hdr,hdt,sub_zero] at h'
  simp only [separator,Pi.mul_apply,Pi.sub_apply]
  by_cases he : X t = X r
  · have hy : Y t ≠ Y r := fun hy => hne (Prod.ext he.symm hy.symm)
    rw [he,sub_self,mul_zero,zero_add] at h h'
    rw [(mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hy),
      (mul_eq_zero.mp h').resolve_right (sub_ne_zero.mpr hy),zero_mul,mul_zero,sub_zero]
  · apply mul_right_cancel₀ (sub_ne_zero.mpr he)
    linear_combination dy s p q d X Y r t * h - dy s p q c X Y r t * h'

theorem Point.separator_diag (h : Point s p q a b c (X r) (Y r))
    (ha : AffineWeight s p q a) (hb : AffineWeight s p q b)
    (hd : value s p q d (X r) (Y r) = 0)
    (he : ∑ i ∈ s, term p q d (X r) (Y r) i * (a i:K) ≠ 0) :
    separator s p q c d X Y r r ≠ 0 := by
  obtain ⟨u,v,w,h₁⟩ := ha
  obtain ⟨u',v',w',h₂⟩ := hb
  have hz := h.critical
  have ht := h.transverse
  rw [expand_weight _ X Y r h₁ h.on_curve] at hz
  rw [expand_weight _ X Y r h₂ h.on_curve] at ht
  rw [expand_weight _ X Y r h₁ hd] at he
  intro hsep
  simp only [separator,Pi.mul_apply,Pi.sub_apply] at hsep
  apply mul_ne_zero ht he
  linear_combination
    ((u':K) * dx s p q d X Y r r * X r + (v':K) * dy s p q d X Y r r * Y r) * hz +
    (((u':K)*v - (v':K)*u)*X r*Y r) * hsep

theorem rows_independent [CharZero K] [Fintype α]
    (ha : AffineWeight s p q a) (hb : AffineWeight s p q b)
    (hp : ∀ i ∈ s, p i ≤ B) (hq : ∀ i ∈ s, q i ≤ C)
    (hinj : Set.InjOn a s) (hc : ∀ i ∈ s, c i ≠ 0)
    (hxy : Function.Injective (fun r => (X r,Y r)))
    (h : ∀ r, Point s p q a b c (X r) (Y r)) :
    LinearIndependent K (row (2*B) (2*C) X Y) := by
  choose k _ _ hz _ he using fun r => (h r).order hinj hc
  apply independent_of_triangular k
  intro r
  refine ⟨separator s p q c (jetCoeff a c (k r)) X Y r,separator_mem hp hq,
    (h r).separator_diag ha hb (hz r _ le_rfl) (he r),?_⟩
  intro t hne hkt
  exact separator_off (fun h => hne (hxy h)) (h r).on_curve (h t).on_curve
    (hz r _ le_rfl) (hz t _ hkt)

/-- The critical point bound counts distinct pairs, including all
conjugates. It is uniform in the two weights and in the coefficients. -/
theorem card_bound [CharZero K] [Fintype α]
    (ha : AffineWeight s p q a) (hb : AffineWeight s p q b)
    (hp : ∀ i ∈ s, p i ≤ B) (hq : ∀ i ∈ s, q i ≤ C)
    (hinj : Set.InjOn a s) (hc : ∀ i ∈ s, c i ≠ 0)
    (hxy : Function.Injective (fun r => (X r,Y r)))
    (h : ∀ r, Point s p q a b c (X r) (Y r)) :
    Fintype.card α ≤ (2*B+1)*(2*C+1) :=
  card_le_of_rows (rows_independent ha hb hp hq hinj hc hxy h)

end Schinzel.Critical
