module

public import Schinzel.RamHeightFixed

@[expose] public section

/-!
# Simultaneous height bounds in both coordinates

Partition by the order of the first nonzero binomial jet, apply one
pencil per class, and repeat with the coordinates interchanged.
-/

noncomputable section
namespace Schinzel.Critical
open Finset NumberField Real
open scoped Classical

variable {K ι α : Type*} [Field K] {B D : ℕ}
  {s : Finset ι} {p q : ι → ℕ} {a b : ι → ℤ} {c : ι → K}

theorem AffineWeight.swap (ha : AffineWeight s p q a) : AffineWeight s q p a := by
  obtain ⟨u,v,w,h⟩ := ha
  exact ⟨v,u,w,fun i hi => by rw [h i hi,add_comm (u * _)]⟩

theorem Point.swap {x y : K} (h : Point s p q a b c x y) : Point s q p a b c y x := by
  have e : term q p c y x = term p q c x y := by
    ext i
    unfold term
    ring
  exact ⟨h.nonzero_y,h.nonzero_x,by simpa only [value,e] using h.on_curve,
    by simpa only [e] using h.critical,by simpa only [e] using h.transverse⟩

namespace Pencil
variable [NumberField K] [Fintype α] {x y : α → K}
  {u : InfinitePlace K → ℝ} {v : FinitePlace K → ℝ}

theorem height_fst
    (ha : AffineWeight s p q a) (hb : AffineWeight s p q b)
    (hp : ∀ i ∈ s, p i ≤ B) (hq : ∀ i ∈ s, q i ≤ D)
    (hinj : Set.InjOn a s) (hc : ∀ i ∈ s, c i ≠ 0)
    (hxy : Function.Injective (fun r => (x r,y r)))
    (h : ∀ r, Point s p q a b c (x r) (y r))
    (hu : ∀ w, 1 ≤ u w) (hv : ∀ w, 1 ≤ v w) (hs : Function.HasFiniteMulSupport v)
    (hcu : ∀ w : InfinitePlace K, ∀ i ∈ s, w (c i) ≤ u w)
    (hcv : ∀ w : FinitePlace K, ∀ i ∈ s, w (c i) ≤ v w)
    (hdu : ∀ k ≤ s.card, ∀ w : InfinitePlace K, ∀ i ∈ s, w (jetCoeff a c k i) ≤ u w)
    (hdv : ∀ k ≤ s.card, ∀ w : FinitePlace K, ∀ i ∈ s, w (jetCoeff a c k i) ≤ v w) :
    ∑ r, (B:ℝ) * pointHeight (x r) ≤
      s.card * cost ((4*B+1)*(4*D+1)) (pencilHeight u v) := by
  choose k _ hk hz _ he using fun r => (h r).order hinj hc
  let j (r : α) : Fin s.card := ⟨k r,Nat.lt_of_succ_lt (hk r)⟩
  rw [← Fintype.sum_fiberwise j]
  have hsum (l : Fin s.card) :
      ∑ r : {r // j r = l}, (B:ℝ) * pointHeight (x r) ≤
        cost ((4*B+1)*(4*D+1)) (pencilHeight u v) := by
    refine fixed_height (x := fun r : {r // j r = l} => x r) (y := fun r => y r.val)
      ha hb hp hq hinj (fun _ _ e => Subtype.ext (hxy e)) (fun r => h r)
      ?_ ?_ hu hv hs hcu hcv (hdu l l.isLt.le) (hdv l l.isLt.le)
    · rintro ⟨r,hr⟩
      subst l
      exact hz r _ le_rfl
    · rintro ⟨r,hr⟩
      subst l
      exact he r
  refine (sum_le_sum (fun l _ => hsum l)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem height_both
    (ha : AffineWeight s p q a) (hb : AffineWeight s p q b)
    (hp : ∀ i ∈ s, p i ≤ B) (hq : ∀ i ∈ s, q i ≤ D)
    (hinj : Set.InjOn a s) (hc : ∀ i ∈ s, c i ≠ 0)
    (hxy : Function.Injective (fun r => (x r,y r)))
    (h : ∀ r, Point s p q a b c (x r) (y r))
    (hu : ∀ w, 1 ≤ u w) (hv : ∀ w, 1 ≤ v w) (hs : Function.HasFiniteMulSupport v)
    (hcu : ∀ w : InfinitePlace K, ∀ i ∈ s, w (c i) ≤ u w)
    (hcv : ∀ w : FinitePlace K, ∀ i ∈ s, w (c i) ≤ v w)
    (hdu : ∀ k ≤ s.card, ∀ w : InfinitePlace K, ∀ i ∈ s, w (jetCoeff a c k i) ≤ u w)
    (hdv : ∀ k ≤ s.card, ∀ w : FinitePlace K, ∀ i ∈ s, w (jetCoeff a c k i) ≤ v w) :
    ∑ r, ((B:ℝ) * pointHeight (x r) + (D:ℝ) * pointHeight (y r)) ≤
      2 * (s.card * cost ((4*B+1)*(4*D+1)) (pencilHeight u v)) := by
  rw [sum_add_distrib,two_mul]
  refine add_le_add (height_fst ha hb hp hq hinj hc hxy h hu hv hs hcu hcv hdu hdv) ?_
  rw [mul_comm (4*B+1)]
  exact height_fst ha.swap hb.swap hq hp hinj hc (x := y) (y := x)
    (fun _ _ e => hxy (congrArg Prod.swap e)) (fun r => (h r).swap) hu hv hs hcu hcv hdu hdv

end Pencil
end Schinzel.Critical
