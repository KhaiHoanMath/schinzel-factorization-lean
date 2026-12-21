module

public import Schinzel.PencilMinor
public import Schinzel.RamHeightEntries

@[expose] public section

/-!
# The two witnesses for the pencil

One row at each transverse critical point is evaluation at that
point. The second vector consists of the coefficients of its
Bézoutian. We treat each order separately, so each Bézoutian
vanishes at all other points in the group.
-/

noncomputable section
namespace Schinzel.Critical.Pencil
open Polynomial Finset Matrix
open scoped Classical
variable {K ι α : Type*} [Field K] [Infinite K] {B D : ℕ}
  {s : Finset ι} {p q : ι → ℕ} {a b : ι → ℤ} {c d : ι → K}
  {x y : α → K}

theorem witnesses (ha : AffineWeight s p q a) (hb : AffineWeight s p q b)
    (hp : ∀ i ∈ s, p i ≤ B) (hq : ∀ i ∈ s, q i ≤ D)
    (hxy : Function.Injective (fun r => (x r,y r)))
    (h : ∀ r, Point s p q a b c (x r) (y r))
    (hz : ∀ r, value s p q d (x r) (y r) = 0)
    (he : ∀ r, ∑ i ∈ s, term p q d (x r) (y r) i * (a i:K) ≠ 0) :
    let M := pencil B D s p q c d
    ∃ L J : α → Rows B D → K,
      (∀ r j, L r ⬝ᵥ (fun i => (M i j).eval (x r ^ B)) = 0) ∧
      (∀ r, L r ⬝ᵥ J r ≠ 0) ∧
      (∀ r t, r ≠ t → L r ⬝ᵥ J t = 0) ∧
      (∀ r, ∃ u : Cols B D → K[X], M *ᵥ u = fun i => (X - C (x r ^ B)) * C (J r i)) := by
  intro M
  let R (r) := (x r,y r)
  let L (r) := row (4*B) (4*D) Prod.fst Prod.snd (R r)
  let J (r) := H B D s p q c d (R r)
  have hd (r t) : L r ⬝ᵥ J t = separator s p q c d Prod.fst Prod.snd (R t) (R r) :=
    recover (mono (by omega) (by omega) (separator_mem hp hq)) (R r)
  refine ⟨L,J,fun r j => annihilates (R r) (equation_mem c hp hq) (equation_mem d hp hq)
    (h r).on_curve (hz r) j,?_,?_,fun r => certificate hp hq (R r) (h r).on_curve (hz r)⟩
  · intro r
    rw [hd]
    exact Point.separator_diag (h r) ha hb (hz r) (he r)
  · intro r t hrt
    rw [hd]
    exact separator_off (fun h => hrt (hxy h.symm)) (h t).on_curve (h r).on_curve (hz t) (hz r)

theorem minor [Fintype α]
    (ha : AffineWeight s p q a) (hb : AffineWeight s p q b)
    (hp : ∀ i ∈ s, p i ≤ B) (hq : ∀ i ∈ s, q i ≤ D)
    (hxy : Function.Injective (fun r => (x r,y r)))
    (h : ∀ r, Point s p q a b c (x r) (y r))
    (hz : ∀ r, value s p q d (x r) (y r) = 0)
    (he : ∀ r, ∑ i ∈ s, term p q d (x r) (y r) i * (a i:K) ≠ 0) :
    let M := pencil B D s p q c d
    ∃ (n : ℕ) (r : Fin n → Rows B D) (j : Fin n → Cols B D),
      n ≤ (4*B+1)*(4*D+1) ∧ (M.submatrix r j).det ≠ 0 ∧
        (∏ t, (X - C (x t ^ B))) ∣ (M.submatrix r j).det := by
  intro M
  obtain ⟨L,J,hL,hd,ho,hJ⟩ := witnesses ha hb hp hq hxy h hz he
  obtain ⟨n,r,j,hn,hm,hh⟩ := Schinzel.Pencil.exists_minor M (fun t => x t ^ B) L J hL hd ho hJ
  exact ⟨n,r,j,by simpa [Rows,Indices] using hn,hm,hh⟩

end Schinzel.Critical.Pencil
