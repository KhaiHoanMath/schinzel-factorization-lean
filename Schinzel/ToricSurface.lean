module

public import Schinzel.ToricSurfaceBound

@[expose] public section

/-!
# From the two geometric inputs to bounded toric Bertini

We order the branch exponents, retaining only a polynomial loss in
the exclusion radius. A graph on an irreducible surface is then
excluded from splitting by the intersection and contact estimates.
The exponent is uniform for all base dimensions through n.
-/

namespace Schinzel.Toric
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {s D n A : ℕ}

private theorem ordered_bertini
    (hres : SurfaceRestriction K n A) (hgeom : SurfaceIntersections K)
    (hs : 3 ≤ s) (hs' : s ≤ n) (hD : 2 ≤ D)
    {p : Polynomial (Laurent K s)} (hm : p.Monic) (hd : 2 ≤ p.natDegree)
    (hd' : p.natDegree ≤ D) (hw : ∀ i, p.coeff i ∈ window K s D)
    (hp : PowerStable p) (ho : Ordered (branch p))
    {w : Vec s} (hpos : ∀ i, 0 < w i) (hr : NoShortRelation (D^(A+16*(10*s+6))) w) :
    Irreducible (p.map (lineField w)) := by
  have hd0 : 0 < D := by omega
  obtain ⟨U,hu,he,hcov⟩ := hres _ _ hs hs' hD _ hm hd hd' hw hp ho w hpos
    (hr.weaken (Nat.pow_le_pow_right hd0 (Nat.le_add_right ..)))
  exact surface_line hgeom.closed (by omega) hD hm hd hd' hw hp ho
    (hr.weaken (by rw [← pow_mul]; exact Nat.pow_le_pow_right hd0 (Nat.le_add_left ..)))
      hu he hcov

theorem monic_line_of_surfaces
    (hres : SurfaceRestriction K n A) (hgeom : SurfaceIntersections K) :
    ∃ E : ℕ, MonicLineBertini K n E := by
  choose b hb hcone using fun s => exists_ordered_branch (K := K) s
  let e (s : ℕ) := b s + b s * (A+16*(10*s+6))
  refine ⟨(Finset.range (n+1)).sup e,?_⟩
  intro s D hs hs' hD p hm hpos hd hw hp c hc
  by_cases h₁ : p.natDegree = 1
  · apply irreducible_of_degree_eq_one
    rw [degree_eq_natDegree (hm.map _).ne_zero, hm.natDegree_map, h₁, Nat.cast_one]
  have h₀ : 0 < D := by omega
  let D' := D^b s
  have hle : D ≤ D' := Nat.le_self_pow (Nat.ne_of_gt (hb s)) _
  have hD' := hD.trans hle
  have hc' : NoShortRelation (D^b s * D'^(A+16*(10*s+6))) c := by
    unfold D'
    rw [← pow_mul,← pow_add]
    exact hc.weaken (Nat.pow_le_pow_right h₀
      (Finset.le_sup (s := Finset.range (n+1)) (f := e)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hs'))))
  obtain ⟨V,w,k,hV,hwidth,hk,he,hpos',hr,ho⟩ := hcone s p c hD hd hw hc'
    (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (show D' ≠ 0 by omega)))
  have hpow : PowerStable p := hp
  apply irreducible_of_line_multiple hm hk he
  apply ordered_bertini hres hgeom hs hs' hD' (hm.map _)
    _ _ hwidth (hpow.pull hm hV) ho hpos' hr
  · rw [hm.natDegree_map]
    omega
  · rw [hm.natDegree_map]
    exact hd.trans hle

theorem toric_bound_of_surfaces
    (hres : SurfaceRestriction (AlgebraicClosure K) n A)
    (hgeom : SurfaceIntersections (AlgebraicClosure K)) :
    ∃ E : ℕ, ToricBertiniBound K n E := by
  obtain ⟨_,h⟩ := monic_line_of_surfaces hres hgeom
  exact ⟨_,h.descend⟩

end Schinzel.Toric
