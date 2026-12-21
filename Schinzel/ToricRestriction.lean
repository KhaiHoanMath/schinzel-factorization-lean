module

public import Schinzel.ToricChartVariable
public import Schinzel.ToricRankOne

@[expose] public section

/-!
# Restriction to an irreducible surface by induction

Choose i of maximum weight. For each j up to the degree, first take
the j-th power map on the original torus. Over the function field of
the i-th coordinate the remaining polynomial is monic, has coefficients
in the square of the original box, and retains the pullback property.
The lower-dimensional theorem on the projected line gives the desired
irreducibility over the two-variable function field.
-/

namespace Schinzel.Toric
open Matrix Polynomial

theorem restriction_step {K : Type*} [Field K] {s A D : ℕ}
    (h : MonoDim (FractionRing (Laurent K 1)) s A) (hD : 2 ≤ D)
    (p : Polynomial (Laurent K (s+1))) (hm : p.Monic)
    (hd : 0 < p.natDegree) (hd' : p.natDegree ≤ D)
    (hw : ∀ i, p.coeff i ∈ window K (s+1) D) (hp : PowerStable p)
    (w : Vec (s+1)) (hpos : ∀ i, 0 < w i) (hr : NoShortRelation (D^(2*A)) w) :
    ∃ U : Rect (s+1) 2, (∀ i j, 0 ≤ U i j) ∧ U *ᵥ slope (radius w) = w ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ p.natDegree →
        Irreducible ((p.map (chartPull U)).map (powerField K 2 j)) := by
  obtain ⟨i,hi,he,hgen⟩ := exists_columnChart hpos hr
  refine ⟨columnChart w i,hi,he,?_⟩
  intro j hj hj'
  apply chart_irreducible_power hm
  let q := p.map (pull (scale (s+1) j))
  have hmq : q.Monic := hm.map _
  have heq : (q.map (freeMap i)).natDegree = p.natDegree :=
    (hmq.natDegree_map _).trans (hm.natDegree_map _)
  have hs : D ≤ D^2 := Nat.le_self_pow (by decide) _
  have hpow : PowerStable q := hp.pull hm (scale_det _ (by omega))
  rw [pow_mul] at hgen
  apply h (D^2) (hD.trans hs) _ (hmq.map _) _ _ _ (hpow.free hmq i) _ hgen
  · rwa [heq]
  · rw [heq]
    exact hd'.trans hs
  · intro k
    rw [coeff_map]
    apply window_freeMap
    unfold q
    rw [coeff_map]
    exact window_scalar_cover (hw k) (hj'.trans hd')

end Schinzel.Toric
