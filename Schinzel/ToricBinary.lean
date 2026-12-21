module

public import Schinzel.ToricBertini
public import Schinzel.BinaryNormalize
public import Schinzel.CoverLaurent

@[expose] public section

/-!
# The effective bound in rank two

The base lattice can be taken to be the two-column matrix itself.
Its first column repeats the fibre column, so the additional variable
can be removed by a shear. No degree estimate on the equation is needed.
-/

namespace Schinzel

open Matrix Polynomial

variable {K : Type*} [Field K] {n D : ℕ} {G : Laurent K n} {r d : Vec n}

theorem genericFibre_of_irreducible {P : Laurent K 2}
    (hi : Irreducible P) (hr : FullRank P) : Irreducible (genericFibre P) := by
  let D := (collisionSet P).sup radius
  have hb : ∀ v ∈ P.coeff.support, ∀ w ∈ P.coeff.support,
      (v 0 - w 0).natAbs ≤ D ∧ (v 1 - w 1).natAbs ≤ D := by
    intro v hv w hw
    have h : v-w ∈ collisionSet P :=
      Finset.mem_biUnion.mpr ⟨v,hv,Finset.mem_image.mpr ⟨w,hw,rfl⟩⟩
    have h' : radius (v-w) ≤ D := Finset.le_sup (f := radius) h
    exact ⟨(inBox_radius (v-w) 0).trans h', (inBox_radius (v-w) 1).trans h'⟩
  obtain ⟨F,he,h0,_,hd,_⟩ := binary_normalize hr hi.ne_zero hb
  exact (he.map genericFibre).irreducible ((genericFibre_irreducible_iff h0).mpr
    (cover_fraction_irreducible (he.symm.irreducible hi) h0 hd))

theorem fibreColumns_mul (V : Mat n) (x : Vec n) :
    V * fibreColumns x 1 = fibreColumns (V *ᵥ x) V := by
  ext i j
  cases j using Fin.cases with
  | zero => simp [Matrix.mul_apply,fibreColumns,mulVec,dotProduct]
  | succ j => simp [Matrix.mul_apply,fibreColumns,Matrix.one_apply]

theorem irreducible_of_duplicate {V : Mat n} {x : Vec n}
    (h : Irreducible (chartPull (fibreColumns (V *ᵥ x) V) G)) : Irreducible (pull V G) := by
  rw [← fibreColumns_mul,chartPull_mul,← fibreMatrix_pull] at h
  have hu : IsUnit (fibreMatrix x 1).det := by rw [det_fibreMatrix]; simp
  exact irreducible_extend_iff.mp ((MulEquiv.irreducible_iff (changeVariables _ hu)).mp h)

theorem binary_plane_det {r d : Vec 2} (hd : d ≠ 0)
    (hD : radius d ≤ D) (hr : NoShortRelation D r) : (planeColumns d r).det ≠ 0 := by
  have hn : ![-d 1,d 0] ≠ (0 : Vec 2) := by
    intro h
    have h₀ := congrFun h 0
    have h₁ := congrFun h 1
    simp at h₀ h₁
    apply hd
    ext i
    fin_cases i <;> simp [h₀,h₁]
  have hbox : inBox D ![-d 1,d 0] := by
    intro i
    fin_cases i
    · simpa using (inBox_radius d 1).trans hD
    · simpa using (inBox_radius d 0).trans hD
  have he : dotProduct ![-d 1,d 0] r = (planeColumns d r).det := by
    simp only [dotProduct,Fin.sum_univ_two,Matrix.det_fin_two,planeColumns]
    simp
    ring
  rw [← he]
  exact hr _ hn hbox

/-- Two base variables require no degree-dependent loss. -/
theorem toric_binary {r d : Vec 2} {G : Laurent K 2} (hf : FullRank G) (hd : d ≠ 0)
    (hD : radius d ≤ D)
    (h : ∀ V : Mat 2, V.det ≠ 0 → r ∈ V.mulVecLin.range →
      Irreducible (chartPull (fibreColumns d V) G))
    (hr : NoShortRelation D r) : Irreducible (genericFibre (chartPull (planeColumns d r) G)) := by
  let V : Mat 2 := planeColumns d r
  have hV : V.det ≠ 0 := binary_plane_det hd hD hr
  have he : V *ᵥ ![1,0] = d := by
    ext i
    simp [mulVec,dotProduct,Fin.sum_univ_two,V,planeColumns]
  have hr' : r ∈ V.mulVecLin.range := by
    refine ⟨![0,1],?_⟩
    change V *ᵥ ![0,1] = r
    simpa [V] using planeColumns_direction 0 d r
  have hir := h V hV hr'
  rw [← he] at hir
  exact genericFibre_of_irreducible (irreducible_of_duplicate hir) (hf.pull hV)

theorem toricBertiniBound_two (K : Type*) [Field K] : ToricBertiniBound K 2 1 := by
  intro s D hs hs' _ G r d hf hd hD _ h hr
  have he : s = 2 := by omega
  subst s
  rw [pow_one] at hr
  exact toric_binary hf hd hD h hr

end Schinzel
