module

public import Schinzel.ToricSeparation
public import Schinzel.ToricDeckLattice

@[expose] public section

/-!
# Width estimates on scalar covers

The width of every divisor is bounded by the width of the ambient
equation. The scalar cover multiplies each coordinate width by its
order. Normalizing then puts the entire support in the resulting box.
-/

namespace Schinzel.Toric

open Matrix

variable {K : Type*} [Field K] {n s m D : ℕ} {F H : Laurent K s}

def WidthBound (D : ℕ) (F : Laurent K s) : Prop :=
  ∀ v ∈ F.coeff.support, ∀ w ∈ F.coeff.support, radius (v-w) ≤ D

theorem WidthBound.of_dvd (h : WidthBound D F) (hf : F ≠ 0) (hd : H ∣ F) :
    WidthBound D H := support_radius_of_dvd hf hd h

theorem WidthBound.window (h : WidthBound D F) (hf : Normal F) :
    F ∈ Schinzel.window K s D := by
  apply mem_window.mpr
  have h0 : 0 ∈ F.coeff.support := Finsupp.mem_support_iff.mpr (by rw [hf.1]; exact one_ne_zero)
  intro v hv i
  have hr := h v hv 0 h0
  rw [sub_zero] at hr
  exact (inBox_radius v i).trans hr

theorem WidthBound.geometric_power (h : WidthBound D F) (m : ℕ) :
    WidthBound (m*D) (pull (scale s m) (geometric F)) := by
  have hx (u : Vec s) (hu : u ∈ (pull (scale s m) (geometric F)).coeff.support) :
      ∃ v ∈ F.coeff.support, (m:ℤ) • v = u := by
    change u ∈ ((geometric F).coeff.mapDomain (scale s m).vecMulLinear.toAddMonoidHom).support at hu
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hu)
    rw [support_geometric] at hv
    refine ⟨v,hv,?_⟩
    change _ = v ᵥ* scale s m
    rw [scale,vecMul_smul,vecMul_one]
  intro u hu t ht
  obtain ⟨v,hv,rfl⟩ := hx u hu
  obtain ⟨w,hw,rfl⟩ := hx t ht
  rw [← smul_sub]
  apply Finset.sup_le
  intro i _
  rw [Pi.smul_apply,smul_eq_mul,Int.natAbs_mul,Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ ((inBox_radius (v-w) i).trans (h v hv w hw))

theorem horizontal_chart {d r : Vec s} (h : WidthBound D F) (hf : FullRank F)
    (hd : d ≠ 0) (hr : NoShortRelation D r) :
    ¬ Vertical (chartPull (planeColumns d r) F) := by
  let V := planeColumns d r
  have hs (v : Vec s) : (v ᵥ* V) 1 = dotProduct v r := by
    simp [vecMul,V,planeColumns]
  have hd' (v : Vec s) : (v ᵥ* V) 0 = dotProduct v d := by
    simp [vecMul,V,planeColumns]
  have hin : Set.InjOn V.vecMulLinear.toAddMonoidHom (F.coeff.support : Set (Vec s)) := by
    intro v hv w hw he
    by_contra hne
    apply hr _ (sub_ne_zero.mpr hne) fun i =>
      (inBox_radius _ i).trans (h _ hv _ hw)
    change v ᵥ* V = w ᵥ* V at he
    rw [sub_dotProduct,← hs,← hs,he,sub_self]
  have hmem (v : Vec s) (hv : v ∈ F.coeff.support) :
      v ᵥ* V ∈ (chartPull V F).coeff.support := by
    change V.vecMulLinear.toAddMonoidHom v ∈
      (F.coeff.mapDomain V.vecMulLinear.toAddMonoidHom).support
    rw [Finsupp.mapDomain_support_of_injOn _ hin]
    exact Finset.mem_image_of_mem _ hv
  have hne : line d ≠ 0 := by
    intro e
    apply hd
    funext i
    have hh := DFunLike.congr_fun e (Pi.single i 1)
    simpa [line,single_dotProduct] using hh
  obtain ⟨v,hv,w,hw,hvw⟩ := hf (line d) hne
  intro h'
  exact hvw ((hd' v).symm.trans ((h' _ (hmem _ hv) _ (hmem _ hw)).trans (hd' w)))

end Schinzel.Toric
