module

public import Schinzel.FiniteContactCharge

@[expose] public section

/-!
# Transport of critical-point costs

An extension of a normalized finite value multiplies its logarithm
by a positive real number. This scales the entire charge by the
same factor and preserves the test excluding simple contacts.
-/

noncomputable section
namespace Schinzel.FiniteContact
open Real Finset

variable {K L β ι : Type} [Field K] [Field L] {s : Finset ι}
  {a b : ι → ℤ} {c : ι → K} {t u : K} {j : ℕ}
  {v : AbsoluteValue K ℝ} {w : AbsoluteValue L ℝ} {φ : K →+* L} {D : ℝ}

def Record.map (φ : K →+* L) (r : Record β K) : Record β L :=
  ⟨r.index,φ r.t,φ r.u,r.j⟩

structure Scaled (φ : K →+* L) (v : AbsoluteValue K ℝ) (w : AbsoluteValue L ℝ) (D : ℝ) : Prop where
  pos : 0 < D
  scale : ∀ z, w (φ z) = v z ^ D

theorem Scaled.loss_map (h : Scaled φ v w D) (z : K) : loss w (φ z) = D * loss v z := by
  by_cases hz : z = 0
  · simp [hz,loss]
  rw [loss,loss,h.scale,log_rpow (v.pos hz),mul_max_of_nonneg _ _ h.pos.le,mul_zero,mul_neg]

theorem Scaled.unit (h : Scaled φ v w D) {z : K} : w (φ z) = 1 ↔ v z = 1 := by
  rw [h.scale]
  exact ⟨fun he => rpow_left_inj (v.nonneg _) zero_le_one h.pos.ne' |>.mp
    (he.trans (one_rpow D).symm),fun he => by rw [he,one_rpow]⟩

theorem map_leading (φ : K →+* L) :
    φ (FiniteJet.jet s a (weight a b c t u) j) =
      FiniteJet.jet s a (weight a b (φ ∘ c) (φ t) (φ u)) j := by
  simp only [FiniteJet.jet,weight,map_sum,map_mul,map_intCast,map_zpow₀,Function.comp_apply]

theorem map_transverse (φ : K →+* L) :
    φ (transverse s a b c t u) = transverse s a b (φ ∘ c) (φ t) (φ u) := by
  simp only [transverse,weight,map_sum,map_mul,map_intCast,map_zpow₀,Function.comp_apply]

theorem Scaled.other (h : Scaled φ v w D)
    (ho : Other w s a b (φ ∘ c) (φ t) (φ u) j) : Other v s a b c t u j := by
  intro p hp hm hchar ht hj ha he
  apply ho p hp hm
  · rw [← map_natCast φ,h.scale]
    exact rpow_lt_one (v.nonneg _) hchar h.pos
  · exact h.unit.mpr ht
  · rw [← map_leading]
    exact h.unit.mpr hj
  · rw [← map_transverse]
    exact h.unit.mpr ha
  · rw [← map_natCast φ,← map_one φ,← map_sub,h.scale,h.scale,he]

theorem Scaled.charge_map (h : Scaled φ v w D) (s : Finset ι) (a : ι → ℤ)
    (b : β → ι → ℤ) (c : ι → K) (r : Record β K) :
    charge w s a b (φ ∘ c) (sizes w s a) (r.map φ) =
      D * charge v s a b c (sizes v s a) r := by
  have hp : ∀ t u j, pointCost w s a (b r.index) (φ ∘ c) (φ t) (φ u) j =
      D * pointCost v s a (b r.index) c t u j := by
    intro t u j
    rw [pointCost,pointCost,← map_transverse,← map_leading,← map_one φ,← map_sub]
    rw [mul_add,mul_add]
    exact congrArg₂ (·+·) (congrArg₂ (·+·) (h.loss_map _) (h.loss_map _)) (h.loss_map _)
  simp only [charge,Record.map,hp,sizes,← map_zpow₀,← map_inv₀,h.loss_map,mul_add,mul_sum]

end Schinzel.FiniteContact
