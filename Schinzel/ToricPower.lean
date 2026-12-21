module

public import Schinzel.ToricDeckOrbit
public import Schinzel.IntermediateModulus
public import Schinzel.OrbitRank

@[expose] public section

/-!
# Geometric components on the second Smith cover

All components, including those defined only over the algebraic
closure, are stable under every further isogeny. The size of this
scalar cover is polynomial in the width of the input equation.
-/

namespace Schinzel.Toric

open Matrix

variable {K : Type*} [Field K] [CharZero K] {s m D : ℕ} {F : Laurent K s}
  {P : Laurent (AlgebraicClosure K) s}

theorem scale_range (s m : ℕ) : (scale s m).mulVecLin.range = multiples s m := by
  ext v
  constructor <;> rintro ⟨x,rfl⟩ <;> refine ⟨x,?_⟩
  · change (m:ℤ) • x = scale s m *ᵥ x
    rw [scale,smul_mulVec,one_mulVec]
  · change scale s m *ᵥ x = (m:ℤ) • x
    rw [scale,smul_mulVec,one_mulVec]

theorem geometric_power_stable (hf : Irreducible F) (hr : FullRank F)
    (hm : m = modulus hr) (hm' : m ≠ 0) (hp : Irreducible P)
    (hd : P ∣ pull (scale s m) (geometric F)) :
    ∀ U : Mat s, U.det ≠ 0 → Irreducible (pull U P) := by
  intro U hu
  have hne := (geometric_eq_zero_iff _).not.mpr hf.ne_zero
  apply irreducible_pull_of_count hu (pull_ne_zero (scale_det s hm') hne) _ hp hd
  let B := scale s m
  have hb : B.det ≠ 0 := scale_det s hm'
  have hdet : (B*U).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero hb hu
  obtain ⟨k,W,hk,hW,h₁,h₂⟩ := common_power_cover _ hdet
  apply le_of_eq
  apply factorCount_eq_of_descent hu (pull_ne_zero hb hne)
  intro J hj hd'
  have hh := _root_.map_dvd (pull W) hd'
  rw [← pull_mul B U,← pull_mul,h₁] at hh
  have hl : (B*U).mulVecLin.range ⊔ multiples s (modulus hr) = B.mulVecLin.range := by
    rw [← hm,← scale_range]
    apply sup_eq_right.mpr
    rw [mulVecLin_mul,LinearMap.range_comp]
    rintro _ ⟨x,_,rfl⟩
    exact LinearMap.mem_range_self _ _
  exact (geometric_concentration hf hr hk _ hh).descend hk hu hW h₂ hl hj.ne_zero

theorem geometric_power_rank (hf : Irreducible F) (hr : FullRank F)
    (hm : m ≠ 0) (hp : Irreducible P) (hd : P ∣ pull (scale s m) (geometric F)) :
    FullRank P := by
  let _ := laurent_ufd (AlgebraicClosure K) s
  obtain ⟨S,_,ha,hi,_,ht,_⟩ := geometric_orbit hf
  have hh := hd.trans (ha.map (pull (scale s m))).dvd
  rw [map_prod] at hh
  obtain ⟨Q,hq,hdq⟩ := hp.prime.exists_mem_multiset_map_dvd hh
  exact fullRank_factor (scale_det s hm) (hi Q hq).1
    (fullRank_geometric_factor hr ha hq (ht Q hq)) hp hdq

end Schinzel.Toric
