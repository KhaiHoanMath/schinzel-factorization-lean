module

public import Schinzel.FiniteContactPoint

@[expose] public section

/-!
# From approximate critical points to an algebraic critical point

The eliminant has only finitely many roots. At every precision one
of them can be used as the second coordinate. Pin that root, then
apply the same argument to the first coordinate using F(X,y).
This compactness argument involves two finite sets, not the closed
disc of an algebraically closed field.
-/

namespace Schinzel.FiniteContact
open Polynomial Finset

variable {K : Type*} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
  {F : Polynomial K[X]} {ρ : ℝ} {k : ℕ} {A : ℝ}

private theorem pin (S : Finset K) (V : ℝ → K → Prop)
    (h : ∀ ε : ℝ, 0 < ε → ∃ z ∈ S, ∀ δ : ℝ, ε ≤ δ → V δ z) :
    ∃ z ∈ S, ∀ ε : ℝ, 0 < ε → V ε z := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using h 1 one_pos
  | @insert i S hi ih =>
    by_cases hv : ∀ ε : ℝ, 0 < ε → V ε i
    · exact ⟨i,mem_insert_self ..,hv⟩
    push Not at hv
    obtain ⟨a,ha,he⟩ := hv
    have hh : ∀ ε : ℝ, 0 < ε → ∃ z ∈ S, ∀ δ : ℝ, ε ≤ δ → V δ z := by
      intro ε hε
      obtain ⟨z,hz,hv⟩ := h (min ε a) (lt_min hε ha)
      rcases mem_insert.mp hz with rfl|hz
      · exact (he (hv a (min_le_right ..))).elim
      exact ⟨z,hz,fun δ hδ => hv δ ((min_le_left ..).trans hδ)⟩
    obtain ⟨z,hz,hv⟩ := ih hh
    exact ⟨z,mem_insert_of_mem hz,hv⟩

include hv

private theorem near_closed {x y : K} (hx : v x ≤ ρ) (h : v (x-y) ≤ ρ) : v y ≤ ρ := by
  have he := hv x (-(x-y))
  rw [v.map_neg, show x + -(x-y) = y by ring] at he
  exact he.trans (max_le hx h)

private theorem variation_le {x y z w : K} (hf : Bounded₂ v F) (hr : ρ < 1)
    (hx : v x ≤ ρ) (hy : v y ≤ ρ) (hz : v z ≤ ρ) (hw : v w ≤ ρ)
    {ε : ℝ} (hf' : v (atPoint F x y) ≤ ε) (he : v (x-z) ≤ ε) (he' : v (y-w) ≤ ε) :
    v (atPoint F z w) ≤ ε :=
  near_closed hv hf' ((hf.lipschitz hv (hx.trans hr.le) (hy.trans hr.le)
    (hz.trans hr.le) (hw.trans hr.le)).trans (max_le he he'))

/-- Pin the second coordinate by elimination on the smooth locus. -/
theorem pin_second [IsAlgClosed K] [CharZero K] (hf : Normal v F)
    (hr : 0 < ρ) (hr' : ρ < 1)
    (happ : ∀ N : ℕ, ∃ x y : K, v x ≤ ρ ∧ v y ≤ ρ ∧ atPoint (dx F) x y = 0 ∧
      v (atPoint F x y) ≤ ρ ^ N) :
    ∃ y : K, v y ≤ ρ ∧ ∀ ε : ℝ, 0 < ε → ∃ x : K, v x ≤ ρ ∧
      v (atPoint (dx F) x y) ≤ ε ∧ v (atPoint F x y) ≤ ε := by
  classical
  obtain ⟨D,B,hD,hB,hb⟩ := eliminant_bound hv hf
  let V := fun ε (z : K) => v z ≤ ρ ∧ ∃ x : K, v x ≤ ρ ∧
      v (atPoint (dx F) x z) ≤ ε ∧ v (atPoint F x z) ≤ ε
  suffices ∃ z ∈ D.roots.toFinset, ∀ ε : ℝ, 0 < ε → V ε z by
    obtain ⟨z,_,hz⟩ := this
    exact ⟨z,(hz _ hr).1, fun ε hε => (hz ε hε).2⟩
  apply pin
  intro ε hε
  let r := min ρ ε
  have hR : 0 < r := lt_min hr hε
  have hpos := div_pos (mul_pos (v.pos (leadingCoeff_ne_zero.mpr hD))
    (pow_pos hR D.roots.card)) hB
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one (lt_min hε hpos) hr'
  obtain ⟨x,y,hx,hy,hg,he⟩ := happ N
  have hd : v (D.eval y) < v D.leadingCoeff * r ^ D.roots.card := by
    refine (hb x y (hx.trans_lt hr') (hy.trans_lt hr') hg).trans_lt ?_
    rw [mul_comm]
    exact (lt_div_iff₀ hB).mp (he.trans_lt (lt_min_iff.mp hN).2)
  obtain ⟨z,hz,hclose⟩ := near_root v (IsAlgClosed.splits _) hR hd
  obtain ⟨hclose',hc⟩ := lt_min_iff.mp hclose
  have hzn := near_closed hv hy hclose'.le
  refine ⟨z,Multiset.mem_toFinset.mpr hz,fun δ hδ => ⟨hzn,x,hx,?_,?_⟩⟩
  · exact (variation_le hv (hf.integral.dx hv) hr' hx hy hx hzn (by rw [hg,map_zero];exact hε.le)
      (by rw [sub_self,map_zero];exact hε.le) hc.le).trans hδ
  · exact (variation_le hv hf.integral hr' hx hy hx hzn
      (he.trans (lt_min_iff.mp hN).1.le) (by rw [sub_self,map_zero];exact hε.le) hc.le).trans hδ

/-- Once the second coordinate is fixed, the remaining candidate
points lie in the zero set of a nonzero polynomial in X. -/
theorem pin_first [IsAlgClosed K] (hf : Normal v F) (h0 : F.coeff 0 ≠ 0)
    (hr : 0 < ρ) (hr' : ρ < 1) {y : K} (hy : v y ≤ ρ)
    (happ : ∀ ε : ℝ, 0 < ε → ∃ x : K, v x ≤ ρ ∧
      v (atPoint (dx F) x y) ≤ ε ∧ v (atPoint F x y) ≤ ε) :
    ∃ x : K, v x ≤ ρ ∧ atPoint F x y = 0 ∧ atPoint (dx F) x y = 0 := by
  classical
  let P := F.eval (C y)
  have hn : P ≠ 0 := hf.specialization_ne_zero hv h0 (hy.trans_lt hr')
  let V := fun ε (z : K) => v z ≤ ρ ∧ v (atPoint (dx F) z y) ≤ ε
  suffices ∃ z ∈ P.roots.toFinset, ∀ ε : ℝ, 0 < ε → V ε z by
    obtain ⟨z,hz,h⟩ := this
    have he := (mem_roots hn).mp (Multiset.mem_toFinset.mp hz)
    refine ⟨z,(h _ hr).1,(atPoint_left F z y).trans he.eq_zero,?_⟩
    by_contra hne
    obtain ⟨ε,hε,hε'⟩ := exists_between (v.pos hne)
    exact hε'.not_ge (h _ hε).2
  apply pin
  intro ε hε
  let r := min ρ ε
  have hR : 0 < r := lt_min hr hε
  have hp := mul_pos (v.pos (leadingCoeff_ne_zero.mpr hn)) (pow_pos hR P.roots.card)
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min hε hp)
  obtain ⟨x,hx,hg,he⟩ := happ a ha
  rw [atPoint_left] at he
  obtain ⟨z,hz,hclose⟩ := near_root v (IsAlgClosed.splits P) hR
    (he.trans_lt (lt_min_iff.mp ha').2)
  obtain ⟨hz',hc⟩ := lt_min_iff.mp hclose
  have hzn := near_closed hv hx hz'.le
  refine ⟨z,Multiset.mem_toFinset.mpr hz,fun δ hδ => ⟨hzn,?_⟩⟩
  exact (variation_le hv (hf.integral.dx hv) hr' hx hy hzn hy
    (hg.trans (lt_min_iff.mp ha').1.le) hc.le (by rw [sub_self,map_zero];exact hε.le)).trans hδ

/-- Local critical point theorem in characteristic zero. A coefficient
of F(X,0) in degree k forces a genuine critical point in the indicated
disc when the logarithmic slope at the origin is sufficiently small. -/
theorem critical_in_disc [IsAlgClosed K] [CharZero K] (hf : Normal v F)
    (hpos : 0 < A) (hc : A ≤ v ((F.coeff 0).coeff k))
    (hr : 0 < ρ) (hr' : ρ < 1)
    (hsmall : v ((dx F).coeff 0 |>.coeff 0) < A * v (k.factorial:K) * ρ ^ (k-1)) :
    ∃ x y : K, v x ≤ ρ ∧ v y ≤ ρ ∧ atPoint F x y = 0 ∧ atPoint (dx F) x y = 0 ∧
      v (atPoint F.derivative x y) = 1 := by
  have h0 : F.coeff 0 ≠ 0 := by
    intro h
    rw [h,coeff_zero,map_zero] at hc
    exact hpos.not_ge hc
  obtain ⟨y,hy,h⟩ := pin_second hv hf hr hr'
    (approximate_critical hv hf hpos hc hr hr' hsmall)
  obtain ⟨x,hx,hf',hg⟩ := pin_first hv hf h0 hr hr' hy h
  exact ⟨x,y,hx,hy,hf',hg,hf.unit_dy hv (hx.trans_lt hr') (hy.trans_lt hr')⟩

end Schinzel.FiniteContact
