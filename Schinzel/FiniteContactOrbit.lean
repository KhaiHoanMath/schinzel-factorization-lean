module

public import Schinzel.FiniteContactRestriction
public import Schinzel.FiniteOrbitWeighted

@[expose] public section

/-!
# Descent from the common field to one critical orbit

For each place of the common field the embeddings of the residue
field may have been selected independently. After restriction,
repetitions over a prime of the residue field cost at most the
degree of the common field. The estimate for one critical point
therefore has exactly the required multiplicity.
-/

noncomputable section
namespace Schinzel.FiniteContact
open NumberField Finset Real Module Schinzel.Witt.ArithmeticPlaces
open scoped Classical

variable {K L E β ι : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Field E] [CharZero E] [IsAlgClosed E] {s : Finset ι} {a : ι → ℤ}
  {d : β → ι → ℤ} {c : ι → K} {r : Record β K}

omit [NumberField K] in
theorem charge_nonneg (v : AbsoluteValue K ℝ) (s : Finset ι) (a : ι → ℤ)
    (d : β → ι → ℤ) (c : ι → K) (r : Record β K) :
    0 ≤ charge v s a d c (sizes v s a) r :=
  add_nonneg (sum_nonneg fun _ _ => loss_nonneg ..) pointCost_nonneg
theorem orbit_sum (w : FinitePlace L → AbsoluteValue E ℝ) (ψ : L →+* E)
    (hw : ∀ v, IsNonarchimedean (w v)) (he : ∀ v z, w v (ψ z) = v z)
    (S : Finset (FinitePlace L)) (T : FinitePlace L → Finset (K →+* E))
    (hsep : Set.InjOn a s) (hc : Critical.Centre s a (d r.index) c r.t r.u)
    (hj : Order s a (d r.index) c r.t r.u r.j)
    (hv : ∀ v ∈ S, ∀ φ ∈ T v, w v (φ r.u) = 1)
    (ho : ∀ v ∈ S, ∀ φ ∈ T v, Other (w v) s a (d r.index) (φ ∘ c) (φ r.t) (φ r.u) r.j) :
    (∑ v ∈ S, ∑ φ ∈ T v, charge (w v) s a d (φ ∘ c) (sizes (w v) s a) (r.map φ)) /
      degree L ≤ (finrank ℚ K : ℝ) * centreBudget s a (d r.index) c r.t r.u r.j := by
  have hprime (v : FinitePlace L) : ∃ p : ℕ, p.Prime ∧ w v (p:E) < 1 := by
    obtain ⟨p,hp,hh⟩ := prime_below v
    exact ⟨p,hp,by rw [← map_natCast ψ,he]; exact hh⟩
  choose p m hs using fun v (σ : K →+* E) => exists_scaled (hw v) σ (hprime v)
  let U := S.biUnion (fun v => (T v).image (p v))
  let f := fun q : FinitePlace K => charge q.val s a d c (sizes q.val s a) r
  have hbound := scale_sum_mul w ψ hw he p m hs S T f (fun q => charge_nonneg ..)
  have hu (q : FinitePlace K) (hq : q ∈ U) : q r.u = 1 := by
    obtain ⟨v,hv',h⟩ := mem_biUnion.mp hq
    obtain ⟨σ,hσ,rfl⟩ := mem_image.mp h
    exact (hs v σ).unit.mp (hv v hv' σ hσ)
  have hot (q : FinitePlace K) (hq : q ∈ U) : Other q.val s a (d r.index) c r.t r.u r.j := by
    obtain ⟨v,hv',h⟩ := mem_biUnion.mp hq
    obtain ⟨σ,hσ,rfl⟩ := mem_image.mp h
    exact (hs v σ).other (ho v hv' σ hσ)
  have hb := charge_le_budget (d := d) (r := r) U hsep hc hj hu hot
  have hsum : ∑ q ∈ U, f q ≤ degree K * centreBudget s a (d r.index) c r.t r.u r.j :=
    (div_le_iff₀' degree_pos).mp
      ((le_add_of_nonneg_right (mul_nonneg (by norm_num) (archContact_nonneg r.u))).trans hb)
  apply (div_le_iff₀' degree_pos).mpr
  simp only [fun v σ => (hs v σ).charge_map s a d c r]
  exact hbound.trans (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))

end Schinzel.FiniteContact
