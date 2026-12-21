module

public import Schinzel.ArchOmission
public import Schinzel.RamHeightTests

@[expose] public section

/-!
# Arithmetic cost of the archimedean critical points in a chart

We take the first nonzero binomial jet at an algebraic centre. The
same order works at every embedding of its residue field. This permits
the use of the rectangular pencil in the exact field of definition.
-/

noncomputable section
namespace Schinzel.Arch
open Real Finset NumberField Module FiniteContact Witt.ArithmeticPlaces

variable {ι : Type*} {s : Finset ι} {n : ι → ℤ} {q : Chart ι} {d : ι → ℚ}
variable {K : Type} [Field K] [NumberField K] {T S : K} {B C : ℕ} {H : ℝ}

def archCharge (s : Finset ι) (d : ι → ℚ) (H : ℝ) :=
  orbitConstant s.card * H + 6*(∑ i ∈ s, rationalCost (d i))

def centreCharge (D : Critical.Chart s n q.m B C) (d : ι → ℚ) (H : ℝ) (T S : K) :=
  archCharge s d H + 6*s.card*D.mass T S + (height (S-1) - numeratorRadical (S-1))

theorem sum_centre (D : Critical.Chart s n q.m B C)
    (ha : Set.InjOn n s) (hd : ∀ i ∈ s, d i ≠ 0)
    (h : Critical.Centre s n q.m (fun i => algebraMap ℚ K (d i)) T S)
    (hH : 1 ≤ H) (hn : ∀ i ∈ s, ‖(n i:ℂ)‖ ≤ exp H)
    (hm : ∀ i ∈ s, ‖(q.m i:ℂ)‖ ≤ exp H) :
    ∑ σ : K →+* ℂ, (Mark.mk q (σ T) (σ S)).cost s n
      (fun i => algebraMap ℚ ℂ (d i)) H ≤ (finrank ℚ K:ℝ) * centreCharge D d H T S := by
  obtain ⟨j,hj⟩ := h.order ha (fun i hi => (map_ne_zero _).mpr (hd _ hi))
  let o : Orbit K s n (fun i => algebraMap ℚ ℂ (d i)) := {
    mark := fun σ => ⟨q, σ T, σ S⟩
    m := q.m
    v := FiniteContact.weight n q.m (fun i => algebraMap ℚ K (d i)) T S
    S := S
    j := j
    coordinate := fun _ => rfl
    coeff := fun σ i _ => by
      simp only [Mark.coeff,terms,FiniteContact.weight,map_mul,map_zpow₀,eq_ratCast,map_ratCast]
    weights := fun _ => rfl
    vanishing := fun _ => hj.zeros
    leading := fun _ => hj.leading }
  refine (o.sum_cost H).trans (mul_le_mul_of_nonneg_left
    ((o.heightCost_le hH hn hm hj.upper.le).trans ?_) (Nat.cast_nonneg _))
  have hw := (D.height_terms h).trans
    (add_le_add (sum_le_sum (fun i _ => height_rational K (d i))) le_rfl)
  dsimp only [o,centreCharge,archCharge]
  linarith only [hw,contact_le_excess h.nonzero_s]

end Schinzel.Arch
