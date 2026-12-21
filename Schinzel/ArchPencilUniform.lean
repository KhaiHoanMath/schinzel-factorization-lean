module

public import Schinzel.ArchOrbitCover
public import Schinzel.ArchPencil
public import Schinzel.IntermediateCharts
public import Schinzel.ArchDecay

@[expose] public section

/-!
# The local estimate at one retained relation

Apply the asymmetric height estimate to the residue fields, one copy
for each embedding. Its scale parameter uses the length of the omitted
relation, whereas only the number of critical pairs enters the other terms.
-/

noncomputable section
namespace Schinzel.Arch
open Real Finset NumberField Module Witt.LineAtlas Critical.Chart FiniteContact

variable {m : ℕ} {F : Laurent ℚ (m+1)} {a h v : Vec (m+1)}
variable {q : Chart (Vec (m+1))} {K R l : ℝ} {V : Finset (Mark (Vec (m+1)))}

def chartCost (A W N l : ℝ) : ℝ :=
  A*(N/l)*log N + (40+18*(6*(16+Witt.denominatorConstant))) *
    (l*(W*(N/l))/(log N)^5 + 4*(W*(N/l))*(2*log N)^(7*(32^18:ℕ)+1))

variable (P : ∀ (L : Type) [Field L] [NumberField L], RangePredicate L)
  (hP : ∀ (L : Type) [Field L] [NumberField L], RangeTop (P L))
  (hW : ∀ (L : Type) [Field L] [NumberField L], AffineTheorem (P L))

include hP hW in
theorem omitted_sum (U : OmissionChart F a h v R) (hR : 2 ≤ R)
    (ha : Set.InjOn (line a) F.coeff.support) (he : q.m = line h)
    (hv : ∀ z, z ∈ V ↔ z.chart = q ∧ z.Critical F.coeff.support (line a) (coefficients F))
    (hK : 2 ≤ K) :
    (∑ z ∈ V, z.cost F.coeff.support (line a) (coefficients F) (K*log (radius a))) ≤
      chartCost (archConstant F.coeff.support F.coeff K R)
        (wittConstant (m+1) F.coeff.support F.coeff R) (radius a) (radius v) := by
  have hd : ∀ i ∈ F.coeff.support, F.coeff i ≠ 0 := fun _ hi => Finsupp.mem_support_iff.mp hi
  have ht : 1 ≤ log (radius a) := by linarith only [U.hlog]
  have hH := mul_le_mul_of_nonneg_right hK (zero_le_one.trans ht)
  have D : Critical.Chart F.coeff.support (line a) q.m U.X U.Y := he.symm ▸ U.D
  refine chart_sum (d := F.coeff) D ha hd hv (by linarith only [ht,hH])
    (fun i hi => (U.hn i hi).trans (exp_le_exp.mpr hH))
    (fun i hi => by rw [he]; exact (U.hm i hi).trans (exp_le_exp.mpr hH)) ?_
  intro α L _ _ _ G _ _ t u e hi hg hc
  have hc' : ∀ r, Critical.Centre F.coeff.support (line a) (line h)
      (fun i => algebraMap ℚ (G r) (F.coeff i)) (t r) (u r) := by
    rw [← he]
    exact hc
  have hex := U.D.excess_uniform e ha hd hi hg hc' U.hH U.hn U.hp U.hq U.hb U.hc
    U.hpv U.hqv U.hB U.hC (by linarith only [hR]) U.hM U.hlog U.hpos U.hst U.hBC
    U.hfreq (fun r => P (G r)) (fun r => hP (G r)) (fun r => hW (G r))
  exact pencil_charge D e ha hd hi hc U.hH U.hn U.hB U.hC (by linarith only [hR]) U.hM ht
    U.hpos U.hBC U.hfreq (by linarith only [hK]) hex

end Schinzel.Arch
