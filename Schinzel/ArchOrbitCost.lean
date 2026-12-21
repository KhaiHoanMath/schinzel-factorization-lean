module

public import Schinzel.ArchOrbit

@[expose] public section

/-!
# A height bound for all the logarithmic weights at a critical point

Conjugates may be indexed by a field larger than the field of
definition, at the expense of counting embeddings with repetition.
-/

namespace Schinzel.Arch
open Real Finset NumberField Module FiniteJet

variable {ι : Type*} {s : Finset ι} {n : ι → ℤ} {c : ι → ℂ}
variable {K : Type*} [Field K] [NumberField K]

structure Orbit (K : Type*) [Field K] (s : Finset ι) (n : ι → ℤ) (c : ι → ℂ) where
  mark : (K →+* ℂ) → Mark ι
  m : ι → ℤ
  v : ι → K
  S : K
  j : ℕ
  coordinate : ∀ σ, (mark σ).S = σ S
  coeff : ∀ σ i, i ∈ s → (mark σ).coeff n c i = σ (v i)
  weights : ∀ σ, (mark σ).chart.m = m
  vanishing : S = 1 → ∀ k < j, jet s n v k = 0
  leading : S = 1 → jet s n v j ≠ 0

namespace Orbit
omit [NumberField K] in section
variable (o : Orbit K s n c)

noncomputable def derivative : K := ∑ i ∈ s, o.v i * o.m i

theorem transverse (σ : K →+* ℂ) :
    (o.mark σ).transverse s n c = σ o.derivative := by
  rw [Mark.transverse,derivative,map_sum]
  exact sum_congr rfl fun i hi => by rw [o.coeff σ i hi,o.weights,map_mul,map_intCast]

theorem jet_map (σ : K →+* ℂ) (k : ℕ) :
    jet s n ((o.mark σ).coeff n c) k = σ (jet s n o.v k) := by
  rw [jet,jet,map_sum]
  exact sum_congr rfl fun i hi => by rw [o.coeff σ i hi,map_mul,map_intCast]

theorem leading_map (hs : o.S = 1) (σ : K →+* ℂ) :
    taylor ((o.mark σ).series s n c) ((o.mark σ).order s n c) = σ (jet s n o.v o.j) := by
  have hS : (o.mark σ).S = 1 := by rw [o.coordinate,hs,map_one]
  have h := Mark.leading_jet (j := o.j) (s := s) (n := n) (c := c) hS
    (fun k hk => by rw [o.jet_map,o.vanishing hs k hk,map_zero])
    (by rw [o.jet_map]; exact (map_ne_zero _).mpr (o.leading hs))
  exact h.2.trans (o.jet_map σ o.j)

end

variable (o : Orbit K s n c)

noncomputable def heightCost (H : ℝ) : ℝ :=
  log (1+s.card) + 2*(∑ i ∈ s, pointHeight (o.v i)) + 2 + 2*s.card*H +
    (log 2 + 2*pointHeight o.derivative + 2*pointHeight (jet s n o.v o.j) + contact o.S)

theorem sum_cost (H : ℝ) :
    ∑ σ : K →+* ℂ, (o.mark σ).cost s n c H ≤ (finrank ℚ K:ℝ)*o.heightCost H := by
  have hm := orbit_mass o.coeff
  have hl := orbit_loss o.coordinate o.transverse o.leading_map
  simp only [Mark.cost,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Embeddings.card,heightCost]
  linarith only [hm,hl]

end Orbit
end Schinzel.Arch
