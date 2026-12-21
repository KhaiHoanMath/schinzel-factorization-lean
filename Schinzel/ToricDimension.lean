module

public import Schinzel.ToricMonoDim
public import Schinzel.ToricClosedContacts

@[expose] public section

/-!
# Specialization in one base dimension more

The exponent may grow with the dimension. The free coordinate has
maximum weight, so after restriction the line is the graph of a
power of precisely that weight. The contact bound therefore cancels
the large parameter without introducing it into the exponent.
-/
namespace Schinzel.Toric

open Matrix Polynomial

variable {K : Type*} [Field K] [CharZero K] {s A : ℕ}

def GraphRestriction (K : Type*) [Field K] (s A : ℕ) : Prop :=
  ∀ D : ℕ, 2 ≤ D → ∀ p : Polynomial (Laurent K s), p.Monic →
    0 < p.natDegree → p.natDegree ≤ D → (∀ i, p.coeff i ∈ window K s D) →
    PowerStable p → ∀ w : Vec s, (∀ i, 0 < w i) → NoShortRelation (D^A) w →
      ∃ U : Rect s 2, (∀ i j, 0 ≤ U i j) ∧ U *ᵥ slope (radius w) = w ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ p.natDegree →
          Irreducible ((p.map (chartPull U)).map (powerField K 2 j))

theorem monoDim_of_restriction (hs : 0 < s) (h : GraphRestriction K s A)
    (hg : SurfaceContact K) : ∃ E : ℕ, MonoDim K s E := by
  obtain ⟨b,hb,hcone⟩ := exists_ordered_branch (K := K) s
  let G := A + 16*(10*s+6)
  refine ⟨b + b*G,?_⟩
  intro D hD p hm hpos hd hw hp c hc
  by_cases h₁ : p.natDegree = 1
  · apply irreducible_of_degree_eq_one
    rw [degree_eq_natDegree (hm.map _).ne_zero,hm.natDegree_map,h₁,Nat.cast_one]
  have h₀ : 0 < D := by omega
  let D' := D^b
  have hle : D ≤ D' := Nat.le_self_pow (by omega) _
  have hD' := hD.trans hle
  have hc' : NoShortRelation (D^b * D'^G) c := by
    unfold D'
    rwa [← pow_mul,← pow_add]
  obtain ⟨V,w,k,hV,hwidth,hk,he,hpos',hr,ho⟩ := hcone p c hD hd hw hc'
    (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (show D' ≠ 0 by omega)))
  let Q := p.map (pull V)
  have heq : Q.natDegree = p.natDegree := hm.natDegree_map _
  have hdq : 2 ≤ Q.natDegree := by omega
  have hdq' : Q.natDegree ≤ D' := by omega
  have hag : NoShortRelation (D'^A) w :=
    hr.weaken (Nat.pow_le_pow_right (by omega) (Nat.le_add_right ..))
  have has : NoShortRelation ((D'^16)^(10*s+6)) w := by
    rw [← pow_mul]
    exact hr.weaken (Nat.pow_le_pow_right (by omega) (Nat.le_add_left ..))
  obtain ⟨U,hu,hU,hcov⟩ := h D' hD' Q (hm.map _) (by omega) hdq' hwidth
    (hp.pull hm hV) w hpos' hag
  apply irreducible_of_line_multiple hm hk he
  exact surface_line hg hs hD' (hm.map _) hdq hdq' hwidth (hp.pull hm hV) ho has hu hU hcov

omit [CharZero K] in
theorem monic_of_dims {n : ℕ} (h : ∀ s : ℕ, 0 < s → s ≤ n → ∃ A, MonoDim K s A) :
    ∃ E : ℕ, MonicLineBertini K n E := by
  classical
  choose! a ha using h
  refine ⟨(Finset.range (n+1)).sup a,?_⟩
  intro s D hs hs' hd p hm hp hd' hw hpow r hr
  exact ha s (by omega) hs' D hd p hm hp hd' hw hpow r
    (hr.weaken (Nat.pow_le_pow_right (by omega)
      (Finset.le_sup (s := Finset.range (n+1)) (f := a)
        (Finset.mem_range.mpr (by omega)))))

end Schinzel.Toric
