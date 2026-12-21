module

public import Schinzel.RankInductionInputs
public import Schinzel.RankInductionVisible
public import Schinzel.RankInductionSize

@[expose] public section

/-!
# The choice of a new line

We first fix the detection exponent. This fixes the exponent in the
upper bound for the new primitive radius, so the strong line estimate
can be invoked before choosing the intermediate lattice coefficients.
Both stability conditions are preserved by a single congruence.
-/

namespace Schinzel
open Matrix
open scoped Matrix

lemma NoShortRelation.weaken {n X H : ℕ} {v : Vec n} (h : NoShortRelation H v) (hx : X ≤ H) :
    NoShortRelation X v := fun w hw hb => h w hw fun i => (hb i).trans hx

namespace RankInduction

variable {n r s A p k H Y M T e D : ℕ} {K : Type*} [Field K] {J : Laurent K n}

def DetectionAt (J : Laurent K n) (p H : ℕ) : Prop :=
  ∀ (r D : ℕ) (U : Rect n r), 2 ≤ r → r ≤ n → 2 ≤ D → H ≤ D →
    entryBound D U → chartPull U J ≠ 0 → ∀ d : Vec r, NoShortRelation (D^p) d →
    radius d ≤ D^((p+1)*(n+3)) →
    (∀ v : Vec r, v ≠ 0 → radius v ≤ D^2 → radius d ≤ D^(2*n+4) * (v ⬝ᵥ d).natAbs) →
    Detects (chartPull U J) d

def LinesAt (J : Laurent K n) (A k H : ℕ) : Prop :=
  ∀ (s T M : ℕ) (V : Rect n s) (L : Rect s n) (w : Vec s) (G : Laurent K s),
    2 ≤ s → s ≤ n → 1 ≤ T → 2 ≤ M → L*V = 1 → entryBound T V → entryBound T L →
    T^k ≤ M → NoShortRelation M w → radius (primitivePart (V *ᵥ w)) ≤ M^A →
    NoShortRelation H (V *ᵥ w) → FullRank G → CarriesCore J V G → StableAlong G w →
    StableAlong J (V *ᵥ w) → Irreducible (core (spec (V *ᵥ w) J))

lemma congruent_of_dvd {q : ℕ} {x y : ℤ} (hd : q ∣ e)
    (h : (x : ZMod e) = (y : ZMod e)) : (x : ZMod q) = (y : ZMod q) := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h ⊢
  exact (Int.natCast_dvd_natCast.mpr hd).trans h

/-- A new direction with prescribed residues, simultaneously generic
in the intermediate and the original torus. -/
theorem choose_line (ht : DetectionAt J p H) (hp : 1 ≤ p)
    {U : Rect n r} {V : Rect n s} {W : Rect s r} {u : Vec r}
    (hr : 2 ≤ r) (hrn : r ≤ n) (hs : s ≤ n)
    (hm : 3 ≤ M) (hn : n ≤ M) (hd : 3^n ≤ M) (hh : H ≤ M)
    (he : 0 < e) (he' : e ≤ M^(cost n A))
    (hu : U = V*W) (hu' : entryBound (M^(cost n A)) U)
    (hv : entryBound T V) (hw : entryBound (M^(cost n A)) W)
    (hrows : NoShortRows M W) (hy : n*T*Y ≤ M)
    (ha : NoShortRelation Y (U *ᵥ u)) (hne : chartPull U J ≠ 0) :
    ∃ d : Vec r, (∀ i, (d i : ZMod e) = (u i : ZMod e)) ∧
      Detects (chartPull U J) d ∧ NoShortRelation M (W *ᵥ d) ∧ NoShortRelation Y (U *ᵥ d) ∧
      radius (primitivePart (U *ᵥ d)) ≤ M^(direction_cost n A p) := by
  have hD := pow_cost (M := M) n A
  obtain ⟨d,hcong,hrel,hrad,hstrip⟩ := grid hrn (hm.trans hD) (hd.trans hD) he he' hp u
  have hd' := hrel.weaken (Nat.pow_le_pow_right (show 0 < M^(cost n A) by omega)
    (Nat.le_succ p))
  have htest := ht _ _ _ hr hrn (by omega) (hh.trans hD) hu' hne d hd' hrad hstrip
  have hbudget : s*M^(cost n A)*M ≤ (M^(cost n A))^(p+1) :=
    row_budget hp (hs.trans hn) (by omega)
  obtain ⟨hb,ha'⟩ := transfer_relations hu hw hv hbudget hy hrows hrel ha
  exact ⟨d,hcong,htest,hb,ha',direction_size (hrn.trans hn) hu' hrad⟩

end RankInduction
end Schinzel
