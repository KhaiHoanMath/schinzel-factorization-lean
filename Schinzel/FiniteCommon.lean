module

public import Schinzel.BoxDivision
public import Schinzel.FactorExistence
public import Schinzel.RankOneLaurent
public import Schinzel.Torsion

@[expose] public section

/-!
# A uniform common-divisor bound for a finite family

A single box contains the original equations together with a chosen list of
their irreducible factors. A common prime factor after specialization comes
from one of these irreducibles. Some other equation is not divisible by it,
so the two-equation estimate applies with the same box for every subfamily.
-/

namespace Schinzel

open UniqueFactorizationMonoid
open scoped Polynomial

/-- A uniform linear cutoff for all subfamilies without a common nonunit
factor. The subfamily may depend on the direction and the prime divisor. -/
theorem finite_common {K : Type*} [Field K] {n : ℕ} (hn : 0 < n)
    (S : Finset (Laurent K n)) :
    ∃ C : ℕ, 0 < C ∧ ∀ (a : Vec n) (D : ℕ), 0 < D → NoShortRelation (C * D) a →
      ∀ p : K[X], p.coeff 0 ≠ 0 → ∀ s : Finset (Laurent K n), s ⊆ S →
        (∃ H ∈ s, H ≠ 0) → (∀ R : Laurent K n, (∀ H ∈ s, R ∣ H) → IsUnit R) →
        (∀ H ∈ s, p.toLaurent ∣ spec a H) → Irreducible p →
        D * p.natDegree < radius a := by
  classical
  let _ := laurent_ufd K n
  let _ := laurent_pid K
  let T := S ∪ S.biUnion fun H => (factors H).toFinset
  choose b hb using fun H : Laurent K n => exists_window H
  let c := T.sup b + 1
  have hc : 0 < c := Nat.succ_pos _
  have hbox (H) (hH : H ∈ T) : H ∈ window K n c :=
    window_mono ((Finset.le_sup (f := b) hH).trans (Nat.le_succ _)) (hb H)
  let R := 2 * c * n * 3 ^ (n - 1) * n
  refine ⟨2 * c * (R + 1), Nat.mul_pos (by omega) (Nat.succ_pos _), ?_⟩
  rintro a D hD ha p hp s hs ⟨H,hH,hne⟩ hunit hdiv hirr
  have hprime := (RankOne.toLaurent_irreducible hirr hp).prime
  have hd := (hdiv H hH).trans (((factors_prod hne).symm.map (spec a)).dvd)
  rw [map_multiset_prod] at hd
  obtain ⟨F,hF,hdF⟩ := hprime.exists_mem_multiset_map_dvd hd
  have hf := irreducible_of_factor F hF
  have hex : ¬ ∀ G ∈ s, F ∣ G := fun h => hf.not_isUnit (hunit F h)
  push Not at hex
  obtain ⟨G,hG,hnd⟩ := hex
  have hF' : F ∈ T := Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨H,hs hH,Multiset.mem_toFinset.mpr hF⟩)
  have hG' : G ∈ T := Finset.mem_union_left _ (hs hG)
  rw [Nat.mul_assoc (2 * c), Nat.mul_assoc 2, Nat.add_mul R, Nat.one_mul] at ha
  have hB : 2 * c * n * 3 ^ (n - 1) * (n * D) < R * D + D := by
    rw [← Nat.mul_assoc]
    exact Nat.lt_add_of_pos_right hD
  exact common_degree_lt hn hf hnd (hbox F hF') (hbox G hG') hc hD hB ha hp hdF (hdiv G hG)

end Schinzel
