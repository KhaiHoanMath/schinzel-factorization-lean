module

public import Schinzel.Isogeny

@[expose] public section

/-!
# Avoiding common components under twists of large prime order

A nontrivial translate of an irreducible full-rank Laurent equation by a
torsion point of sufficiently large prime order has no common geometric
component with the original equation. The proof separates two finite
obstructions, coefficient ratios of normalized factors and the index of
the vertex-difference lattice.
-/

namespace Schinzel

open Smith AddMonoidAlgebra
open scoped Matrix

variable {K : Type*} [Field K] {n p : ℕ} {ζ : Kˣ} {u : Vec n}
  {F P Q : Laurent K n} {l : Multiset (Laurent K n)}

/-- An irreducible equation over the ground field has geometric factors
with a common support after normalization. This is the degree-one case
of the common-support theorem for power covers. -/
theorem common_geometric_support [CharZero K] (hf : Irreducible F)
    {t : Multiset (Laurent (AlgebraicClosure K) n)}
    (ht : Factoring (geometric F) t) :
    ∀ P ∈ t, ∀ Q ∈ t, P.coeff.support = Q.coeff.support := by
  apply common_support hf (one_ne_zero : (1 : ℕ) ≠ 0)
    (orderOf_one (G := (AlgebraicClosure K)ˣ))
  simpa using ht

/-- The difference lattice of a Laurent support. -/
def supportDifferences (P : Laurent K n) : Submodule ℤ (Vec n) :=
  Submodule.span ℤ {v | ∃ a ∈ P.coeff.support, ∃ b ∈ P.coeff.support, a - b = v}

/-- A vertex difference of the product is the number of factors times a
difference of common-support exponents. This gives an integral inclusion
even when the factors occur with multiplicity. -/
theorem Factoring.vertexLattice_le (hl : Factoring F l)
    (hP : P ∈ l) (hs : ∀ Q ∈ l, Q.coeff.support = P.coeff.support) :
    vertexLattice F.coeff.support ≤ supportDifferences P := by
  obtain ⟨shift, r, hr, he⟩ := associated_single hl.1
  let G := l.toList.get
  have prod : (∏ i, G i) = single shift r * pull (((1 : ℕ) : ℤ) • (1 : Mat n)) F := by
    rw [← List.prod_ofFn, List.ofFn_get, Multiset.prod_toList, he]
    simp
  have hn : P.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff, Ne, coeff_eq_zero]
    exact (hl.2 _ hP).1.ne_zero
  have hg (i) : (G i).coeff.support = P.coeff.support :=
    hs _ (Multiset.mem_toList.mp (l.toList.get_mem i))
  have h := PowerProduct.of_pull one_ne_zero hr prod hn hg
  apply Submodule.span_le.mpr
  rintro _ ⟨a, b, ha, hb, rfl⟩
  obtain ⟨x, hx, he₁⟩ := h.scale one_ne_zero ha
  obtain ⟨y, hy, he₂⟩ := h.scale one_ne_zero hb
  have hxy : x - y ∈ supportDifferences P := Submodule.subset_span ⟨x, hx, y, hy, rfl⟩
  have hm := (supportDifferences P).nsmul_mem hxy (Fintype.card (Fin l.toList.length))
  rwa [smul_sub, he₁, he₂, one_smul, one_smul, add_sub_add_left_eq_sub] at hm

/-- A common nonunit divisor of two Laurent polynomials gives an actual
coincidence among normalized irreducible factors. -/
theorem Factoring.common_of_not_isRelPrime {t : Multiset (Laurent K n)}
    (hl : Factoring P l) (ht : Factoring Q t) (h : ¬ IsRelPrime P Q) :
    ∃ A ∈ l, A ∈ t := by
  unfold IsRelPrime at h
  push Not at h
  obtain ⟨D, hd, hd', hnu⟩ := h
  obtain ⟨s, hs, hD⟩ := hl.of_dvd hd hl.ne_zero
  have hne : s ≠ 0 := by
    rintro rfl
    apply hnu
    apply hD.1.isUnit_iff.mpr
    simp
  obtain ⟨A, hA⟩ := Multiset.exists_mem_of_ne_zero hne
  exact ⟨A, Multiset.mem_of_le hs hA, Multiset.mem_of_le ((hD.dvd_iff_le ht).mp hd') hA⟩


/-- A uniform bound for the finite orders of the ratios which can occur
when one factor on a fixed list is a twist of another. The order of an
element of infinite order is represented by zero. -/
noncomputable def coefficientOrderBound (l : Multiset (Laurent K n)) : ℕ := by
  classical
  exact l.toFinset.sup fun P ↦ l.toFinset.sup fun Q ↦
    P.coeff.support.sup fun v ↦ orderOf (Q.coeff v / P.coeff v)

theorem coefficient_order_le (hP : P ∈ l) (hQ : Q ∈ l) {v : Vec n}
    (hv : v ∈ P.coeff.support) :
    orderOf (Q.coeff v / P.coeff v) ≤ coefficientOrderBound l := by
  classical
  exact Finset.le_sup_of_le (Multiset.mem_toFinset.mpr hP)
    (Finset.le_sup_of_le (Multiset.mem_toFinset.mpr hQ) (Finset.le_sup
      (f := fun v ↦ orderOf (Q.coeff v / P.coeff v)) hv))

/-- If no nontrivial divisor of the order is small, a translation between
two factors on the list is trivial on the support of the first factor. -/
theorem dvd_dot_of_deck_eq (hP : P ∈ l) (hQ : Q ∈ l)
    (hζ : orderOf ζ = p) (h : deck ζ u P = Q)
    (hb : ∀ d : ℕ, d ∣ p → d ≤ coefficientOrderBound l → d = 1)
    {v : Vec n} (hv : v ∈ P.coeff.support) : (p : ℤ) ∣ dotProduct v u := by
  have he : Q.coeff v / P.coeff v = (↑(ζ ^ dotProduct v u) : K) := by
    apply (div_eq_iff (Finsupp.mem_support_iff.mp hv)).mpr
    rw [deck_twist ζ u P v, h]
  have hpow : (Q.coeff v / P.coeff v) ^ p = 1 := by
    rw [he, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm,
      zpow_mul, zpow_natCast, ← hζ, pow_orderOf_eq_one, one_zpow, Units.val_one]
  have hone := orderOf_eq_one_iff.mp
    (hb _ (orderOf_dvd_of_pow_eq_one hpow) (coefficient_order_le hP hQ hv))
  have hu : ζ ^ dotProduct v u = 1 := Units.ext (he.symm.trans hone)
  have hd := Int.modEq_iff_dvd.mp (zpow_eq_one_iff_modEq.mp hu).symm
  rwa [hζ, sub_zero] at hd

/-- Annihilation of a support modulo `p` implies annihilation of its
integral difference lattice. -/
theorem dvd_dot_supportDifferences
    (ha : ∀ v ∈ P.coeff.support, (p : ℤ) ∣ dotProduct v u)
    {x : Vec n} (hx : x ∈ supportDifferences P) : (p : ℤ) ∣ dotProduct x u := by
  induction hx using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨a, ha', b, hb, rfl⟩ := hx
    rw [sub_dotProduct]
    exact dvd_sub (ha _ ha') (ha _ hb)
  | zero => rw [zero_dotProduct]; exact dvd_zero _
  | add a b _ _ ha hb => rw [add_dotProduct]; exact dvd_add ha hb
  | smul c a _ ha => rw [smul_dotProduct, smul_eq_mul]; exact dvd_mul_of_dvd_right ha c

/-- Reduction modulo an integer coprime to the lattice index preserves
the nondegeneracy of the ambient coordinate pairing. -/
theorem dvd_coords_of_lattice {D : Submodule ℤ (Vec n)}
    (hc : p.Coprime D.toAddSubgroup.index)
    (h : ∀ x ∈ D, (p : ℤ) ∣ dotProduct x u) (i : Fin n) : (p : ℤ) ∣ u i := by
  have hd := h _ (D.toAddSubgroup.nsmul_index_mem (Pi.single i 1))
  rw [smul_dotProduct, single_dotProduct, one_mul, nsmul_eq_mul] at hd
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast] at hd ⊢
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hd
  exact hc.dvd_of_dvd_mul_left hd

/-- The finite obstructions suffice for a fixed normalized factorization
with common support. This statement also applies to composite orders. -/
theorem Factoring.isRelPrime_deck (hl : Factoring F l)
    (hs : ∀ P ∈ l, ∀ Q ∈ l, P.coeff.support = Q.coeff.support)
    (hζ : orderOf ζ = p)
    (hb : ∀ d : ℕ, d ∣ p → d ≤ coefficientOrderBound l → d = 1)
    (hc : p.Coprime (vertexLattice F.coeff.support).toAddSubgroup.index)
    (hu : ∃ i, ¬ (p : ℤ) ∣ u i) : IsRelPrime F (deck ζ u F) := by
  by_contra h
  obtain ⟨A, hA, hA'⟩ := hl.common_of_not_isRelPrime
    (hl.transport (deck ζ u) (deck_normal ζ u)) h
  obtain ⟨B, hB, he⟩ := Multiset.mem_map.mp hA'
  have hdot (v) (hv : v ∈ B.coeff.support) : (p : ℤ) ∣ dotProduct v u :=
    dvd_dot_of_deck_eq hB hA hζ he hb hv
  have hle := hl.vertexLattice_le hB (fun Q hQ ↦ hs Q hQ B hB)
  obtain ⟨i, hi⟩ := hu
  exact hi (dvd_coords_of_lattice hc (fun _ hx ↦ dvd_dot_supportDifferences hdot (hle hx)) i)

/-- A single bound works for all translations of orders without small
nontrivial divisors. This uses only the full affine rank and irreducibility
over the ground field. -/
theorem twist_avoid_of_no_small_divisor [CharZero K]
    (hf : Irreducible F) (hr : FullRank F) :
    ∃ N : ℕ, ∀ m : ℕ, (∀ d : ℕ, d ∣ m → d ≤ N → d = 1) →
      ∀ ζ : (AlgebraicClosure K)ˣ, orderOf ζ = m →
      ∀ u : Vec n, (∃ i, ¬ (m : ℤ) ∣ u i) →
      IsRelPrime (geometric F) (deck ζ u (geometric F)) := by
  obtain ⟨t, ht⟩ := exists_factoring ((geometric_eq_zero_iff F).not.mpr hf.ne_zero)
  let D := vertexLattice (geometric F).coeff.support
  have hR : FullRank (geometric F) := by simpa [FullRank] using hr
  let _ : Finite (Vec n ⧸ D.toAddSubgroup) :=
    D.finiteQuotientOfFreeOfRankEq (vertexLattice_rank hR)
  have hi : 0 < D.toAddSubgroup.index := Nat.card_pos (α := Vec n ⧸ D.toAddSubgroup)
  refine ⟨max (coefficientOrderBound t) D.toAddSubgroup.index,
    fun m hb ζ hζ u hu ↦ ht.isRelPrime_deck (common_geometric_support hf ht) hζ ?_ ?_ hu⟩
  · exact fun d hd h ↦ hb d hd (h.trans (le_max_left _ _))
  · rw [Nat.coprime_iff_gcd_eq_one]
    exact hb _ (Nat.gcd_dvd_left _ _) ((Nat.gcd_le_right _ hi).trans (le_max_right _ _))

/-- Nontrivial translations of sufficiently large prime order avoid all
common geometric factors. The bound is independent of the primitive root
of unity and of the translation direction. -/
theorem twist_avoid [CharZero K] (hf : Irreducible F) (hr : FullRank F) :
    ∃ N : ℕ, ∀ p : ℕ, p.Prime → N < p →
      ∀ ζ : (AlgebraicClosure K)ˣ, orderOf ζ = p →
      ∀ u : Vec n, (∃ i, ¬ (p : ℤ) ∣ u i) →
      IsRelPrime (geometric F) (deck ζ u (geometric F)) := by
  obtain ⟨N, hN⟩ := twist_avoid_of_no_small_divisor hf hr
  refine ⟨N, fun p hp h ↦ hN p ?_⟩
  intro d hd hle
  exact (Nat.dvd_prime hp |>.mp hd).resolve_right (hle.trans_lt h).ne

end Schinzel
