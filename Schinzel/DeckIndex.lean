module

public import Schinzel.TheoremA
public import Schinzel.SupportDescent
public import Schinzel.OrbitIndex
public import Schinzel.NormalFactors
public import Schinzel.DeckNormal

@[expose] public section

/-!
# The deck stabilizer and the second Smith invariant

When the normalized irreducible factors of a common power pullback have
the same support, they have the same deck stabilizer. Its index divides
the number of factors counted with multiplicity, so the vertex comparison
of §7.2 bounds its exponent. We apply this to every divisor by taking
a product of normalized factors and translating the support.
-/

namespace Schinzel

open Smith AddMonoidAlgebra
open scoped Matrix

variable {K : Type*} [Field K] {n m e : ℕ} {ζ : Kˣ}
  {F P Q : Laurent K n} {l : Multiset (Laurent K n)}

/-- Equal supports give the same stabilizer for a diagonal action on
coefficients. There is no choice of scalar once the equations are fixed. -/
private theorem stabilizer_of_support [AddAction (Vec n) (Laurent K n)]
    (ht : ∀ (a : Vec n) (G : Laurent K n), Twist ζ a G (a +ᵥ G))
    (hs : P.coeff.support = Q.coeff.support) :
    AddAction.stabilizer (Vec n) P = AddAction.stabilizer (Vec n) Q := by
  have criterion (a : Vec n) (R : Laurent K n) :
      a ∈ AddAction.stabilizer (Vec n) R ↔
      ∀ v ∈ R.coeff.support, (↑(ζ ^ dotProduct v a) : K) = 1 := by
    rw [AddAction.mem_stabilizer_iff]
    constructor
    · intro he v hv
      apply mul_right_cancel₀ (Finsupp.mem_support_iff.mp hv)
      rw [ht a R v, he, one_mul]
    · intro h
      ext v
      rw [← ht a R v]
      by_cases hv : v ∈ R.coeff.support
      · rw [h v hv, one_mul]
      rw [Finsupp.notMem_support_iff.mp hv, mul_zero]
  ext a
  rw [criterion a P, criterion a Q, hs]

/-- Write one factor for each occurrence in the multiset. Indexing by
positions keeps multiplicities in the vertex-scaling formula. -/
private theorem scaled_of_multiset (hm : m ≠ 0) (hζ : orderOf ζ = m)
    {H : AddSubgroup (Vec n)} (hi : H.index ∣ l.card)
    (hprod : Associated (pull ((m : ℤ) • (1 : Mat n)) F) l.prod)
    (hs : ∀ Q ∈ l, Q.coeff.support = P.coeff.support)
    (hp : P ∈ l) (hne : P ≠ 0) (hH : ScalarOn P ζ H) :
    ScaledAnnihilator (vertexLattice F.coeff.support) H m := by
  obtain ⟨shift, r, hr, he⟩ := associated_single hprod
  let G := l.toList.get
  have prod : (∏ i, G i) = single shift r * pull ((m : ℤ) • (1 : Mat n)) F := by
    rw [← List.prod_ofFn, List.ofFn_get, Multiset.prod_toList, he]
  have nonempty : P.coeff.support.Nonempty := by
    rwa [Finsupp.support_nonempty_iff, Ne, coeff_eq_zero]
  have common (i) : (G i).coeff.support = P.coeff.support :=
    hs _ (Multiset.mem_toList.mp (l.toList.get_mem i))
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp (Multiset.mem_toList.mpr hp)
  have hG := PowerProduct.of_pull hm hr prod nonempty common
  apply hG.scaledAnnihilator (H := H) (j := j) hm hζ
  · rwa [Fintype.card_fin, Multiset.length_toList]
  · change ScalarOn (l.toList.get j) ζ H
    rwa [hj]

/-- Taking `u = e • εᵢ` in the scalar action recovers the coordinate
divisibilities of the concentration criterion. -/
theorem concentrated_of_scalar (hζ : orderOf ζ = m)
    (h : ScalarOn P ζ (multiples n e).toAddSubgroup) : Concentrated P m e := by
  intro v hv w hw i
  have hu : (e : ℤ) • (Pi.single i 1 : Vec n) ∈ (multiples n e).toAddSubgroup :=
    smul_mem_multiples _ _
  have hvw := h.annihilates hv hw hu
  rwa [hζ, dotProduct_smul, dotProduct_single_one, smul_eq_mul, Pi.sub_apply] at hvw

/-- Translation of the support by a monomial does not change the pairwise
differences. -/
private theorem concentrated_of_associated (ha : Associated P Q)
    (h : Concentrated Q m e) : Concentrated P m e := by
  obtain ⟨shift, r, hr, he⟩ := associated_single ha
  have mem (v : Vec n) (hv : v ∈ P.coeff.support) : shift + v ∈ Q.coeff.support := by
    rw [he, support_coeff_single_mul_eq_image _ (fun y ↦ by simp [hr])
      (IsAddLeftRegular.all shift)]
    exact Finset.mem_image_of_mem _ hv
  intro v hv w hw i
  simpa only [Pi.add_apply, add_sub_add_left_eq_sub] using h _ (mem v hv) _ (mem w hw) i

/-- The deck action on the equations preserves every normalized
factorization of the pullback. -/
theorem Factoring.deck_map (hζ : orderOf ζ = m)
    (hl : Factoring (pull ((m : ℤ) • (1 : Mat n)) F) l) (a : Vec n) :
    l.map (deck ζ a) = l :=
  hl.map _ (deck_pull ζ a hζ F) (deck_normal ζ a)

/-- For the common stabilizer `H`, the index divides the total number of
factors. The vertex comparison therefore applies directly to the whole
multiset, even if it contains several deck orbits. -/
theorem deck_fixed_of_same_support (hr : FullRank F)
    (hm : m ≠ 0) (hζ : orderOf ζ = m)
    (hl : Factoring (pull ((m : ℤ) • (1 : Mat n)) F) l)
    (hs : ∀ P ∈ l, ∀ Q ∈ l, P.coeff.support = Q.coeff.support)
    (hp : P ∈ l) {a : Vec n} (ha : a ∈ multiples n (modulus hr)) :
    deck ζ a P = P := by
  let _ : AddAction (Vec n) (Laurent K n) := deckAction ζ
  let H := AddAction.stabilizer (Vec n) P
  have inv (u : Vec n) : l.map (fun G ↦ u +ᵥ G) = l := hl.deck_map hζ u
  have hstab (Q) (hq : Q ∈ l) : AddAction.stabilizer (Vec n) Q = H :=
    stabilizer_of_support (deck_twist ζ) (hs Q hq P hp)
  let _ : Finite (Vec n ⧸ H) := finite_stab_quot hp inv
  have hi : H.index ∣ l.card := index_dvd_card hp inv hstab
  have scalar : ScalarOn P ζ H := by
    intro u hu
    have he : deck ζ u P = P := AddAction.mem_stabilizer_iff.mp hu
    exact ⟨1, fun v ↦ by rw [deck_twist ζ u P v, he, one_mul]⟩
  have hinc := scaled_of_multiset hm hζ hi hl.1 (fun Q hq ↦ hs Q hq P hp)
    hp (hl.2 P hp).1.ne_zero scalar
  let s := Classical.choice (exists_diagonal (vertexLattice_rank hr))
  have hle : (multiples n (modulus hr)).toAddSubgroup ≤ H :=
    multiples_le (s.exponent_dvd hinc hm)
  exact AddAction.mem_stabilizer_iff.mp (hle ha)

/-- Concentration of the support of *every* divisor on the common power
cover. The divisor itself need not be normalized. Its normalized associate
is a product of factors fixed by translations from `d₂ℤⁿ`. -/
theorem concentrated_of_same_support (hr : FullRank F)
    (hm : m ≠ 0) (hζ : orderOf ζ = m)
    (hl : Factoring (pull ((m : ℤ) • (1 : Mat n)) F) l)
    (hs : ∀ P ∈ l, ∀ Q ∈ l, P.coeff.support = Q.coeff.support)
    (P : Laurent K n) (hd : P ∣ pull ((m : ℤ) • (1 : Mat n)) F) :
    Concentrated P m (modulus hr) := by
  obtain ⟨t, ht, hfact⟩ := hl.of_dvd hd hl.ne_zero
  apply concentrated_of_associated hfact.1
  apply concentrated_of_scalar hζ
  intro a ha
  have hmap : t.map (deck ζ a) = t := by
    refine (Multiset.map_congr rfl ?_).trans (Multiset.map_id' t)
    intro Q hq
    exact deck_fixed_of_same_support hr hm hζ hl hs (Multiset.mem_of_le ht hq) ha
  refine ⟨1, fun v ↦ ?_⟩
  rw [deck_twist ζ a t.prod v, map_multiset_prod, hmap, one_mul]

end Schinzel
