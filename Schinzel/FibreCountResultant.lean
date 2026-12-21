module

public import Schinzel.FibreCountSum
public import Schinzel.FibreCountDegree
public import Schinzel.FibreResultant
public import Schinzel.FibreResultantRegular

@[expose] public section

/-!
# The branch count for the primitive plane equation

On each disc we can charge branches to a finite set of exceptional fibres.
The resulting sum for a family of discs of overlap B is at most
B (4n − 1) L. The field of the fibres may be larger than the field
over which the original equation is irreducible.
-/

namespace Schinzel
open Polynomial
open scoped Classical

variable {K E ι : Type*} [Field K] [Field E] {F : Polynomial (K[X])} {L B : ℕ}

/-- The total branch loss over any finite set of fibres. -/
theorem fibreLoss_bound (s : Finset K)
    (hd : 0 < F.natDegree) (hf : ∀ x ∈ s, F.map (evalRingHom x) ≠ 0)
    (h₀ : F.coeff 0 ≠ 0) (hL : ∀ i, (F.coeff i).natDegree ≤ L)
    (hR : F.resultant F.derivative F.natDegree (F.natDegree - 1) ≠ 0) :
    (∑ x ∈ s, fibreLoss F.natDegree (F.map (evalRingHom x))) ≤ (4*F.natDegree - 1)*L := by
  have h := fibreLoss_sum s hf h₀ (fun x hx => fibre_order F x hd (hf x hx) hR)
  refine h.trans ((Nat.add_le_add (Nat.mul_le_mul_left _ (branch_resultant_degree hL))
    (hL 0)).trans ?_)
  rw [← mul_assoc, ← Nat.succ_mul, Nat.succ_eq_add_one, show 2 * (2 * F.natDegree - 1) + 1 =
    4 * F.natDegree - 1 by omega]

/-- The discriminant bound counted with the overlap of the chosen discs.
The sets S i record the exceptional fibres in the corresponding disc. -/
theorem fibreLoss_bound_map [CharZero K] (φ : K →+* E)
    (hi : Irreducible (bivariateLaurent F)) (hp : F.IsPrimitive)
    (hd : 0 < F.natDegree) (h₀ : F.coeff 0 ≠ 0)
    (hL : ∀ i, (F.coeff i).natDegree ≤ L)
    (T : Finset ι) (S : ι → Finset E) (hov : ∀ x, (T.filter fun i => x ∈ S i).card ≤ B) :
    (∑ i ∈ T, ∑ x ∈ S i,
      fibreLoss F.natDegree ((F.map (mapRingHom φ)).map (evalRingHom x))) ≤
        B * ((4*F.natDegree - 1)*L) := by
  let G := F.map (mapRingHom φ)
  have hφ : Function.Injective (mapRingHom φ) := Polynomial.map_injective φ φ.injective
  have hdeg : G.natDegree = F.natDegree := natDegree_map_eq_of_injective hφ F
  have hg₀ : G.coeff 0 ≠ 0 := by
    unfold G
    rw [coeff_map]
    exact (map_ne_zero_iff _ hφ).mpr h₀
  have hgL (i : ℕ) : (G.coeff i).natDegree ≤ L := by
    unfold G
    rw [coeff_map]
    exact natDegree_map_le.trans (hL i)
  have h := fibreLoss_bound (T.biUnion S) (show 0 < G.natDegree by rwa [hdeg])
    (fun x _ => fibre_not_identically_zero_map φ hp x) hg₀ hgL
    (fibre_resultant_ne_zero_map φ hi h₀ hd)
  rw [hdeg] at h
  exact (sum_le_of_overlap T S
    (fun x => fibreLoss F.natDegree (G.map (evalRingHom x))) hov).trans
      (Nat.mul_le_mul_left B h)

end Schinzel
