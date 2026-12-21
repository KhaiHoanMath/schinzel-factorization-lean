module

public import Schinzel.ToricGraphMap
public import Schinzel.IntermediateResultantDegree

@[expose] public section

/-!
# Reduction of the powers of one local sheet

Suppose the sheet satisfies a relation of degree k with leading
coefficient g, up to order R along the graph. We reduce gⁿτᵐ for
every m ≤ n. When m ≥ k the new powers have exponents m − k + i,
all strictly smaller than m. Each reduction costs at most H in
the inner degree, so clearing all the denominators costs at most dH.
-/

namespace Schinzel.Toric
open Polynomial Finset

variable {K S : Type*} [Field K] [CommRing S] {k d H R m n : ℕ}

private theorem graph_small (φ : Polynomial (K[X]) →+* S) (τ : S)
    (hmd : m < d-1) (g : K[X]) (hg : g.natDegree ≤ H) :
    ∃ v : Fin (d-1) → Polynomial (K[X]), (∀ j, YBound (n*H) (v j)) ∧
      (φ X)^R ∣ φ (C (g^n))*τ^m - ∑ j, φ (v j)*τ^j.val := by
  let i : Fin (d-1) := ⟨m,hmd⟩
  refine ⟨fun j => if j = i then C (g^n) else 0,?_,?_⟩
  · intro j
    dsimp only
    split
    · intro r
      rw [coeff_C]
      split
      · rw [natDegree_pow]
        exact Nat.mul_le_mul_left _ hg
      · simp
    · exact YBound.zero _
  · rw [sum_eq_single i]
    · simp [i]
    · intro j _ hji
      simp [hji]
    · simp

private theorem graph_reduction (φ : Polynomial (K[X]) →+* S) (τ : S)
    (hk : 0 < k) (hkd : k < d) (g : K[X]) (u : Fin k → Polynomial (K[X]))
    (hg : g.natDegree ≤ H) (hu : ∀ i j, ((u i).coeff j).natDegree ≤ H)
    (h : (φ X)^R ∣ φ (C g)*τ^k - ∑ i, φ (u i)*τ^i.val) (n m : ℕ) (hm : m ≤ n) :
    ∃ v : Fin (d-1) → Polynomial (K[X]), (∀ j, YBound (n*H) (v j)) ∧
      (φ X)^R ∣ φ (C (g^n))*τ^m - ∑ j, φ (v j)*τ^j.val := by
  induction n generalizing m with
  | zero => exact graph_small φ τ (by omega) g hg
  | succ n ih =>
    rcases lt_or_ge m k with hmk|hmk
    · exact graph_small φ τ (by omega) g hg
    choose v hv he using fun i : Fin k => ih (m-k+i.val) (by omega)
    refine ⟨fun j => ∑ i, u i * v i j,?_,?_⟩
    · intro j
      rw [Nat.succ_mul,add_comm (n*H)]
      exact YBound.sum _ _ fun i _ => YBound.mul (hu i) (hv i j)
    · let y := φ (C (g^n))*τ^(m-k)
      have h1 := dvd_mul_of_dvd_right h y
      rw [mul_sub,Finset.mul_sum] at h1
      have h2 := Finset.dvd_sum (s := univ) fun i _ => dvd_mul_of_dvd_right (he i) (φ (u i))
      have hleft : y*(φ (C g)*τ^k) = φ (C (g^(n+1)))*τ^m := by
        unfold y
        rw [mul_mul_mul_comm,← map_mul,← map_mul,← pow_succ,← pow_add,Nat.sub_add_cancel hmk]
      have hmid (i : Fin k) : y*(φ (u i)*τ^i.val) =
          φ (u i) * (φ (C (g^n))*τ^(m-k+i.val)) := by
        unfold y
        rw [pow_add]
        ring
      simp only [hleft,hmid] at h1
      simp only [mul_sub,Finset.sum_sub_distrib] at h2
      refine (dvd_add h1 h2).trans (dvd_of_eq ?_)
      rw [sub_add_sub_cancel]
      congr 1
      simp only [Finset.mul_sum,Finset.sum_mul,map_sum,map_mul,mul_assoc]
      rw [Finset.sum_comm]

theorem graph_divide (φ : Polynomial (K[X]) →+* S) (τ : S) (hk : 0 < k) (hkd : k < d)
    (g : K[X]) (u : Fin k → Polynomial (K[X]))
    (hg : g.natDegree ≤ H) (hu : ∀ i j, ((u i).coeff j).natDegree ≤ H)
    (h : (φ X)^R ∣ φ (C g)*τ^k - ∑ i, φ (u i)*τ^i.val) :
    ∃ v : Fin d → Fin (d-1) → Polynomial (K[X]),
      (∀ i j r, ((v i j).coeff r).natDegree ≤ d*H) ∧
      ∀ i, (φ X)^R ∣ φ (C (g^d))*τ^i.val - ∑ j, φ (v i j)*τ^j.val := by
  choose v hv he using fun i : Fin d => graph_reduction φ τ hk hkd g u hg hu h d i.val i.isLt.le
  exact ⟨v,hv,he⟩

end Schinzel.Toric
