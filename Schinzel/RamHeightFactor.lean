module

public import Schinzel.RamHeightHensel

@[expose] public section

/-!
# Lifting a coprime factorization of the central polynomial

Work directly with power series whose coefficients are polynomials
in the sheet variable. At each order the pair of lower-degree terms
is obtained by inverting the same Sylvester map.
-/

noncomputable section
namespace Schinzel.Toric.Hensel
open Polynomial Finset
open scoped Classical

variable {K : Type*} [Field K] {p q : K[X]} {P : PowerSeries K[X]}

private abbrev Pair (p q : K[X]) :=
  (degreeLT K p.natDegree) × (degreeLT K q.natDegree)

private theorem less {f : K[X]} {m : ℕ} (hm : 0 < m) (h : f ∈ degreeLT K m) :
    f.natDegree < m := by
  by_cases hf : f = 0
  · rwa [hf,natDegree_zero]
  exact (natDegree_lt_iff_degree_lt hf).mpr (mem_degreeLT.mp h)

private theorem solve (h : p.resultant q ≠ 0)
    (f : K[X]) (hf : f ∈ degreeLT K (p.natDegree + q.natDegree)) :
    ∃ z : Pair p q, p*z.2.val + q*z.1.val = f := by
  let u : degreeLT K (p.natDegree+q.natDegree) := ⟨f,hf⟩
  let v : Pair p q := adjSylvester p q u
  refine ⟨(p.resultant q)⁻¹ • v,?_⟩
  have he : sylvesterMap p q le_rfl le_rfl v = (p.resultant q) • u :=
    LinearMap.congr_fun (sylvesterMap_comp_adjSylvester p q le_rfl le_rfl) u
  rw [← sylvesterMap_apply_coe p q le_rfl le_rfl,map_smul,he,inv_smul_smul₀ h]

private def residual (P : PowerSeries K[X]) (n : ℕ)
    (f : ∀ i, i < n → Pair p q) : K[X] :=
  layer P (n+1) - ∑ i : Fin n, (f i i.isLt).1.val *
    (f (n-1-i.val) (by have := i.isLt;omega)).2.val

private theorem residual_mem (hp : 0 < p.natDegree) (hq : 0 < q.natDegree)
    (h : ∀ n, (layer P (n+1)).natDegree < p.natDegree + q.natDegree)
    (n : ℕ) (f : ∀ i, i < n → Pair p q) :
    residual P n f ∈ degreeLT K (p.natDegree+q.natDegree) := by
  refine Submodule.sub_mem _ (mem_degreeLT.mpr
    (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (h n)))) ?_
  refine Submodule.sum_mem _ fun i _ => mem_degreeLT.mpr
    (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (natDegree_mul_le.trans_lt ?_)))
  exact Nat.add_lt_add (less hp (f i i.isLt).1.property)
    (less hq (f (n-1-i.val) (by have := i.isLt;omega)).2.property)

theorem exists_lift (hp : 0 < p.natDegree) (hq : 0 < q.natDegree)
    (h : ∀ n, (layer P (n+1)).natDegree < p.natDegree + q.natDegree)
    (h₀ : layer P 0 = p*q) (hr : p.resultant q ≠ 0) :
    ∃ F G : PowerSeries K[X], F*G = P ∧ layer F 0 = p ∧ layer G 0 = q ∧
      (∀ n, (layer F (n+1)).natDegree < p.natDegree) ∧
      (∀ n, (layer G (n+1)).natDegree < q.natDegree) := by
  choose step hstep using fun n f => solve hr _ (residual_mem hp hq h n f)
  let z (n : ℕ) := Nat.strongRecOn (motive := fun _ => Pair p q) n step
  have hz (n : ℕ) : p * (z n).2.val + q * (z n).1.val =
      residual P n (fun i _ => z i) := by
    have he : z n = step n (fun i _ => z i) := Nat.strongRecOn_eq step n
    rw [he]
    exact hstep _ _
  let F : PowerSeries K[X] := PowerSeries.mk fun n =>
    Nat.casesOn n p (fun i => (z i).1.val)
  let G : PowerSeries K[X] := PowerSeries.mk fun n =>
    Nat.casesOn n q (fun i => (z i).2.val)
  have hf : layer F 0 = p := PowerSeries.coeff_mk _ _
  have hg : layer G 0 = q := PowerSeries.coeff_mk _ _
  have hf' (i) : layer F (i+1) = (z i).1.val := PowerSeries.coeff_mk _ _
  have hg' (i) : layer G (i+1) = (z i).2.val := PowerSeries.coeff_mk _ _
  refine ⟨F,G,?_,hf,hg,fun i => by rw [hf']; exact less hp (z i).1.property,
    fun i => by rw [hg']; exact less hq (z i).2.property⟩
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    change layer (F*G) 0 = layer P 0
    rw [h₀,← hf,← hg]
    unfold layer
    rw [PowerSeries.coeff_zero_eq_constantCoeff,map_mul]
  | succ n =>
    have hc := coefficient_step F G n
    rw [hf,hg,hf',hg',hz,residual,← Fin.sum_univ_eq_sum_range] at hc
    have hs : ∑ i : Fin n, layer F (i.val+1) * layer G (n-i.val) =
        ∑ i : Fin n, (z i).1.val * (z (n-1-i.val)).2.val := by
      refine sum_congr rfl fun i _ => ?_
      rw [show n-i.val = n-1-i.val+1 by have := i.isLt; omega,hf',hg']
    rw [hs] at hc
    exact sub_left_inj.mp hc.symm

end Schinzel.Toric.Hensel
