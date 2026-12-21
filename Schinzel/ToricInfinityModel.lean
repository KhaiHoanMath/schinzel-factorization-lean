module

public import Schinzel.ToricInfinityReflect

@[expose] public section

/-!
# An integral generator at infinity

For a monic equation of degree d, replace the generator by v^M times
the generator, where v = 1/y. Its coefficient of degree i is the
reversal in y of length M(d-i). It suffices to bound all y-degrees
by M because the leading coefficient is one.
-/

noncomputable section
namespace Schinzel.Toric.Infinity
open Polynomial Hensel

variable {K L : Type*} [Field K] [Field L]
    {P : Polynomial (Polynomial (K[X]))} {M : ℕ}

/-- Uniform bound used for reversal in the y coordinate. -/
def Bounded (P : Polynomial (Polynomial (K[X]))) (M : ℕ) :=
  ∀ i j, ((P.coeff i).coeff j).natDegree ≤ M * (P.natDegree - i)

theorem exists_bound (hm : P.Monic) (b : ℕ) : ∃ M : ℕ, b ≤ M ∧ Bounded P M := by
  let D (i : ℕ) := (P.coeff i).support.sup fun j => ((P.coeff i).coeff j).natDegree
  let M := max b (P.support.sup D)
  refine ⟨M,le_max_left _ _,fun i j => ?_⟩
  rcases lt_trichotomy i P.natDegree with hi | hi | hi
  · by_cases hj : j ∈ (P.coeff i).support
    · have h : i ∈ P.support := by
        rw [mem_support_iff]
        intro he
        simp [he] at hj
      exact ((Finset.le_sup (f := fun j => ((P.coeff i).coeff j).natDegree) hj).trans
        ((Finset.le_sup (f := D) h).trans (le_max_right b _))).trans
          (Nat.le_mul_of_pos_right M (Nat.sub_pos_of_lt hi))
    · simp [not_ne_iff.mp (mt mem_support_iff.mpr hj)]
  · rw [hi,hm.coeff_natDegree,coeff_one]
    split <;> simp
  · simp [coeff_eq_zero_of_natDegree_lt hi]

def model (P : Polynomial (Polynomial (K[X]))) (M : ℕ) :
    Polynomial (Polynomial (K[X])) :=
  adjust P (fun i p => rev p (M * (P.natDegree - i)))

theorem model_coeff (i : ℕ) :
    (model P M).coeff i = rev (P.coeff i) (M * (P.natDegree - i)) :=
  coeff_adjust P (fun j p => rev p (M * (P.natDegree - j))) (fun _ => rev_zero _) i

theorem model_monic_degree (hm : P.Monic) (M : ℕ) :
    (model P M).Monic ∧ (model P M).natDegree = P.natDegree := by
  have hl : (model P M).natDegree ≤ P.natDegree :=
    natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
      rw [model_coeff,coeff_eq_zero_of_natDegree_lt hi,rev_zero]
  have hc : (model P M).coeff P.natDegree = 1 := by
    rw [model_coeff,hm.coeff_natDegree,Nat.sub_self,mul_zero,rev_one]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ hl hc,
    natDegree_eq_of_le_of_coeff_ne_zero hl (hc ▸ one_ne_zero)⟩

theorem model_map (hm : P.Monic) (hM : Bounded P M)
    (φ ψ : K[X] →+* L) (hc : ∀ c : K, ψ (C c) = φ (C c))
    (hx : (ψ X)⁻¹ = φ X) (hn : ψ X ≠ 0) :
    (model P M).map (mapRingHom φ) =
      (P.map (mapRingHom ψ)).scaleRoots (C (φ X) ^ M) := by
  ext i : 2
  rw [coeff_map,model_coeff,coe_mapRingHom,rev_map (hM i) φ ψ hc hx hn,
    coeff_scaleRoots,coeff_map,coe_mapRingHom,hm.natDegree_map,pow_mul]

theorem model_graph (hm : P.Monic) (hM : Bounded P M)
    (φ ψ : FractionRing K[X] →+* L)
    (hc : ∀ c : K, ψ (algebraMap K[X] _ (C c)) = φ (algebraMap K[X] _ (C c)))
    (hx : reciprocal ψ = φ (algebraMap K[X] _ X)) :
    graphPoly (model P M) φ =
      (graphPoly P ψ).scaleRoots (PowerSeries.C (reciprocal ψ ^ M)) := by
  let i := algebraMap K[X] (FractionRing K[X])
  have hn : ψ (i X) ≠ 0 :=
    (map_ne_zero_iff _ ψ.injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr X_ne_zero)
  have hb : coeToPowerSeries.ringHom (P.map (mapRingHom (ψ.comp i))).leadingCoeff ≠
      (0 : PowerSeries L) := by
    rw [(hm.map _).leadingCoeff,map_one]
    exact one_ne_zero
  unfold graphPoly
  rw [← Polynomial.map_map,model_map hm hM (φ.comp i) (ψ.comp i) hc hx hn,
    map_scaleRoots _ _ _ hb,Polynomial.map_map,map_pow,
    coeToPowerSeries.ringHom_apply,coe_C,RingHom.comp_apply,← map_pow]
  rw [hx]

end Schinzel.Toric.Infinity
