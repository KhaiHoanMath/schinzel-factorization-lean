module

public import Schinzel.Specialization
public import Schinzel.AbsoluteOrbit

@[expose] public section

/-!
# Separating a distinguished factor from the other conjugates

The common-zero hypothesis extends by induction to a second equation
of arbitrary multiplicities. On the source, regularity of pullback
ensures that no new common component appears after an isogeny.
-/

noncomputable section
namespace Schinzel
open AddMonoidAlgebra

variable {K : Type*} [Field K] {n : ℕ} {F G J : Laurent K n} {U : Mat n}

/-- Only the first equation needs to be irreducible, and only its
specialization needs to have its torsion factors removed. -/
theorem CommonZeros.coprime (hz : CommonZeros K n) (hf : Irreducible F)
    (hd : ¬F ∣ G) : Outside (fun a => IsCoprime (core (spec a F)) (spec a G)) := by
  let _ := laurent_ufd K n
  induction G using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hd (dvd_zero _)).elim
  | unit u hu => exact ⟨∅, fun a _ =>
    isCoprime_one_right.of_isCoprime_of_dvd_right (hu.map (spec a)).dvd⟩
  | mul A P _ hp ih =>
    have hd' : ¬Associated F P := fun he => hd (he.dvd.trans (dvd_mul_right ..))
    have hne : Outside (fun a => spec a F ≠ 0) :=
      ⟨collisionSet F, fun _ => spec_ne_zero hf.ne_zero⟩
    refine ((hne.and (hz F P hf hp hd')).and
      (ih (fun h => hd (h.trans (dvd_mul_left ..))))).mono ?_
    rintro a ⟨⟨ha,ht⟩,hc⟩
    rw [map_mul]
    refine IsCoprime.mul_right ?_ hc
    apply laurent_isCoprime_iff.mpr
    intro x he he'
    obtain ⟨hx,hn⟩ := ((isCore_core ha).eval₂_eq_zero_iff x).mp he
    exact hn (ht x hx he')

theorem factor_not_dvd_pull (hu : U.det ≠ 0) (hf : Irreducible F)
    (hfg : ¬F ∣ G) (hj : Irreducible J) (hd : J ∣ pull U F) :
    ¬J ∣ pull U G := by
  let _ := laurent_ufd K n
  intro he
  have hn := pull_ne_zero hu hf.ne_zero
  obtain ⟨X,hX⟩ := hd
  have hh : pull U F ∣ X := pull_regular hu hf.prime hfg X (by
    rw [hX]; exact mul_dvd_mul he dvd_rfl)
  rw [hX] at hh hn
  exact hj.not_isUnit (isUnit_of_dvd_one ((mul_dvd_mul_iff_right
    (right_ne_zero_of_mul hn)).mp (by simpa using hh : J * X ∣ 1 * X)))

/-- A component of multiplicity one pulls back to components of
multiplicity one, even when the other components have multiplicity. -/
theorem factor_sq_not_dvd_pull [CharZero K] (hu : U.det ≠ 0) (hf : Irreducible F)
    (hfg : F ∣ G) (hfg' : ¬F ^ 2 ∣ G) (hj : Irreducible J) (hd : J ∣ pull U F) :
    ¬J ^ 2 ∣ pull U G := by
  let _ := laurent_ufd K n
  obtain ⟨B,rfl⟩ := hfg
  have hfb : ¬F ∣ B := fun h => hfg' (by rw [sq]; exact mul_dvd_mul dvd_rfl h)
  have hjb := factor_not_dvd_pull hu hf hfb hj hd
  obtain ⟨A,hA⟩ := hd
  intro h
  rw [sq, map_mul, hA, mul_assoc] at h
  have hja := (hj.prime.dvd_or_dvd ((mul_dvd_mul_iff_left hj.ne_zero).mp h)).resolve_right hjb
  exact hj.not_isUnit (squarefree_pull hu hf J (by rw [hA]; exact mul_dvd_mul dvd_rfl hja))

variable [NumberField K]

/-- The factor F occurs only once in its rational norm, and does not
occur in the inverse of that norm. Neither condition requires a Galois
assumption on the coefficient field. -/
def NormDisjoint (F : Laurent K n) : Prop :=
  ¬F ^ 2 ∣ mapRingHom (Vec n) (algebraMap ℚ K) (rationalNorm F) ∧
  ¬F ∣ mapRingHom (Vec n) (algebraMap ℚ K) (rationalNorm (mirror F))

private theorem mapped_norm_factor (hd : J ∣ pull U F) :
    mapRingHom (Vec n) (algebraMap ℚ K) (rationalNorm J) ∣
      pull U (mapRingHom (Vec n) (algebraMap ℚ K) (rationalNorm F)) := by
  rw [← laurent_map_pull, rationalNorm_pull]
  apply map_dvd
  obtain ⟨A,hA⟩ := hd
  rw [hA,rationalNorm_mul]
  exact dvd_mul_right ..

/-- Each irreducible component after an isogeny also occurs simply
and stays distinct from all the inverse conjugates. -/
theorem NormDisjoint.factor (h : NormDisjoint F) (hu : U.det ≠ 0)
    (hf : Irreducible F) (hj : Irreducible J) (hd : J ∣ pull U F) :
    NormDisjoint J := by
  refine ⟨fun hs => factor_sq_not_dvd_pull hu hf (dvd_rationalNorm F) h.1 hj hd
    (hs.trans (mapped_norm_factor hd)), ?_⟩
  intro hs
  have hd' := map_dvd mirror hd
  rw [mirror_pull] at hd'
  exact factor_not_dvd_pull hu hf h.2 hj hd (hs.trans (mapped_norm_factor hd'))

end Schinzel
