module

public import Schinzel.StarCorrelation
public import Schinzel.CMFlip
public import Schinzel.StableReciprocal

@[expose] public section

/-!
# The conjugate reciprocal argument over CM fields

On a stable line, a partial conjugate reciprocal is associated either
to the original specialization or to its conjugate reciprocal. In a
factorization of the core we may include all torsion factors on one
side. Cancellation then puts one of the two factors of the core into
the conjugate reciprocal. This gives a common-zero criterion, and
hence the finite rule in dimension two.
-/

noncomputable section
namespace Schinzel
open NumberField
open scoped ComplexConjugate

namespace Hermitian

variable {K : Type*} [Field K] (σ : K ≃+* K) {n : ℕ} {F J : Laurent K n}

theorem irreducible_starMirror (hσ : Function.Involutive σ) (hj : Irreducible J) :
    Irreducible (starMirror σ J) := by
  have key (P : Laurent K n) (hu : IsUnit (starMirror σ P)) : IsUnit P := by
    simpa only [starMirror_starMirror σ hσ] using hu.map (starMirror σ)
  refine ⟨fun hu => hj.not_isUnit (key J hu), ?_⟩
  intro P Q he
  have h' := congrArg (starMirror σ) he
  rw [starMirror_starMirror σ hσ, map_mul] at h'
  exact (hj.isUnit_or_isUnit h').imp (key P) (key Q)

/-- Pullback preserves the distinction between an irreducible equation
and its conjugate reciprocal on each irreducible component. -/
theorem nonreciprocal_factor (hσ : Function.Involutive σ) {U : Mat n} (hu : U.det ≠ 0)
    (hf : Irreducible F) (hne : ¬Associated F (starMirror σ F))
    (hj : Irreducible J) (hd : J ∣ pull U F) : ¬Associated J (starMirror σ J) := by
  let _ := laurent_ufd K n
  have hnd : ¬F ∣ starMirror σ F := fun h => hne (dvd_dvd_iff_associated.mp
    ⟨h, hf.dvd_symm (irreducible_starMirror σ hσ hf) h⟩)
  intro h
  have hd' := h.dvd.trans (map_dvd (starMirror σ) hd)
  rw [starMirror_pull] at hd'
  have hn := pull_ne_zero hu hf.ne_zero
  obtain ⟨X, hx⟩ := hd
  have hh : pull U F ∣ X := pull_regular hu hf.prime hnd X (by
    rw [hx]; exact mul_dvd_mul hd' dvd_rfl)
  rw [hx] at hh hn
  exact hj.not_isUnit (isUnit_of_dvd_one ((mul_dvd_mul_iff_right
    (right_ne_zero_of_mul hn)).mp (by simpa using hh : J * X ∣ 1 * X)))

/-- Removing the torsion part after a partial conjugate reciprocal
requires only the maximality of the core among torsion-free divisors. -/
theorem irreducible_of_partial (hσ : Function.Involutive σ) {P : LaurentPolynomial K}
    (hp : P ≠ 0) (hu : ¬IsUnit (core P)) (hc : IsCoprime (core P) (core (rev σ P)))
    (h : ∀ A B, P = A * B → Associated (A * rev σ B) P ∨
      Associated (A * rev σ B) (rev σ P)) :
    Irreducible (core P) := by
  have hne {Q : LaurentPolynomial K} (hq : Q ≠ 0) : rev σ Q ≠ 0 := by
    intro he
    apply hq
    simpa only [rev_rev σ hσ, map_zero] using congrArg (rev σ) he
  have hcore := isCore_core hp
  have key {Q : LaurentPolynomial K} (hd : Q ∣ core P) (ht : Q ∣ rev σ P) : IsUnit Q :=
    hc.isUnit_of_dvd' hd ((isCore_core (hne hp)).greatest
      (fun j => (hcore.free j).of_isCoprime_of_dvd_left hd) ht)
  refine ⟨hu, fun A B he => ?_⟩
  obtain ⟨D,hD⟩ := hcore.dvd
  rw [he, mul_assoc] at hD
  have hn : A * (B * D) ≠ 0 := hD ▸ hp
  rcases h A (B * D) hD with ha | ha
  · right
    apply key (by rw [he]; exact dvd_mul_left ..)
    rw [hD] at ha ⊢
    have hb := ha.of_mul_left (Associated.refl _) (left_ne_zero_of_mul hn)
    rw [map_mul]
    exact (dvd_mul_right B D).trans (hb.symm.dvd.trans (dvd_mul_left ..))
  · left
    apply key (by rw [he]; exact dvd_mul_right ..)
    rw [hD, map_mul (rev σ) A (B * D)] at ha ⊢
    have hb := ha.of_mul_right (Associated.refl _) (hne (right_ne_zero_of_mul hn))
    exact hb.dvd.trans (dvd_mul_right ..)

variable [NumberField K]
variable (hσ : ∀ (φ : K →+* ℂ) (x : K), φ (σ x) = conj (φ x))
include hσ

/-- On generic stable lines, the obstruction to irreducibility is
exactly a common nontorsion zero with the conjugate reciprocal. -/
theorem criterion (hn : 2 ≤ n) (hj : Irreducible J) (hr : FullRank J)
    (hne : ¬Associated J (starMirror σ J)) :
    Outside (fun a => StableAlong J a →
      (Irreducible (core (spec a J)) ↔
        IsCoprime (core (spec a J)) (core (spec a (starMirror σ J))))) := by
  let _ := laurent_pid K
  have hi := involutive_of_embeddings σ hσ
  have hj' := irreducible_starMirror σ hi hj
  have hd : ¬J ∣ starMirror σ J := fun h =>
    hne (dvd_dvd_iff_associated.mp ⟨h, hj.dvd_symm hj' h⟩)
  have hz : Outside (fun a => spec a J ≠ 0) :=
    ⟨collisionSet J, fun _ => spec_ne_zero hj.ne_zero⟩
  have hz' : Outside (fun a => spec a (starMirror σ J) ≠ 0) :=
    ⟨collisionSet _, fun _ => spec_ne_zero hj'.ne_zero⟩
  obtain ⟨M,hM⟩ := outside_flip_bound σ hσ J
  refine ((hz.and hz').and ((outside_core_nonunit hn hj hr).and
    ((outside_core_not_dvd hn hj hr hd).and
      (hM.and (outside_star_partial σ hi (by omega) J M))))).mono ?_
  rintro a ⟨⟨ha,ha'⟩,hu,hs,hb,hf⟩ hst
  constructor
  · intro hirr
    exact (hirr.isCoprime_or_dvd _).resolve_right
      fun h => hs (h.trans (isCore_core ha').dvd)
  · rw [spec_starMirror]
    intro hc
    apply irreducible_of_partial σ hi ha hu hc
    intro A B he
    exact hf hst _ (hb A B he) (by rw [he, flip_identity σ hi])

theorem nonreciprocal (hn : 2 ≤ n) (hz : CommonZeros K n)
    (hj : Irreducible J) (hr : FullRank J) (hne : ¬Associated J (starMirror σ J)) :
    Outside (fun a => StableAlong J a → Irreducible (core (spec a J))) := by
  have hi := irreducible_starMirror σ (involutive_of_embeddings σ hσ) hj
  have hJ : Outside (fun a => spec a J ≠ 0) :=
    ⟨collisionSet J, fun _ => spec_ne_zero hj.ne_zero⟩
  have hM : Outside (fun a => spec a (starMirror σ J) ≠ 0) :=
    ⟨collisionSet _, fun _ => spec_ne_zero hi.ne_zero⟩
  refine ((hJ.and hM).and ((criterion σ hσ hn hj hr hne).and
    (hz _ _ hj hi hne))).mono ?_
  rintro a ⟨⟨ha,hb⟩,hc,ht⟩ hs
  exact (hc hs).mpr (((isCore_core ha).isCoprime_iff (isCore_core hb)).mpr ht)

theorem finite_rule (hn : 2 ≤ n) (hz : CommonZeros K n)
    (hf : Irreducible F) (hr : FullRank F) (hne : ¬Associated F (starMirror σ F)) :
    FiniteRule F (modulus hr) := by
  apply finite_rule_of_inputs hf (Smith.uniform_list_second.{_,0,0} (F := F) hn hr).1
    (countComparison_second hf hr) hz
  intro U hu J hj hd
  exact nonreciprocal σ hσ hn hz hj (fullRank_factor hu hf hr hj hd)
    (nonreciprocal_factor σ (involutive_of_embeddings σ hσ) hu hf hne hj hd)

end Hermitian

variable {K : Type*} [Field K] [NumberField K] [IsCMField K]

/-- Theorem A over CM fields for plane equations distinct up to associates
from their conjugate reciprocals. -/
theorem theoremA_plane_cm_nonreciprocal {P : Laurent K 2}
    (hp : Irreducible P) (ht : NonTorsion P)
    (hne : ¬Associated P (starMirror (IsCMField.complexConj K).toRingEquiv P)) :
    Conclusion P := by
  by_cases hr : FullRank P
  · have h := Hermitian.finite_rule _ (IsCMField.complexEmbedding_complexConj K)
      le_rfl (commonZeros_plane K) hp hr hne
    exact ⟨h.forget, fun _ _ => h⟩
  · exact conclusion_plane_of_rank_drop hp ht hr

/-- The remaining stable-line statement over a CM field in dimension two
can be restricted to conjugate reciprocal equations. -/
theorem theoremA_plane_cm_iff_reciprocal :
    TheoremA K 2 ↔ ∀ P : Laurent K 2, Irreducible P → FullRank P →
      Associated P (starMirror (IsCMField.complexConj K).toRingEquiv P) →
        Outside (fun a => StableAlong P a → Irreducible (core (spec a P))) := by
  refine ⟨fun h P hp hr _ => h.line le_rfl P hp hr, ?_⟩
  intro h
  apply theoremA_plane_of_line
  intro P hp hr
  by_cases he : Associated P (starMirror (IsCMField.complexConj K).toRingEquiv P)
  · exact h P hp hr he
  · exact Hermitian.nonreciprocal _ (IsCMField.complexEmbedding_complexConj K)
      le_rfl (commonZeros_plane K) hp hr he

end Schinzel
