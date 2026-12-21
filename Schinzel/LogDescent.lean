module

public import Schinzel.ThreeLines
public import Schinzel.LogLines

@[expose] public section

/-!
# Descent to the affine span in the logarithmic range

An unused variable can be deleted without increasing the primitive radius of the
direction or shortening its shortest relation. The unimodular change of
coordinates which exposes this variable is fixed by the equation. It is
therefore absorbed by a change in the cutoff in `LogRange`.
-/

namespace Schinzel
open NumberField Matrix

variable {K : Type*} [Field K] {n : ℕ} {F Q : Laurent K n}

/-- Both assertions of Theorem A restricted to directions in the logarithmic range. -/
def LogConclusion (F : Laurent K n) : Prop :=
  LogFactorizationRule F ∧ (2 ≤ n → ∀ hr : FullRank F, LogFiniteRule F (modulus hr))

theorem FactorizationRule.logRange (h : FactorizationRule F) : LogFactorizationRule F := by
  obtain ⟨s, hs, ha⟩ := h
  exact ⟨s, hs, Outside.logRange ((eventually_generic_iff _).mpr ha)⟩

theorem LogFactorizationRule.extend (h : LogFactorizationRule F) :
    LogFactorizationRule (Schinzel.extend F) := by
  classical
  obtain ⟨s, hs, C, ha⟩ := h
  refine ⟨s.image extendMatrix, ?_, C, fun m hm a hrel hrad => ?_⟩
  · intro V hv
    obtain ⟨U, hu, rfl⟩ := Finset.mem_image.mp hv
    rw [det_extendMatrix]
    exact hs U hu
  · have htail : radius (primitivePart (Fin.tail a)) ≤ radius (primitivePart a) := by
      by_cases ha0 : a = 0
      · rw [ha0, show Fin.tail (0 : Vec (n+1)) = (0 : Vec n) from rfl, primitivePart_zero,
          primitivePart_zero]
        simp [radius]
      apply le_trans _ (show radius (Fin.tail (primitivePart a)) ≤ radius (primitivePart a) from
        Finset.sup_le fun i _ => inBox_radius (primitivePart a) i.succ)
      apply primitive_radius_bound (one_ne_zero : (1 : ℤ) ≠ 0)
        (Int.natCast_ne_zero.mpr (coordGcd_pos ha0).ne')
      rw [one_smul]
      exact congrArg Fin.tail (coordGcd_smul_primitivePart a).symm
    obtain ⟨U, hu, b, l, hi⟩ := ha m hm _ hrel.tail (htail.trans hrad)
    exact ⟨_, Finset.mem_image_of_mem _ hu, _, _, hi.extend⟩

theorem LogFactorizationRule.change {U : Mat n} (h : LogFactorizationRule Q)
    (hu : IsUnit U.det) (ha : Associated F (pull U Q)) : LogFactorizationRule F := by
  classical
  obtain ⟨s, hs, ht⟩ := h
  have inv := (isUnit_nonsing_inv_det _ hu).ne_zero
  refine ⟨s.image (fun V => U⁻¹ * V), ?_, (ht.pullback hu.ne_zero).mono ?_⟩
  · intro W hw
    obtain ⟨V, hv, rfl⟩ := Finset.mem_image.mp hw
    rw [det_mul]
    exact mul_ne_zero inv (hs _ hv)
  · rintro a ⟨V, hv, b, l, hl⟩
    exact ⟨_, Finset.mem_image_of_mem _ hv, b, l, hl.change hu ha⟩

variable [NumberField K]

/-- A full-rank theorem on a class of equations descends to all ranks if
the defining condition survives deletion of an unused Laurent variable. -/
theorem log_reduce_to_full_rank (P : ∀ r : ℕ, Laurent K r → Prop)
    (step : ∀ r : ℕ, 2 ≤ r → ∀ G : Laurent K r, Irreducible G → NonTorsion G →
      P r G → ∀ hr : FullRank G, LogFiniteRule G (modulus hr))
    (drop : ∀ r : ℕ, ∀ G : Laurent K (r+1), Irreducible G → P (r+1) G →
      ∀ U : Mat (r+1), IsUnit U.det → ∀ H : Laurent K r, Irreducible H →
        Associated G (pull U (extend H)) → P r H)
    (hf : Irreducible F) (ht : NonTorsion F) (hp : P n F) : LogConclusion F := by
  induction n with
  | zero => exact (not_irreducible_zero_dim F hf).elim
  | succ n ih =>
    refine ⟨?_, fun hn => step _ hn F hf ht hp⟩
    by_cases hn : n = 0
    · subst n
      exact (finite_rule_one hf ht).logRange
    by_cases hr : FullRank F
    · exact (step _ (by omega) F hf ht hp hr).forget
    obtain ⟨U, hu, H, ha⟩ := rank_drop hf.ne_zero hr
    obtain ⟨hi, he⟩ := descend_hypotheses hu ha hf ht
    have hj := irreducible_extend_iff.mp hi
    have h := ih hj (nonTorsion_of_extend he) (drop n F hf hp U hu H hj ha)
    exact h.1.extend.change hu ha

/-- The logarithmic range in every ambient dimension over a totally real
field for an equation distinct from its reciprocal. -/
theorem theoremA_log_nonreciprocal [IsTotallyReal K] (hf : Irreducible F) (ht : NonTorsion F)
    (hne : ¬Associated F (mirror F)) : LogConclusion F := by
  refine log_reduce_to_full_rank (fun _ G => ¬Associated G (mirror G)) ?_ ?_ hf ht hne
  · intro r hr G hg _ h hs
    exact (flipLines_real (by omega : 0 < r)).log_finite_rule hr hg hs h
  intro r G _ h U _ H _ ha he
  apply h
  refine ha.trans (Associated.trans ?_ (ha.map mirror).symm)
  rw [mirror_pull, mirror_extend]
  exact (he.map extend).map (pull U)

/-- Over a CM field, the reflection also conjugates the coefficients. -/
theorem theoremA_log_cm_nonreciprocal [IsCMField K] (hf : Irreducible F) (ht : NonTorsion F)
    (hne : ¬Associated F (starMirror (IsCMField.complexConj K).toRingEquiv F)) :
    LogConclusion F := by
  refine log_reduce_to_full_rank (fun _ G =>
    ¬Associated G (starMirror (IsCMField.complexConj K).toRingEquiv G)) ?_ ?_ hf ht hne
  · intro r hr G hg _ h hs
    exact Hermitian.log_finite_rule _ (IsCMField.complexEmbedding_complexConj K) hr hg hs h
  intro r G _ h U _ H _ ha he
  apply h
  refine ha.trans (Associated.trans ?_ (ha.map (starMirror _)).symm)
  rw [starMirror_pull, starMirror_extend]
  exact (he.map extend).map (pull U)

/-- Over any number field, simplicity and separation from the reflected
norm give both conclusions in the logarithmic range. -/
theorem theoremA_log_normDisjoint (hf : Irreducible F) (ht : NonTorsion F)
    (hd : NormDisjoint F) : LogConclusion F := by
  refine log_reduce_to_full_rank (fun _ G => NormDisjoint G) ?_ ?_ hf ht hd
  · intro r hr G hg _ h hs
    exact h.log_finite_rule hr hg hs
  intro r G hg h U hu H hi ha
  apply NormDisjoint.of_extend
  apply h.factor (isUnit_nonsing_inv_det _ hu).ne_zero hg (irreducible_extend_iff.mpr hi)
  have he := ha.map (pull U⁻¹)
  rw [← pull_mul, mul_nonsing_inv U hu, pull_one] at he
  exact he.symm.dvd

end Schinzel
