module

public import Schinzel.LogRange
public import Schinzel.TransferRelations

@[expose] public section

/-!
# Transport of the logarithmic range

The range is closed under finite intersections and under fixed
nonsingular changes of direction. In passing from a direction to its
preimage under U we apply the adjugate, then divide by the determinant.
Doubling the parameter m absorbs the fixed factor in the radius bound
at the cost of a factor eight in the relation threshold.
-/

namespace Schinzel
open Matrix
open scoped Matrix

variable {n : ℕ} {p q : Vec n → Prop}

theorem LogRange.mono (h : LogRange p) (hp : ∀ a, p a → q a) : LogRange q := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun m hm a ha hr => hp a (hC m hm a ha hr)⟩

theorem LogRange.and (h : LogRange p) (h' : LogRange q) :
    LogRange (fun a => p a ∧ q a) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨D, hD⟩ := h'
  refine ⟨max C D, ?_⟩
  intro m hm a ha hr
  have hle (k : ℕ) (hk : k ≤ max C D) : NoShortRelation (k * m^3) a :=
    fun v hv h => ha v hv fun i => (h i).trans (Nat.mul_le_mul_right _ hk)
  exact ⟨hC m ((le_max_left _ _).trans hm) a (hle C (le_max_left _ _)) hr,
    hD m ((le_max_right _ _).trans hm) a (hle D (le_max_right _ _)) hr⟩

theorem LogRange.all {ι : Type*} {s : Finset ι} {P : ι → Vec n → Prop}
    (h : ∀ i ∈ s, LogRange (P i)) : LogRange (fun a => ∀ i ∈ s, P i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s _ ih =>
    exact ((h i (Finset.mem_insert_self ..)).and
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).mono (by simp)

theorem LogRange.list {ι : Type*} {l : List ι} {P : ι → Vec n → Prop}
    (h : ∀ i ∈ l, LogRange (P i)) : LogRange (fun a => ∀ i ∈ l, P i a) := by
  classical
  simpa using LogRange.all (P := P) (s := l.toFinset) (by simpa using h)

/-- Every fixed finite set of exceptional hyperplanes is avoided in
the logarithmic range. -/
theorem Outside.logRange {P : Vec n → Prop} (h : Outside P) : LogRange P := by
  obtain ⟨C, hC⟩ := (eventually_generic_iff P).mp h
  refine ⟨C + 1, ?_⟩
  intro m hm a ha _
  have hle : C ≤ (C + 1) * m^3 :=
    (Nat.le_succ C).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega : 0 < m)))
  exact hC a (fun v hv hv' => ha v hv fun i => (hv' i).trans hle)

/-- A fixed map with independent rows preserves the range even after
division by a nonzero integer whenever that division is integral. -/
private theorem log_range_matrix {W : Mat n} (h : LogRange p)
    (hw : ∀ v : Vec n, v ≠ 0 → v ᵥ* W ≠ 0) :
    LogRange (fun a => ∀ (k : ℤ), k ≠ 0 → ∀ b : Vec n, k • b = W *ᵥ a → p b) := by
  obtain ⟨c, hc⟩ := h
  let A := Finset.univ.sup fun i => radius (W.row i)
  have hA : entryBound A W := fun i j =>
    (inBox_radius (W.row i) j).trans
      (Finset.le_sup (f := fun i => radius (W.row i)) (Finset.mem_univ i))
  let C := c + n*A + n*A*c*2^3 + 1
  refine ⟨C, ?_⟩
  intro m hm a ha hr k hk b hb
  have hm0 : 0 < m := by unfold C at hm; omega
  apply hc (2*m) (by unfold C at hm; omega) b
  · have hrows : NoShortRows (c * (2*m)^3) W := fun v hv _ => hw v hv
    have hsize : n * A * (c * (2*m)^3) ≤ C * m^3 := by
      calc
        _ = n*A*c*2^3 * m^3 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by unfold C; omega)
    rw [← noShortRelation_smul_iff b hk, hb]
    exact hrows.mulVec hA hsize ha
  · have hdiv : radius b ≤ radius (W *ᵥ a) := by
      rw [← hb]
      apply Finset.sup_le
      intro i _
      have h := inBox_radius (k • b) i
      rw [Pi.smul_apply, smul_eq_mul, Int.natAbs_mul] at h
      exact (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hk)).trans h
    calc
      radius b ≤ radius (W *ᵥ a) := hdiv
      _ ≤ n * A * radius a := hA.radius_mulVec a
      _ ≤ m * m^m := Nat.mul_le_mul (by unfold C at hm; omega) hr
      _ = m^(m+1) := (pow_succ' _ _).symm
      _ ≤ m^(2*m) := pow_le_pow_right₀ hm0 (by omega)
      _ ≤ (2*m)^(2*m) := Nat.pow_le_pow_left (by omega) _

theorem LogRange.pullback {U : Mat n} (h : LogRange p) (hu : U.det ≠ 0) :
    LogRange (fun b => p (U *ᵥ b)) := by
  have hw (v : Vec n) (hv : v ≠ 0) : v ᵥ* U ≠ 0 :=
    fun he => hv (exponent_injective hu (he.trans (zero_vecMul U).symm))
  exact (log_range_matrix h hw).mono fun _ h' => h' 1 one_ne_zero _ (one_smul ℤ _)

/-- Passing from a direction to its preimage under a nonsingular
integral matrix preserves the logarithmic range. -/
theorem LogRange.descend {U : Mat n} (hU : U.det ≠ 0) (h : LogRange p) :
    LogRange (fun a => ∀ b, U.mulVec b = a → p b) := by
  have hw (v : Vec n) (hv : v ≠ 0) : v ᵥ* U.adjugate ≠ 0 := by
    intro he
    have h' := congrArg (fun w : Vec n => w ᵥ* U) he
    change (v ᵥ* U.adjugate) ᵥ* U = 0 ᵥ* U at h'
    rw [vecMul_vecMul, adjugate_mul, vecMul_smul, vecMul_one, zero_vecMul] at h'
    exact smul_ne_zero hU hv h'
  apply (log_range_matrix h hw).mono
  rintro _ ha b rfl
  apply ha _ hU b
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]

theorem LogRange.transfer {U : Mat n} (hU : U.det ≠ 0) (h : LogRange p) :
    LogRange (fun a => ∀ b, U.mulVec b = a → p b) :=
  LogRange.descend hU h

end Schinzel
