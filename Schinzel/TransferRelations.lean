module

public import Schinzel.TestLine
public import Schinzel.BoxPigeonhole
public import Mathlib.Algebra.GCDMonoid.Finset

@[expose] public section

/-!
# Short relations and the primitive norm of a test line

The rectangular matrices satisfy U = V W. First transfer the absence of
short relations from d to W d, using the bound for row relations on W.
For the second transfer it suffices that one old direction U d₀ have no
short relations up to the desired threshold. We also prove that an
integral left inverse of V preserves the gcd and controls the lower
bound on the primitive norm.

The final theorem combines these bounds with the residue-class and strip
conditions of the test-line construction in §7.5. All thresholds are
integers. They exclude relations of norm at most the threshold.
-/

namespace Schinzel
noncomputable section
open Matrix
open scoped Matrix

variable {n s r H X Y A B C : ℕ}

abbrev Rect (n r : ℕ) := Matrix (Fin n) (Fin r) ℤ

/-- The coefficients of the matrix lie in the indicated closed interval. -/
def entryBound (A : ℕ) (U : Rect n r) : Prop := ∀ i j, (U i j).natAbs ≤ A

/-- The shortest nonzero integral row relation on U has norm greater than X. -/
def NoShortRows (X : ℕ) (U : Rect n r) : Prop :=
  ∀ v : Vec n, v ≠ 0 → inBox X v → v ᵥ* U ≠ 0

variable {U : Rect n r} {V : Rect n s} {W : Rect s r} {L : Rect s n}
  {d d₀ : Vec r} {b : Vec s} {a : Vec n}

lemma entryBound.restrict (h : entryBound A U) {v : Vec n} (hv : inBox X v) :
    inBox (n*A*X) (v ᵥ* U) := by
  intro j
  rw [mul_assoc, mul_comm A X]
  exact dotProduct_bound hv (fun i => h i j)

lemma entryBound.radius_mulVec (h : entryBound A U) (d : Vec r) :
    radius (U *ᵥ d) ≤ r*A*radius d := by
  rw [mul_assoc]
  exact Finset.sup_le fun i _ => dotProduct_bound (h i) (inBox_radius d)

/-- Restrict a putative short normal along U. Nonvanishing follows
from the hypothesis on the rows, and its size fits the threshold for d. -/
theorem NoShortRows.mulVec (h : NoShortRows X U) (hu : entryBound A U)
    (hsize : n*A*X ≤ H) (hd : NoShortRelation H d) :
    NoShortRelation X (U *ᵥ d) := by
  intro v hv hb
  rw [dotProduct_mulVec]
  exact hd _ (h v hv hb) fun i => (hu.restrict hb i).trans hsize

/-- A single old direction in the image of V suffices to detect
the restrictions of short integral normals to that image. -/
theorem NoShortRelation.rows (h : NoShortRelation Y (V *ᵥ b)) :
    NoShortRows Y V := by
  intro v hv hb hz
  apply h v hv hb
  rw [dotProduct_mulVec, hz, zero_dotProduct]

/-- Transfer the lower bounds on the two shortest relations in §7.5.
The old direction is U d₀ and the new direction is U d. -/
theorem transfer_relations (hu : U = V * W) (hw : entryBound A W)
    (hv : entryBound B V) (hX : s*A*X ≤ H) (hY : n*B*Y ≤ X)
    (hW : NoShortRows X W) (hd : NoShortRelation H d)
    (ha : NoShortRelation Y (U *ᵥ d₀)) :
    NoShortRelation X (W *ᵥ d) ∧ NoShortRelation Y (U *ᵥ d) := by
  rw [hu, ← mulVec_mulVec] at ha ⊢
  have hb := hW.mulVec hw hX hd
  exact ⟨hb, ha.rows.mulVec hv hY hb⟩

lemma mulVec_congruent {e : ℕ} (U : Rect n r)
    (h : ∀ j, (d j : ZMod e) = (d₀ j : ZMod e)) :
    ∀ i, ((U *ᵥ d) i : ZMod e) = ((U *ᵥ d₀) i : ZMod e) := by
  intro i
  simp only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul, h]

/-- Positive gcd of the coordinates, with value zero on the zero vector. -/
def coordGcd (a : Vec n) : ℕ := Finset.univ.gcd fun i => (a i).natAbs

def primitivePart (a : Vec n) : Vec n := fun i => a i / (coordGcd a : ℤ)

@[simp] lemma primitivePart_zero : primitivePart (0 : Vec n) = 0 := by
  funext i
  simp [primitivePart]

lemma coordGcd_dvd (a : Vec n) (i : Fin n) : (coordGcd a : ℤ) ∣ a i :=
  Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i))

lemma coordGcd_smul_primitivePart (a : Vec n) : (coordGcd a : ℤ) • primitivePart a = a :=
  funext fun i => Int.mul_ediv_cancel_of_dvd (coordGcd_dvd a i)

lemma coordGcd_pos (ha : a ≠ 0) : 0 < coordGcd a := by
  by_contra h
  apply ha
  simpa [Nat.eq_zero_of_not_pos h] using (coordGcd_smul_primitivePart a).symm

lemma coordGcd_smul (k : ℕ) (a : Vec n) : coordGcd ((k : ℤ) • a) = k * coordGcd a := by
  simp only [coordGcd, Pi.smul_apply, smul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
  rw [Finset.gcd_mul_left]
  simp

theorem primitivePart_coprime (ha : a ≠ 0) : coordGcd (primitivePart a) = 1 := by
  have h := coordGcd_smul (coordGcd a) (primitivePart a)
  rw [coordGcd_smul_primitivePart] at h
  exact Nat.eq_of_mul_eq_mul_left (coordGcd_pos ha) (h.symm.trans (Nat.mul_one _).symm)

theorem noShortRelation_primitivePart_iff (a : Vec n) :
    NoShortRelation X (primitivePart a) ↔ NoShortRelation X a := by
  by_cases ha : a = 0
  · subst a
    simp
  have h := noShortRelation_smul_iff (N := X) (primitivePart a)
    (Int.natCast_ne_zero.mpr (coordGcd_pos ha).ne')
  rw [coordGcd_smul_primitivePart] at h
  exact h.symm

lemma coordGcd_dvd_mulVec (V : Rect n s) (b : Vec s) :
    coordGcd b ∣ coordGcd (V *ᵥ b) := by
  apply Finset.dvd_gcd
  intro i _
  apply Int.natCast_dvd.mp
  change _ ∣ ∑ j, V i j * b j
  exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (coordGcd_dvd b j) _

theorem coordGcd_mulVec (hl : L * V = 1) (b : Vec s) :
    coordGcd (V *ᵥ b) = coordGcd b := by
  refine Nat.dvd_antisymm ?_ (coordGcd_dvd_mulVec V b)
  have h := coordGcd_dvd_mulVec L (V *ᵥ b)
  rwa [mulVec_mulVec, hl, one_mulVec] at h

/-- A split integral embedding carries primitive parts to primitive parts. -/
theorem primitivePart_mulVec (hl : L * V = 1) (b : Vec s) :
    primitivePart (V *ᵥ b) = V *ᵥ primitivePart b := by
  by_cases hb : b = 0
  · subst b
    simp
  apply smul_right_injective (Vec n) (Int.natCast_ne_zero.mpr (coordGcd_pos hb).ne')
  change (coordGcd b : ℤ) • primitivePart (V *ᵥ b) = (coordGcd b : ℤ) • V *ᵥ primitivePart b
  rw [← mulVec_smul, coordGcd_smul_primitivePart, ← coordGcd_mulVec hl b,
    coordGcd_smul_primitivePart]

lemma radius_primitivePart_le (a : Vec n) : radius (primitivePart a) ≤ radius a := by
  apply Finset.sup_le
  intro i _
  exact (Int.natAbs_ediv_le_natAbs _ _).trans (inBox_radius a i)

/-- A relation supported on two coordinates bounds the shortest
relation from above by the sup norm of the direction. -/
theorem NoShortRelation.lt_radius (ha : NoShortRelation X a)
    (hn : 2 ≤ n) (hX : 0 < X) : X < radius a := by
  by_contra! hle
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := fun h => Nat.zero_ne_one (Fin.mk.inj h)
  have haj : a j ≠ 0 := by
    have h := ha (Pi.single j 1) (by simp) (by
      intro k
      by_cases hk : k = j
      · simpa [hk] using (show 1 ≤ X from hX)
      · simp [hk])
    simpa [single_dotProduct] using h
  let v : Vec n := Pi.single i (a j) - Pi.single j (a i)
  have hv : v ≠ 0 := by
    intro he
    have h := congrFun he i
    simp [v, hij] at h
    exact haj h
  have hb : inBox X v := by
    intro k
    by_cases hi : k = i
    · simpa [v, hi, hij] using (inBox_radius a j).trans hle
    by_cases hj : k = j
    · simpa [v, hj, hij.symm] using (inBox_radius a i).trans hle
    simp [v, hi, hj]
  apply ha v hv hb
  simp only [v, sub_dotProduct, single_dotProduct, mul_comm (a j), sub_self]

theorem NoShortRelation.lt_radius_primitivePart (ha : NoShortRelation X a)
    (hn : 2 ≤ n) (hX : 0 < X) : X < radius (primitivePart a) :=
  ((noShortRelation_primitivePart_iff a).mpr ha).lt_radius hn hX

/-- The fixed integral left inverse controls the loss in passing from
the lower bound on the shortest relation on Wd to a lower bound on the
primitive norm of VWd. -/
theorem primitivePart_lower (hl : L * V = 1) (hL : entryBound C L)
    (hs : 2 ≤ s) (hX : 0 < X) (hb : NoShortRelation X b) :
    X < n*C*radius (primitivePart (V *ᵥ b)) := by
  have h := hL.radius_mulVec (primitivePart (V *ᵥ b))
  rw [primitivePart_mulVec hl, mulVec_mulVec, hl, one_mulVec] at h
  rw [primitivePart_mulVec hl]
  exact (hb.lt_radius_primitivePart hs hX).trans_le h

/-- Lift a relation on W through the integer left inverse. The lifted
normal restricts on V to the original relation. This is useful when
the short relations on U are known to vanish on V. -/
lemma noShortRows_of_lift (hu : U = V * W) (hl : L * V = 1) (hL : entryBound C L)
    (hX : s*C*X ≤ H)
    (h : ∀ v : Vec n, inBox H v → v ᵥ* U = 0 → v ᵥ* V = 0) : NoShortRows X W := by
  intro v hv hb he
  have hleft : (v ᵥ* L) ᵥ* V = v := by rw [vecMul_vecMul, hl, vecMul_one]
  apply hv
  rw [← hleft]
  apply h _ (fun i => (hL.restrict hb i).trans hX)
  rw [hu, ← vecMul_vecMul, hleft, he]

/-- The line constructed in the prescribed residue class has the two
transferred genericity bounds, as well as upper and lower estimates
for the norm of the primitive part of U d. The strip bound is retained
for applying the degree estimate to each nonunit factor. -/
theorem exists_transferred_test_line {e : ℕ} (hr : 0 < r) (he : 0 < e) (hA : 0 < A)
    (hsize : r * (3 * e) ^ r ≤ A) (hcost : 4 * e * 2 ^ r ≤ A)
    (hu : U = V * W) (hl : L * V = 1) (hU : entryBound A U) (hw : entryBound A W)
    (hv : entryBound B V) (hL : entryBound C L) (hs : 2 ≤ s)
    (hX : 0 < X) (hWX : s*A*X ≤ A ^ (4*r)) (hVY : n*B*Y ≤ X)
    (hW : NoShortRows X W) (ha : NoShortRelation Y (U *ᵥ d₀)) :
    let H := A ^ (4*r)
    ∃ d : Vec r,
      (∀ i, (d i : ZMod e) = (d₀ i : ZMod e)) ∧
      (∀ i, ((W *ᵥ d) i : ZMod e) = ((W *ᵥ d₀) i : ZMod e)) ∧
      inBox (H ^ (r+1)) d ∧ NoShortRelation H d ∧
      (∀ v : Vec r, v ≠ 0 → inBox A v → H ^ r * A ^ (2*r) < (v ⬝ᵥ d).natAbs) ∧
      NoShortRelation X (W *ᵥ d) ∧ NoShortRelation Y (U *ᵥ d) ∧
      X < n*C*radius (primitivePart (U *ᵥ d)) ∧
      radius (primitivePart (U *ᵥ d)) ≤ r*A*H^(r+1) := by
  obtain ⟨d, heq, hz, hd, hsep⟩ := exists_test_line_scaled hr he hA hsize hcost d₀
  obtain ⟨hb, ha'⟩ := transfer_relations hu hw hv hWX hVY hW hd ha
  refine ⟨d, heq, mulVec_congruent W heq, hz, hd, hsep, hb, ha', ?_, ?_⟩
  · rw [hu, ← mulVec_mulVec]
    exact primitivePart_lower hl hL hs hX hb
  · exact (radius_primitivePart_le _).trans ((hU.radius_mulVec d).trans
      (Nat.mul_le_mul_left _ (Finset.sup_le fun i _ => hz i)))

end
end Schinzel
