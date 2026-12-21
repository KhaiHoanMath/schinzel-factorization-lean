module

public import Schinzel.BoxDimension

@[expose] public section

/-!
# Counting excluded strips in a congruence class (§7.5)

We put a grid with step `e` inside the prescribed box. For each nonzero
normal, fixing all coordinates but one leaves at most `⌊2L/e⌋ + 1`
points in a closed strip of half-width `L`. This gives a finite bound
with the modulus in the denominator of the strip term. At `L = 0`
the same count applies to the excluded hyperplanes.
-/

namespace Schinzel
open scoped Matrix

variable {n m e H R L Z : ℕ}

namespace TestGrid

/-- The grid based at `c` with step `e` in each coordinate. -/
def point (e : ℕ) (c : Vec n) (x : Fin n → Fin m) : Vec n :=
  c + (e : ℤ) • (fun i ↦ ((x i).val : ℤ))

/-- Parameters for grid points in a strip. -/
def strip (m e L : ℕ) (c v : Vec n) : Finset (Fin n → Fin m) :=
  Finset.univ.filter fun x ↦ (v ⬝ᵥ point e c x).natAbs ≤ L

/-- If all but one coordinate and the projection are known, then so is
the remaining coordinate, provided its coefficient is nonzero. -/
private theorem recover {v : Vec n} {i : Fin n} (hi : v i ≠ 0)
    {x y : Fin n → Fin m} (h : ∀ j, j ≠ i → x j = y j)
    (he : v ⬝ᵥ (fun j ↦ ((x j).val : ℤ)) = v ⬝ᵥ (fun j ↦ ((y j).val : ℤ))) :
    x = y := by
  have hz := sub_eq_zero.mpr he
  rw [← dotProduct_sub, dotProduct, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at hz
  · funext j
    by_cases hj : j = i
    · subst j
      exact Fin.ext (Int.ofNat_injective (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hi)))
    · exact h j hj
  · intro j _ hj
    simp [h j hj]

/-- A strip occupies at most `(⌊2L/e⌋ + 1)/m` of the grid when `m > 0`.
We count with a spare coordinate to avoid any division by the grid size. -/
theorem strip_count (he : 0 < e) (c : Vec n) {v : Vec n} (hv : v ≠ 0) :
    (strip m e L c v).card * m ≤ m ^ n * (2 * L / e + 1) := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
  have he' : 0 < (e : ℤ) := by exact_mod_cast he
  let s := strip m e L c v
  let q (x : s) : ℤ := (v ⬝ᵥ point e c x.val + L) / (e : ℤ)
  have bounds (x : s) : 0 ≤ q x ∧ q x ≤ ((2 * L / e : ℕ) : ℤ) := by
    have hx : (v ⬝ᵥ point e c x.val).natAbs ≤ L := (Finset.mem_filter.mp x.property).2
    unfold q
    rw [Int.natCast_ediv]
    exact ⟨Int.ediv_nonneg (by omega) he'.le, Int.ediv_le_ediv he' (by omega)⟩
  have eqn (x : s) : q x = (v ⬝ᵥ c + L) / (e : ℤ) +
      v ⬝ᵥ (fun j ↦ ((x.val j).val : ℤ)) := by
    unfold q point
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, add_right_comm,
      Int.add_mul_ediv_left _ _ he'.ne']
  let tag (x : s) : Fin (2 * L / e + 1) :=
    ⟨(q x).toNat, Nat.lt_succ_of_le (Int.toNat_le.mpr (bounds x).2)⟩
  let encode (p : s × Fin m) : (Fin n → Fin m) × Fin (2 * L / e + 1) :=
    (Function.update p.1.val i p.2, tag p.1)
  have inj : Function.Injective encode := by
    rintro ⟨x, a⟩ ⟨y, b⟩ h
    have hxy : Function.update x.val i a = Function.update y.val i b := congrArg Prod.fst h
    have ht : tag x = tag y := congrArg Prod.snd h
    apply Prod.ext
    · apply Subtype.ext
      apply recover hi
      · intro j hj
        simpa only [Function.update_of_ne hj] using congrFun hxy j
      · have hq : q x = q y := by
          rw [← Int.toNat_of_nonneg (bounds x).1, ← Int.toNat_of_nonneg (bounds y).1]
          exact congrArg Nat.cast (congrArg Fin.val ht)
        rw [eqn, eqn] at hq
        exact add_left_cancel hq
    · simpa only [Function.update_self] using congrFun hxy i
  simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Fintype.card_fun] using
    Fintype.card_le_of_injective encode inj

/-- Simultaneous exclusions for all nonzero normals in a box. -/
def excluded (m e R L : ℕ) (c : Vec n) : Finset (Fin n → Fin m) :=
  ((shortNormals n R).erase 0).biUnion (strip m e L c)

theorem excluded_count (he : 0 < e) (c : Vec n) :
    (excluded m e R L c).card * m ≤ m ^ n * (((2 * R + 1) ^ n - 1) * (2 * L / e + 1)) := by
  let S := (shortNormals n R).erase 0
  have hc : S.card = (2 * R + 1) ^ n - 1 := by
    rw [Finset.card_erase_of_mem, card_shortNormals]
    exact mem_shortNormals.mpr (by simp)
  calc
    _ ≤ (∑ v ∈ S, (strip m e L c v).card) * m :=
        Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ S, m ^ n * (2 * L / e + 1) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun _ hv ↦ strip_count he c (Finset.mem_erase.mp hv).1
    _ = _ := by rw [Finset.sum_const, hc, nsmul_eq_mul, Nat.cast_id]; ring

theorem outside {x : Fin n → Fin m} {c : Vec n} (hx : x ∉ excluded m e R L c)
    {v : Vec n} (hv : v ≠ 0) (hr : inBox R v) : L < (v ⬝ᵥ point e c x).natAbs := by
  by_contra! h
  exact hx (Finset.mem_biUnion.mpr ⟨v, Finset.mem_erase.mpr ⟨hv, mem_shortNormals.mpr hr⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)

end TestGrid

/-- Number of grid layers charged to the forbidden hyperplanes and strips.
The zero normal is omitted in both counts. -/
def stripBudget (n e H R L : ℕ) : ℕ :=
  ((2 * H + 1) ^ n - 1) + ((2 * R + 1) ^ n - 1) * (2 * L / e + 1)

/-- Finite version of the strip argument of §7.5. The condition ensures
that the desired residue class contains a grid with more layers than
the union bound charges to all exclusions. -/
theorem exists_strip_test_sharp (he : 0 < e)
    (hsize : e * (stripBudget n e H R L + 1) ≤ 2 * Z + 1) (a : Vec n) :
    ∃ d : Vec n, (∀ i, (d i : ZMod e) = (a i : ZMod e)) ∧
      (∀ i, (d i).natAbs ≤ Z) ∧ NoShortRelation H d ∧
      ∀ v : Vec n, v ≠ 0 → (∀ i, (v i).natAbs ≤ R) → L < (v ⬝ᵥ d).natAbs := by
  let _ : NeZero e := ⟨he.ne'⟩
  let m := stripBudget n e H R L + 1
  let r (i : Fin n) := (a i + (Z : ℤ) : ℤ)
  let c : Vec n := fun i ↦ (((r i : ZMod e).val : ℤ) - Z)
  let A := TestGrid.excluded m e H 0 c
  let B := TestGrid.excluded m e R L c
  have hA : A.card * m ≤ m ^ n * ((2 * H + 1) ^ n - 1) := by
    simpa only [Nat.mul_zero, Nat.zero_div, Nat.zero_add, Nat.mul_one] using
      TestGrid.excluded_count (m := m) (R := H) (L := 0) he c
  have hB := TestGrid.excluded_count (m := m) (R := R) (L := L) he c
  have hlt : (A ∪ B).card < (Finset.univ : Finset (Fin n → Fin m)).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    apply Nat.lt_of_mul_lt_mul_right (a := m)
    calc
      _ ≤ (A.card + B.card) * m := Nat.mul_le_mul_right _ (Finset.card_union_le _ _)
      _ ≤ m ^ n * stripBudget n e H R L := by
        rw [Nat.add_mul, stripBudget, Nat.mul_add (m ^ n)]
        exact Nat.add_le_add hA hB
      _ < _ := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (Nat.pow_pos (Nat.succ_pos _))
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨TestGrid.point e c x, ?_, ?_, ?_, ?_⟩
  · intro i
    simp [TestGrid.point, c, r]
  · intro i
    have hri := (r i : ZMod e).val_lt
    have hxi : e * ((x i).val + 1) ≤ 2 * Z + 1 :=
      (Nat.mul_le_mul_left e (x i).isLt).trans hsize
    rw [Nat.mul_add, Nat.mul_one] at hxi
    change (((r i : ZMod e).val : ℤ) - Z + (e : ℤ) * (x i).val).natAbs ≤ Z
    rw [← Int.natCast_mul]
    omega
  · intro v hv hr
    exact Int.natAbs_pos.mp (TestGrid.outside (fun h ↦ hx (Finset.mem_union_left _ h)) hv hr)
  · intro v hv hr
    exact TestGrid.outside (fun h ↦ hx (Finset.mem_union_right _ h)) hv hr

/-- A simpler sufficient condition, with no integer divisions. -/
theorem exists_strip_test (he : 0 < e)
    (hsize : ((2 * H + 1) ^ n + (2 * R + 1) ^ n * (2 * L + 1)) * e + e ≤ Z)
    (a : Vec n) :
    ∃ d : Vec n, (∀ i, (d i : ZMod e) = (a i : ZMod e)) ∧
      (∀ i, (d i).natAbs ≤ Z) ∧ NoShortRelation H d ∧
      ∀ v : Vec n, v ≠ 0 → (∀ i, (v i).natAbs ≤ R) → L < (v ⬝ᵥ d).natAbs := by
  apply exists_strip_test_sharp he _ a
  have hb : stripBudget n e H R L ≤ (2 * H + 1) ^ n + (2 * R + 1) ^ n * (2 * L + 1) :=
    Nat.add_le_add (Nat.sub_le ..) (Nat.mul_le_mul (Nat.sub_le ..)
      (Nat.add_le_add_right (Nat.div_le_self ..) 1))
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm e]
  exact ((Nat.add_le_add_right (Nat.mul_le_mul_right e hb) e).trans hsize).trans (by omega)

private theorem strip_budget_bound (n e : ℕ) (hH : 0 < H) (hR : 0 < R) (L : ℕ) :
    e * (stripBudget n e H R L + 1) ≤
      (e * 3 ^ n) * H ^ n + (3 ^ n * R ^ n) * (2 * L + e) := by
  have h₁ : (2 * H + 1) ^ n ≤ 3 ^ n * H ^ n := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  have h₂ : (2 * R + 1) ^ n - 1 ≤ 3 ^ n * R ^ n := by
    rw [← mul_pow]
    exact (Nat.sub_le ..).trans (Nat.pow_le_pow_left (by omega) _)
  have h₃ : e * (2 * L / e + 1) ≤ 2 * L + e := by
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have hp : 1 ≤ (2 * H + 1) ^ n := Nat.pow_pos (by omega)
  rw [stripBudget, Nat.add_right_comm, Nat.sub_add_cancel hp, Nat.mul_add,
    Nat.mul_assoc e (3 ^ n), Nat.mul_left_comm e]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h₁) (Nat.mul_le_mul h₂ h₃)

/-- At the manuscript's scales the count works whenever `3^n e ≤ H`.
Thus even a modulus growing up to a fixed fraction of `H` is allowed.
The threshold `H^n R^(2n)` is `Z / √H`, since `H = R^(4n)`. -/
theorem exists_strip_test_scaled (hn : 0 < n) (he : 0 < e) (hR : 9 ≤ R)
    (hsize : e * 3 ^ n ≤ R ^ (4 * n)) (a : Vec n) :
    let H := R ^ (4 * n)
    ∃ d : Vec n, (∀ i, (d i : ZMod e) = (a i : ZMod e)) ∧
      (∀ i, (d i).natAbs ≤ H ^ (n + 1)) ∧ NoShortRelation H d ∧
      ∀ v : Vec n, v ≠ 0 → (∀ i, (v i).natAbs ≤ R) →
        H ^ n * R ^ (2 * n) < (v ⬝ᵥ d).natAbs := by
  let H := R ^ (4 * n)
  let L := H ^ n * R ^ (2 * n)
  have hH : 0 < H := Nat.pow_pos (by omega)
  have hel : e ≤ L := calc
    e ≤ e * 3 ^ n := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
    _ ≤ H := hsize
    _ ≤ H ^ n := Nat.le_self_pow hn.ne' _
    _ ≤ L := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have hsmall : 3 ^ n * 3 ≤ R ^ n := by
    calc
      _ ≤ 3 ^ n * 3 ^ n := Nat.mul_le_mul_left _ (Nat.le_self_pow hn.ne' _)
      _ = 9 ^ n := by rw [← mul_pow]; rfl
      _ ≤ _ := Nat.pow_le_pow_left hR _
  have hstrips : (3 ^ n * R ^ n) * (2 * L + e) ≤ H ^ (n + 1) := by
    calc
      _ ≤ (3 ^ n * R ^ n) * (3 * L) := Nat.mul_le_mul_left _ (by omega)
      _ = (3 ^ n * 3) * (R ^ n * L) := by ring
      _ ≤ R ^ n * (R ^ n * L) := Nat.mul_le_mul_right _ hsmall
      _ = H ^ (n + 1) := by
        unfold L
        rw [← mul_assoc, ← pow_add, pow_succ, mul_comm (R ^ (n + n)), mul_assoc,
          ← pow_add, show 2 * n + (n + n) = 4 * n by omega]
  have hplanes : (e * 3 ^ n) * H ^ n ≤ H ^ (n + 1) := by
    rw [pow_succ', Nat.mul_le_mul_right_iff (Nat.pow_pos hH)]
    exact hsize
  apply exists_strip_test_sharp he _ a
  exact (strip_budget_bound n e hH (show 0 < R by omega) L).trans
    ((Nat.add_le_add hplanes hstrips).trans (by rw [two_mul]; exact Nat.le_succ _))

open Matrix

variable {A N M : ℕ}

/-- The first transfer in §7.5. A bounded row relation on `W d` would
give a bounded nonzero relation on the test direction `d`. -/
theorem noShortRelation_mulVec {W : Matrix (Fin m) (Fin n) ℤ} {d : Vec n}
    (hW : ∀ u : Vec m, u ≠ 0 → inBox N u → u ᵥ* W ≠ 0)
    (hA : ∀ i j, (W i j).natAbs ≤ A) (hsize : m * (N * A) ≤ H)
    (hd : NoShortRelation H d) : NoShortRelation N (W *ᵥ d) := by
  intro u hu hb
  rw [dotProduct_mulVec]
  apply hd _ (hW u hu hb)
  intro j
  rw [vecMul_apply]
  exact (dotProduct_bound hb (fun i ↦ hA i j)).trans hsize

/-- Transfer to the original ambient space. The old direction rules out
short rows in the left kernel of `V`, so that the new direction can be
tested in the smaller space. -/
theorem NoShortRelation.transfer_mulVec {V : Matrix (Fin m) (Fin n) ℤ} {b b' : Vec n}
    (ha : NoShortRelation N (V *ᵥ b)) (hb : NoShortRelation H b')
    (hA : ∀ i j, (V i j).natAbs ≤ A) (hsize : m * (M * A) ≤ H) :
    NoShortRelation (min N M) (V *ᵥ b') := by
  refine noShortRelation_mulVec ?_ hA
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.min_le_right N M))).trans hsize) hb
  intro u hu hrow hz
  apply ha u hu (fun i ↦ (hrow i).trans (Nat.min_le_left ..))
  rw [dotProduct_mulVec, hz, zero_dotProduct]

/-- In dimension at least two, every pair of distinct coordinates of a
direction without short relations contains an entry larger than the
threshold. The same conclusion holds after removing any common factor. -/
theorem NoShortRelation.pair_large {b : Vec n} (hb : NoShortRelation N b)
    (hN : 1 ≤ N) (i j : Fin n) (hij : i ≠ j) :
    N < (b i).natAbs ∨ N < (b j).natAbs := by
  by_contra! h
  have hbi : b i ≠ 0 := by
    have hne : (Pi.single i 1 : Vec n) ≠ 0 := by
      intro h0
      have := congrFun h0 i
      simp at this
    have hi : inBox N (Pi.single i 1 : Vec n) := by
      intro k
      by_cases hk : k = i
      · simpa [hk] using hN
      · simp [Pi.single_eq_of_ne hk]
    simpa only [single_dotProduct, one_mul] using hb _ hne hi
  let v : Vec n := Pi.single j (b i) - Pi.single i (b j)
  have hv : v ≠ 0 := by
    intro h0
    exact hbi (by simpa [v, Pi.single_eq_of_ne hij.symm] using congrFun h0 j)
  apply hb v hv
  · intro k
    by_cases hk : k = i
    · subst k
      simpa [v, Pi.single_eq_of_ne hij] using h.2
    · by_cases hk' : k = j
      · subst k
        simpa [v, Pi.single_eq_of_ne hij.symm] using h.1
      · simp [v, Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hk']
  · unfold v
    rw [sub_dotProduct, single_dotProduct, single_dotProduct, mul_comm, sub_self]

end Schinzel
