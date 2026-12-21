module

public import Schinzel.BoxDimension
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Short intervals of specialized exponents

The exponents in a box project to an interval of length at most
`2 n B M`, where `M` is the sup norm of the direction. Partitioning
according to the integer part of the rescaled projection gives a large
subfamily with pairwise differences strictly smaller than `M / D` for
positive `D`. The integer formulation avoids rounding the latter length.
-/

namespace Schinzel

/-- Sup norm of an integral vector. -/
def radius {n : ℕ} (a : Vec n) : ℕ :=
  Finset.univ.sup fun i ↦ (a i).natAbs

variable {n B D N : ℕ} {a : Vec n}

theorem inBox_radius (a : Vec n) : inBox (radius a) a :=
  fun i ↦ Finset.le_sup (f := fun j ↦ (a j).natAbs) (Finset.mem_univ i)

theorem radius_pos (hn : 0 < n) (hN : 1 ≤ N) (ha : NoShortRelation N a) :
    0 < radius a := by
  by_contra h
  have hz : a = 0 := by
    funext i
    have := inBox_radius a i
    change a i = 0
    omega
  have ho : (fun _ : Fin n ↦ (1 : ℤ)) ≠ 0 := by
    intro he
    exact one_ne_zero (congrFun he ⟨0, hn⟩)
  apply ha _ ho (fun _ ↦ hN)
  simp [hz]

theorem abs_dotProduct_le_of_inBox {v : Vec n} (hv : inBox B v) (a : Vec n) :
    |dotProduct v a| ≤ (n : ℤ) * B * radius a := by
  calc
    _ ≤ ∑ i, |v i * a i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, (B : ℤ) * radius a := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← Int.natCast_natAbs, Int.natAbs_mul]
      exact_mod_cast Nat.mul_le_mul (hv i) (inBox_radius a i)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

private theorem abs_sub_lt_of_ediv_eq {x y m : ℤ} (hm : 0 < m) (h : x / m = y / m) :
    |x - y| < m := by
  have hx := (Int.ediv_le_iff_le_mul hm).mp h.le
  have hy := (Int.ediv_le_iff_le_mul hm).mp h.ge
  have lx := Int.ediv_mul_le x hm.ne'
  have ly := Int.ediv_mul_le y hm.ne'
  rw [abs_lt]
  omega

/-- Among the lattice points of the box one can choose at least a fraction
`1 / (2 n B D + 1)` whose projections all lie in one short interval. -/
theorem box_pigeonhole (ha : 0 < radius a) :
    ∃ s : Finset (Vec n), (∀ v ∈ s, inBox B v) ∧
      (2 * B + 1)^n ≤ (2 * n * B * D + 1) * s.card ∧
      ∀ v ∈ s, ∀ w ∈ s, D * (dotProduct v a - dotProduct w a).natAbs < radius a := by
  let M : ℤ := radius a
  have hm : 0 < M := by unfold M; exact_mod_cast ha
  let t (v : Vec n) := (D : ℤ) * (dotProduct v a + (n : ℤ) * B * M)
  let bucket (v : Vec n) := (t v / M).toNat
  let indices := Finset.range (2 * n * B * D + 1)
  have hpos : ∀ v ∈ shortNormals n B, 0 ≤ t v / M := by
    intro v hv
    have hl := (abs_le.mp (abs_dotProduct_le_of_inBox (mem_shortNormals.mp hv) a)).1
    refine Int.ediv_nonneg (mul_nonneg (Int.natCast_nonneg D) ?_) hm.le
    change -((n : ℤ) * B * M) ≤ dotProduct v a at hl
    omega
  have hmaps : Set.MapsTo bucket ↑(shortNormals n B) ↑indices := by
    intro v hv
    have hu := (abs_le.mp (abs_dotProduct_le_of_inBox (mem_shortNormals.mp hv) a)).2
    refine Finset.mem_range.mpr ((Int.toNat_lt (hpos v hv)).mpr ?_)
    push_cast
    apply (Int.ediv_lt_iff_lt_mul hm).mpr
    calc
      t v ≤ (D : ℤ) * ((n : ℤ) * B * M + (n : ℤ) * B * M) :=
        mul_le_mul_of_nonneg_left (add_le_add_left hu _) (Int.natCast_nonneg D)
      _ = 2 * (n : ℤ) * B * D * M := by ring
      _ < _ := by rw [add_mul, one_mul]; omega
  let fiber (k : ℕ) := (shortNormals n B).filter fun v ↦ bucket v = k
  have hne : indices.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  obtain ⟨k, _, hmax⟩ := Finset.exists_max_image indices (fun i ↦ (fiber i).card) hne
  refine ⟨fiber k, fun _ hv ↦ mem_shortNormals.mp (Finset.mem_filter.mp hv).1, ?_, ?_⟩
  · calc
      _ = (shortNormals n B).card := (card_shortNormals n B).symm
      _ = ∑ i ∈ indices, (fiber i).card := Finset.card_eq_sum_card_fiberwise hmaps
      _ ≤ indices.card • (fiber k).card := Finset.sum_le_card_nsmul _ _ _ hmax
      _ = _ := by simp [indices]
  · intro v hv w hw
    obtain ⟨hv', hk⟩ := Finset.mem_filter.mp hv
    obtain ⟨hw', hk'⟩ := Finset.mem_filter.mp hw
    have he : t v / M = t w / M := by
      rw [← Int.toNat_of_nonneg (hpos v hv'), ← Int.toNat_of_nonneg (hpos w hw')]
      exact congrArg Nat.cast (hk.trans hk'.symm)
    have hlt := abs_sub_lt_of_ediv_eq hm he
    have ht : t v - t w = (D : ℤ) * (dotProduct v a - dotProduct w a) := by
      unfold t
      ring
    rw [ht, ← Int.natCast_natAbs, Int.natAbs_mul, Int.natAbs_natCast] at hlt
    unfold M at hlt
    exact_mod_cast hlt

end Schinzel
