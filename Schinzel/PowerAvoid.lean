module

public import Schinzel.Isogeny

@[expose] public section

/-!
# Full-rank hypersurfaces and positive power maps

The concentration theorem gives a fixed integer multiplying every
support difference on a power cover. Applying this to a putative
invariant hypersurface on iterated covers leads to a contradiction.
-/

namespace Schinzel
noncomputable section
variable {K : Type*} [Field K] {n : ℕ}

/-- Divisibility by a power pullback persists under iteration. -/
theorem dvd_iterated_power_pull {J : Laurent K n} {m : ℕ}
    (hd : J ∣ pull ((m : ℤ) • (1 : Mat n)) J) (k : ℕ) :
    J ∣ pull (((m^k : ℕ) : ℤ) • (1 : Mat n)) J := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := hd.trans (map_dvd (pull ((m : ℤ) • (1 : Mat n))) ih)
    rw [← pull_mul, Matrix.smul_mul, one_mul, smul_smul, ← Nat.cast_mul] at h
    rw [pow_succ]
    exact h

/-- An irreducible full-rank hypersurface of dimension at least one cannot
be preserved by a nontrivial positive power map. Otherwise every power of m
would divide the same nonzero scaled coordinate difference in its support. -/
theorem not_dvd_power_pull {J : Laurent K n} [CharZero K] (hn : 2 ≤ n)
    (hf : Irreducible J) (hr : FullRank J) {m : ℕ} (hm : 1 < m) :
    ¬ J ∣ pull ((m : ℤ) • (1 : Mat n)) J := by
  intro hd
  have he : 0 < modulus hr := (Smith.uniform_list_second.{_,0,0} (F := J) hn hr).1
  let i : Fin n := ⟨0, by omega⟩
  let x := Pi.evalAddMonoidHom (fun _ : Fin n => ℤ) i
  have hx : x ≠ 0 := by
    intro h
    have h' := DFunLike.congr_fun h (Pi.single i 1)
    simp [x] at h'
  obtain ⟨v, hv, w, hw, hne⟩ := hr x hx
  let d : ℤ := (modulus hr : ℤ) * (v i - w i)
  have hpos : 0 < d.natAbs := Int.natAbs_pos.mpr
    (mul_ne_zero (Int.natCast_ne_zero.mpr he.ne') (sub_ne_zero.mpr hne))
  have hdiv (k : ℕ) : m^k ∣ d.natAbs := by
    have hg := (geometric_dvd_geometric_iff _ _).mpr (dvd_iterated_power_pull hd k)
    rw [geometric_pull] at hg
    have hc := geometric_concentration hf hr (pow_ne_zero k (by omega : m ≠ 0)) (geometric J) hg
    simp only [Concentrated, support_geometric] at hc
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr (hc v hv w hw i)
  exact (Nat.lt_pow_self hm).not_ge (Nat.le_of_dvd hpos (hdiv d.natAbs))

end
end Schinzel
