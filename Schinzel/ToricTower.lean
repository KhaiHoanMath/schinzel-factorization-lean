module

public import Schinzel.ToricDimension
public import Schinzel.ToricRestriction

@[expose] public section

/-!
# Induction over rational function fields

Start with a field K. Peeling off one free coordinate replaces K by
the fraction field of its Laurent ring in that coordinate. Thus the
only geometric information needed in rank n concerns surfaces over
K and over the next n − 2 rational function fields.
-/

namespace Schinzel.Toric
open Polynomial

universe u

/-- The first `k` ground fields obtained by freeing one variable at a time. -/
def SurfaceTower (K : Type u) [Field K] : ℕ → Prop
  | 0 => True
  | k + 1 => SurfaceContact K ∧ SurfaceTower (FractionRing (Laurent K 1)) k

variable {K : Type u} [Field K] [CharZero K] {s n : ℕ}

theorem SurfaceTower.dimension (ht : SurfaceTower K n)
    (hs : 0 < s) (hle : s ≤ n+1) : ∃ A, MonoDim K s A := by
  induction n generalizing s K with
  | zero =>
    obtain rfl : s = 1 := by omega
    exact ⟨_,monoDim_one K⟩
  | succ n ih =>
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
    by_cases hz : s = 0
    · subst s
      exact ⟨_,monoDim_one K⟩
    rw [SurfaceTower] at ht
    let _ := charZero_of_injective_algebraMap
      (algebraMap K (FractionRing (Laurent K 1))).injective
    obtain ⟨A,ha⟩ := ih (K := FractionRing (Laurent K 1)) ht.2
      (Nat.pos_of_ne_zero hz) (by omega)
    exact monoDim_of_restriction hs (A := 2*A)
      (fun _ => restriction_step ha) ht.1
theorem SurfaceTower.monic (ht : SurfaceTower K (n-1)) :
    ∃ A, MonicLineBertini K n A :=
  monic_of_dims fun _ hs hn => ht.dimension hs (by omega)

end Schinzel.Toric
