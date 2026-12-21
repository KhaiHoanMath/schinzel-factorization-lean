module

public import Schinzel.ArchLift
public import Schinzel.RamHeightTorus
public import Schinzel.BoxPigeonhole

@[expose] public section

/-!
# From a reduced plane basis to the critical chart

The support lies in a rectangle with sides controlled by the two
basis lengths. The same Laurent chart is used for the arithmetic
estimates and for counting the marks in the analytic proof.
-/

namespace Schinzel

open Finset Matrix

noncomputable def Critical.Chart.of_basis {m : ℕ} (F : Laurent ℚ m)
    (u h b c : Vec m) (σ τ κ l : ℤ) (hu : u = σ • b + τ • c) (hh : h = κ • b + l • c)
    (hdet : σ*l-τ*κ = 1 ∨ σ*l-τ*κ = -1) :
    Critical.Chart F.coeff.support (line u) (line h)
      (m * F.coeff.support.sup radius * radius b)
      (m * F.coeff.support.sup radius * radius c) := by
  have hbd (a i : Vec m) (hi : i ∈ F.coeff.support) :
      (line a i).natAbs ≤ m * F.coeff.support.sup radius * radius a := by
    rw [mul_assoc]
    exact (dotProduct_bound (inBox_radius i) (inBox_radius a)).trans
      (Nat.mul_le_mul_left m (Nat.mul_le_mul_right _ (le_sup (f := radius) hi)))
  refine ⟨line b,line c,σ,τ,κ,l,hdet,?_,?_,hbd b,hbd c⟩
  · intro i _
    rw [hu]
    change i ⬝ᵥ _ = _
    rw [dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    rfl
  · intro i _
    rw [hh]
    change i ⬝ᵥ _ = _
    rw [dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    rfl

namespace Arch

variable {ι : Type*} {s : Finset ι} {n : ι → ℤ} {q : Chart ι} {c : ι → ℂ}

structure Rectangle (s : Finset ι) (n : ι → ℤ) (q : Chart ι) where
  B : ℕ
  C : ℕ
  chart : Critical.Chart s n q.m B C

theorem Mark.centre {R : Mark ι} (h : R.Critical s n c) (hq : R.chart = q) :
    Critical.Centre s n q.m c R.T R.S := by
  subst q
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩

theorem Mark.of_centre {T S : ℂ} (h : Critical.Centre s n q.m c T S) :
    (Mark.mk q T S).Critical s n c :=
  ⟨h.nonzero_t,h.nonzero_s,h.on_curve,h.critical,h.transverse⟩

end Arch
end Schinzel
