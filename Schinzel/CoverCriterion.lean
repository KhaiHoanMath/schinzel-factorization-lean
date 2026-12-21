module

public import Schinzel.GridCover
public import Schinzel.RankOneLaurent

@[expose] public section

/-!
# From the Fourier bounds to a polynomial irreducibility test

The estimate from §4 involves one irreducible factor at a time. Different
factors may use different sample sets, and even different covers. The only
comparison we need is with the total degree of the polynomial being tested.
-/

noncomputable section
namespace Schinzel
open Polynomial

variable {K : Type*} [Field K] {f : K[X]}

/-- Cover estimates for a factor of degree d of a polynomial of degree D.
The parameters n, B, L bound the degree after substituting y = x^B. -/
structure CoverBound (D d : ℕ) where
  n : ℕ
  B : ℕ
  Q : ℕ
  [n_ne : NeZero n]
  [B_ne : NeZero B]
  L : ℝ
  E : ℝ
  Δ : ℝ
  I : Fin n → Finset (ZMod B)
  total : (D : ℝ) ≤ n * (B : ℝ) + L
  low : 2 * L ≤ n * (B : ℝ)
  pos : 0 < Q
  size : Q ^ 3 ≤ B
  scale : 16 * Real.log 4 ≤ Real.log Q
  rows : Grid.CoverEstimates I Q d E Δ
  error : (Grid.smallOrders Q).card * E ≤ (d : ℝ) / 350
  loss : Δ ≤ d * Real.log Q / 350

theorem CoverBound.majority {D d : ℕ} (h : CoverBound D d) (hd : 0 < d) :
    D < 2 * d := by
  let _ := h.n_ne
  let _ := h.B_ne
  have hh := h.rows.excludes_smaller_factor h.pos h.size h.scale
    (by exact_mod_cast hd) h.low h.error h.loss
  exact_mod_cast lt_of_le_of_lt h.total hh

/-- An input to the small-common-divisor argument of §7.4. -/
def Covers (f : K[X]) : Prop :=
  0 < f.natDegree ∧ ∀ p : K[X], Irreducible p → p ∣ f →
    Nonempty (CoverBound f.natDegree p.natDegree)

theorem Covers.irreducible (h : Covers f) : Irreducible f := by
  have hn : f ≠ 0 := fun he => by simpa [he] using h.1
  have maj (g : K[X]) (hd : g ∣ f) (hu : ¬ IsUnit g) : f.natDegree < 2 * g.natDegree := by
    have hg := ne_zero_of_dvd_ne_zero hn hd
    obtain ⟨p, hp, hpg⟩ := WfDvdMonoid.exists_irreducible_factor hu hg
    obtain ⟨hc⟩ := h.2 p hp (hpg.trans hd)
    exact lt_of_lt_of_le (hc.majority hp.natDegree_pos)
      (Nat.mul_le_mul_left 2 (natDegree_le_of_dvd hpg hg))
  refine ⟨not_isUnit_of_natDegree_pos _ h.1, ?_⟩
  intro g k he
  by_contra! hsplit
  have hg : g ∣ f := ⟨k, he⟩
  have hk : k ∣ f := ⟨g, he.trans (mul_comm _ _)⟩
  have h₁ := maj g hg hsplit.1
  have h₂ := maj k hk hsplit.2
  have heq : f.natDegree = g.natDegree + k.natDegree :=
    (congrArg natDegree he).trans (natDegree_mul (ne_zero_of_dvd_ne_zero hn hg)
      (ne_zero_of_dvd_ne_zero hn hk))
  omega

theorem Covers.laurent {P : LaurentPolynomial K} (h : Covers f)
    (hc : f.coeff 0 ≠ 0) (ha : Associated P (toLaurent f)) : Irreducible P :=
  ha.symm.irreducible (RankOne.toLaurent_irreducible h.irreducible hc)

end Schinzel
