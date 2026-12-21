module

public import Schinzel.SylvesterWidth
public import Schinzel.CoverResultant
public import Schinzel.BandRoots
public import Schinzel.CoverArithmetic
public import Schinzel.CoverSpecialize

@[expose] public section

/-!
# Intersection on a cyclic cover

We count distinct nonzero first coordinates of common points. The
weighted width of the Sylvester determinant gives the required bound
over the ground field. In particular the argument requires no roots
of unity in that field.
-/

namespace Schinzel
open Polynomial

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
  {F J : Polynomial (K[X])} {a q d L n h B t : ℕ}

theorem strip_intersection {u v r s : ℤ}
    (hf : Irreducible (F.map (algebraMap K[X] (FractionRing K[X]))))
    (hj : J ≠ 0) (hd : J.natDegree < F.natDegree)
    (hF : CoverBand q a u v F) (hJ : CoverBand q a r s J)
    (x y : Fin d → E) (hx : Function.Injective x) (hn : ∀ i, x i ≠ 0)
    (hfz : ∀ i, F.eval₂ (eval₂RingHom (algebraMap K E) (x i)) (y i) = 0)
    (hjz : ∀ i, J.eval₂ (eval₂RingHom (algebraMap K E) (x i)) (y i) = 0) :
    (q : ℤ) * d ≤ (F.natDegree : ℤ) * (s - r) + (J.natDegree : ℤ) * (v - u) := by
  obtain ⟨l, b, hb, he⟩ := resultant_width hF hJ F.natDegree J.natDegree
  have hpos : 0 < F.natDegree := Nat.zero_le _ |>.trans_lt hd
  exact (band_roots_eval₂ (algebraMap K E) (cover_resultant_ne_zero hf hj hd)
    hb x hx hn (fun i => cover_resultant_root hpos _ _ (hfz i) (hjz i))).trans_eq he

/-- On the power line, no nonzero combination in the indicated strip
and of smaller outer degree can vanish at all d points. -/
theorem separate_strip (he : F.natDegree = n) (hn : 0 < n) (hq : 0 < q)
    (ha : a < q) (hh : 0 < h) (hdef : h = d / (n*q) - 4*(L+q+1))
    (hB : B = q*t+a) (hF : ∀ i, (F.coeff i).natDegree ≤ L)
    (hf : Irreducible ((coverPoly a q F).map (algebraMap K[X] (FractionRing K[X]))))
    (hj : J ≠ 0) (hd : J.natDegree < n*q)
    (hJ : CoverBand q a (-↑(a*(q-1) : ℕ)) (↑(q*(h-1+L) : ℕ)) J)
    (x : Fin d → E) (hx : Function.Injective x) (hx' : ∀ i, x i ≠ 0)
    (hfz : ∀ i, (planeSpecialize B F).eval₂ (algebraMap K E) (x i) = 0)
    (hjz : ∀ i, (planeSpecialize t J).eval₂ (algebraMap K E) (x i) = 0) : False := by
  have hdeg : (coverPoly a q F).natDegree = n*q := by
    rw [coverPoly_natDegree, he, Nat.mul_comm]
  have hc := strip_intersection hf hj (hd.trans_eq hdeg.symm)
    (coverPoly_band a hq hF) hJ x (fun i => x i ^ t) hx hx'
    (fun i => by rw [← planeSpecialize_eval₂, planeSpecialize_coverPoly hB, hfz])
    (fun i => by rw [← planeSpecialize_eval₂, hjz])
  rw [hdeg, sub_neg_eq_add, sub_zero] at hc
  have hle : q*d ≤ (n*q) * (q*(h-1+L) + a*(q-1)) + J.natDegree * (q*L) := by
    exact_mod_cast hc
  apply (Nat.mul_lt_mul_of_pos_left (cover_budget hn hq ha hh hdef) hq).not_ge
  refine hle.trans ?_
  calc
    _ ≤ n*q * (q*(h-1+L) + a*(q-1)) + (n*q-1) * (q*L) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    _ = _ := by ring

end Schinzel
