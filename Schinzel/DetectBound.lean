module

public import Schinzel.DetectEquation

@[expose] public section

/-!
# A polynomial separation threshold for the test line

The exponent of D used to rule out short relations is chosen *before*
the number of Galois powers. The latter affects the lower cutoff on D,
but it does not re-enter the exponent of the auxiliary equation.
-/

namespace Schinzel
open LaurentPolynomial Module Matrix
open scoped Matrix Polynomial
variable {K : Type*} [Field K] [NumberField K] {n r D c b : ℕ}

theorem test_scale {d : Vec r} (hD : 2 ≤ D)
    (h₀ : 2 * n * 3^(n-1) * n < D) (hr : r ≤ n)
    (h : NoShortRelation (D^(2*c+b+2)) d) :
    2 * D^c * r * 3^(r-1) * (r * D^b) < D^(c+b+1) ∧
      NoShortRelation (2*(D^c*D^(c+b+1))) d := by
  constructor
  · calc
      _ = 2 * r * 3^(r-1) * r * D^(c+b) := by rw [pow_add]; ring
      _ < D * D^(c+b) := by
        refine Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt ?_ h₀) (by positivity)
        gcongr
      _ = _ := (pow_succ' D _).symm
  · have hle : 2*(D^c*D^(c+b+1)) ≤ D^(2*c+b+2) := by
      refine (Nat.mul_le_mul_right _ hD).trans_eq ?_
      rw [← pow_add, ← pow_succ']
      congr 1
      omega
    exact fun v hv hbox => h _ hv fun i => (hbox i).trans hle

omit [NumberField K] in
theorem visible_associated {P Q : Laurent K r} (he : Associated P Q) (h : Visible P) :
    Visible Q := by
  obtain ⟨a,hn,ht⟩ := h
  have ha := he.map (spec a)
  have hn' : spec a Q ≠ 0 := ha.eq_zero_iff.not.mp hn
  refine ⟨a,hn',fun ht' => ht ((torsionOnly_iff hn).mpr ?_)⟩
  exact fun _ hz => ht'.root (eval₂_zero_of_dvd ha.dvd hz)

theorem test_detects (J : Laurent K n) : TestDetects J := by
  intro b
  let c := 2 * (finrank ℚ K).factorial + 4
  let p := 2*c+b+2
  let k := (p+1)*(n+3)+4
  let H := 2*n*3^(n-1)*n + 1 + sectionConstant J + J.coeff.support.card +
    2*finrank ℚ K*n + k + 2^k
  refine ⟨p,H,by unfold p; omega,?_⟩
  intro r D U hr hr' hD hH hU hJ d hd hsize hstrip Q hi hq hv ht
  unfold H at hH
  have h2k : 0 < 2^k := by positivity
  have hD' : 0 < D := by omega
  have hw {W : Laurent K r} (hdv : W ∣ chartPull U J) := chartPull_factor_radius hU (show sectionConstant J ≤ D by omega) hJ hdv
  obtain ⟨R,hR,he⟩ := translate_window hi.ne_zero (hw hq)
  have hdiv := he.symm.dvd.trans hq
  have hir := he.irreducible hi
  have hdr := radius_pos (by omega : 0 < r) (pow_pos hD' p) hd
  obtain ⟨hne,f,hf,he',hl⟩ := test_degree_lower hir (hw hdiv) hstrip hdr
  have hf' := test_degree_upper hr' hD (by omega) hsize hR hne hf he'
  have h₂ : NoShortRelation (D^2) d := by
    have hle : D^2 ≤ D^p := Nat.pow_le_pow_right hD' (by unfold p; omega)
    exact fun v hv hbox => hd _ hv fun i => (hbox i).trans hle
  have hne' := generic_chartPull hJ (hw dvd_rfl) h₂
  have htor : TorsionOnly (spec d R) := by
    apply (torsionOnly_iff hne).mpr
    exact fun _ hz => ht.root (eval₂_zero_of_dvd (he.symm.map (spec d)).dvd hz)
  obtain ⟨G,hG,hnG,hfG⟩ := test_auxiliary_equation hir (visible_associated he hv)
    hdiv hR hne' hf he' htor hD' (by omega) (by omega : k ≤ D) (by omega) hf'
  have hR' : R ∈ window K r (D^c) :=
    window_mono (Nat.pow_le_pow_right hD' (by unfold c; omega)) hR
  obtain ⟨hB,hrel⟩ := test_scale (b := b) (c := c) hD (by omega) hr' hd
  exact hl.not_gt (common_degree_lt (by omega) hir hnG hR' hG
    (by positivity) (pow_pos hD' b) hB hrel hf he'.dvd hfG)

end Schinzel
