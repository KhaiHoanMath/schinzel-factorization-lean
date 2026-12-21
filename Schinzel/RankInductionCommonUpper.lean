module

public import Schinzel.RankInductionMeet
public import Schinzel.RankInductionCommonSize
public import Schinzel.RamHeight

@[expose] public section

/-!
# The upper bound in a separated section

A common nontorsion zero belongs to a visible irreducible factor
of the first intermediate equation. That factor and the second
equation can both be put into windows of size proportional to the
frame bound. The box estimate then contradicts the degree lower
bound in the ambient torus.
-/

namespace Schinzel.CommonDescent
open Matrix LaurentPolynomial
open scoped Matrix Polynomial

variable {K : Type*} [Field K] {n s M A T H : ℕ} {J G : Laurent K n}
  {V : Rect n s} {L : Rect s n} {b : Vec s}

def width (J G : Laurent K n) := sectionConstant J + sectionConstant G

lemma width_pos (J G : Laurent K n) : 0 < width J G :=
  Nat.add_pos_left (sectionConstant_pos J) _

/-- At a given nontorsion zero, take the irreducible factor on
the intermediate torus that vanishes there. -/
theorem visible_at_zero {F : Laurent K s} {x : (AlgebraicClosure K)ˣ}
    (hf : spec b F ≠ 0) (hz : eval₂ (algebraMap K (AlgebraicClosure K)) x (spec b F) = 0)
    (hx : ¬ ∃ k : ℕ, 0 < k ∧ x^k = 1) :
    ∃ P, Irreducible P ∧ P ∣ F ∧ Visible P ∧
      eval₂ (algebraMap K (AlgebraicClosure K)) x (spec b P) = 0 := by
  let _ := laurent_ufd K s
  induction F using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hf (map_zero _)).elim
  | unit u hu => exact (((hu.map (spec b)).map _).ne_zero hz).elim
  | mul F P _ hp ih =>
    rw [map_mul] at hf
    rw [map_mul,map_mul,mul_eq_zero] at hz
    rcases hz with h|h
    · exact ⟨P,hp,dvd_mul_right _ _,
        ⟨b,left_ne_zero_of_mul hf,fun ht => hx (ht.root h)⟩,h⟩
    obtain ⟨Q,hq,hd,hv,he⟩ := ih (right_ne_zero_of_mul hf) h
    exact ⟨Q,hq,hd.trans (dvd_mul_left _ _),hv,he⟩

theorem upper (hs : 0 < s) (ht : 1 ≤ T) (hv : entryBound T V)
    (hl : entryBound T L) (hLV : L*V = 1) (hsep : Separated J G V)
    (hb : NoShortRelation M b)
    (hm : cutoff s (width J G*T) ≤ M)
    (hj : spec (V *ᵥ b) J ≠ 0) (hg : spec (V *ᵥ b) G ≠ 0)
    {P : Laurent K s} (hp : Irreducible P) (hd : P ∣ chartPull V J) (hvis : Visible P)
    {q : K[X]} (hc : q.coeff 0 ≠ 0)
    (hdP : q.toLaurent ∣ spec b P) (hdG : q.toLaurent ∣ spec (V *ᵥ b) G) :
    M * q.natDegree < loss n s (width J G) T * radius (V *ᵥ b) := by
  have hj' := RankInduction.section_nonzero hj
  have hg' := RankInduction.section_nonzero hg
  have hjw := chartPull_factor_box hv hj' hd
  have hgw := chartPull_factor_box hv hg' dvd_rfl
  obtain ⟨R,hR,he⟩ := translate_window (B := width J G*T) hp.ne_zero (by
    intro u hu v hv'
    exact Finset.sup_le fun i _ => (hjw _ hu _ hv' i).trans
      (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
  obtain ⟨S,hS,he'⟩ := translate_window (B := width J G*T) hg' (by
    intro u hu v hv'
    exact Finset.sup_le fun i _ => (hgw _ hu _ hv' i).trans
      (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))
  have hnd : ¬ R ∣ S := fun hrs => hsep P hp hvis hd (he.dvd.trans (hrs.trans he'.symm.dvd))
  rw [← spec_chartPull] at hdG
  have hh := common_degree_cutoff hs (he.irreducible hp) hnd hR hS
    (Nat.mul_pos (width_pos J G) ht) hm hb hc (hdP.trans (he.map (spec b)).dvd)
    (hdG.trans (he'.map (spec b)).dvd)
  have hsize := hl.radius_mulVec (V *ᵥ b)
  rw [mulVec_mulVec,hLV,one_mulVec] at hsize
  refine hh.trans_le ((Nat.mul_le_mul_left _ hsize).trans_eq ?_)
  unfold loss
  ring

/-- The exponent of the lower bound depends on the upper bound for
the radius, not on the subpower coefficients or the actual point. -/
def LowerAt (J G : Laurent K n) (A H : ℕ) : Prop :=
  ∀ a, NoShortRelation H a → ∀ q : K[X], Irreducible q → q.coeff 0 ≠ 0 →
    ¬ TorsionOnly q.toLaurent → q.toLaurent ∣ spec a J → q.toLaurent ∣ spec a G →
    radius a^(2*(A+1)-1) ≤ q.natDegree^(2*(A+1))

theorem clean_of_separated (hn : 0 < n) (hs : 0 < s) (ht : 1 ≤ T)
    (hv : entryBound T V) (hl : entryBound T L) (hLV : L*V = 1) (hsep : Separated J G V)
    (hb : NoShortRelation M b) (hm : 2 ≤ M) (he : loss n s (width J G) T ^ 2 < M)
    (hsize : radius (V *ᵥ b) ≤ M^A) (hlo : LowerAt J G A H)
    (ha : NoShortRelation H (V *ᵥ b))
    (hj : spec (V *ᵥ b) J ≠ 0) (hg : spec (V *ᵥ b) G ≠ 0) : Clean J G (V *ᵥ b) := by
  intro x hxj hxg
  by_contra hx
  obtain ⟨P,hp,hd,hvis,hz⟩ := visible_at_zero (F := chartPull V J) (b := b)
    (by rwa [spec_chartPull]) (by rwa [spec_chartPull]) hx
  let q := minpoly K (x : AlgebraicClosure K)
  have hint : IsIntegral K (x : AlgebraicClosure K) := Algebra.IsIntegral.isIntegral _
  have hc : q.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint x.ne_zero
  have hq : Irreducible q := minpoly.irreducible hint
  have hqj : q.toLaurent ∣ spec (V *ᵥ b) J := laurent_minpoly_dvd_iff.mpr hxj
  have hqg : q.toLaurent ∣ spec (V *ᵥ b) G := laurent_minpoly_dvd_iff.mpr hxg
  have hqv : ¬ TorsionOnly q.toLaurent := fun hv' => hx (hv'.root (by
    rw [eval₂_toLaurent,← Polynomial.aeval_def]
    exact minpoly.aeval _ _))
  have hcut : cutoff s (width J G*T) ≤ M :=
    (loss_dominate hn ht).trans ((Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) _).trans he.le)
  have hup := upper hs ht hv hl hLV hsep hb hcut hj hg hp hd hvis hc
    (laurent_minpoly_dvd_iff.mpr hz) hqg
  exact incompatible hm he hsize hup (hlo _ ha q hq hc hqv hqj hqg)

end Schinzel.CommonDescent
