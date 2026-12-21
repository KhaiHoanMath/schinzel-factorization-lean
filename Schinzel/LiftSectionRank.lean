module

public import Schinzel.CoreWidth
public import Schinzel.ChartLift
public import Schinzel.TransferRelations

@[expose] public section

/-!
# Affine rank after removing the torsion contribution

The lower bound for the degree of the core on a line already implies
the rank assertion of Section 7.3. If a weight is constant on the
retained support, varying the direction along that weight changes
the section only by a monomial. A single generic direction in the
image then gives arbitrarily long generic directions with core
degree uniformly bounded, a contradiction.
-/

namespace Schinzel

open AddMonoidAlgebra Matrix LaurentPolynomial

variable {n s : ℕ} {K : Type*} [Field K]

namespace SectionLift

/-- A lattice line through one generic direction has arbitrarily
large generic elements, provided its direction is nonzero. -/
theorem generic_progression {S : Finset (Vec n)} {a z : Vec n}
    (ha : Generic S a) (hz : z ≠ 0) (N : ℕ) :
    ∃ k : ℤ, Generic S (a + k • z) ∧ N < radius (a + k • z) := by
  let H := S.sup fun v => (dotProduct v a).natAbs
  let k := ((H+N+radius a+1:ℕ):ℤ)
  have hk : k.natAbs = H+N+radius a+1 := Int.natAbs_natCast _
  have h (x : ℤ) (hx : x ≠ 0) : k.natAbs ≤ (k*x).natAbs := by
    rw [Int.natAbs_mul]
    exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hx)
  refine ⟨k,?_,?_⟩
  · intro v hv hv' he
    have hne := ha v hv hv'
    rw [dotProduct_add,dotProduct_smul,smul_eq_mul] at he
    have hn : dotProduct v z ≠ 0 := by intro h'; rw [h',mul_zero,add_zero] at he; contradiction
    have hl := h _ hn
    have hh : (dotProduct v a).natAbs ≤ H := Finset.le_sup (f := fun u => (dotProduct u a).natAbs) hv
    omega
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
    have hl := h (z i) hi
    have he : k*z i = (a + k • z) i - a i := by simp
    rw [he] at hl
    have h₁ := hl.trans ((Int.natAbs_sub_le _ _).trans
      (Nat.add_le_add (inBox_radius _ i) (inBox_radius a i)))
    omega

private theorem weight_direction {ℓ : Vec s →+ ℤ} (hℓ : ℓ ≠ 0) :
    ∃ z : Vec s, z ≠ 0 ∧ ∀ v, dotProduct v z = ℓ v := by
  let z : Vec s := fun i => ℓ (Pi.single i 1)
  have he (v : Vec s) : dotProduct v z = ℓ v := by
    have hv : v = ∑ i, v i • (Pi.single i 1 : Vec s) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv => rhs; rw [hv,map_sum]
    simp only [dotProduct,z,map_zsmul,smul_eq_mul]
  refine ⟨z,?_,he⟩
  intro hz
  apply hℓ
  apply AddMonoidHom.ext
  intro v
  rw [← he,hz,dotProduct_zero]
  rfl

theorem spec_progression {G : Laurent K s} (hg : G ≠ 0) (hf : ¬ FullRank G) :
    ∃ z : Vec s, z ≠ 0 ∧ ∀ b : Vec s, ∀ k : ℤ,
      Associated (spec (b + k • z) G) (spec b G) := by
  unfold FullRank at hf
  push Not at hf
  obtain ⟨ℓ,hℓ,he⟩ := hf
  obtain ⟨z,hz,hv⟩ := weight_direction hℓ
  have hs : G.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun h => hg (by ext v; rw [h]; rfl)
  obtain ⟨w,hw⟩ := hs
  refine ⟨z,hz,?_⟩
  intro b k
  have hshift : spec (b + k • z) G = spec b G * T (k * ℓ w) := by
    have hsum : G = ∑ v ∈ G.coeff.support, single v (G.coeff v) := (sum_coeff_single G).symm
    rw [hsum,map_sum,map_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun v h => ?_
    change spec (b+k • z) (single v (G.coeff v)) = spec b (single v (G.coeff v)) *
      (single (k * ℓ w) (1:K) : LaurentPolynomial K)
    rw [spec_single,spec_single,single_mul_single,dotProduct_add,dotProduct_smul,
      smul_eq_mul,hv,he _ h w hw,mul_one]
  rw [hshift]
  exact associated_mul_unit_left _ _ (isUnit_T _)

end SectionLift

open SectionLift

/-- A chart divisor retaining the core on every nonzero line has full
affine rank as soon as the image contains one generic direction. -/
theorem FullRank.section_factor [NumberField K] {J : Laurent K n}
    (hn : 2 ≤ n) (hj : Irreducible J) (hr : FullRank J) :
    Outside (fun a => ∀ (s : ℕ) (V : Rect n s) (b : Vec s) (G : Laurent K s),
      Function.Injective V.mulVecLin → V *ᵥ b = a → G ∣ chartPull V J →
      (∀ x : Vec s, spec (V *ᵥ x) J ≠ 0 → core (spec (V *ᵥ x) J) ∣ spec x G) →
      FullRank G) := by
  obtain ⟨D,_,hw⟩ := hr.core_width hn hj
  have hnz : Outside (fun a => spec a J ≠ 0) :=
    ⟨collisionSet J,fun _ => spec_ne_zero hj.ne_zero⟩
  obtain ⟨S,hS⟩ := hnz.and hw
  refine ⟨S,?_⟩
  intro a ha s V b G hv he hd hcore
  have hbg : spec b G ≠ 0 := by
    have hd' := _root_.map_dvd (spec b) hd
    rw [spec_chartPull, he] at hd'
    exact ne_zero_of_dvd_ne_zero (hS _ ha).1 hd'
  have hg : G ≠ 0 := fun h => hbg (by rw [h,map_zero])
  obtain ⟨g,j,hg₀,hg'⟩ := exists_ordinary_shift hbg
  have hg₁ : g ≠ 0 := by intro h; simp [h] at hg₀
  by_contra h
  obtain ⟨z,hz,hline⟩ := spec_progression hg h
  have hz' : V *ᵥ z ≠ 0 := fun hh => hz (hv (hh.trans (map_zero V.mulVecLin).symm))
  obtain ⟨k,hk,hbig⟩ := generic_progression ha hz' (D*g.natDegree)
  obtain ⟨hne,f,hf,ha',hw'⟩ := hS _ hk
  have h' : V *ᵥ (b+k • z) = a + k • (V *ᵥ z) := by rw [mulVec_add,mulVec_smul,he]
  have hdiv := hcore (b+k • z) (by rwa [h'])
  rw [h'] at hdiv
  have hfg : f ∣ g := by
    apply (RankOne.toLaurent_dvd_iff hf).mp
    have hga : Associated (spec b G) g.toLaurent := by
      rw [hg']
      exact associated_mul_unit_left _ _ (isUnit_T j)
    exact ha'.symm.dvd.trans (hdiv.trans ((hline b k).dvd.trans hga.dvd))
  exact hbig.not_ge (hw'.trans (Nat.mul_le_mul_left _ (Polynomial.natDegree_le_of_dvd hfg hg₁)))

end Schinzel
