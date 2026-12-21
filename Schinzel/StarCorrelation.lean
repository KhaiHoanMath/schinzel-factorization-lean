module

public import Schinzel.CorePower
public import Schinzel.BoundedPattern
public import Schinzel.Hermitian

@[expose] public section

/-!
# Lifting conjugate reciprocal identities

The coefficient automorphism preserves support, while inversion negates
every exponent. Thus the product with the conjugate reciprocal has support
in the set of pairwise differences. A specialization that separates the
differences on the two sides together reflects the identity of the products.
-/

noncomputable section
namespace Schinzel
open Matrix AddMonoidAlgebra
open scoped Matrix

variable {K : Type*} [Field K] {n m : ℕ} {F G : Laurent K n} (σ : K ≃+* K)

/-- Invert every variable and apply the given automorphism to the coefficients. -/
def starMirror : Laurent K n →+* Laurent K n :=
  (mapRingHom (Vec n) σ.toRingHom).comp (pull (-1 : Mat n))

private theorem coeffMap_pull (U : Mat n) (F : Laurent K n) :
    mapRingHom (Vec n) σ.toRingHom (pull U F) =
      pull U (mapRingHom (Vec n) σ.toRingHom F) :=
  DFunLike.congr_fun (mapRingHom_comp_mapDomainRingHom
    σ.toRingHom U.vecMulLinear.toAddMonoidHom) F

theorem starMirror_starMirror (hσ : Function.Involutive σ) (F : Laurent K n) :
    starMirror σ (starMirror σ F) = F := by
  rw [starMirror, RingHom.comp_apply, RingHom.comp_apply, ← coeffMap_pull,
    ← pull_mul, neg_mul_neg, one_mul, pull_one]
  ext v
  rw [coeff_mapRingHom, coeff_mapRingHom]
  exact hσ _

theorem starMirror_pull (U : Mat n) (F : Laurent K n) :
    starMirror σ (pull U F) = pull U (starMirror σ F) := by
  rw [starMirror, RingHom.comp_apply, RingHom.comp_apply, ← coeffMap_pull,
    ← pull_mul, ← pull_mul, neg_mul, mul_neg, one_mul, mul_one]

theorem spec_starMirror (a : Vec n) (F : Laurent K n) :
    spec a (starMirror σ F) = Hermitian.rev σ (spec a F) := by
  have h (P : Laurent K n) : mapRingHom ℤ σ.toRingHom (spec a P) =
      spec a (mapRingHom (Vec n) σ.toRingHom P) :=
    DFunLike.congr_fun (mapRingHom_comp_mapDomainRingHom σ.toRingHom (line a)) P
  rw [starMirror, RingHom.comp_apply, ← h, spec_pull, neg_mulVec, one_mulVec,
    ← neg_one_smul ℤ a, spec_smul, power_neg_one_eq_invert]
  rfl

theorem starMirror_refl (F : Laurent K n) :
    starMirror (RingEquiv.refl K) F = pull (-1 : Mat n) F := by
  change mapRingHom (Vec n) (RingHom.id K) (pull (-1 : Mat n) F) = _
  rw [mapRingHom_id]
  rfl

theorem rev_refl (P : LaurentPolynomial K) :
    Hermitian.rev (RingEquiv.refl K) P = RankOne.power (-1) P := by
  rw [power_neg_one_eq_invert]
  change mapRingHom ℤ (RingHom.id K) (LaurentPolynomial.invert P) = _
  rw [mapRingHom_id]
  rfl

private theorem mem_support_pull {x : Vec n} {U : Mat n}
    (hx : x ∈ (pull U F).coeff.support) :
    ∃ v ∈ F.coeff.support, v ᵥ* U = x := by
  change x ∈ (mapDomain U.vecMulLinear.toAddMonoidHom F).coeff.support at hx
  rw [coeff_mapDomain] at hx
  exact Finset.mem_image.mp (Finsupp.mapDomain_support hx)

/-- Every exponent in the autocorrelation is a difference of exponents. -/
theorem mem_support_star_correlation {x : Vec n} (hx : x ∈ (F * starMirror σ F).coeff.support) :
    ∃ v ∈ F.coeff.support, ∃ w ∈ F.coeff.support, x = v - w := by
  obtain ⟨v, hv, y, hy, rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset _ _ hx)
  have hy' : y ∈ (pull (-1 : Mat n) F).coeff.support := by
    rw [starMirror, RingHom.comp_apply, Finsupp.mem_support_iff, coeff_mapRingHom] at hy
    exact Finsupp.mem_support_iff.mpr (fun h => hy (by rw [h, map_zero]))
  obtain ⟨w, hw, rfl⟩ := mem_support_pull (F := F) (U := -1) hy'
  refine ⟨v, hv, w, hw, ?_⟩
  rw [vecMul_neg, vecMul_one, sub_eq_add_neg]

private theorem mem_support_sum_rows {V : Matrix (Fin m) (Fin n) ℤ} {r : Fin m → K}
    {x : Vec n} (hx : x ∈ (∑ i, single (V i) (r i)).coeff.support) :
    ∃ i, x = V i := by
  by_contra! hn
  apply Finsupp.mem_support_iff.mp hx
  rw [coeff_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i _ => by
    rw [coeff_single, Finsupp.single_apply, ite_eq_right (hn i).symm]

private theorem reflect_identity {L R : Laurent K n} {c : Vec n}
    (hL : Set.InjOn (line c) (L.coeff.support : Set (Vec n)))
    (hR : Set.InjOn (line c) (R.coeff.support : Set (Vec n)))
    (hLR : ∀ x ∈ L.coeff.support, ∀ y ∈ R.coeff.support, line c x = line c y → x = y)
    (he : spec c L = spec c R) : L = R := by
  have hi : Set.InjOn (line c) ((L.coeff.support : Set (Vec n)) ∪ R.coeff.support) := by
    intro x hx y hy hxy
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · exact hL hx hy hxy
    · exact hLR x hx y hy hxy
    · exact (hLR y hy x hx hxy.symm).symm
    · exact hR hx hy hxy
  apply coeff_injective
  apply Finsupp.mapDomain_injOn _ hi
  · exact Set.subset_union_left
  · exact Set.subset_union_right
  · exact congrArg AddMonoidAlgebra.coeff he

/-- A lift preserving equal differences of exponents, both within H and
between H and the source F, preserves the autocorrelation identity. -/
theorem lift_star_correlation {H : LaurentPolynomial K} {a c : Vec n} {b : Vec m}
    {r : Fin m → K} {U : Mat n} {V : Matrix (Fin m) (Fin n) ℤ}
    (hgen : Generic (collisionSet (F * starMirror σ F)) a)
    (hcorr : spec a F * Hermitian.rev σ (spec a F) = H * Hermitian.rev σ H)
    (hh : H = ∑ i, single (b i) (r i))
    (hu : U *ᵥ c = a) (hv : V *ᵥ c = b)
    (hbb : ∀ i j k l, b i - b j = b k - b l → V i - V j = V k - V l)
    (hbf : ∀ i j v w, v ∈ F.coeff.support → w ∈ F.coeff.support →
      b i - b j = dotProduct (v-w) a → V i - V j = (v-w) ᵥ* U) :
    ∃ G : Laurent K n, spec c G = H ∧ G * starMirror σ G = pull U F * starMirror σ (pull U F) := by
  let G : Laurent K n := ∑ i, single (V i) (r i)
  have hl (i) : dotProduct (V i) c = b i := congrFun hv i
  have hg : spec c G = H := by simp only [G, hh, map_sum, spec_single, hl]
  have rows {x : Vec n} (hx : x ∈ (G * starMirror σ G).coeff.support) :
      ∃ i j, x = V i - V j := by
    obtain ⟨v, hv, w, hw, rfl⟩ := mem_support_star_correlation σ hx
    obtain ⟨i, rfl⟩ := mem_support_sum_rows (V := V) (r := r) hv
    obtain ⟨j, rfl⟩ := mem_support_sum_rows (V := V) (r := r) hw
    exact ⟨i, j, rfl⟩
  have row_line (i j) : line c (V i - V j) = b i - b j :=
    (sub_dotProduct _ _ _).trans (congrArg₂ (· - ·) (hl i) (hl j))
  have pull_line (v : Vec n) : line c (v ᵥ* U) = line a v := by
    change v ᵥ* U ⬝ᵥ c = v ⬝ᵥ a
    rw [← dotProduct_mulVec, hu]
  refine ⟨G, hg, ?_⟩
  rw [starMirror_pull, ← map_mul]
  apply reflect_identity (c := c)
  · intro x hx y hy hxy
    obtain ⟨i, j, rfl⟩ := rows hx
    obtain ⟨k, l, rfl⟩ := rows hy
    rw [row_line, row_line] at hxy
    exact hbb i j k l hxy
  · intro x hx y hy hxy
    obtain ⟨v, hv, rfl⟩ := mem_support_pull hx
    obtain ⟨w, hw, rfl⟩ := mem_support_pull hy
    rw [pull_line, pull_line] at hxy
    rw [support_separated _ hgen hv hw hxy]
  · intro x hx y hy hxy
    obtain ⟨i, j, rfl⟩ := rows hx
    obtain ⟨d, hd, rfl⟩ := mem_support_pull hy
    obtain ⟨v, hv, w, hw, rfl⟩ := mem_support_star_correlation σ hd
    rw [row_line, pull_line] at hxy
    exact hbf i j v w hv hw hxy
  · rw [spec_pull, hu, map_mul, map_mul, spec_starMirror, spec_starMirror, hg, hcorr]

/-- An irreducible Laurent polynomial is determined up to associates
and conjugate inversion by its autocorrelation. -/
theorem associated_of_star_correlation (hσ : Function.Involutive σ) (hf : Irreducible F)
    (he : G * starMirror σ G = F * starMirror σ F) :
    Associated G F ∨ Associated G (starMirror σ F) := by
  let _ := laurent_ufd K n
  have hn : starMirror σ F ≠ 0 := fun h => hf.ne_zero (by
    simpa only [starMirror_starMirror σ hσ, map_zero] using congrArg (starMirror σ) h)
  have haux (P : Laurent K n) (hd : F ∣ P) (hp : P * starMirror σ P = F * starMirror σ F) :
      Associated P F := by
    obtain ⟨Q, rfl⟩ := hd
    rw [map_mul, mul_mul_mul_comm] at hp
    have hq : Q * starMirror σ Q = 1 := by
      apply mul_left_cancel₀ (mul_ne_zero hf.ne_zero hn)
      rwa [mul_one]
    exact (associated_mul_unit_right _ _ (isUnit_iff_exists_inv.mpr ⟨_, hq⟩)).symm
  rcases hf.prime.dvd_or_dvd (he.symm ▸ dvd_mul_right F (starMirror σ F) : F ∣ G * starMirror σ G) with h|h
  · exact Or.inl (haux G h he)
  · have h' := haux (starMirror σ G) h (by rw [starMirror_starMirror σ hσ, mul_comm, he])
    right
    simpa only [starMirror_starMirror σ hσ] using h'.map (starMirror σ)

private theorem enumerate_terms (H : LaurentPolynomial K) :
    ∃ (b : Vec H.coeff.support.card) (r : Fin H.coeff.support.card → K),
      H = ∑ i, single (b i) (r i) := by
  let s := H.coeff.support
  let e := s.equivFin.symm
  let g : ℤ → LaurentPolynomial K := fun v => single v (H.coeff v)
  refine ⟨fun i => (e i).val, fun i => H.coeff (e i).val, ?_⟩
  calc
    H = ∑ v ∈ s, g v := (sum_coeff_single H).symm
    _ = ∑ v : ↥s, g v.val := (Finset.sum_coe_sort s g).symm
    _ = _ := (e.sum_comp (fun v => g v.val)).symm

/-- For fixed F the exceptional set depends only on a bound for the
length of H. The lifted exponents live on a nonsingular pullback. -/
theorem outside_lift_star (hn : 0 < n) (F : Laurent K n) (M : ℕ) :
    Outside (fun a => ∀ H : LaurentPolynomial K,
      H.coeff.support.card ≤ M →
      spec a F * Hermitian.rev σ (spec a F) = H * Hermitian.rev σ H →
      ∃ (U : Mat n) (c : Vec n) (G : Laurent K n), U.det ≠ 0 ∧ U *ᵥ c = a ∧ spec c G = H ∧
        G * starMirror σ G = pull U F * starMirror σ (pull U F)) := by
  have hgen : Outside (Generic (collisionSet (F * starMirror σ F))) := ⟨_, fun _ h => h⟩
  refine (hgen.and (lift_differences hn F.coeff.support M)).mono ?_
  rintro a ⟨ha, lift⟩ H hM hc
  obtain ⟨b, r, hh⟩ := enumerate_terms H
  obtain ⟨U, V, c, hU, hu, hv, hbb, hbf⟩ := lift _ hM b
  obtain ⟨G, hg, he⟩ := lift_star_correlation σ ha hc hh hu hv hbb hbf
  exact ⟨U, c, G, hU, hu, hg, he⟩

/-- On a stable generic line, the autocorrelation of the specialization
determines every solution with at most M terms up to a Laurent unit and
conjugate inversion. This assertion is independent of the characteristic. -/
theorem outside_star_partial (hσ : Function.Involutive σ) (hn : 0 < n) (F : Laurent K n) (M : ℕ) :
    Outside (fun a => StableAlong F a → ∀ H : LaurentPolynomial K,
      H.coeff.support.card ≤ M →
      spec a F * Hermitian.rev σ (spec a F) = H * Hermitian.rev σ H →
      Associated H (spec a F) ∨ Associated H (Hermitian.rev σ (spec a F))) := by
  refine (outside_lift_star σ hn F M).mono ?_
  intro a ha hs H hM hc
  obtain ⟨U, c, G, hU, hu, hg, he⟩ := ha H hM hc
  have hi := hs U hU ⟨c, hu⟩
  rcases associated_of_star_correlation σ hσ hi he with h|h
  · left
    simpa only [hg, spec_pull, hu] using h.map (spec c)
  · right
    simpa only [hg, spec_starMirror, spec_pull, hu] using h.map (spec c)

end Schinzel
