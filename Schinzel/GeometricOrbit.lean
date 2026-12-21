module

public import Schinzel.DeckNormal
public import Schinzel.NormalFactors

@[expose] public section

/-!
# The Galois orbit of a geometric factor

Choose one normalized irreducible factor over the algebraic closure.
Its distinct conjugates form a finite set because they all occur in the
normalized factorization. The product, with each conjugate taken once,
is invariant and descends to a nonunit divisor over the ground field.
Irreducibility there forces this product to exhaust the entire equation.
In particular, no separate argument for geometric reducedness is needed.
-/

noncomputable section
namespace Schinzel

variable {K : Type*} [Field K] {n : ℕ} {J : Laurent K n}

/-- Coefficientwise conjugation permutes any finite set closed under
the absolute Galois group, hence fixes its product. -/
theorem conjugation_prod_of_closed
    {s : Finset (Laurent (AlgebraicClosure K) n)}
    (hc : ∀ G ∈ s, ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, conjugation σ G ∈ s)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    conjugation σ (∏ G ∈ s, G) = ∏ G ∈ s, G := by
  rw [map_prod]
  refine Finset.prod_bij (fun G _ => conjugation σ G)
    (fun G hG => hc G hG σ) (fun _ _ _ _ he => (conjugation σ).injective he) ?_
    (fun _ _ => rfl)
  intro G hG
  refine ⟨conjugation σ.symm G, hc G hG σ.symm, ?_⟩
  ext v
  simp only [conjugation_coeff, AlgEquiv.apply_symm_apply]

variable [CharZero K]

/-- The orbit of any specified normalized geometric irreducible divisor
gives a factorization of the whole equation, without repetitions. -/
theorem geometric_orbit_of_factor (hj : Irreducible J)
    {P : Laurent (AlgebraicClosure K) n} (hp : Irreducible P) (hn : Normal P)
    (hd : P ∣ geometric J) :
    ∃ s : Finset (Laurent (AlgebraicClosure K) n),
      (∀ G, G ∈ s ↔ ∃ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, conjugation σ P = G) ∧
      Associated (geometric J) (∏ G ∈ s, G) := by
  classical
  obtain ⟨l,hl⟩ := exists_factoring ((geometric_eq_zero_iff J).not.mpr hj.ne_zero)
  have hmem (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) : conjugation σ P ∈ l := by
    apply (hl.mem_iff_dvd (hp.map (conjugation σ)) (conjugation_normal σ P hn)).mpr
    simpa only [conjugation_geometric] using map_dvd (conjugation σ) hd
  let s := l.toFinset.filter (fun G =>
    ∃ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, conjugation σ P = G)
  have hs (G) : G ∈ s ↔
      ∃ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, conjugation σ P = G := by
    refine ⟨fun h => (Finset.mem_filter.mp h).2, ?_⟩
    rintro ⟨σ,rfl⟩
    exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (hmem σ),σ,rfl⟩
  have hc : ∀ G ∈ s, ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, conjugation σ G ∈ s := by
    intro G hG σ
    obtain ⟨τ,rfl⟩ := (hs G).mp hG
    apply (hs _).mpr
    refine ⟨τ.trans σ,?_⟩
    ext v
    simp only [conjugation_coeff, AlgEquiv.trans_apply]
  have hle : s.val ≤ l := (Multiset.le_iff_subset s.nodup).mpr fun _ h =>
    Multiset.mem_toFinset.mp (Finset.mem_filter.mp (show _ ∈ s from h)).1
  have hprod : (∏ G ∈ s, G) ∣ geometric J := by
    have h := Multiset.prod_dvd_prod_of_le hle
    rw [Finset.prod_val] at h
    exact h.trans hl.1.symm.dvd
  obtain ⟨Q,hQ⟩ := geometric_of_invariant (conjugation_prod_of_closed hc)
  have hp' : P ∈ s := by
    refine (hs _).mpr ⟨AlgEquiv.refl, ?_⟩
    ext v
    rw [conjugation_coeff]
    rfl
  have hnu : ¬IsUnit Q := by
    intro hu
    have ht := (isUnit_geometric_iff Q).mpr hu
    rw [hQ] at ht
    exact hp.not_isUnit (isUnit_of_dvd_unit (Finset.dvd_prod_of_mem (fun G => G) hp') ht)
  have hd' : Q ∣ J := (geometric_dvd_geometric_iff Q J).mp (hQ.symm ▸ hprod)
  refine ⟨s,hs,?_⟩
  rw [← hQ, geometric_associated_iff]
  exact (hj.dvd_iff.mp hd').resolve_left hnu

/-- All normalized geometric factors are distinct, and any one can be
carried to any other by a field automorphism over the ground field. -/
theorem geometric_orbit (hj : Irreducible J) :
    ∃ s : Finset (Laurent (AlgebraicClosure K) n),
      s.Nonempty ∧ Associated (geometric J) (∏ G ∈ s, G) ∧
      (∀ G ∈ s, Irreducible G ∧ Normal G) ∧
      (∀ G ∈ s, ∀ H ∈ s, G ≠ H → ¬Associated G H) ∧
      (∀ G ∈ s, ∀ H ∈ s, ∃ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
        conjugation σ G = H) ∧
      ∀ G ∈ s, ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, conjugation σ G ∈ s := by
  obtain ⟨l,hl⟩ := exists_factoring ((geometric_eq_zero_iff J).not.mpr hj.ne_zero)
  have hne : l ≠ 0 := by
    intro hz
    apply hj.not_isUnit
    apply (isUnit_geometric_iff J).mp
    apply hl.1.symm.isUnit
    rw [hz,Multiset.prod_zero]
    exact isUnit_one
  obtain ⟨P,hP⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨hp,hn⟩ := hl.2 P hP
  obtain ⟨s,hs,ha⟩ := geometric_orbit_of_factor hj hp hn ((hl.mem_iff_dvd hp hn).mp hP)
  have hi (G) (hG : G ∈ s) : Irreducible G ∧ Normal G := by
    obtain ⟨σ,rfl⟩ := (hs G).mp hG
    exact ⟨hp.map (conjugation σ),conjugation_normal σ P hn⟩
  refine ⟨s,⟨_,(hs _).mpr ⟨AlgEquiv.refl,rfl⟩⟩,ha,hi,?_,?_,?_⟩
  · intro G hG H hH hne he
    exact hne ((hi G hG).2.eq_of_associated (hi H hH).2 he)
  · intro G hG H hH
    obtain ⟨σ,rfl⟩ := (hs G).mp hG
    obtain ⟨τ,rfl⟩ := (hs H).mp hH
    refine ⟨σ.symm.trans τ,?_⟩
    ext v
    simp only [conjugation_coeff, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
  · intro G hG σ
    obtain ⟨τ,rfl⟩ := (hs G).mp hG
    refine (hs _).mpr ⟨τ.trans σ,?_⟩
    ext v
    simp only [conjugation_coeff, AlgEquiv.trans_apply]

end Schinzel
