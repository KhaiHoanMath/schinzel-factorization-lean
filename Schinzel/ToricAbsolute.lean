module

public import Schinzel.ToricPlaneDescent
public import Schinzel.ToricPower
public import Schinzel.ToricPowerBounds
public import Schinzel.ToricExponent

@[expose] public section

/-!
# Descent of the effective Bertini bound from the geometric case

Over the algebraic closure we need only the pullback property, with
no exceptional isogenies and only in dimension at least three. The
scalar cover taken here is the second Smith cover of the original
equation. Its size, the cutoff for separating its components and
the final exclusion radius are all polynomial in the original widths.
-/

namespace Schinzel

open Matrix Toric

/-- Geometric input in Laurent form. The geometric components have
already been separated. The conclusion discards factors depending
only on the coefficient variable. -/
def GeometricToricBertini (E : Type*) [Field E] (n A : ℕ) : Prop :=
  ∀ s D : ℕ, 3 ≤ s → s ≤ n → 2 ≤ D → ∀ (F : Laurent E s) (r d : Vec s),
    FullRank F → (∀ U : Mat s, U.det ≠ 0 → Irreducible (pull U F)) →
    WidthBound D F → d ≠ 0 → radius d ≤ D → NoShortRelation (D^A) r →
    FibrePrime (chartPull (planeColumns d r) F)

namespace Toric

variable {K : Type*} [Field K] {s n m D A : ℕ} {F : Laurent K s} {r d : Vec s}

private theorem pair_pull
    (h : ∀ V : Mat s, V.det ≠ 0 → r ∈ V.mulVecLin.range →
      Irreducible (chartPull (fibreColumns d V) F))
    (L : Mat s) (hl : L.det ≠ 0)
    (hle : (planeColumns d r).mulVecLin.range ≤ L.mulVecLin.range) :
    Irreducible (pull L F) := by
  have h₀ : d ∈ L.mulVecLin.range := by
    apply hle
    refine ⟨![1,0],?_⟩
    change planeColumns d r *ᵥ ![1,0] = d
    ext i
    simp [mulVec,dotProduct,Fin.sum_univ_two,planeColumns]
  have h₁ : r ∈ L.mulVecLin.range := by
    apply hle
    refine ⟨![0,1],?_⟩
    change planeColumns d r *ᵥ ![0,1] = r
    simpa using planeColumns_direction 0 d r
  obtain ⟨x,hx⟩ := h₀
  change L *ᵥ x = d at hx
  have hir := h L hl h₁
  rw [← hx] at hir
  exact irreducible_of_duplicate hir

private theorem separate_complement {G P R : Laurent K s}
    (hs : 0 < s) (hi : Irreducible P) (hp : Normal P)
    (hne : G ≠ 0) (hsq : Squarefree G) (he : G = P*R)
    (hg : WidthBound m G) (hm : 0 < m) (hd : radius d ≤ D)
    (hr : NoShortRelation (separationCutoff s m D) r)
    (X : Laurent K 2) (hx : X ∣ chartPull (planeColumns d r) P)
    (hy : X ∣ chartPull (planeColumns d r) R) : Vertical X := by
  have hpf : P ∣ G := ⟨R,he⟩
  have hrf : R ∣ G := by rw [he]; exact dvd_mul_left _ _
  obtain ⟨T,ht,ha⟩ := exists_normal (ne_zero_of_dvd_ne_zero hne hrf)
  have hpt : ¬P ∣ T := by
    intro h
    apply hi.not_isUnit
    apply hsq P
    rw [he]
    exact mul_dvd_mul dvd_rfl (h.trans ha.symm.dvd)
  exact vertical_common hs hi hpt ((hg.of_dvd hne hpf).window hp)
    ((hg.of_dvd hne (ha.symm.dvd.trans hrf)).window ht) hm hd hr hx
    (hy.trans (ha.map _).dvd)

theorem geometric_descent [CharZero K]
    (hb : GeometricToricBertini (AlgebraicClosure K) n A)
    (hs : 3 ≤ s) (hs' : s ≤ n) (hD : 2 ≤ D)
    (hf : FullRank F) (hd : d ≠ 0) (hd' : radius d ≤ D)
    (hw : WidthBound D F)
    (hp : ∀ L : Mat s, L.det ≠ 0 →
      (planeColumns d r).mulVecLin.range ≤ L.mulVecLin.range → Irreducible (pull L F))
    (hr : NoShortRelation (D^descentExp n A) r) :
    FibrePrime (chartPull (planeColumns d r) F) := by
  have hi : Irreducible F := by
    rw [← pull_one F]
    apply hp _ (by simp)
    rintro _ ⟨u,rfl⟩
    exact ⟨_,one_mulVec _⟩
  let m := modulus hf
  have hm : 0 < m := (Smith.uniform_list_second.{_,0,0} (F := F) (by omega) hf).1
  have hsize : m ≤ s.factorial * D^s := modulus_bound (by omega) hf
    (fun u hu v hv i => (inBox_radius _ i).trans (hw u hu v hv))
  obtain ⟨hl,hcover,hsep⟩ := descent_bounds hs' hD hsize hm A
  have hshort (B : ℕ) (hB : B ≤ D^descentExp n A) : NoShortRelation B r :=
    fun u hu hb => hr _ hu fun i => (hb i).trans hB
  have hne := pull_ne_zero (scale_det s hm.ne')
    ((geometric_eq_zero_iff F).not.mpr hi.ne_zero)
  obtain ⟨l,hfac⟩ := exists_factoring hne
  have hsq := squarefree_cover (scale_det s hm.ne') (squarefree_geometric hi)
  have hbound := hw.geometric_power m
  refine plane_descent hm.ne' hp hfac (horizontal_chart hw hf hd (hshort _ hl)) ?_ ?_
  · intro P hP
    have hdiv := (Multiset.dvd_prod hP).trans hfac.1.symm.dvd
    have hpi := (hfac.2 P hP).1
    have hg := Nat.le_mul_of_pos_left D hm
    exact hb s (m*D) hs hs' (hD.trans hg) P r d
      (geometric_power_rank hi hf hm.ne' hpi hdiv)
      (geometric_power_stable hi hf rfl hm.ne' hpi hdiv)
      (hbound.of_dvd hne hdiv) hd (hd'.trans hg) (hshort _ hcover)
  · intro P hP R he
    obtain ⟨hpi,hpn⟩ := hfac.2 P hP
    exact separate_complement (by omega) hpi hpn hne hsq he hbound
      (by positivity) hd' (hshort _ hsep)

end Toric

theorem GeometricToricBertini.descend {K : Type*} [Field K] [CharZero K] {n A : ℕ}
    (h : GeometricToricBertini (AlgebraicClosure K) n A) :
    ToricBertiniBound K n (descentExp n A) := by
  intro s D hs hs' hD G r d hf hd hd' hw hstable hr
  by_cases h₂ : s = 2
  · subst s
    apply toric_binary hf hd hd' hstable
    intro v hv hb
    apply hr _ hv
    exact fun i => (hb i).trans (Nat.le_self_pow (by unfold descentExp; omega) _)
  exact (geometric_descent h (by omega) hs' hD hf hd hd' hw (pair_pull hstable) hr).irreducible

end Schinzel
