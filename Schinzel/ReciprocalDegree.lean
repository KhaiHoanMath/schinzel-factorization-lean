module

public import Schinzel.ReciprocalPrime
public import Schinzel.CoreWidth

@[expose] public section

/-!
# The large factor on a nonreciprocal stable line

A partial reciprocal test leaves exactly one nonreciprocal irreducible
factor of a nonreciprocal polynomial, with multiplicity one. The rest
of the polynomial divides the inverted equation. The common-divisor
estimate bounds the entire remaining degree, including multiplicities.
-/

noncomputable section
namespace Schinzel
open LaurentPolynomial
open scoped Polynomial

variable {K : Type*} [Field K] {P A B : LaurentPolynomial K}

private theorem reverse_twice (P : LaurentPolynomial K) :
    RankOne.power (-1) (RankOne.power (-1) P) = P := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h k => simp only [map_add, h, k]
  | single i x =>
    rw [single_eq_C_mul_T, map_mul, RankOne.power_C, RankOne.power_T,
      map_mul, RankOne.power_C, RankOne.power_T, neg_one_mul, neg_one_mul, neg_neg]

private theorem reciprocal_of_dvd_reverse (h : P ∣ RankOne.power (-1) P) : Reciprocal P :=
  dvd_dvd_iff_associated.mp ⟨h, by
    have he := map_dvd (RankOne.power (-1)) h
    rwa [reverse_twice] at he⟩

private theorem reciprocal_transport (h : Reciprocal A) (he : Associated A B) :
    Reciprocal B := he.symm.trans (h.trans (he.map _))

private theorem reciprocalSplit_transport (h : ReciprocalSplit A) (he : Associated A B) :
    ReciprocalSplit B := by
  rintro X Y rfl
  obtain ⟨u,hu⟩ := he.symm
  rw [mul_assoc] at hu
  exact (h X _ hu.symm).imp_right fun hr =>
    reciprocal_transport hr (associated_mul_unit_left _ _ u.isUnit)

private theorem exists_nonreciprocal_factor (h : ¬ Reciprocal P) :
    ∃ A : LaurentPolynomial K, Irreducible A ∧ ¬ Reciprocal A ∧ A ∣ P := by
  let _ := laurent_pid K
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (h (by simp [Reciprocal])).elim
  | unit u hu => exact (h (reciprocal_of_dvd_reverse hu.dvd)).elim
  | mul a i _ hi ih =>
    by_cases hr : Reciprocal i
    · have ha : ¬ Reciprocal a := by
        intro hx
        exact h (by rw [Reciprocal, map_mul]; exact hr.mul_mul hx)
      obtain ⟨Q,hQ,hN,hD⟩ := ih ha
      exact ⟨Q,hQ,hN,hD.trans (dvd_mul_left _ _)⟩
    exact ⟨i,hi,hr,dvd_mul_right _ _⟩

/-- Once a nonreciprocal irreducible has been removed, every divisor
of the cofactor is reciprocal. In particular the factor removed cannot
occur again. -/
theorem ReciprocalSplit.cofactor (h : ReciprocalSplit (A * B)) (ha : Irreducible A)
    (hn : ¬ Reciprocal A) (hb : B ≠ 0) :
    ∀ Q, Q ∣ B → Reciprocal Q := by
  let _ := laurent_pid K
  have hd : ¬ A ∣ RankOne.power (-1) A := fun he => hn (reciprocal_of_dvd_reverse he)
  have hr := (h A B rfl).resolve_left hn
  have key (Q) (hq : Q ∣ B) (hne : ¬ Reciprocal Q) :
      A ∣ RankOne.power (-1) Q := by
    obtain ⟨R, hR⟩ := hq
    have hnR : ¬ Reciprocal R := by
      intro hrec
      rw [hR, Reciprocal, map_mul] at hr
      exact hne (hr.of_mul_right hrec (right_ne_zero_of_mul (hR ▸ hb)))
    have hx := (h (A * Q) R (by rw [hR, mul_assoc])).resolve_right hnR
    rw [Reciprocal, map_mul] at hx
    exact (ha.prime.dvd_or_dvd ((dvd_mul_right A Q).trans hx.dvd)).resolve_left hd
  intro Q hq
  by_contra hne
  have h₁ := (key Q hq hne).trans ((map_dvd _ hq).trans hr.symm.dvd)
  exact hd (key A h₁ hn)

/-- Factor the ordinary representative, keeping the reciprocal cofactor
with all of its multiplicities. -/
theorem ReciprocalSplit.ordinary {f : K[X]} (h : ReciprocalSplit f.toLaurent)
    (hc : f.coeff 0 ≠ 0) (hn : ¬Reciprocal f.toLaurent) :
    ∃ q g : K[X], f = q * g ∧ q.coeff 0 ≠ 0 ∧ g.coeff 0 ≠ 0 ∧
      Irreducible q ∧ ¬Reciprocal q.toLaurent ∧
      (∀ Q, Q ∣ g.toLaurent → Reciprocal Q) := by
  obtain ⟨A,ha,hna,hd⟩ := exists_nonreciprocal_factor hn
  obtain ⟨q,hq,hqc,he⟩ := RankOne.ordinary_representative ha
  obtain ⟨g,rfl⟩ := (RankOne.toLaurent_dvd_iff hqc).mp (he.symm.dvd.trans hd)
  have hg : g.coeff 0 ≠ 0 := by
    change Polynomial.constantCoeff (q*g) ≠ 0 at hc
    rw [map_mul] at hc
    exact right_ne_zero_of_mul hc
  have hne : ¬ Reciprocal q.toLaurent := fun ht => hna (reciprocal_transport ht he.symm)
  rw [map_mul] at h
  exact ⟨q,g,rfl,hqc,hg,hq,hne,h.cofactor (he.irreducible ha) hne
    (by apply Polynomial.toLaurent_ne_zero.mpr; rintro rfl; simp at hg)⟩

variable [NumberField K] {n : ℕ} {J : Laurent K n}

/-- On stable lines away from finitely many hyperplanes, the unique
nonreciprocal factor accounts for an arbitrarily large proportion of
the degree of the core. -/
theorem FlipLines.dominant_factor (h : FlipLines K n) (hn : 2 ≤ n)
    (hj : Irreducible J) (hr : FullRank J) (hne : ¬Associated J (mirror J)) (D : ℕ) :
    Outside (fun a => StableAlong J a → ∃ q g : K[X], q.coeff 0 ≠ 0 ∧ g.coeff 0 ≠ 0 ∧
      Irreducible q ∧ ¬Reciprocal q.toLaurent ∧ (∀ Q, Q ∣ g.toLaurent → Reciprocal Q) ∧
      Associated (core (spec a J)) (q*g).toLaurent ∧ D * g.natDegree < q.natDegree) := by
  have hnd : ¬ J ∣ mirror J := by
    intro hd
    exact hne (dvd_dvd_iff_associated.mp ⟨hd, by simpa using map_dvd mirror hd⟩)
  have hz : Outside (fun a => spec a J ≠ 0) :=
    ⟨collisionSet J, fun _ => spec_ne_zero hj.ne_zero⟩
  obtain ⟨C,hC,hw⟩ := hr.core_width hn hj
  have hbound := outside_common_degree (show 0 < n by omega) hj hnd
    (show 0 < C * (D+1) from Nat.mul_pos hC (Nat.succ_pos _))
  have hsep := outside_core_not_dvd hn hj hr hnd
  refine ((h J hj hr).and (hz.and (hw.and (hsep.and hbound)))).mono ?_
  rintro a ⟨hs,ha,⟨f,hc,hf,hwidth⟩,hsep,hbound⟩ hstable
  have hdf := hf.symm.dvd.trans (isCore_core ha).dvd
  have hnon : ¬ Reciprocal f.toLaurent := by
    intro hrec
    apply hsep
    rw [spec_mirror]
    exact hf.dvd.trans (hrec.dvd.trans (map_dvd _ hdf))
  obtain ⟨q,g,rfl,hqc,hgc,hq,hqn,hg⟩ := (reciprocalSplit_transport (hs hstable) hf).ordinary hc hnon
  have hgd : g.toLaurent ∣ spec a J := dvd_trans (by rw [map_mul]; exact dvd_mul_left ..) hdf
  have hgd' : g.toLaurent ∣ spec a (mirror J) := by
    rw [spec_mirror]
    exact (hg _ dvd_rfl).dvd.trans (map_dvd _ hgd)
  have hlt := (hbound g hgc hgd hgd').trans_le hwidth
  rw [Nat.mul_assoc, Polynomial.natDegree_mul hq.ne_zero (by rintro rfl; simp at hgc)] at hlt
  have hsmall := Nat.lt_of_mul_lt_mul_left hlt
  rw [Nat.add_mul, one_mul] at hsmall
  exact ⟨q,g,hqc,hgc,hq,hqn,hg,hf,by omega⟩

end Schinzel
