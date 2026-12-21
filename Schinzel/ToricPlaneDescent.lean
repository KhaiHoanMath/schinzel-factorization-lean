module

public import Schinzel.ToricPlaneOrbit
public import Schinzel.ToricSeparation
public import Schinzel.GeometricComplement
public import Schinzel.NormDisjoint

@[expose] public section

/-!
# Descent of an irreducible generic fibre through a scalar cover

Each horizontal factor in a putative splitting meets the image of
some geometric component upstairs. By transitivity it meets all of
them. The two factors cannot meet the same component, since that
component has just one horizontal factor, with multiplicity one,
and the complementary product does not contain that factor.
-/

namespace Schinzel.Toric

open Matrix

variable {K : Type*} [Field K] {s m : ℕ} {V : Rect s 2} {F : Laurent K s}

theorem squarefree_cover [CharZero K] {U : Mat s} (hu : U.det ≠ 0)
    (hf : Squarefree F) : Squarefree (pull U F) := by
  let _ := laurent_ufd K s
  induction F using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hf.ne_zero rfl).elim
  | unit x hx => exact (hx.map _).squarefree
  | mul a i _ hi ih =>
    rw [map_mul]
    refine squarefree_mul_iff.mpr ⟨?_,squarefree_pull hu hi,ih hf.of_mul_right⟩
    have hia := hi.isRelPrime_iff_not_dvd.mp (IsRelPrime.of_squarefree_mul hf)
    exact WfDvdMonoid.isRelPrime_of_no_irreducible_factors
      (fun h => pull_ne_zero hu hi.ne_zero h.1)
      (fun _ hj hd => factor_not_dvd_pull hu hi hia hj hd)

private theorem exclusive {P R X Y : Laurent K 2}
    (he : P * R = X * Y) (hp : FibrePrime P)
    (hsep : ∀ A, A ∣ P → A ∣ R → Vertical A)
    (hx : Shares P X) (hy : Shares P Y) : False := by
  let _ := laurent_ufd K 2
  obtain ⟨A,ha,hva,hap,hax⟩ := hx
  obtain ⟨B,hb,hvb,hbp,hby⟩ := hy
  obtain ⟨C,hc⟩ := hap
  have hv := (hp.2 A C hc).resolve_left hva
  have hpn : P ≠ 0 := fun h => hp.1 (h ▸ vertical_zero)
  have hcn : C ≠ 0 := right_ne_zero_of_mul (hc ▸ hpn : A*C ≠ 0)
  have hba := (hb.prime.dvd_or_dvd (hc ▸ hbp : B ∣ A*C)).resolve_right
    (fun h => hvb (hv.of_dvd hcn h))
  have hxy : A * A ∣ P * R := by
    rw [he]
    exact mul_dvd_mul hax ((hb.dvd_symm ha hba).trans hby)
  rw [hc,mul_assoc] at hxy
  have har := (ha.prime.dvd_or_dvd ((mul_dvd_mul_iff_left ha.ne_zero).mp hxy)).resolve_left
    (fun h => hva (hv.of_dvd hcn h))
  exact hva (hsep A ⟨C,hc⟩ har)

variable [CharZero K] {l : Multiset (Laurent (AlgebraicClosure K) s)}

private theorem shares_member (hl : Factoring (pull (scale s m) (geometric F)) l)
    (hm : m ≠ 0) {X : Laurent K 2} (hx : ¬ Vertical X) (hd : X ∣ chartPull V F) :
    ∃ P ∈ l, Shares (chartPull V P) (liftPower m X) := by
  let _ := laurent_ufd (AlgebraicClosure K) 2
  obtain ⟨A,ha,hv,hax⟩ := exists_horizontal (liftPower_horizontal hm hx)
  have hd' : liftPower m X ∣ liftPower m (chartPull V F) :=
    _root_.map_dvd _ ((geometric_dvd_geometric_iff _ _).mpr hd)
  rw [liftPower_chart] at hd'
  have hprod := (hax.trans hd').trans (hl.1.map (chartPull V)).dvd
  rw [map_multiset_prod] at hprod
  obtain ⟨P,hp,hdp⟩ := ha.prime.exists_mem_multiset_map_dvd hprod
  exact ⟨P,hp,A,ha,hv,hdp,hax⟩

theorem plane_descent (hm : m ≠ 0)
    (hf : ∀ A : Mat s, A.det ≠ 0 → V.mulVecLin.range ≤ A.mulVecLin.range →
      Irreducible (pull A F))
    (hl : Factoring (pull (scale s m) (geometric F)) l)
    (h0 : ¬ Vertical (chartPull V F))
    (hprim : ∀ P ∈ l, FibrePrime (chartPull V P))
    (hsep : ∀ P ∈ l, ∀ R, pull (scale s m) (geometric F) = P*R →
      ∀ A, A ∣ chartPull V P → A ∣ chartPull V R → Vertical A) :
    FibrePrime (chartPull V F) := by
  refine ⟨h0,?_⟩
  intro X Y hxy
  by_contra! h
  obtain ⟨P,hp,hx⟩ := shares_member hl hm h.1 (show X ∣ chartPull V F by
    rw [hxy]; exact dvd_mul_right _ _)
  obtain ⟨Q,hq,hy⟩ := shares_member hl hm h.2 (show Y ∣ chartPull V F by
    rw [hxy]; exact dvd_mul_left _ _)
  obtain ⟨ζ,hζ⟩ := root_of_order (K := K) hm
  have hy' : Shares (chartPull V P) (liftPower m Y) := by
    refine one_orbit hm hζ hf hl (fun T => Shares (chartPull V T) (liftPower m Y))
      ?_ ?_ Q hq P hp hy
    · intro t T
      rw [chart_deck]
      exact Shares.fixed_iff _ (fun B => (deck_twist _ _ B).support.symm) (deck_pull ζ t hζ _)
    · intro σ T
      rw [← conjugation_chart]
      exact Shares.fixed_iff _ (support_conjugation σ)
        (by rw [liftPower,conjugation_pull,conjugation_geometric])
  obtain ⟨R,hR⟩ := (Multiset.dvd_prod hp).trans hl.1.symm.dvd
  refine exclusive ?_ (hprim P hp) (hsep P hp R hR) hx hy'
  rw [← map_mul,← hR,← liftPower_chart,hxy,liftPower,geometric_mul,map_mul]
  rfl

end Schinzel.Toric
