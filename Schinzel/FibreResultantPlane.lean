module

public import Schinzel.FibreResultantInduction
public import Schinzel.FibreCountPlane
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

@[expose] public section

/-!
# The total branch deficit over a family of parameter domains

Choose all parameters over zeros of the derivative resultant or of the
constant coefficient. Injectivity on each domain lets us sum the losses
over their images in the x-plane. The overlap bound in that plane now
gives the estimate D (4n − 1) L for the number of discarded branches.
-/

namespace Schinzel
open Polynomial Set
open scoped Classical

theorem fibre_exp_injOn (a : ℂ) {r : ℝ} (hr : r ≤ Real.pi) :
    Set.InjOn (fun z : ℂ => Complex.exp (z * Complex.I)) (Metric.ball a r) := by
  have hb (z : ℂ) (hz : z ∈ Metric.ball a r) :
      -Real.pi < (z * Complex.I - a * Complex.I).im ∧
      (z * Complex.I - a * Complex.I).im < Real.pi := by
    apply abs_lt.mp
    refine (Complex.abs_im_le_norm _).trans_lt ?_
    rw [← sub_mul, norm_mul, Complex.norm_I, mul_one, ← dist_eq_norm]
    exact (Metric.mem_ball.mp hz).trans_le hr
  intro x hx y hy h
  have he : Complex.exp (x * Complex.I - a * Complex.I) =
      Complex.exp (y * Complex.I - a * Complex.I) := by
    rw [Complex.exp_sub, Complex.exp_sub, show Complex.exp (x * Complex.I) = _ from h]
  have hm := Complex.exp_inj_of_neg_pi_lt_of_le_pi (hb x hx).1 (hb x hx).2.le
    (hb y hy).1 (hb y hy).2.le he
  exact mul_right_cancel₀ Complex.I_ne_zero (sub_left_inj.mp hm)

variable {A : Polynomial (ℂ[X])} {φ : ℂ → ℂ} {V : Set ℂ} {m : ℕ}

theorem FibreSections.le_degree (hw : FibreSections A φ V m) (hne : V.Nonempty)
    (hp : ∀ x, A.map (evalRingHom x) ≠ 0) : m ≤ A.natDegree := by
  obtain ⟨z, _, hi, hr⟩ := hw
  obtain ⟨t,ht⟩ := hne
  let f := A.map (evalRingHom (φ t))
  have hs : Finset.univ.image (fun i => z i t) ⊆ f.roots.toFinset := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact Multiset.mem_toFinset.mpr ((mem_roots (hp _)).mpr (hr i t ht).2)
  have h := Finset.card_le_card hs
  rw [Finset.card_image_of_injective _ (hi t ht), Finset.card_univ, Fintype.card_fin] at h
  exact h.trans (f.roots.toFinset_card_le.trans ((card_roots' f).trans natDegree_map_le))

private theorem fibre_bad_parameters (hA : fibreExceptional A ≠ 0)
    (hinj : Set.InjOn φ V) :
    ∃ S : Finset ℂ, (∀ t ∈ S, t ∈ V) ∧
      ∀ t ∈ V, t ∉ S → (fibreExceptional A).eval (φ t) ≠ 0 := by
  let R := (fibreExceptional A).roots.toFinset
  let B := {t ∈ V | (fibreExceptional A).eval (φ t) = 0}
  have hb : B.Finite := by
    refine Set.Finite.of_injOn (f := φ) ?_ (hinj.mono (show B ⊆ V from fun _ h => h.1))
      R.finite_toSet
    intro t ht
    exact Multiset.mem_toFinset.mpr ((mem_roots hA).mpr ht.2)
  exact ⟨hb.toFinset, fun _ h => (hb.mem_toFinset.mp h).1,
    fun _ ht hn h => hn (hb.mem_toFinset.mpr ⟨ht, h⟩)⟩

variable {K ι : Type*} [Field K] [CharZero K] {F G : Polynomial (K[X])} {L B D : ℕ}

/-- The branch count of Section 4.4, including the existence of the
holomorphic branches, over any complex embedding of the ground field. -/
theorem fibre_sections_plane (ψ : K →+* ℂ) (hg : G ≠ 0) (hL : ∀ i, (G.coeff i).natDegree ≤ L)
    (hdvd : F ∣ G) (hx : ¬ C X ∣ F) (h₀ : F.coeff 0 ≠ 0) (hd : 0 < F.natDegree)
    (hi : Irreducible (bivariateLaurent (coverPoly (B % 1) 1 F)))
    (T : Finset ι) (U : ι → Set ℂ) (φ : ℂ → ℂ)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ i, Convex ℝ (U i)) (hne : ∀ i, (U i).Nonempty)
    (ha : ∀ i, AnalyticOnNhd ℂ φ (U i)) (hinj : ∀ i, Set.InjOn φ (U i))
    (hov : ∀ x, (T.filter fun i => x ∈ φ '' (U i)).card ≤ D) :
    ∃ b : ι → ℕ, (∀ i, b i ≤ F.natDegree ∧
      FibreSections (F.map (mapRingHom ψ)) φ (U i) (F.natDegree - b i)) ∧
      (∑ i ∈ T, b i) ≤ D * ((4*F.natDegree - 1)*L) := by
  let H := F.map (mapRingHom ψ)
  have hψ : Function.Injective (mapRingHom ψ) := Polynomial.map_injective ψ ψ.injective
  have hdeg : H.natDegree = F.natDegree := natDegree_map_eq_of_injective hψ F
  have hI := fibre_of_cover_one hi
  have hP := fibre_laurent_primitive hI hx h₀ hd
  have hp (x : ℂ) : H.map (evalRingHom x) ≠ 0 := fibre_not_identically_zero_map ψ hP x
  have hE : fibreExceptional H ≠ 0 := by
    apply mul_ne_zero (fibre_resultant_ne_zero_map ψ hI h₀ hd)
    unfold H
    rw [coeff_map]
    exact (map_ne_zero_iff _ hψ).mpr h₀
  choose S hs hr using fun i => fibre_bad_parameters hE (hinj i)
  choose m hm hsec using fun i => fibre_sections_finite (S i) (hd.trans_eq hdeg.symm)
    (ho i) (hc i) (hne i) (ha i) (hs i) (hr i) (fun _ _ => hp _)
  refine ⟨fun i => F.natDegree - m i, ?_, ?_⟩
  · intro i
    have hle := ((hsec i).le_degree (hne i) hp).trans_eq hdeg
    exact ⟨Nat.sub_le .., by rw [Nat.sub_sub_self hle]; exact hsec i⟩
  have hImage (x : ℂ) : (T.filter fun i => x ∈ (S i).image φ).card ≤ D := by
    refine (Finset.card_le_card ?_).trans (hov x)
    intro i hi'
    obtain ⟨hit, hxi⟩ := Finset.mem_filter.mp hi'
    obtain ⟨t, ht, hxt⟩ := Finset.mem_image.mp hxi
    exact Finset.mem_filter.mpr ⟨hit, t, hs i t ht, hxt⟩
  refine le_trans ?_ (fibreLoss_plane ψ hg hL hdvd hx h₀ hd hi T
    (fun i => (S i).image φ) hImage)
  apply Finset.sum_le_sum
  intro i _
  have h := hm i
  rw [hdeg] at h
  have hinji : Set.InjOn φ (S i) := (hinj i).mono (fun t ht => hs i t ht)
  rw [Finset.sum_image hinji]
  exact Nat.sub_le_iff_le_add'.mpr h

end Schinzel
