module

public import Schinzel.GridAssigned
public import Schinzel.FibrePatchAssign

@[expose] public section

/-!
# A common labelling for the divisors of the plane specialization

Construct the grid using the first cover, then select the roots of H.
Only after this choice do we pass to smaller minors for each q. The
minor may depend on q. Its labels, logarithms and grid angles are all
inherited from the same assignment.
-/

namespace Schinzel
open Polynomial NumberField Real Finset Grid

variable {K : Type*} [Field K] [NumberField K]
  {F G : Polynomial (K[X])} {H : K[X]} {B L n d N Q : ℕ}
  {M C₀ : ℝ} {v : InfinitePlace K}

/-- The grid of the ambient specialization is S. Its retained part is
indexed by T. -/
structure IndexedDivisor (F G : Polynomial (K[X])) (H : K[X]) (B L n d : ℕ)
    (M C₀ : ℝ) (v : InfinitePlace K) where
  z : Fin d → ℂ
  injective : Function.Injective z
  nonzero : ∀ i, z i ≠ 0
  root : ∀ i, H.eval₂ v.embedding (z i) = 0
  J : ℕ
  P : ℕ
  δ : ℝ
  ε : ℝ
  b : ℕ → ℕ
  g : Fin J × Fin P → Fin n → ℂ → ℂ
  S : Finset (Fin n × ZMod B)
  patch : ↥S → Fin J × Fin P
  t : ↥S → ℂ
  count : (1 - patchLossConstant C₀ * (1/M)) * n * B ≤ (S.card : ℝ)
  geometry :
    let w := 1 / ((L:ℝ)*M)
    let u := w / M^2
    let η := u / M
    GridAssignment (F.map (mapRingHom v.embedding)) b δ ε η η g S patch t ∧
      PatchLogs (F.map (mapRingHom v.embedding)) b δ ε (3*u) w M g ∧
      0 < J ∧ 0 < P ∧ J*δ = 2*π ∧ P*ε = δ ∧ w ≤ δ ∧ δ ≤ 2*w ∧ u ≤ ε ∧ ε ≤ 2*u
  T : Finset (Fin d)
  label : ↥T ↪ ↥S
  missed : d - T.card ≤ n*B - S.card + 2*L
  agree : ∀ j, fibreExp (t (label j)) = z j
  regular : ∀ j ∈ T, G.map (eval₂RingHom v.embedding (z j)) ≠ 0
  radial : (∑ j ∈ T, |log ‖z j‖|) ≤ 2 * (Module.finrank ℚ K : ℝ) *
    (d * (max 0 (planeCoefficientHeight G) / ((B : ℝ) - L)))

/-- The finite determinant assertion after restricting the columns to the
common index set. -/
def IndexedDivisor.LargeMinor (D : IndexedDivisor F G H B L n d M C₀ v) (N q : ℕ) : Prop :=
  ∃ (I : Finset (Fin d)) (u : ↥I ↪ CoverIndices d n L q), I ⊆ D.T ∧
    d - I.card ≤ n*q*(4*(L+q+1)+1) + (d - D.T.card) ∧
    (indexedCoverMatrix B n L q G v v.embedding D.z I u).det ≠ 0 ∧
    d * log N - (Module.finrank ℚ K : ℝ) *
      (d * log N - discriminantHeight H + 2*d*planeCoefficientHeight G) -
      2 * ((d - I.card : ℕ) : ℝ) * log d ≤
        2 * log ‖(indexedCoverMatrix B n L q G v v.embedding D.z I u).det‖

theorem IndexedDivisor.angular (D : IndexedDivisor F G H B L n d M C₀ v) (j : ↥D.T) :
    |(D.t (D.label j)).re / (2 * π) - (D.label j).val.2.val / (B : ℝ)| ≤ 1 / B :=
  D.geometry.1.angular (D.label j)

/-- §§4.2–4.4. The hypotheses refer only to the two plane equations, H,
their sizes and the indicated finite list of irreducible covers. -/
theorem PlaneData.indexed_family (D : PlaneData F G H B L n d)
    (hs : Squarefree H) (h0 : H.coeff 0 ≠ 0) (hd : 0 < d) (hN : d ≤ N)
    (v : InfinitePlace K) (hx : ¬ Polynomial.C X ∣ F)
    (hL : 0 < L) (hM : 12 ≤ M) (hB : (L:ℝ)*M^6 ≤ B)
    (hC : 0 ≤ C₀) (hh : (Module.finrank ℚ K : ℝ) * planeCoefficientHeight G ≤ C₀)
    (hQ : 0 < Q) (hc : ∀ q, 0 < q → q ≤ Q →
      Irreducible (bivariateLaurent (coverPoly (B%q) q F))) :
    ∃ D' : IndexedDivisor F G H B L n d M C₀ v,
      ∀ q, 0 < q → q ≤ Q → D'.LargeMinor N q := by
  have hn := D.degree
  subst n
  let _ : NeZero B := ⟨(hL.trans D.gap).ne'⟩
  obtain ⟨z, hz, hnz, hr, hmat⟩ := D.cover_family hs h0 hd hN v hc
  obtain ⟨J, P, δ, ε, b, g, S, patch, t, hcount, hg⟩ := assign_grid_plane
    v.embedding D.ambient D.bound D.factor hx D.constant D.pos (hc 1 (by decide) hQ)
    hL hM hB hC hh
  obtain ⟨T, e, ht, he, hreg, hrad⟩ := D.retain_labels hs h0 v.embedding z hz hr
    univ (fun a => fibreExp (t a)) hg.1.injective.injOn (fun a _ => hg.1.eval₂ a)
  rw [card_univ, Fintype.card_coe] at ht
  exact ⟨⟨z, hz, hnz, hr, J, P, δ, ε, b, g, S, patch, t, hcount, hg, T, e, ht,
    fun j => (he j).2, hreg, hrad⟩, fun q hq hu => hmat q hq hu T⟩

end Schinzel
