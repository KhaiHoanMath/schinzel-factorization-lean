module

public import Schinzel.ArchFrame

@[expose] public section

/-!
# Constructing the local data simultaneously at all embeddings
-/

namespace Schinzel.Arch
open Real Finset

variable {ι : Type*} {L : Type*} [Field L]

structure Prepared (s u : Finset ι) (n : ι → ℤ) (c : ι → ℂ) (N C H B : ℝ) : Prop where
  dir : Direction s n c N C H
  block : u ⊂ s
  nonempty : u.Nonempty
  base : 1 ≤ B
  mass : (s.card:ℝ) * (1+C)^2 * exp (2*C) ≤ exp B
  gap : ∃ g K : ℝ, 0 < g ∧ 1 ≤ K ∧ 2*(1+C) ≤ g*K ∧
    (∀ i ∈ u, ∀ j ∈ s, j ∉ u → g ≤ ‖freq n N i - freq n N j‖) ∧
    K^(s.card-1) * (s.card.factorial:ℝ) ≤ exp B

variable {s u : Finset ι} {n e : ι → ℤ} {c : ι → ℂ} {N C H B : ℝ}
variable {V : Finset (Mark ι)} {v : ι → L}

theorem Prepared.log_card_le (h : Prepared s u n c N C H B) : log s.card ≤ B := by
  have hc := h.dir.pos
  apply (log_le_iff_le_exp (Nat.cast_pos.mpr h.dir.terms_pos)).mpr
  exact ((le_mul_of_one_le_right (Nat.cast_nonneg s.card)
    (show (1:ℝ) ≤ (1+C)^2 from one_le_pow₀ (by linarith))).trans
      (le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr (by positivity)))).trans h.mass

theorem Prepared.mass_bound (h : Prepared s u n c N C H B) (v : ι → L) (e : ι → ℤ)
    (σ : L →+* ℂ) :
    (∑ i ∈ s, ‖σ (v i)‖) * (1+C)^2 * exp (2*C) ≤ exp (budget s u v e B σ) := by
  let A := budget s u v e B σ
  have hm : ∑ i ∈ s, ‖σ (v i)‖ ≤ s.card * exp (A-B) := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun i hi => budget_term σ u v e B i hi
  calc
    _ ≤ s.card * exp (A-B) * (1+C)^2 * exp (2*C) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (by positivity)) (by positivity)
    _ = s.card * (1+C)^2 * exp (2*C) * exp (A-B) := by ring
    _ ≤ exp B * exp (A-B) := by gcongr; exact h.mass
    _ = _ := by rw [← exp_add,add_sub_cancel]

theorem Prepared.root (h : Prepared s u n c N C H B) (fr : Frame s n e c N C H B V)
    (σ : L →+* ℂ) {x : ℂ} (hx : x ≠ 0) (hz : ∑ i ∈ s, terms n c x i = 0)
    (hn : normalized s n c N x ≠ 0) (hterms : ∀ i, σ (v i) = terms n c x i)
    (hu : ∑ i ∈ u, v i ≠ 0) (he : ∑ i ∈ s, v i * (e i:L) ≠ 0) :
    RootData s n c N C H (budget s u v e B σ) x V := by
  have hb := budget_ge s u v e B σ
  have hA := h.base.trans hb
  refine ⟨hA,hx,hz,hn,fun hlarge => ?_⟩
  have hwe := budget_weighted σ u B he
  simp only [map_sum,map_mul,map_intCast,hterms] at hwe
  obtain ⟨q,hq,hl⟩ := fr.select hwe (zero_le_one.trans hA) hlarge hn
  obtain ⟨g,K,hg,hK,hgap,hsep,hsize⟩ := h.gap
  refine ⟨q,⟨fr.offset _ hq,fr.width _ hq,fr.indices _ hq,fr.frequencies _ hq,hl,?_,
    u,g,K,hg,hK,hgap,h.block.1,hsep,hsize.trans (exp_le_exp.mpr hb),?_⟩,fr.cover _ hq⟩
  · simpa only [hterms] using h.mass_bound v e σ
  · simpa only [map_sum,hterms] using budget_block σ s e (zero_le_one.trans h.base) hu

end Schinzel.Arch
