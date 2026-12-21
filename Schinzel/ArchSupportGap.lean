module

public import Schinzel.ArchPrepare

@[expose] public section

/-!
# A separated block from the width of the support

If every nontrivial cut of a finite set has an edge of length less
than g across it, the diameter is at most the cardinality times g.
For full affine rank this would contradict the lower bound for the
width of the specialized support.
-/

namespace Schinzel.Arch
open Finset Real

variable {ι : Type*} {s : Finset ι} {a : ι → ℂ} {g : ℝ}

theorem separated_block (hg : 0 < g)
    (h : ∃ i ∈ s, ∃ j ∈ s, s.card*g < ‖a i - a j‖) :
    ∃ u ⊂ s, u.Nonempty ∧ ∀ i ∈ u, ∀ j ∈ s, j ∉ u → g ≤ ‖a i - a j‖ := by
  classical
  obtain ⟨i,hi,j,hj,hij⟩ := h
  let U := s.powerset.filter (fun u => i ∈ u ∧ ∀ k ∈ u, ‖a i-a k‖ ≤ u.card*g)
  have hne : U.Nonempty := by
    refine ⟨{i},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hi),by simp [hg.le]⟩⟩
  obtain ⟨u,hu,hm⟩ := exists_max_image U card hne
  obtain ⟨hs,hi',hu'⟩ := mem_filter.mp hu
  have hsub := mem_powerset.mp hs
  have hproper : u ⊂ s := by
    refine ⟨hsub,fun he => hij.not_ge ?_⟩
    exact (hu' j (he hj)).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card hsub)) hg.le)
  refine ⟨u,hproper,⟨i,hi'⟩,fun k hk v hv hv' => ?_⟩
  by_contra! hlt
  have hu'' : insert v u ∈ U := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hv hsub),mem_insert_of_mem hi',?_⟩
    intro l hl
    rw [card_insert_of_notMem hv',Nat.cast_succ]
    rcases mem_insert.mp hl with rfl|hl
    · exact (norm_sub_le_norm_sub_add_norm_sub _ (a k) _).trans
        (by linarith only [hu' k hk,hlt])
    · linarith only [hu' l hl,hg]
  have h' := hm _ hu''
  rw [card_insert_of_notMem hv'] at h'
  omega

theorem freq_distance (n : ι → ℤ) {N : ℝ} (hN : 0 < N) (i j : ι) :
    ‖freq n N i - freq n N j‖ = (↑(n i - n j).natAbs:ℝ)/N := by
  rw [freq,freq,← sub_div,← Int.cast_sub,norm_div,Complex.norm_intCast,Complex.norm_real,
    Real.norm_of_nonneg hN.le]
  have h : |((n i - n j:ℤ):ℝ)| = (↑(n i - n j).natAbs:ℝ) := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  rw [h]

variable {m : ℕ} {F : Laurent ℚ m}

theorem full_rank_gap (hf : FullRank F) (hs : F.coeff.support.Nonempty) :
    ∃ g : ℝ, 0 < g ∧ ∀ a : Vec m, 1 ≤ (radius a:ℝ) →
      ∃ u ⊂ F.coeff.support, u.Nonempty ∧
        ∀ i ∈ u, ∀ j ∈ F.coeff.support, j ∉ u →
          g ≤ ‖freq (line a) (radius a) i - freq (line a) (radius a) j‖ := by
  obtain ⟨D,hD,hbound⟩ := hf.radius_bound
  let s := F.coeff.support
  have ht : 0 < (s.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
  let g : ℝ := 1/(2*D*s.card)
  have hg : 0 < g := by unfold g; positivity
  refine ⟨g,hg,fun a hN => separated_block hg ?_⟩
  let dist (p : Vec m × Vec m) := (line a p.1 - line a p.2).natAbs
  obtain ⟨⟨i,j⟩,hij,hmax⟩ := exists_max_image _ dist (hs.product hs)
  have hd := hbound a (dist (i,j)) fun k hk l hl => hmax (k,l) (mem_product.mpr ⟨hk,hl⟩)
  have hd' : (radius a:ℝ) ≤ D * (↑(line a i - line a j).natAbs:ℝ) := by exact_mod_cast hd
  have hN' := zero_lt_one.trans_le hN
  refine ⟨i,(mem_product.mp hij).1,j,(mem_product.mp hij).2,?_⟩
  rw [freq_distance _ hN',lt_div_iff₀ hN']
  have he : (s.card:ℝ)*g = 1/(2*D:ℝ) := by unfold g; field_simp
  rw [he,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  linarith only [hN,hd']

end Schinzel.Arch
