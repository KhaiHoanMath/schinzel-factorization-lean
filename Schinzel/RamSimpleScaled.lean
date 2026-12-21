module

public import Schinzel.RamSimpleScale

@[expose] public section

/-!
# Primitive section estimates suffice for all scales

The split embedding preserves the gcd of the direction. At every test
divisor of that gcd the scaled ambient equation is irreducible by
stability. We can therefore use the primitive estimate on every such
pullback at a common threshold.
-/

namespace Schinzel
open Matrix
open scoped Matrix

variable {K : Type*} [Field K] {n s : ℕ} {J : Laurent K n}

private theorem scalar_det {t : ℕ} (ht : 0 < t) :
    ((t : ℤ) • (1 : Mat n)).det ≠ 0 := by
  rw [Matrix.det_smul, Matrix.det_one, mul_one]
  exact pow_ne_zero _ (Int.natCast_ne_zero.mpr ht.ne')

/-- The divisibility on all lines survives simultaneous scaling.
No stability is required here. -/
theorem CarriesCore.scale {V : Rect n s} {G : Laurent K s} (h : CarriesCore J V G)
    {t : ℕ} (ht : 0 < t) :
    CarriesCore (pull ((t : ℤ) • (1 : Mat n)) J) V (pull ((t : ℤ) • (1 : Mat s)) G) := by
  refine ⟨?_, ?_⟩
  · change chartPull ((t:ℤ) • (1 : Mat s)) G ∣ chartPull V (chartPull ((t:ℤ) • (1 : Mat n)) J)
    rw [← chartPull_mul, Matrix.smul_mul, Matrix.one_mul, ← Matrix.mul_one V,
      ← Matrix.mul_smul, chartPull_mul]
    exact map_dvd _ h.1
  · intro x hx
    rw [spec_pull, smul_mulVec, one_mulVec] at hx
    rw [spec_pull, spec_pull, smul_mulVec, smul_mulVec, one_mulVec, one_mulVec]
    have hx' : spec (V *ᵥ x) J ≠ 0 := by
      intro he
      exact hx (by rw [spec_smul, he, map_zero])
    rw [spec_smul (t:ℤ) x]
    exact (core_spec_smul hx' (Int.natCast_ne_zero.mpr ht.ne')).dvd.trans (map_dvd _ (h.2 x hx'))

private theorem primitive_fixedScale
    (h : ∀ R : Laurent K n, Irreducible R → FullRank R → StrongPrimitiveLines R)
    (hr : FullRank J) (A : ℕ) {t : ℕ} (ht : 0 < t) :
    ∃ k H : ℕ, ∀ (s T M : ℕ) (V : Rect n s) (L : Rect s n) (w : Vec s) (G : Laurent K s),
      2 ≤ s → s ≤ n → 1 ≤ T → 2 ≤ M → L * V = 1 → entryBound T V → entryBound T L →
      T^k ≤ M → NoShortRelation M w → radius (V *ᵥ w) ≤ M^A →
      NoShortRelation H (V *ᵥ w) → FullRank G → CarriesCore J V G →
      StableAlong G ((t:ℤ) • w) → StableAlong J ((t:ℤ) • (V *ᵥ w)) →
      coordGcd (V *ᵥ w) = 1 → Irreducible (core (spec ((t:ℤ) • (V *ᵥ w)) J)) := by
  let U : Mat n := (t:ℤ) • (1 : Mat n)
  have hu : U.det ≠ 0 := scalar_det ht
  by_cases hi : Irreducible (pull U J)
  · obtain ⟨k,H,hk⟩ := h _ hi (hr.pull hu) A
    refine ⟨k,H,?_⟩
    intro s T M V L w G hs hs' hT hM hLV hV hL hTk hw hrad ha hf hc hsg hsj hp
    let W : Mat s := (t:ℤ) • (1 : Mat s)
    have hW : W.det ≠ 0 := scalar_det ht
    have hg' : StableAlong G (W *ᵥ w) := by simpa only [W,smul_mulVec,one_mulVec] using hsg
    have hj' : StableAlong J (U *ᵥ (V *ᵥ w)) := by simpa only [U,smul_mulVec,one_mulVec] using hsj
    have he := hk s T M V L w (pull W G) hs hs' hT hM hLV hV hL hTk hw
      ((radius_primitivePart_le _).trans hrad) ha (hf.pull hW) (hc.scale ht)
      (hg'.pullback hW) (hj'.pullback hu) hp
    rwa [spec_pull, show U = (t:ℤ) • (1 : Mat n) from rfl, smul_mulVec,one_mulVec] at he
  · refine ⟨0,0,?_⟩
    intro s T M V L w G _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsj _
    exact (hi (hsj U hu ⟨V *ᵥ w, by change U *ᵥ _ = _; rw [show U = (t:ℤ) • (1 : Mat n) from rfl,smul_mulVec,one_mulVec]⟩)).elim

/-- The power tests are uniform even though the intermediate dimension,
torus, direction, and equation are all allowed to vary. -/
theorem strongSectionLines_of_primitive [NumberField K] (hn : 2 ≤ n)
    (h : ∀ R : Laurent K n, Irreducible R → FullRank R → StrongPrimitiveLines R)
    (hi : Irreducible J) (hr : FullRank J) : StrongSectionLines J := by
  classical
  intro A
  obtain ⟨B,hB,hbound⟩ := uniform_core_prime_bound hn hi hr
  have hspec : Outside (fun a => spec a J ≠ 0) :=
    ⟨collisionSet J, fun _ => spec_ne_zero hi.ne_zero⟩
  obtain ⟨N,hN⟩ := (eventually_generic_iff _).mp (hspec.and hbound)
  choose! k H hk using fun (t:ℕ) (ht : 0 < t) => primitive_fixedScale h hr A ht
  let S := Finset.Icc 1 B
  refine ⟨S.sup k, N + S.sup H, ?_⟩
  intro s T M V L w G hs hs' hT hM hLV hV hL hTk hw hrad ha hf hc hsg hsj
  have hne : w ≠ 0 := by
    intro he
    have hv : (fun _ : Fin s => (1:ℤ)) ≠ 0 :=
      fun h' => one_ne_zero (congrFun h' ⟨0,by omega⟩)
    exact hw _ hv (fun _ => by simpa using (show 1 ≤ M by omega)) (by rw [he,dotProduct_zero])
  let b := primitivePart w
  let g := coordGcd w
  have hg : 0 < g := coordGcd_pos hne
  have he : (g:ℤ) • b = w := coordGcd_smul_primitivePart w
  have he' : (g:ℤ) • (V *ᵥ b) = V *ᵥ w := by rw [← mulVec_smul,he]
  have hb : coordGcd (V *ᵥ b) = 1 := by rw [coordGcd_mulVec hLV]; exact primitivePart_coprime hne
  rw [primitivePart_mulVec hLV] at hrad
  have hwa : NoShortRelation M b := (noShortRelation_primitivePart_iff _).mpr hw
  have hab : NoShortRelation (N + S.sup H) (V *ᵥ b) := by
    rw [← primitivePart_mulVec hLV, noShortRelation_primitivePart_iff]
    exact ha
  have hJ : StableAlong J ((g:ℤ) • (V *ᵥ b)) := he'.symm ▸ hsj
  have hG : StableAlong G ((g:ℤ) • b) := he.symm ▸ hsg
  have hsmall (t : ℕ) (ht : t ∣ g) (hle : t ≤ B) :
      Irreducible (core (spec ((t:ℤ) • (V *ᵥ b)) J)) := by
    have ht' := Nat.pos_of_dvd_of_pos ht hg
    have hmem : t ∈ S := Finset.mem_Icc.mpr ⟨ht',hle⟩
    have hp := (Nat.pow_le_pow_right hT (Finset.le_sup (f := k) hmem)).trans hTk
    have hrel : NoShortRelation (H t) (V *ᵥ b) :=
      fun v hv h => hab _ hv fun i => (h i).trans
        ((Finset.le_sup (f := H) hmem).trans (Nat.le_add_left ..))
    exact hk t ht' s T M V L b G hs hs' hT hM hLV hV hL hp hwa hrad hrel hf hc
      (hG.of_dvd ht) (hJ.of_dvd ht) hb
  have hprim : Irreducible (core (spec (V *ᵥ b) J)) := by
    simpa using hsmall 1 (one_dvd _) (by omega)
  obtain ⟨f,hir,h0,heq⟩ := RankOne.ordinary_representative hprim
  obtain ⟨hsp,hpow⟩ := hN (V *ᵥ b)
    (fun v hv hv' => hab v hv fun i => (hv' i).trans (Nat.le_add_right ..))
  rw [← he']
  exact scaled_of_small_cores hsp heq h0 (hpow f hir h0 heq) hB hg
    (fun t hdiv hle _ => hsmall t hdiv hle)

/-- Quantifying over the fixed equations, the two forms of the intermediate
section estimate are equivalent. -/
theorem strongSectionLines_iff_primitive [NumberField K] (hn : 2 ≤ n) :
    (∀ J : Laurent K n, Irreducible J → FullRank J → StrongSectionLines J) ↔
    (∀ J : Laurent K n, Irreducible J → FullRank J → StrongPrimitiveLines J) := by
  refine ⟨?_, fun h _ hi hr => strongSectionLines_of_primitive hn h hi hr⟩
  intro h J hi hr A
  obtain ⟨k,H,hk⟩ := h J hi hr A
  refine ⟨k,H,?_⟩
  intro s T M V L w G hs hs' hT hM hLV hV hL hTk hw hrad ha hf hc hsg hsj _
  exact hk s T M V L w G hs hs' hT hM hLV hV hL hTk hw hrad ha hf hc hsg hsj

end Schinzel
