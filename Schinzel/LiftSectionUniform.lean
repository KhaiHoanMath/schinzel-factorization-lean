module

public import Schinzel.LiftSectionWidths
public import Schinzel.IntermediateLine

@[expose] public section

/-!
# Uniform simultaneous sections

The order cutoff Q is chosen before the approximate columns, and the
same pair of columns is used at all orders q ≤ Q. Any polynomial
exclusion radius for the intermediate problem can be prescribed. The
constants in front of log Q are independent of the primitive direction.
-/

namespace Schinzel

open Real Matrix SectionLift

set_option exponentiation.threshold 1100

/-- Simultaneous approximation in a prescribed split lattice. The
bounds on V concern only the entries, not the index of any minor. -/
theorem section_at_scale {n s M Q A C H : ℕ} {V : Rect n s} {w : Vec s} {a : Vec n}
    (hs : 2 ≤ s) (hs' : s ≤ n) (hC : 1 ≤ C) (hq : 240 ≤ Q) (hcq : 4*C ≤ Q)
    (hsc : 8*C*n ≤ Q) (hV : entryBound Q V) (hw : V *ᵥ w = a)
    (hl : 16*log 4 ≤ log Q) (hv : ((H+1:ℕ):ℝ)*log Q ≤ Q)
    (hN : radius a ≤ Q^H) (hM : Q^cost n A ≤ M) (hR : NoShortRelation M w) :
    ∃ (B : ℕ) (c r : Vec s), 0 < B ∧ w = r + (B:ℤ) • c ∧
      0 < radius c ∧ radius c ≤ Q^(1003*n) ∧
      (∀ q : ℕ, 0 < q → q ≤ Q → NoShortRelation (Q^A) (r + ((B%q:ℕ):ℤ) • c)) ∧
      ∀ m : ℕ, 0 < m → m ≤ C*radius (V *ᵥ c) →
        PlaneRange m B (C*(radius (V *ᵥ r)+1)) Q ∧ m*B ≤ 2*C*radius a := by
  have hp : 0 < Q := by omega
  have hD : 2 ≤ Q^1003 := (show 2 ≤ Q by omega).trans (Nat.le_self_pow (by decide) _)
  have hM' : Q^A ≤ M := (Nat.pow_le_pow_right hp (by unfold cost; omega)).trans hM
  have hr : NoShortRelation (Q^A) w :=
    fun v hv hb => hR v hv fun i => (hb i).trans hM'
  have hsize := ((approximation_cost hs' (by omega : 3 ≤ Q) A).trans hM).trans
    (hR.lt_radius hs ((pow_pos hp _).trans_le hM)).le
  obtain ⟨c,r,B,he,hc,hc',hB,_,_,hwidth,hrq⟩ := section_approx w hs hD hp hr hsize
  have hRr : NoShortRelation (Q^A) r := by
    simpa using (hrq 1 (by decide) hp).1
  have hp' : 0 < radius r := (pow_pos hp A).trans (hRr.lt_radius hs (by positivity))
  have hgap := width_gap hV ((Nat.mul_le_mul_left _ hs').trans hsc) (by omega) hs hp' hwidth
  have ha : a = V *ᵥ r + (B:ℤ) • (V *ᵥ c) := by
    rw [← hw,he,mulVec_add,mulVec_smul]
  rw [← pow_mul] at hc'
  exact ⟨B,c,r,hB,he,hc,hc'.trans (Nat.pow_le_pow_right hp (Nat.mul_le_mul_left _ hs')),
    fun q hq hq' => (hrq q hq hq').1, plane_range hC hq hcq hl hv ha hN hB hgap⟩

/-- For all sufficiently large primitive directions, select the lattice,
the cutoff and the two columns simultaneously. The last assertion is
uniform in the width of the subsequent plane model. -/
theorem uniform_section {n : ℕ} (A C Q₀ : ℕ) (hC : 1 ≤ C) :
    ∃ T : ℝ, 0 < T ∧ ∃ N : ℕ, ∀ a : Vec n, N < radius a → coordGcd a = 1 →
    ∃ (s Q B : ℕ) (V : Rect n s) (L : Rect s n) (w c r : Vec s),
      2 ≤ s ∧ s ≤ n ∧ Q₀ ≤ Q ∧ 0 < Q ∧ 0 < B ∧ L * V = 1 ∧ V *ᵥ w = a ∧
      coordGcd w = 1 ∧ entryBound Q V ∧ entryBound Q L ∧
      w = r + (B:ℤ) • c ∧ 0 < radius c ∧ radius c ≤ Q^(1003*n) ∧
      (∀ q : ℕ, 0 < q → q ≤ Q → NoShortRelation (Q^A) (r + ((B%q:ℕ):ℤ) • c)) ∧
      log (radius a) ≤ T * log Q ∧
      ∀ m : ℕ, 0 < m → m ≤ C*radius (V *ᵥ c) →
        PlaneRange m B (C*(radius (V *ᵥ r)+1)) Q ∧ m*B ≤ 2*C*radius a := by
  let k := cost n A
  have hk : 0 < k := cost_pos n A
  obtain ⟨P,hP,N,hN⟩ := exists_intermediate_line n k
  let H := 2*k*P
  obtain ⟨q,hq⟩ := volume_cutoff H
  let q₀ := 240+q+Q₀+4*C+8*C*n
  refine ⟨H,by unfold H; positivity, max N ((q₀^k)^P),?_⟩
  intro a ha hg
  obtain ⟨ha₁,ha₂⟩ := max_lt_iff.mp ha
  obtain ⟨s,T,M,V,L,w,hs,hs',_,_,he,hw,hg',hV,hL,hT,hsize,hR⟩ := hN a ha₁ hg
  have hM : q₀^k ≤ M := by
    by_contra! h
    exact not_lt_of_ge (hsize.trans (Nat.pow_le_pow_left h.le P)) ha₂
  obtain ⟨Q,hQ,hT',hM₁,hM₂⟩ := choose_order hk hT (by unfold q₀; omega) hM
  unfold q₀ at hQ
  have hp : 0 < Q := by omega
  have hv : entryBound Q V := fun i j => (hV i j).trans hT'
  obtain ⟨hl,hvol⟩ := hq Q (by omega)
  have hpow : radius a ≤ Q^H := by
    rw [show H = 2*k*P from rfl,pow_mul]
    exact hsize.trans (Nat.pow_le_pow_left hM₂ _)
  obtain ⟨B,c,r,hB,her,hc,hc',hrq,hplane⟩ :=
    section_at_scale (A := A) hs hs' hC (by omega) (by omega) (by omega) hv hw hl hvol
      hpow hM₁ hR
  refine ⟨s,Q,B,V,L,w,c,r,hs,hs',by omega,hp,hB,he,hw,hg',hv,
    fun i j => (hL i j).trans hT',her,hc,hc',hrq,?_,hplane⟩
  have hpa : 0 < radius a := by omega
  rw [← log_pow]
  exact log_le_log (by positivity) (by exact_mod_cast hpow)

end Schinzel
