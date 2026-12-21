module

public import Schinzel.Normal
public import Schinzel.FactorExistence

@[expose] public section

/-!
# Multiplicities of normalized irreducible Laurent factors

We choose the representative with least exponent zero and constant coefficient one
in each association class of irreducibles. Unique factorization then gives equality
of multisets, including multiplicities. In these coordinates divisibility becomes
the multiset order and automorphisms preserving the normalization act by permutation.
-/

namespace Schinzel

variable {K : Type*} [Field K] {n : ℕ} {P Q : Laurent K n} {l l' : Multiset (Laurent K n)}

/-- A factorization records one occurrence for each copy of an irreducible
factor, ignoring the overall unit. -/
def Factoring (P : Laurent K n) (l : Multiset (Laurent K n)) : Prop :=
  Associated P l.prod ∧ ∀ G ∈ l, Irreducible G ∧ Normal G

/-- The factorization of a product is obtained by adding multiplicities. -/
theorem Factoring.mul (h : Factoring P l) (h' : Factoring Q l') :
    Factoring (P * Q) (l + l') := by
  refine ⟨by rw [Multiset.prod_add]; exact h.1.mul_mul h'.1, ?_⟩
  intro G hG
  exact (Multiset.mem_add.mp hG).elim (h.2 G) (h'.2 G)

theorem Factoring.singleton (hp : Irreducible P) (hn : Normal P) : Factoring P {P} := by
  exact ⟨by simp, by simpa using And.intro hp hn⟩

private theorem normalize_irreducibles (s : Multiset (Laurent K n))
    (hi : ∀ G ∈ s, Irreducible G) : ∃ t, Factoring s.prod t := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, Associated.refl _, by simp⟩
  | cons G s ih =>
    have hg := hi G (Multiset.mem_cons_self _ _)
    obtain ⟨H, hH, ha⟩ := exists_normal hg.ne_zero
    obtain ⟨t, ht⟩ := ih (fun Q hQ => hi Q (Multiset.mem_cons_of_mem hQ))
    have hG : Factoring G {H} :=
      ⟨by simpa using ha, (Factoring.singleton (ha.irreducible_iff.mp hg) hH).2⟩
    rw [Multiset.prod_cons]
    exact ⟨_, hG.mul ht⟩

theorem exists_factoring (h : P ≠ 0) : ∃ l, Factoring P l := by
  let _ := laurent_ufd K n
  obtain ⟨s, hi, hs⟩ := WfDvdMonoid.exists_factors P h
  obtain ⟨t, ht, hn⟩ := normalize_irreducibles s hi
  exact ⟨t, hs.symm.trans ht, hn⟩

/-- Uniqueness up to associates becomes literal equality after normalization. -/
theorem Factoring.unique (h : Factoring P l) (h' : Factoring P l') : l = l' := by
  let _ := laurent_ufd K n
  have hr := UniqueFactorizationMonoid.factors_unique
    (fun G hG => (h.2 G hG).1) (fun G hG => (h'.2 G hG).1) (h.1.symm.trans h'.1)
  exact Multiset.rel_eq.mp (hr.mono fun G hG H hH ha =>
    Normal.eq_of_associated (h.2 G hG).2 (h'.2 H hH).2 ha)

/-- Transport a normalized factorization along a ring automorphism. -/
theorem Factoring.transport (h : Factoring P l) (e : Laurent K n ≃+* Laurent K n)
    (hn : ∀ Q, Normal Q → Normal (e Q)) : Factoring (e P) (l.map e) := by
  refine ⟨by rw [← map_multiset_prod]; exact h.1.map e, ?_⟩
  intro H hH
  obtain ⟨G, hG, rfl⟩ := Multiset.mem_map.mp hH
  exact ⟨(h.2 G hG).1.map e, hn G (h.2 G hG).2⟩

theorem Factoring.map (h : Factoring P l) (e : Laurent K n ≃+* Laurent K n)
    (he : e P = P) (hn : ∀ Q, Normal Q → Normal (e Q)) : l.map e = l := by
  have h' := h.transport e hn
  rw [he] at h'
  exact h'.unique h

/-- A divisor inherits its factorization by selecting a submultiset. -/
theorem Factoring.of_dvd (h : Factoring P l) (hd : Q ∣ P) (hp : P ≠ 0) :
    ∃ t ≤ l, Factoring Q t := by
  obtain ⟨F, rfl⟩ := hd
  obtain ⟨t, ht⟩ := exists_factoring (left_ne_zero_of_mul hp)
  obtain ⟨s, hs⟩ := exists_factoring (right_ne_zero_of_mul hp)
  rw [h.unique (ht.mul hs)]
  exact ⟨t, Multiset.le_add_right _ _, ht⟩

theorem Factoring.ne_zero (h : Factoring P l) : P ≠ 0 := by
  classical
  apply h.1.ne_zero_iff.mpr
  intro h0
  exact (h.2 0 (Multiset.prod_eq_zero_iff.mp h0)).1.ne_zero rfl

theorem Factoring.dvd_iff_le (h : Factoring P l) (h' : Factoring Q l') :
    P ∣ Q ↔ l ≤ l' := by
  constructor
  · intro hd
    obtain ⟨t, hle, ht⟩ := h'.of_dvd hd h'.ne_zero
    rwa [h.unique ht]
  · intro hle
    exact h.1.dvd.trans ((Multiset.prod_dvd_prod_of_le hle).trans h'.1.symm.dvd)

theorem Factoring.associated_iff_eq (h : Factoring P l) (h' : Factoring Q l') :
    Associated P Q ↔ l = l' := by
  rw [← dvd_dvd_iff_associated, h.dvd_iff_le h', h'.dvd_iff_le h, le_antisymm_iff]

theorem Factoring.mem_iff_dvd (h : Factoring P l) (hi : Irreducible Q) (hn : Normal Q) :
    Q ∈ l ↔ Q ∣ P := by
  rw [(Factoring.singleton hi hn).dvd_iff_le h, Multiset.singleton_le]

end Schinzel
