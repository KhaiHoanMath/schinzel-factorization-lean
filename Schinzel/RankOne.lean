module

public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.FieldTheory.Separable
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Power substitutions in one variable

Section 7.6, in the polynomial normalization.  Negative exponents are treated by
reversal, which clears a Laurent monomial.  The theorem uses multiplicities in
`normalizedFactors`, so no choice of factor ordering is needed.
-/

noncomputable section

namespace Schinzel.RankOne

open Polynomial UniqueFactorizationMonoid Height

variable {K : Type*} [Field K]


/-- A power sequence without repetitions has positive logarithmic height.
This is the only point where Northcott finiteness is needed for a single element. -/
lemma positive_height [NumberField K] {x : K}
    (hx : Function.Injective (fun n : ℕ ↦ x ^ n)) :
    0 < logHeight₁ x := by
  refine lt_of_le_of_ne (zero_le_logHeight₁ x) ?_
  intro h
  apply Set.infinite_range_of_injective hx
  apply (NumberField.finite_setOfPred_logHeight₁_le K 0).subset
  rintro _ ⟨n, rfl⟩
  change logHeight₁ (x ^ n) ≤ 0
  rw [logHeight₁_pow, ← h, mul_zero]

/-- If `z^g = α^d` in a fixed number field and `α` has infinite order, the
ratio `g/d` is bounded independently of `z`, `g` and `d`. -/
lemma power_ratio [NumberField K] {α : K}
    (hα : Function.Injective (fun n : ℕ ↦ α ^ n)) :
    ∃ C : ℕ, ∀ (z : K) (g d : ℕ), 0 < d → z ^ g = α ^ d → g ≤ C * d := by
  let s : Set K := {x | 0 < logHeight₁ x}
  have h : 0 < logHeight₁ α := positive_height hα
  obtain ⟨w, hw, hmin⟩ := Northcott.exists_min_image logHeight₁ s ⟨α, h⟩
  change 0 < logHeight₁ w at hw
  obtain ⟨C, hC⟩ := exists_nat_gt (logHeight₁ α / logHeight₁ w)
  have hbound := (div_lt_iff₀ hw).mp hC
  refine ⟨C, fun z g d hd hz ↦ ?_⟩
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have heq := congrArg logHeight₁ hz
  rw [logHeight₁_pow, logHeight₁_pow] at heq
  have hzpos : 0 < logHeight₁ z := by
    by_contra! hn
    have hzero := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) g) hn
    rw [heq] at hzero
    exact (not_lt.mpr hzero) (mul_pos hd' h)
  have hc : (g : ℝ) * logHeight₁ w ≤ ((C : ℝ) * d) * logHeight₁ w := by
    calc
      _ ≤ (g : ℝ) * logHeight₁ z :=
        mul_le_mul_of_nonneg_left (hmin z hzpos) (Nat.cast_nonneg _)
      _ = (d : ℝ) * logHeight₁ α := heq
      _ ≤ (d : ℝ) * ((C : ℝ) * logHeight₁ w) :=
        mul_le_mul_of_nonneg_left hbound.le hd'.le
      _ = _ := by rw [← mul_assoc, mul_comm (d : ℝ)]
  exact_mod_cast (le_of_mul_le_mul_right hc hw)

/-- The norm of a root of `p` in the tower obtained by sending
`α` to `β^g`. The power on the right is the relative extension degree. -/
theorem norm_relation {f p : K[X]} (hf : Irreducible f) (hp : Irreducible p)
    {g : ℕ} (hdvd : p ∣ expand K g f) :
    ∃ (z : AdjoinRoot f) (d : ℕ), 0 < d ∧ d ≤ p.natDegree ∧
      z ^ g = (AdjoinRoot.root f) ^ d := by
  let : Fact (Irreducible f) := ⟨hf⟩
  let : Fact (Irreducible p) := ⟨hp⟩
  let β := AdjoinRoot.root p
  have hr : f.eval₂ (algebraMap K (AdjoinRoot p)) (β ^ g) = 0 := by
    rw [← aeval_def, ← expand_aeval]
    exact (AdjoinRoot.aeval_eq _).trans (AdjoinRoot.mk_eq_zero.mpr hdvd)
  let ι := AdjoinRoot.lift (algebraMap K (AdjoinRoot p)) (β ^ g) hr
  let : Algebra (AdjoinRoot f) (AdjoinRoot p) := ι.toAlgebra
  let : IsScalarTower K (AdjoinRoot f) (AdjoinRoot p) :=
    IsScalarTower.of_algebraMap_eq (fun _ ↦ (AdjoinRoot.lift_of hr).symm)
  let : Module.Finite K (AdjoinRoot p) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis hp.ne_zero).basis
  let : Module.Finite (AdjoinRoot f) (AdjoinRoot p) :=
    Module.Finite.of_restrictScalars_finite K _ _
  refine ⟨Algebra.norm (AdjoinRoot f) β, Module.finrank (AdjoinRoot f) (AdjoinRoot p),
    Module.finrank_pos, ?_, ?_⟩
  · exact (Module.finrank_top_le_finrank_of_isScalarTower K (AdjoinRoot f) (AdjoinRoot p)).trans_eq
      (AdjoinRoot.powerBasis hp.ne_zero).finrank
  · have hι : algebraMap (AdjoinRoot f) (AdjoinRoot p) (AdjoinRoot.root f) = β ^ g :=
      AdjoinRoot.lift_root hr
    rw [← map_pow, ← hι, Algebra.norm_algebraMap]

/-- Uniform lower bound on the degree of every irreducible factor of
`f(X^g)`. The constant depends on the fixed polynomial and ground field. -/
theorem uniform_degree [NumberField K] {f : K[X]} (hf : Irreducible f)
    (hn : Function.Injective (fun n : ℕ ↦ (AdjoinRoot.root f) ^ n)) :
    ∃ C : ℕ, ∀ (g : ℕ) (p : K[X]), Irreducible p → p ∣ expand K g f →
      g ≤ C * p.natDegree := by
  let : Fact (Irreducible f) := ⟨hf⟩
  let : Module.Finite K (AdjoinRoot f) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis hf.ne_zero).basis
  let : NumberField (AdjoinRoot f) := NumberField.of_module_finite K _
  obtain ⟨C, hC⟩ := power_ratio hn
  refine ⟨C, fun g p hp hdvd ↦ ?_⟩
  obtain ⟨z, d, hpos, hd, hz⟩ := norm_relation hf hp hdvd
  exact (hC z g d hpos hz).trans (Nat.mul_le_mul_left _ hd)

section FactorCount
variable [DecidableEq K]

/-- The degree estimate summed over the multiset of monic irreducible factors.
In particular no separability assumption is used for the bound. -/
theorem bounded_factors [NumberField K] {f : K[X]} (hf : Irreducible f)
    (hn : Function.Injective (fun n : ℕ ↦ (AdjoinRoot.root f) ^ n)) :
    ∃ B : ℕ, ∀ g : ℕ, 0 < g → (normalizedFactors (expand K g f)).card ≤ B := by
  obtain ⟨C, hC⟩ := uniform_degree hf hn
  refine ⟨C * f.natDegree, fun g hg ↦ Nat.le_of_mul_le_mul_right ?_ hg⟩
  have hfg := (expand_ne_zero hg).mpr hf.ne_zero
  have hsum := Multiset.sum_map_le_sum_map (s := normalizedFactors (expand K g f))
    (fun _ ↦ g) (fun x ↦ C * x.natDegree) (fun p hp ↦ by
      obtain ⟨hi, _, hd⟩ := (Polynomial.mem_normalizedFactors_iff hfg).mp hp
      exact hC g p hi hd)
  rw [Multiset.map_const', Multiset.sum_replicate, smul_eq_mul,
    Multiset.sum_map_mul_left, sum_natDegree_normalizedFactors, natDegree_expand,
    ← mul_assoc] at hsum
  exact hsum

private lemma expanded_irreducible_count_pos {p : K[X]}
    (hp : Irreducible p) {g : ℕ} (hg : 0 < g) :
    0 < (normalizedFactors (expand K g p)).card := by
  let : IsLocalHom (expand K g) := isLocalHom_expand K hg
  rw [Multiset.card_pos, Ne, normalizedFactors_eq_zero_iff
    ((expand_ne_zero hg).mpr hp.ne_zero), isUnit_map_iff]
  exact hp.not_isUnit

/-- Substitution by a positive power cannot decrease the number of factors. -/
theorem count_mono (f : K[X]) {g : ℕ} (hg : 0 < g) :
    (normalizedFactors f).card ≤ (normalizedFactors (expand K g f)).card := by
  induction f using WfDvdMonoid.induction_on_irreducible with
  | zero => simp
  | unit a ha => simp [normalizedFactors_of_isUnit ha]
  | mul a p ha hp ih =>
    rw [normalizedFactors_mul hp.ne_zero ha, normalizedFactors_irreducible hp,
      Multiset.card_add, Multiset.card_singleton, map_mul,
      normalizedFactors_mul ((expand_ne_zero hg).mpr hp.ne_zero)
        ((expand_ne_zero hg).mpr ha), Multiset.card_add]
    exact Nat.add_le_add (expanded_irreducible_count_pos hp hg) ih

/-- Equality in `count_mono` forces every irreducible factor to stay irreducible. -/
theorem irreducible_of_count_le {f p : K[X]} (hf : f ≠ 0)
    {g : ℕ} (hg : 0 < g)
    (hle : (normalizedFactors (expand K g f)).card ≤ (normalizedFactors f).card)
    (hp : Irreducible p) (hdvd : p ∣ f) : Irreducible (expand K g p) := by
  obtain ⟨q, rfl⟩ := hdvd
  have hq := right_ne_zero_of_mul hf
  have hgp := (expand_ne_zero hg).mpr hp.ne_zero
  rw [normalizedFactors_mul hp.ne_zero hq, normalizedFactors_irreducible hp,
    Multiset.card_add, Multiset.card_singleton, map_mul,
    normalizedFactors_mul hgp ((expand_ne_zero hg).mpr hq), Multiset.card_add] at hle
  have hmono := count_mono q hg
  have hpos := expanded_irreducible_count_pos hp hg
  have hone : (normalizedFactors (expand K g p)).card = 1 := by omega
  obtain ⟨r, hr⟩ := Multiset.card_eq_one.mp hone
  have hi := irreducible_of_normalized_factor r
    (show r ∈ normalizedFactors (expand K g p) by rw [hr]; simp)
  have hass := prod_normalizedFactors hgp
  rw [hr, Multiset.prod_singleton] at hass
  exact hass.irreducible hi

/-- When no irreducible factor splits, the multiset with multiplicities is obtained
by substitution term by term. -/
theorem factors_of_stable {f : K[X]} (hf : f ≠ 0) {g : ℕ} (hg : 0 < g)
    (hs : ∀ p : K[X], Irreducible p → p ∣ f → Irreducible (expand K g p)) :
    normalizedFactors (expand K g f) = (normalizedFactors f).map (expand K g) := by
  have hprod := (prod_normalizedFactors hf).map (expand K g)
  rw [map_multiset_prod] at hprod
  have hmonic : ∀ p ∈ (normalizedFactors f).map (expand K g),
      Irreducible p ∧ p.Monic := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hp
    obtain ⟨hi, hm, hd⟩ := (Polynomial.mem_normalizedFactors_iff hf).mp ha
    exact ⟨hs a hi hd, hm.expand hg⟩
  rw [← hprod.normalizedFactors_eq, normalizedFactors_prod_eq _ (fun p hp ↦ (hmonic p hp).1)]
  exact (Multiset.map_congr rfl (g := fun a ↦ a) (fun a ha ↦
    (normalize_eq_self_iff_monic (hmonic a ha).1.ne_zero).mpr (hmonic a ha).2)).trans
    (Multiset.map_id' _)

/-- Every divisor at a stable level is itself in the image of the power substitution,
including its leading coefficient. -/
theorem divisor_in_image {f p : K[X]} (hf : f ≠ 0) {g : ℕ} (hg : 0 < g)
    (hs : ∀ q : K[X], Irreducible q → q ∣ f → Irreducible (expand K g q))
    (hd : p ∣ expand K g f) : ∃ a, expand K g a = p := by
  have hfg := (expand_ne_zero hg).mpr hf
  have hle := (dvd_iff_normalizedFactors_le_normalizedFactors
    (ne_zero_of_dvd_ne_zero hfg hd) hfg).mp hd
  rw [factors_of_stable hf hg hs] at hle
  have hprod : ∃ b, expand K g b = (normalizedFactors p).prod := by
    apply Multiset.prod_induction (fun x ↦ ∃ y, expand K g y = x)
    · rintro a b ⟨c, rfl⟩ ⟨d, rfl⟩
      exact ⟨c * d, map_mul _ _ _⟩
    · exact ⟨1, map_one _⟩
    · intro a ha
      obtain ⟨b, _, hb⟩ := Multiset.mem_map.mp (Multiset.mem_of_le hle ha)
      exact ⟨b, hb⟩
  obtain ⟨b, hb⟩ := hprod
  exact ⟨C p.leadingCoeff * b, by
    rw [map_mul, expand_C, hb, leadingCoeff_mul_prod_normalizedFactors]⟩

end FactorCount

/-- If `p(X^u)` belongs to `K[X^v]` and `u` is prime to `v`, then already
`p` belongs to `K[X^v]`. -/
theorem coprime_descent {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hcop : v.Coprime u) {p : K[X]} (h : ∃ q, expand K v q = expand K u p) :
    ∃ a, expand K v a = p := by
  obtain ⟨q, hq⟩ := h
  refine ⟨contract v p, ?_⟩
  ext i
  rw [coeff_expand hv]
  by_cases hi : v ∣ i
  · rw [ite_eq_left hi, coeff_contract hv.ne', Nat.div_mul_cancel hi]
  · have hni : ¬v ∣ i * u := fun h ↦ hi (hcop.dvd_of_dvd_mul_right h)
    rw [ite_eq_right hi, ← coeff_expand_mul hu p i, ← hq, coeff_expand hv, ite_eq_right hni]

/-- Pass from stability after an auxiliary substitution of degree `u` to
stability at the original level, for substitutions of degree prime to `u`. -/
theorem stable_descent {f : K[X]} (hf : f ≠ 0) {u v : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hcop : v.Coprime u)
    (hs : ∀ q : K[X], Irreducible q → q ∣ expand K u f → Irreducible (expand K v q))
    {p : K[X]} (hp : Irreducible p) (hd : p ∣ f) : Irreducible (expand K v p) := by
  classical
  let : IsLocalHom (expand K v) := isLocalHom_expand K hv
  have hdiv : ∀ d, d ∣ expand K v p → ∃ a, expand K v a = d := by
    intro d hd'
    apply coprime_descent hu hv hcop
    apply divisor_in_image ((expand_ne_zero hu).mpr hf) hv hs
    have h := _root_.map_dvd (expand K u)
      (hd'.trans (_root_.map_dvd (expand K v) hd))
    rw [expand_expand, mul_comm u v, ← expand_expand] at h
    exact h
  refine ⟨fun h ↦ hp.not_isUnit ((isUnit_map_iff _ _).mp h), ?_⟩
  intro a b heq
  obtain ⟨c, rfl⟩ := hdiv a (dvd_of_mul_right_eq b heq.symm)
  obtain ⟨d, rfl⟩ := hdiv b (dvd_of_mul_left_eq _ heq.symm)
  rw [← map_mul, expand_inj hv] at heq
  exact (hp.isUnit_or_isUnit heq).imp (fun h ↦ h.map _) (fun h ↦ h.map _)

section Factorization
variable [DecidableEq K]

/-- The algebraic part of the rank-one argument works over any field.
From any uniform bound on the number of irreducible factors, it produces
a single modulus that controls the factorizations at *all* positive exponents. -/
theorem stabilization_of_bounded {f : K[X]} (hf : f ≠ 0)
    (hb : ∃ B : ℕ, ∀ g : ℕ, 0 < g → (normalizedFactors (expand K g f)).card ≤ B) :
    ∃ m : ℕ, 0 < m ∧ ∀ g : ℕ, 0 < g →
      normalizedFactors (expand K g f) =
        (normalizedFactors (expand K (g.gcd m) f)).map (expand K (g / g.gcd m)) := by
  let s : Set ℕ := {k | ∃ g : ℕ, 0 < g ∧ (normalizedFactors (expand K g f)).card = k}
  have hne : s.Nonempty := ⟨_, 1, Nat.one_pos, rfl⟩
  have hbd : BddAbove s := by
    obtain ⟨B, hB⟩ := hb
    refine ⟨B, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    exact hB g hg
  obtain ⟨m, hm, hmax⟩ := Nat.sSup_mem hne hbd
  refine ⟨m, hm, fun g hg ↦ ?_⟩
  let b := g.gcd m
  have hbg : b ∣ g := Nat.gcd_dvd_left _ _
  have hbm : b ∣ m := Nat.gcd_dvd_right _ _
  have hb' : 0 < b := Nat.gcd_pos_of_pos_left m hg
  have hu : 0 < m / b := Nat.div_pos (Nat.gcd_le_right g hm) hb'
  have hv : 0 < g / b := Nat.div_pos (Nat.gcd_le_left m hg) hb'
  have hcop : (g / b).Coprime (m / b) := Nat.coprime_div_gcd_div_gcd hb'
  have hle : (normalizedFactors (expand K (g / b) (expand K m f))).card ≤
      (normalizedFactors (expand K m f)).card := by
    rw [expand_expand, hmax]
    exact le_csSup hbd ⟨_, Nat.mul_pos hv hm, rfl⟩
  have hstable : ∀ p : K[X], Irreducible p → p ∣ expand K (m / b) (expand K b f) →
      Irreducible (expand K (g / b) p) := by
    rw [expand_expand, Nat.div_mul_cancel hbm]
    exact fun _ ↦ irreducible_of_count_le ((expand_ne_zero hm).mpr hf) hv hle
  have hfb := (expand_ne_zero hb').mpr hf
  have hresult := factors_of_stable hfb hv
    (fun _ ↦ stable_descent hfb hu hv hcop hstable)
  rw [expand_expand, Nat.div_mul_cancel hbg] at hresult
  exact hresult

/-- Rank-one factorization theorem, with a uniform gcd rule.
The hypothesis says exactly that the fixed root is nonzero and nontorsion. -/
theorem stabilization [NumberField K] {f : K[X]} (hf : Irreducible f)
    (hn : Function.Injective (fun n : ℕ ↦ (AdjoinRoot.root f) ^ n)) :
    ∃ m : ℕ, 0 < m ∧ ∀ g : ℕ, 0 < g →
      normalizedFactors (expand K g f) =
        (normalizedFactors (expand K (g.gcd m) f)).map (expand K (g / g.gcd m)) :=
  stabilization_of_bounded hf.ne_zero (bounded_factors hf hn)

end Factorization

/-- No geometric root is a root of unity. For irreducible polynomials this can
be tested over the base field by asking whether `f` divides a binomial. -/
def NonTorsion (f : K[X]) : Prop :=
  ∀ n : ℕ, 0 < n → ¬f ∣ X ^ n - 1

/-- The nonvanishing and nontorsion hypotheses imply that the powers of
the tautological root are pairwise distinct. -/
lemma root_powers_injective {f : K[X]} (hf : Irreducible f)
    (h0 : f.coeff 0 ≠ 0) (ht : NonTorsion f) :
    Function.Injective (fun n : ℕ ↦ (AdjoinRoot.root f) ^ n) := by
  let : Fact (Irreducible f) := ⟨hf⟩
  let α := AdjoinRoot.root f
  have ha : α ≠ 0 := by
    intro h
    have hd : f ∣ X := AdjoinRoot.mk_eq_zero.mp (AdjoinRoot.mk_X.trans h)
    exact h0 (X_dvd_iff.mp (hf.dvd_symm irreducible_X hd))
  have hlt : ∀ i j : ℕ, i < j → α ^ i ≠ α ^ j := by
    intro i j hij he
    apply ht (j-i) (Nat.sub_pos_of_lt hij)
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, map_one]
    change α ^ (j - i) - 1 = 0
    rw [pow_sub₀ α ha hij.le, ← he, mul_inv_cancel₀ (pow_ne_zero _ ha), sub_self]
  intro i j he
  exact le_antisymm (le_of_not_gt fun h ↦ hlt _ _ h he.symm)
    (le_of_not_gt fun h ↦ hlt _ _ h he)

/-- A nonzero constant coefficient is unchanged under a positive power
substitution. -/
lemma expand_constant {f : K[X]} {g : ℕ} (hg : 0 < g) :
    (expand K g f).coeff 0 = f.coeff 0 := by
  simp [coeff_expand hg]

/-- The power substitution is unramified away from zero in characteristic zero. -/
lemma separable_expand [CharZero K] {f : K[X]} (hf : Irreducible f)
    (h0 : f.coeff 0 ≠ 0) {g : ℕ} (hg : 0 < g) :
    (expand K g f).Separable := by
  have hX : IsCoprime (expand K g f) X := by
    apply IsCoprime.symm
    refine (irreducible_X.isCoprime_or_dvd _).resolve_right ?_
    rw [X_dvd_iff, expand_constant hg]
    exact h0
  have hc : IsUnit (g : K[X]) := by
    rw [← C_eq_natCast, isUnit_C, isUnit_iff_ne_zero, Nat.cast_ne_zero]
    exact hg.ne'
  have hunit : IsCoprime (expand K g f) (g : K[X]) :=
    (isCoprime_zero_left.mpr hc).of_isCoprime_of_dvd_left (dvd_zero _)
  rw [separable_def, derivative_expand]
  exact ((isCoprime_expand hg.ne').mpr hf.separable).mul_right (hunit.mul_right hX.pow_right)

/-- Power substitutions introduce no torsion roots when the original
irreducible polynomial has none. -/
lemma coprime_torsion {f : K[X]} (hf : Irreducible f) (ht : NonTorsion f)
    {g : ℕ} (hg : 0 < g) {n : ℕ} (hn : 0 < n) :
    IsCoprime (expand K g f) (X ^ n - 1) := by
  have h := (hf.isCoprime_or_dvd _).resolve_right (ht n hn)
  have hex := (isCoprime_expand hg.ne').mpr h
  rw [map_sub, map_pow, expand_X, map_one, ← pow_mul, mul_comm g n] at hex
  exact hex.of_isCoprime_of_dvd_right (pow_one_sub_dvd_pow_mul_sub_one X n g)

/-- The full specialization has simple roots, nonzero constant coefficient,
and no roots of unity. The equality records the actual factorization,
including its multiplicities, up to the leading scalar. -/
structure Induces [DecidableEq K] (P Q : K[X]) (b : ℕ) : Prop where
  nonzero : Q ≠ 0
  constant_ne : Q.coeff 0 ≠ 0
  torsion_free : ∀ n : ℕ, 0 < n → IsCoprime Q (X ^ n - 1)
  distinct : (normalizedFactors Q).Nodup
  specializes : expand K b P = Q
  factors : normalizedFactors Q = (normalizedFactors P).map (expand K b)

/-- Rank-one factorization for positive exponents. The finite list consists
of all positive divisors of a single integer `m`. -/
theorem positive [NumberField K] [DecidableEq K] {f : K[X]} (hf : Irreducible f)
    (h0 : f.coeff 0 ≠ 0) (ht : NonTorsion f) :
    ∃ m : ℕ, 0 < m ∧ ∀ g : ℕ, 0 < g →
      ∃ u ∈ m.divisors, ∃ b : ℕ, 0 < b ∧ g = u * b ∧
        Induces (expand K u f) (expand K g f) b := by
  obtain ⟨m, hm, h⟩ := stabilization hf (root_powers_injective hf h0 ht)
  refine ⟨m, hm, fun g hg ↦ ?_⟩
  have hfg := (expand_ne_zero hg).mpr hf.ne_zero
  have hd := Nat.gcd_dvd_left g m
  have hv := Nat.div_pos (Nat.gcd_le_left m hg) (Nat.gcd_pos_of_pos_left m hg)
  refine ⟨g.gcd m, Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right g m, hm.ne'⟩,
    _, hv, (Nat.mul_div_cancel' hd).symm,
    hfg, by rwa [expand_constant hg], fun _ hn ↦ coprime_torsion hf ht hg hn,
    (squarefree_iff_nodup_normalizedFactors hfg).mp (separable_expand hf h0 hg).squarefree,
    ?_, h g hg⟩
  rw [expand_expand, Nat.div_mul_cancel hd]

/-! ## Signed exponents -/

private lemma reverse_twice {f : K[X]} (h0 : f.coeff 0 ≠ 0) :
    f.reverse.reverse = f := by
  have htd := natTrailingDegree_eq_zero.mpr (Or.inr h0)
  have hdeg : f.reverse.natDegree = f.natDegree := by rw [reverse_natDegree, htd, tsub_zero]
  change reflect f.reverse.natDegree (reflect f.natDegree f) = f
  rw [hdeg, reflect_reflect]

private lemma reverse_unit {f : K[X]} (h : IsUnit f) : IsUnit f.reverse := by
  have he := eq_C_of_degree_eq_zero (degree_eq_zero_of_isUnit h)
  rw [he, reverse_C, ← he]
  exact h

private lemma reverse_of_irreducible {f : K[X]} (hf : Irreducible f)
    (h0 : f.coeff 0 ≠ 0) : Irreducible f.reverse := by
  refine ⟨fun hu ↦ hf.not_isUnit (by simpa only [reverse_twice h0] using reverse_unit hu), ?_⟩
  intro a b he
  have hconst : (a * b).coeff 0 ≠ 0 := by
    rw [← he, coeff_zero_reverse]
    exact leadingCoeff_ne_zero.mpr hf.ne_zero
  have recover : ∀ c : K[X], c ∣ a * b → IsUnit c.reverse → IsUnit c := by
    intro c hd hu
    have h : c.coeff 0 ≠ 0 := fun hz ↦
      hconst (X_dvd_iff.mp ((X_dvd_iff.mpr hz).trans hd))
    simpa only [reverse_twice h] using reverse_unit hu
  have hrev := congrArg Polynomial.reverse he
  rw [reverse_twice h0, reverse_mul_of_domain] at hrev
  exact (hf.isUnit_or_isUnit hrev).imp
    (recover _ (dvd_mul_right _ _)) (recover _ (dvd_mul_left _ _))

private lemma reverse_nontorsion {f : K[X]} (h0 : f.coeff 0 ≠ 0)
    (ht : NonTorsion f) : NonTorsion f.reverse := by
  rintro n hn ⟨q, hq⟩
  have hd : (X ^ n - 1 : K[X]).natDegree = n := by
    simpa only [C_1] using (natDegree_X_pow_sub_C (n := n) (1 : K))
  have hrev := congrArg Polynomial.reverse hq
  rw [reverse_mul_of_domain, reverse_twice h0, reverse, hd, reflect_sub, reflect_monomial,
    revAt_le le_rfl, tsub_self, pow_zero, reflect_one] at hrev
  exact ht n hn (dvd_sub_comm.mp ⟨q.reverse, hrev⟩)

/-- `signedExpand a f` represents the Laurent polynomial `f(T^a)` after
clearing the negative powers. For `a < 0` the clearing monomial is
`T^(|a|·natDegree f)`. -/
def signedExpand (a : ℤ) (f : K[X]) : K[X] :=
  expand K a.natAbs (if a < 0 then f.reverse else f)

/-- Evaluation verifies the interpretation of the signed substitution on the torus. -/
theorem eval_signedExpand (f : K[X]) (a : ℤ) {x : K} (hx : x ≠ 0) :
    (signedExpand a f).eval x =
      x ^ ((-a).toNat * f.natDegree) * f.eval (x ^ a) := by
  rw [signedExpand, expand_eval]
  by_cases ha : a < 0
  · rw [ite_eq_left ha, show (-a).toNat = a.natAbs by omega, pow_mul]
    let : Invertible (x ^ a) := invertibleOfNonzero (zpow_ne_zero a hx)
    have hi : ⅟(x ^ a) = x ^ a.natAbs := by
      rw [invOf_eq_inv, ← zpow_neg, show -a = (a.natAbs : ℤ) by omega, zpow_natCast]
    have h := eval₂_reverse_mul_pow (RingHom.id K) (x ^ a) f
    rw [hi, eval₂_id, eval₂_id] at h
    rw [← h, ← mul_assoc, mul_comm ((x ^ a.natAbs) ^ _) _, mul_assoc]
    rw [← mul_pow, ← hi, invOf_mul_self, one_pow, mul_one]
  · rw [ite_eq_right ha, show (-a).toNat = 0 by omega, zero_mul, pow_zero, one_mul]
    exact congrArg (fun t : K ↦ f.eval t)
      (by rw [← zpow_natCast, show (a.natAbs : ℤ) = a by omega])

/-- Theorem A in rank one, over arbitrary number fields. The fixed polynomial is
represented up to Laurent units by an irreducible polynomial with nonzero
constant term, and `NonTorsion f` excludes the roots of unity. Both signs of
the original exponent are allowed. -/
theorem theoremA [NumberField K] [DecidableEq K] {f : K[X]}
    (hf : Irreducible f) (h0 : f.coeff 0 ≠ 0) (ht : NonTorsion f) :
    ∃ U : Finset ℤ, (∀ u ∈ U, u ≠ 0) ∧ ∀ a : ℤ, a ≠ 0 →
      ∃ u ∈ U, ∃ b : ℕ, 0 < b ∧ a = u * b ∧
        Induces (signedExpand u f) (signedExpand a f) b := by
  obtain ⟨m, _, hm⟩ := positive hf h0 ht
  have h0r : f.reverse.coeff 0 ≠ 0 := by
    rw [coeff_zero_reverse]
    exact leadingCoeff_ne_zero.mpr hf.ne_zero
  obtain ⟨n, _, hn⟩ := positive (reverse_of_irreducible hf h0) h0r
    (reverse_nontorsion h0 ht)
  refine ⟨m.divisors.image (fun u : ℕ ↦ (u : ℤ)) ∪ n.divisors.image (fun u : ℕ ↦ -(u : ℤ)), ?_, ?_⟩
  · intro u hu
    rcases Finset.mem_union.mp hu with h | h
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h
      exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h
      have := Nat.pos_of_mem_divisors hd
      omega
  intro a ha
  have hg := Int.natAbs_pos.mpr ha
  rcases lt_or_gt_of_ne ha with h | h
  · obtain ⟨u, hu, b, hb, he, hs⟩ := hn _ hg
    have hu' := Nat.pos_of_mem_divisors hu
    refine ⟨-(u : ℤ), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, hu, rfl⟩),
      b, hb, ?_, ?_⟩
    · rw [neg_mul, ← Nat.cast_mul, ← he]
      omega
    · simpa only [signedExpand, ite_eq_left h, ite_eq_left (show -(u : ℤ) < 0 by omega),
        Int.natAbs_neg, Int.natAbs_natCast] using hs
  · obtain ⟨u, hu, b, hb, he, hs⟩ := hm _ hg
    refine ⟨u, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, hu, rfl⟩),
      b, hb, ?_, ?_⟩
    · rw [← Nat.cast_mul, ← he]
      omega
    · simpa only [signedExpand, ite_eq_right (not_lt.mpr h.le),
        ite_eq_right (show ¬ (u : ℤ) < 0 by omega), Int.natAbs_natCast] using hs

end Schinzel.RankOne

