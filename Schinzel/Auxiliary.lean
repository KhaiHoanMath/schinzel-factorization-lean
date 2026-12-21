module

public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.NumberTheory.Wilson
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The auxiliary polynomial of §2.3

The variables indexed by false and true are X and Z. We include the endpoint
Z^B in the strip and count the entire triangle of forbidden monomials.
-/
namespace Schinzel.Auxiliary
noncomputable section
open MvPolynomial

variable {R l : ℕ}

/-- The strip of monomials of weights between (R²-1)ℓ and R²ℓ.
The extra index represents Z^(R²). -/
abbrev Strip (R l : ℕ) := Option (Fin (R^2) × Fin (l + 1))

/-- The coefficients of weight strictly below (R+1)ℓ, indexed starting
with the row of Z-degree R. -/
abbrev Triangle (R l : ℕ) := Σ t : Fin (R + 1), Fin ((t.val + 1) * l)

theorem card_strip (R l : ℕ) : Fintype.card (Strip R l) = R^2 * (l+1) + 1 := by
  simp [Strip]

theorem card_triangle (R l : ℕ) :
    Fintype.card (Triangle R l) * 2 = (R+1) * (R+2) * l := by
  simp only [Triangle, Fintype.card_sigma, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun t => (t+1)*l), ← Finset.sum_mul,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  rw [mul_right_comm, add_mul, Finset.sum_range_id_mul_two, Nat.add_sub_cancel]
  ring

theorem card_lt (hR : 4 ≤ R) (hl : 0 < l) :
    Fintype.card (Triangle R l) < Fintype.card (Strip R l) := by
  have h : (R+1)*(R+2) < R^2 * 2 := by nlinarith
  have hh := Nat.mul_lt_mul_of_pos_right h hl
  rw [← card_triangle, mul_right_comm (R^2)] at hh
  rw [card_strip, mul_add, mul_one]
  omega

/-- Exponent vector of a bivariate monomial. -/
def expPair (i j : ℕ) : Bool →₀ ℕ :=
  Finsupp.single false i + Finsupp.single true j

@[simp] lemma expPair_false (i j : ℕ) : expPair i j false = i := by simp [expPair]
@[simp] lemma expPair_true (i j : ℕ) : expPair i j true = j := by simp [expPair]

def stripExp (R l : ℕ) : Strip R l → (Bool →₀ ℕ)
  | none => expPair 0 (R^2)
  | some (j, i) => expPair ((R^2 - 1 - j.val) * l + i.val) j.val

theorem stripExp_injective (R l : ℕ) : Function.Injective (stripExp R l) := by
  rintro (_ | ⟨j, i⟩) (_ | ⟨u, v⟩) h
  · rfl
  · have ht := congrArg (fun d => d true) h
    simp only [stripExp, expPair_true] at ht
    omega
  · have ht := congrArg (fun d => d true) h
    simp only [stripExp, expPair_true] at ht
    omega
  · have ht := congrArg (fun d => d true) h
    simp only [stripExp, expPair_true] at ht
    obtain rfl := Fin.ext ht
    have hf := congrArg (fun d => d false) h
    simp only [stripExp, expPair_false, Nat.add_right_inj] at hf
    obtain rfl := Fin.ext hf
    rfl

theorem stripExp_weight (x : Strip R l) :
    (R^2-1)*l ≤ stripExp R l x false + l * stripExp R l x true ∧
      stripExp R l x false + l * stripExp R l x true ≤ R^2*l := by
  rcases x with _ | ⟨j, i⟩
  · simp only [stripExp, expPair_false, expPair_true, zero_add, mul_comm l]
    exact ⟨Nat.mul_le_mul_right _ (Nat.sub_le _ _), le_rfl⟩
  · have h₁ : (R^2 - 1 - j.val) + j.val = R^2 - 1 := by omega
    have h₂ : (R^2 - 1).succ = R^2 := by omega
    have hw : (R^2 - 1 - j.val) * l + i.val + l * j.val = (R^2-1)*l + i.val := by
      rw [add_right_comm, mul_comm l (j.val), ← add_mul, h₁]
    simp only [stripExp, expPair_false, expPair_true, hw]
    refine ⟨Nat.le_add_right _ _, ?_⟩
    exact calc
      _ ≤ (R^2 - 1) * l + l := Nat.add_le_add_left (by omega) _
      _ = R^2 * l := by rw [← Nat.succ_mul, h₂]

def lowExp (R l : ℕ) (x : Triangle R l) : Bool →₀ ℕ :=
  expPair x.2.val (R - x.1.val)

lemma lowExp_covers (d : Bool →₀ ℕ)
    (h : d false + l * d true < (R+1) * l) :
    ∃ x : Triangle R l, lowExp R l x = d := by
  have hj : d true ≤ R := by
    by_contra! hh
    have := Nat.mul_le_mul_left l (show R+1 ≤ d true by omega)
    rw [mul_comm l (R+1)] at this
    omega
  have hi : d false < (R - d true + 1) * l := by
    have h' := congrArg (· * l) (show R-d true+1+d true = R+1 by omega)
    rw [add_mul, mul_comm (d true)] at h'
    omega
  refine ⟨⟨⟨R - d true, by omega⟩, ⟨d false, hi⟩⟩, ?_⟩
  ext x
  cases x <;> simp [lowExp, Nat.sub_sub_self hj]

variable {k : Type*} [Field k]

/-- Place an array of coefficients on the strip of monomials. -/
def assemble (k : Type*) [Field k] (R l : ℕ) :
    (Strip R l → k) →ₗ[k] MvPolynomial Bool k where
  toFun c := ∑ x, monomial (stripExp R l x) (c x)
  map_add' c c' := by simp [map_add, Finset.sum_add_distrib]
  map_smul' a c := by simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, map_smul]

lemma assemble_apply (c : Strip R l → k) (x : Strip R l) :
    (assemble k R l c).coeff (stripExp R l x) = c x := by
  change (∑ y, monomial (stripExp R l y) (c y)).coeff _ = _
  rw [coeff_sum]
  simp [coeff_monomial, (stripExp_injective R l).eq_iff]

/-- The dimension argument works for every linear transformation of polynomials. -/
theorem exists_auxiliary (k : Type*) [Field k] {R l : ℕ} (hR : 4 ≤ R) (hl : 0 < l)
    (T : MvPolynomial Bool k →ₗ[k] MvPolynomial Bool k) :
    ∃ P : MvPolynomial Bool k, P ≠ 0 ∧
      (∀ d ∈ P.support, (R^2 - 1) * l ≤ d false + l * d true ∧
        d false + l * d true ≤ R^2 * l) ∧
      ∀ d ∈ (T P).support, (R + 1) * l ≤ d false + l * d true := by
  let A : (Strip R l → k) →ₗ[k] (Triangle R l → k) :=
    LinearMap.pi fun x => (lcoeff k (lowExp R l x)).comp (T.comp (assemble k R l))
  have hker : A.ker ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_pi, Module.finrank_pi]
    exact card_lt hR hl
  obtain ⟨c, hc, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨assemble k R l c, ?_, ?_, ?_⟩
  · intro h
    apply hn
    funext x
    rw [← assemble_apply c x, h]
    simp
  · intro d hd
    change d ∈ (∑ x, monomial (stripExp R l x) (c x)).support at hd
    obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp (support_sum hd)
    obtain rfl := Finset.mem_singleton.mp (support_monomial_subset hx)
    exact stripExp_weight x
  · intro d hd
    by_contra! h
    obtain ⟨x, rfl⟩ := lowExp_covers d h
    exact mem_support_iff.mp hd (congrFun (LinearMap.mem_ker.mp hc) x)

/-- The invariant derivation ∂/∂X − X^(ℓ−1) ∂/∂Z. -/
def deriv (k : Type*) [Field k] (l : ℕ) : MvPolynomial Bool k →ₗ[k] MvPolynomial Bool k :=
  (pderiv false).toLinearMap - (X false : MvPolynomial Bool k) ^ (l-1) • (pderiv true).toLinearMap

lemma deriv_apply (l : ℕ) (P : MvPolynomial Bool k) :
    deriv k l P = pderiv false P - X false ^ (l-1) * pderiv true P := rfl

theorem deriv_mul (l : ℕ) (P Q : MvPolynomial Bool k) :
    deriv k l (P * Q) = deriv k l P * Q + P * deriv k l Q := by
  simp only [deriv_apply, pderiv_mul]
  ring

/-- Every surviving monomial comes from one of weight exactly one higher. -/
theorem deriv_support (hl : 0 < l) (P : MvPolynomial Bool k) (d : Bool →₀ ℕ)
    (hd : d ∈ (deriv k l P).support) :
    ∃ e ∈ P.support, e false + l * e true = d false + l * d true + 1 := by
  have hmem {i : Bool} {m : Bool →₀ ℕ} (h : m ∈ (pderiv i P).support) :
      m + Finsupp.single i 1 ∈ P.support := by
    rw [mem_support_iff, coeff_pderiv] at h
    exact mem_support_iff.mpr (left_ne_zero_of_mul h)
  rw [deriv_apply] at hd
  rcases Finset.mem_union.mp (MvPolynomial.support_sub Bool _ _ hd) with h | h
  · exact ⟨_, hmem h, by simp; omega⟩
  · obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (support_mul _ _ h)
    rw [support_X_pow, Finset.mem_singleton] at hu
    subst u
    refine ⟨_, hmem hv, ?_⟩
    simp [mul_add]
    omega

theorem iterate_support (hl : 0 < l) (P : MvPolynomial Bool k) (a : ℕ) (d : Bool →₀ ℕ)
    (hd : d ∈ ((deriv k l)^[a] P).support) :
    ∃ e ∈ P.support, e false + l * e true = d false + l * d true + a := by
  induction a generalizing d with
  | zero => exact ⟨d, hd, rfl⟩
  | succ a ih =>
    rw [Function.iterate_succ_apply'] at hd
    obtain ⟨f, hf, hfd⟩ := deriv_support hl _ _ hd
    obtain ⟨e, he, hef⟩ := ih f hf
    exact ⟨e, he, by omega⟩

/-- The correction term C(X,1) in the Witt addition law, with its sign.
All divisions in the coefficients are made in ℕ, before mapping into k. -/
def correction (k : Type*) [Field k] (l : ℕ) : MvPolynomial Bool k :=
  -∑ i ∈ Finset.range (l-1),
    C (((l.choose (i+1) / l : ℕ)) : k) * X false ^ (i+1)

/-- Translation by the length-two Witt vector (1,0). -/
def translate (k : Type*) [Field k] (l : ℕ) :
    MvPolynomial Bool k →ₐ[k] MvPolynomial Bool k :=
  aeval fun
    | false => X false + 1
    | true => X true + correction k l

private lemma choose_identity (hl : l.Prime) {i : ℕ} (hi : i < l-1) :
    (l.choose (i+1) / l) * (i+1) = (l-1).choose i := by
  apply Nat.eq_of_mul_eq_mul_left hl.pos
  rw [← mul_assoc, Nat.mul_div_cancel' (hl.dvd_choose_self (by omega) (by omega))]
  simpa [Nat.sub_add_cancel hl.pos] using (Nat.add_one_mul_choose_eq (l-1) i).symm

theorem deriv_correction (k : Type*) [Field k] (hl : l.Prime) :
    deriv k l (correction k l) = X false ^ (l-1) - (X false + 1) ^ (l-1) := by
  unfold correction
  rw [map_neg, map_sum, add_pow, Finset.sum_range_succ]
  simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one]
  rw [add_comm (∑ i ∈ Finset.range (l-1), _), sub_add_eq_sub_sub, sub_self, zero_sub]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := choose_identity hl (Finset.mem_range.mp hi)
  rw [← h]
  simp [deriv_apply, map_natCast]
  ring


@[simp] theorem translate_X (l : ℕ) :
    translate k l (X false) = X false + 1 := aeval_X _ _

@[simp] theorem translate_Z (l : ℕ) :
    translate k l (X true) = X true + correction k l := aeval_X _ _

@[simp] theorem translate_C (l : ℕ) (c : k) : translate k l (C c) = C c := by
  unfold translate
  rw [aeval_C, algebraMap_eq]

@[simp] lemma deriv_X (k : Type*) [Field k] (l : ℕ) : deriv k l (X false) = 1 := by
  simp [deriv_apply]

@[simp] lemma deriv_Z (k : Type*) [Field k] (l : ℕ) :
    deriv k l (X true) = - X false ^ (l-1) := by
  simp [deriv_apply]

theorem deriv_commutes (hl : l.Prime) (P : MvPolynomial Bool k) :
    deriv k l (translate k l P) = translate k l (deriv k l P) := by
  have hX (j : Bool) : deriv k l (translate k l (X j)) = translate k l (deriv k l (X j)) := by
    cases j
    · simp [deriv_apply]
    · rw [translate_Z, map_add, deriv_Z, deriv_correction k hl, map_neg, map_pow, translate_X]
      ring
  induction P using MvPolynomial.induction_on with
  | C a => simp [deriv_apply]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, ← map_add, ← map_add]
  | mul_X P j ih =>
    rw [map_mul, deriv_mul, ih, hX, ← map_mul, ← map_mul, ← map_add, ← deriv_mul]

/-- Upper bound on the weights of all nonzero coefficients. -/
def Upper (l n : ℕ) (P : MvPolynomial Bool k) : Prop :=
  ∀ d ∈ P.support, d false + l * d true ≤ n

namespace Upper

variable {m n : ℕ} {P Q : MvPolynomial Bool k}

lemma add (hP : Upper l n P) (hQ : Upper l n Q) : Upper l n (P+Q) := by
  intro d hd
  rcases Finset.mem_union.mp (support_add hd) with h | h
  · exact hP d h
  · exact hQ d h

lemma mul (hP : Upper l m P) (hQ : Upper l n Q) : Upper l (m + n) (P*Q) := by
  intro d hd
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hd)
  simp only [Finsupp.add_apply, mul_add]
  have := hP u hu
  have := hQ v hv
  omega

lemma one (l n : ℕ) : Upper l n (1 : MvPolynomial Bool k) := by
  intro d hd
  simp only [support_one, Finset.mem_singleton] at hd
  simp [hd]

lemma pow (hP : Upper l m P) (e : ℕ) : Upper l (m*e) (P^e) := by
  induction e with
  | zero => rw [pow_zero]; exact one _ _
  | succ e he => rw [pow_succ, Nat.mul_succ]; exact he.mul hP

lemma const (l : ℕ) (c : k) : Upper l 0 (C c) := by
  intro d hd
  rw [C_apply] at hd
  have h := Finset.mem_singleton.mp (support_monomial_subset hd)
  simp [h]

lemma sum {ι : Type*} {s : Finset ι} {F : ι → MvPolynomial Bool k}
    (hF : ∀ i ∈ s, Upper l n (F i)) : Upper l n (∑ i ∈ s, F i) := by
  intro d hd
  obtain ⟨x, hx, hx'⟩ := Finset.mem_biUnion.mp (support_sum hd)
  exact hF x hx d hx'

lemma mono (hP : Upper l m P) (hm : m ≤ n) : Upper l n P :=
  fun d hd => (hP d hd).trans hm

lemma x (k : Type*) [Field k] (l : ℕ) : Upper l 1 (X (R := k) false) := by
  intro d hd
  simp only [support_X, Finset.mem_singleton] at hd
  simp [hd]

lemma z (k : Type*) [Field k] (l : ℕ) : Upper l l (X (R := k) true) := by
  intro d hd
  simp only [support_X, Finset.mem_singleton] at hd
  simp [hd]

lemma correction_le (k : Type*) [Field k] (l : ℕ) : Upper l l (correction k l) := by
  unfold correction Upper
  rw [support_neg]
  refine Upper.sum fun i hi => ?_
  refine ((Upper.const l _).mul ((x k l).pow (i+1))).mono ?_
  have := Finset.mem_range.mp hi
  omega

lemma translate_le (hP : Upper l m P) : Upper l m (translate k l P) := by
  rw [← support_sum_monomial_coeff P, map_sum]
  refine Upper.sum fun d hd => ?_
  have hm : monomial d (P.coeff d) =
      C (P.coeff d) * X false ^ (d false) * X true ^ (d true) := by
    rw [C_apply, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial,
      monomial_mul_monomial, zero_add, mul_one, mul_one]
    have he : d = Finsupp.single false (d false) + Finsupp.single true (d true) := by
      ext i
      cases i <;> simp
    exact congrArg (fun t => monomial t (P.coeff d)) he
  rw [hm, map_mul, map_mul, map_pow, map_pow, translate_X, translate_Z, translate_C]
  refine (((const l _).mul (((x k l).add (one _ _)).pow _)).mul
    (((z k l).add (correction_le k l)).pow _)).mono ?_
  simpa using hP d hd

end Upper


lemma iterate_translate (hl : l.Prime) (P : MvPolynomial Bool k) (a : ℕ) :
    (deriv k l)^[a] (translate k l P) = translate k l ((deriv k l)^[a] P) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, deriv_commutes hl]

/-- §2.3 up to the pole calculation. One nonzero polynomial serves at both
centres, simultaneously for every order of differentiation. This also works
over a field of arbitrary characteristic if C(X,1) is defined by the same
integral formula. -/
theorem exists_witt_auxiliary (k : Type*) [Field k] {R l : ℕ} (hR : 4 ≤ R) (hl : l.Prime) :
    ∃ P : MvPolynomial Bool k, P ≠ 0 ∧ ∀ a : ℕ,
      (∀ d ∈ ((deriv k l)^[a] P).support,
        (R^2 - 1) * l ≤ d false + l * d true + a ∧
          d false + l * d true + a ≤ R^2 * l) ∧
      ∀ d ∈ (translate k l ((deriv k l)^[a] P)).support,
        (R+1) * l ≤ d false + l * d true + a ∧
          d false + l * d true + a ≤ R^2 * l := by
  obtain ⟨P, hn, hP, ht⟩ := exists_auxiliary k hR hl.pos (translate k l).toLinearMap
  have hx : Upper l (R^2*l) P := fun e he => (hP e he).2
  refine ⟨P, hn, fun a => ⟨?_, ?_⟩⟩
  · intro d hd
    obtain ⟨e, he, hw⟩ := iterate_support hl.pos P a d hd
    rw [← hw]
    exact hP e he
  · intro d hd
    rw [← iterate_translate hl] at hd
    obtain ⟨e, he, hw⟩ := iterate_support hl.pos _ a d hd
    rw [← hw]
    exact ⟨ht e he, hx.translate_le e he⟩


section Powers

/-- In characteristic ℓ a derivation iterated ℓ times is again a derivation.
The commutator with D on End(A) is the difference of two commuting operators. -/
theorem iterate_leibniz {A : Type*} [CommRing A] [Nontrivial A] [Algebra k A]
    (D : Module.End k A) (hD : ∀ x y, D (x*y) = D x*y + x*D y)
    (hl : l.Prime) [CharP k l] (x y : A) :
    D^[l] (x*y) = D^[l] x * y + x * D^[l] y := by
  let L : Module.End k (Module.End k A) := LinearMap.mulLeft k D
  let T : Module.End k (Module.End k A) := LinearMap.mulRight k D
  let M (a : A) : Module.End k A := LinearMap.mulLeft k a
  have h (a : A) : (L - T) (M a) = M (D a) := by
    ext z
    change D (a*z) - a * D z = D a * z
    rw [hD, add_sub_cancel_right]
  have hpow (n : ℕ) : ((L-T)^n) (M x) = M (D^[n] x) := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, h, Function.iterate_succ_apply']
  have : Fact l.Prime := ⟨hl⟩
  have : CharP (Module.End k (Module.End k A)) l :=
    charP_of_injective_algebraMap (algebraMap k _).injective l
  have hcom : Commute (L-T) T := by
    change (L-T)*T = T*(L-T)
    ext f z
    rfl
  have hh := add_pow_char_of_commute l hcom
  have hcancel : L-T+T = L := by
    ext f z
    change D (f z) - f (D z) + f (D z) = D (f z)
    exact sub_add_cancel _ _
  rw [hcancel] at hh
  have hm := congrArg (fun f : Module.End k (Module.End k A) => f (M x)) hh
  change (L ^ l) (M x) = ((L - T) ^ l + T ^ l) (M x) at hm
  rw [LinearMap.add_apply, hpow] at hm
  unfold L T at hm
  rw [LinearMap.pow_mulLeft, LinearMap.pow_mulRight] at hm
  have hh' := LinearMap.congr_fun hm y
  change (D ^ l) (x*y) = D^[l] x * y + x * (D ^ l) y at hh'
  simpa only [pow_apply_eq_iterate] using hh'

lemma iter_X_pow (k : Type*) [Field k] (l n : ℕ) :
    (deriv k l)^[n] (X false ^ n) = ↑n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hd : deriv k l (X false ^ (n+1)) = (n+1) • (X false ^ n) := by
      simp [deriv_apply, nsmul_eq_mul]
    rw [Function.iterate_succ_apply, hd, ← pow_apply_eq_iterate, map_nsmul,
      pow_apply_eq_iterate, ih, nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul]

/-- In characteristic ℓ, Wilson's theorem turns the ℓ-th derivative of Z
into 1. This is the step that rules out invariant factors of low Z-degree. -/
theorem iter_char_eq (hl : l.Prime) [CharP k l] (P : MvPolynomial Bool k) :
    (deriv k l)^[l] P = pderiv true P := by
  have : Fact l.Prime := ⟨hl⟩
  have : CharP (MvPolynomial Bool k) l :=
    charP_of_injective_algebraMap (algebraMap k _).injective l
  have hX (j : Bool) : (deriv k l)^[l] (X j) = pderiv true (X (R := k) j) := by
    cases j
    · have he : l = (l-2)+2 := by have := hl.one_lt; omega
      nth_rw 2 [he]
      simp [Function.iterate_succ_apply, deriv_apply, iterate_map_zero]
    · have hW : (((l-1).factorial : ℕ) : MvPolynomial Bool k) = -1 := by
        simpa only [map_natCast, map_neg, map_one] using congrArg (ZMod.castHom (dvd_refl l) (MvPolynomial Bool k))
          (ZMod.wilsons_lemma l)
      have he : l = (l-1)+1 := by have := hl.one_lt; omega
      nth_rw 2 [he]
      rw [Function.iterate_succ_apply, deriv_Z, iterate_map_neg, iter_X_pow, hW, neg_neg,
        pderiv_X_self]
  induction P using MvPolynomial.induction_on with
  | C a =>
    have he : l = (l-1)+1 := by have := hl.one_lt; omega
    nth_rw 2 [he]
    rw [Function.iterate_succ_apply]
    simp [deriv_apply, iterate_map_zero]
  | add P Q hP hQ => rw [iterate_map_add, hP, hQ, map_add]
  | mul_X P j ih =>
    rw [iterate_leibniz (deriv k l) (deriv_mul l) hl, hX, ih, pderiv_mul]

end Powers

section Elimination

private lemma degree_dvd {P J : MvPolynomial Bool k} (hp : P ≠ 0) (hd : J ∣ P) :
    degreeOf true J ≤ degreeOf true P := by
  obtain ⟨Q, rfl⟩ := hd
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp)]
  exact Nat.le_add_right _ _

/-- Low-degree polynomials genuinely depending on Z have nonzero Z
derivative, even in characteristic ℓ. -/
lemma pderiv_ne [CharP k l] {J : MvPolynomial Bool k}
    (hj : 0 < degreeOf true J) (hb : degreeOf true J < l) :
    pderiv true J ≠ 0 := by
  intro h
  apply hj.not_ge
  rw [degreeOf_le_iff]
  intro d hd
  by_contra! hpos
  have hm : d true < l := (le_degreeOf_of_mem_support true hd).trans_lt hb
  have hne : (d true : k) ≠ 0 :=
    (CharP.cast_eq_zero_iff k l _).not.mpr (Nat.not_dvd_of_pos_of_lt hpos hm)
  let d' := d - Finsupp.single true 1
  have hd' : d' + Finsupp.single true 1 = d :=
    Finsupp.sub_add_single_one_cancel hpos.ne'
  have ht : d' true + 1 = d true := by simpa using congrArg (fun e => e true) hd'
  have hx := coeff_pderiv (i := true) J d'
  rw [h, hd', ← Nat.cast_add_one, ht] at hx
  exact mul_ne_zero (mem_support_iff.mp hd) hne (by simpa using hx.symm)

lemma pderiv_degree_lt {J : MvPolynomial Bool k} (hj : 0 < degreeOf true J) :
    degreeOf true (pderiv true J) < degreeOf true J := by
  suffices degreeOf true (pderiv true J) ≤ degreeOf true J - 1 by omega
  rw [degreeOf_le_iff]
  intro d hd
  rw [mem_support_iff, coeff_pderiv] at hd
  have hm := le_degreeOf_of_mem_support true (mem_support_iff.mpr (left_ne_zero_of_mul hd))
  simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hm
  omega

/-- A principal ideal generated by a polynomial of Z-degree in [1,ℓ)
cannot be preserved by the invariant derivation. -/
lemma not_dvd_deriv [CharP k l] (hl : l.Prime) {J : MvPolynomial Bool k}
    (hj : 0 < degreeOf true J) (hb : degreeOf true J < l) :
    ¬ J ∣ deriv k l J := by
  intro h
  have hiter (n : ℕ) : J ∣ (deriv k l)^[n] J := by
    induction n with
    | zero => exact dvd_refl _
    | succ n ih =>
      obtain ⟨A, ha⟩ := ih
      rw [Function.iterate_succ_apply', ha, deriv_mul]
      exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_right _ _)
  have hh := hiter l
  rw [iter_char_eq hl] at hh
  exact (pderiv_degree_lt hj).not_ge (degree_dvd (pderiv_ne hj hb) hh)

lemma deriv_pow_succ (l n : ℕ) (J : MvPolynomial Bool k) :
    deriv k l (J^(n+1)) = J^n * ((n+1 : ℕ) * deriv k l J) := by
  simp only [deriv_apply, pderiv_pow, Nat.add_sub_cancel]
  ring

private lemma lift_power [CharP k l] {J F : MvPolynomial Bool k}
    (hJ : Prime J) (hD : ¬ J ∣ deriv k l J) {n : ℕ} (hn : n+1 < l)
    (hf : J^(n+1) ∣ F) (hd : J^(n+1) ∣ deriv k l F) : J^(n+2) ∣ F := by
  obtain ⟨A, rfl⟩ := hf
  rw [deriv_mul, deriv_pow_succ] at hd
  have h1 := dvd_sub hd (dvd_mul_right (J^(n+1)) (deriv k l A))
  rw [add_sub_cancel_right, mul_assoc, pow_succ,
      mul_dvd_mul_iff_left (pow_ne_zero n hJ.ne_zero)] at h1
  have hnz : ((n+1 : ℕ) : k) ≠ 0 :=
    (CharP.cast_eq_zero_iff k l _).not.mpr (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) hn)
  have hu : IsUnit ((n+1 : ℕ) : MvPolynomial Bool k) := by
    simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hnz).map (C (σ := Bool))
  have hA : J ∣ A := by
    rcases hJ.dvd_or_dvd h1 with h | h
    · rcases hJ.dvd_or_dvd h with hu' | hd'
      · exact (hJ.not_isUnit (isUnit_of_dvd_unit hu' hu)).elim
      · exact (hD hd').elim
    · exact h
  rw [pow_succ J (n+1)]
  exact mul_dvd_mul_left _ hA

/-- A common prime factor of the first B+1 iterates would occur to order
at least B+1 in the original polynomial, unless it is invariant. -/
theorem high_multiplicity [CharP k l] {B : ℕ} (hB : B < l) {J P : MvPolynomial Bool k}
    (hJ : Prime J) (hD : ¬ J ∣ deriv k l J)
    (h : ∀ i ≤ B, J ∣ (deriv k l)^[i] P) :
    J^(B+1) ∣ P := by
  have h' (n i : ℕ) (hni : n+i ≤ B) : J^(n+1) ∣ (deriv k l)^[i] P := by
    induction n generalizing i with
    | zero => rw [pow_one]; exact h i (by omega)
    | succ n ih =>
      apply lift_power hJ hD (by omega) (ih i (by omega))
      rw [← Function.iterate_succ_apply' (deriv k l) i P]
      exact ih _ (by omega)
  exact h' B 0 (by omega)

/-- The common irreducible divisors over k[X,Z] of P, ∂P, …, ∂^B P all
have Z-degree zero. The proof is in the polynomial ring, without passage
to its fraction field. -/
theorem no_common_factor [CharP k l] (hl : l.Prime) {B : ℕ} (hB : B < l)
    {J P : MvPolynomial Bool k} (hp : P ≠ 0) (hb : degreeOf true P ≤ B)
    (hJ : Irreducible J) (h : ∀ i ≤ B, J ∣ (deriv k l)^[i] P) :
    degreeOf true J = 0 := by
  by_contra! hpos
  have hd : J ∣ P := h 0 (Nat.zero_le _)
  have hlt := ((degree_dvd hp hd).trans hb).trans_lt hB
  have hD := not_dvd_deriv hl (Nat.pos_of_ne_zero hpos) hlt
  have hm := (degree_dvd hp (high_multiplicity hB hJ.prime hD h)).trans hb
  rw [degreeOf_pow_eq true J _ hJ.ne_zero] at hm
  have hge := Nat.mul_le_mul_left (B+1) (show 1 ≤ degreeOf true J by omega)
  omega

theorem common_divisor_independent [CharP k l] (hl : l.Prime) {B : ℕ} (hB : B < l)
    {P : MvPolynomial Bool k} (hp : P ≠ 0) (hb : degreeOf true P ≤ B)
    (J : MvPolynomial Bool k) (h : ∀ i ≤ B, J ∣ (deriv k l)^[i] P) :
    degreeOf true J = 0 := by
  induction J using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp
  | h₂ u hu =>
    have hd := degree_dvd (P := (1 : MvPolynomial Bool k)) one_ne_zero hu.dvd
    simpa using hd
  | h₃ a q ha hq ih =>
    rw [degreeOf_mul_eq hq.ne_zero ha, ih (fun i hi => dvd_of_mul_left_dvd (h i hi))]
    have hq' := no_common_factor hl hB hp hb hq.irreducible
      (fun i hi => dvd_of_mul_right_dvd (h i hi))
    exact hq'

/-- Upper weight Bℓ implies Z-degree at most B. -/
lemma degree_Z {B : ℕ} {P : MvPolynomial Bool k} (hl : 0 < l) (h : Upper l (B*l) P) :
    degreeOf true P ≤ B := by
  apply degreeOf_le_iff.mpr
  intro d hd
  apply Nat.le_of_mul_le_mul_left _ hl
  rw [mul_comm l B]
  exact (Nat.le_add_left _ _).trans (h d hd)

end Elimination
