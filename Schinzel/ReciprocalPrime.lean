module

public import Schinzel.ReciprocalSplit
public import Schinzel.Autocorrelation

@[expose] public section

/-!
# Prime divisibility on nonreciprocal hypersurfaces

If the nontorsion part on a general line is irreducible, separation from
the inverted equation makes this part coprime to its own reciprocal.
Coprimality persists on every multiple of the line. A reciprocal factor
in a factorization on such a multiple must therefore be a unit. Under
the flip criterion this gives irreducibility on every stable multiple.
-/

noncomputable section
namespace Schinzel
open Polynomial
variable {K : Type*} [Field K] {n : ℕ} {J : Laurent K n} {a : Vec n}

/-- Inversion commutes with power substitutions. Coprimality with the
reciprocal thus passes to the nontorsion part on each nonzero multiple. -/
theorem coprime_reverse_scale (hz : spec a J ≠ 0)
    (hc : IsCoprime (core (spec a J)) (RankOne.power (-1) (core (spec a J))))
    {t : ℤ} (ht : t ≠ 0) :
    IsCoprime (core (spec (t • a) J)) (RankOne.power (-1) (core (spec (t • a) J))) := by
  have hp := hc.map (RankOne.power t)
  rw [RankOne.power_mul, mul_comm (-1 : ℤ) t, ← RankOne.power_mul] at hp
  have he := core_spec_smul hz ht
  exact (hp.of_isCoprime_of_dvd_left he.dvd).of_isCoprime_of_dvd_right
    (map_dvd (RankOne.power (-1)) he.dvd)

variable [NumberField K]

/-- A full-rank equation distinct from its inverse cannot have an
irreducible core sharing a factor with its inverse on generic lines. -/
theorem outside_coprime_of_irreducible_core (hn : 2 ≤ n)
    (hj : Irreducible J) (hr : FullRank J) (hne : ¬Associated J (mirror J)) :
    Outside (fun a => Irreducible (core (spec a J)) →
      IsCoprime (core (spec a J)) (RankOne.power (-1) (core (spec a J)))) := by
  let _ := laurent_pid K
  have hnd : ¬ J ∣ mirror J := by
    intro hd
    exact hne (dvd_dvd_iff_associated.mp ⟨hd, by simpa using map_dvd mirror hd⟩)
  have hz : Outside (fun a => spec a J ≠ 0) :=
    ⟨collisionSet J, fun _ => spec_ne_zero hj.ne_zero⟩
  refine (hz.and (outside_core_not_dvd hn hj hr hnd)).mono ?_
  rintro a ⟨ha, h⟩ hi
  apply (hi.isCoprime_or_dvd _).resolve_right
  intro hd
  apply h
  rw [spec_mirror]
  exact hd.trans (map_dvd (RankOne.power (-1)) (isCore_core ha).dvd)

/-- For a nonreciprocal source, irreducibility at a single generic
direction propagates simultaneously to every stable multiple. -/
theorem FlipLines.stable_multiples (h : FlipLines K n) (hn : 2 ≤ n)
    (hj : Irreducible J) (hr : FullRank J) (hne : ¬Associated J (mirror J)) :
    Outside (fun a => Irreducible (core (spec a J)) →
      ∀ t : ℤ, t ≠ 0 → StableAlong J (t • a) →
        Irreducible (core (spec (t • a) J))) := by
  obtain ⟨S,hS⟩ := (h J hj hr).and (outside_core_nonunit hn hj hr)
  have hz : Outside (fun a => spec a J ≠ 0) :=
    ⟨collisionSet J, fun _ => spec_ne_zero hj.ne_zero⟩
  have hgen : Outside (Generic S) := ⟨S, fun _ ha => ha⟩
  refine (hgen.and (hz.and (outside_coprime_of_irreducible_core hn hj hr hne))).mono ?_
  rintro a ⟨ha, h0, hc⟩ hi t ht hs
  obtain ⟨hflip, hu⟩ := hS _ ((generic_smul_iff ht).mpr ha)
  exact (hflip hs).irreducible hu (coprime_reverse_scale h0 (hc hi) ht)

/-- Every obstructing prime in the root field divides the second
Smith invariant. This needs no primitive-line irreducibility theorem. -/
theorem FlipLines.prime_dvd_modulus (h : FlipLines K n) (hn : 2 ≤ n)
    (hj : Irreducible J) (hr : FullRank J) (hne : ¬Associated J (mirror J)) :
    Outside (fun a => StableAlong J a → ∀ f : K[X], Irreducible f →
      f.coeff 0 ≠ 0 → Associated (core (spec a J)) f.toLaurent →
      ∀ p : ℕ, p.Prime → ∀ z : AdjoinRoot f, z ^ p = AdjoinRoot.root f →
        p ∣ modulus hr) := by
  have hz : Outside (fun a => spec a J ≠ 0) :=
    ⟨collisionSet J, fun _ => spec_ne_zero hj.ne_zero⟩
  refine (hz.and (h.stable_multiples hn hj hr hne)).mono ?_
  rintro a ⟨ha,hl⟩ hs f hf hc hfa p hp z hz
  have hi := hfa.symm.irreducible (RankOne.toLaurent_irreducible hf hc)
  exact root_prime_dvd_modulus hj hr ha hs
    (fun t ht => hl hi _ (Int.natCast_ne_zero.mpr ht.ne')) hfa hc hp hz

theorem FlipLines.uniform (h : FlipLines K n) (hn : 2 ≤ n)
    (hj : Irreducible J) (hr : FullRank J) (hne : ¬Associated J (mirror J)) :
    UniformRootBound J := by
  have he := (Smith.uniform_list_second.{_,0,0} (F := J) hn hr).1
  refine ⟨max 4 (modulus hr), le_max_left _ _, (h.prime_dvd_modulus hn hj hr hne).mono ?_⟩
  intro a ha _ hs f hf hc hfa p hp z hz
  exact (Nat.le_of_dvd he (ha hs f hf hc hfa p hp z hz)).trans (le_max_right _ _)

end Schinzel
