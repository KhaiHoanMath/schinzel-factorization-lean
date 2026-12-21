module

public import Schinzel.Reduction
public import Schinzel.CoreWidth

@[expose] public section

/-!
# A finite decomposition into stable specializations

This is the unconditional part of the higher-rank factorization statement.
The isogeny and its complete factorization are fixed in each residue
class before selecting the line. Every factor on that list contributes
a nonunit nontorsion part. These parts are pairwise nonassociate.
Their individual irreducibility is the remaining condition in Induces.
-/

noncomputable section
namespace Schinzel
open Matrix
variable {K : Type*} [Field K] {n : ℕ} {F : Laurent K n}

/-- A list of full-rank factors on stable lines, with their product. -/
structure StableFactors (F : Laurent K n) (a : Vec n) (U : Mat n) (b : Vec n)
    (l : List (Laurent K n)) : Prop where
  direction : U.mulVec b = a
  nonzero : spec a F ≠ 0
  source : Associated (pull U F) l.prod
  factors : ∀ J ∈ l, Irreducible J ∧ FullRank J ∧ StableAlong J b
  surviving : ∀ J ∈ l, spec b J ≠ 0 ∧ ¬IsUnit (core (spec b J))
  distinct : l.Pairwise (fun J R => ¬Associated (core (spec b J)) (core (spec b R)))
  target : Associated (core (spec a F)) (l.map (fun J => core (spec b J))).prod

theorem StableFactors.induces_iff {a b : Vec n} {U : Mat n} {l : List (Laurent K n)}
    (h : StableFactors F a U b l) :
    Induces F a U b l ↔ ∀ J ∈ l, Irreducible (core (spec b J)) :=
  ⟨fun hh J hj => (hh.surviving J hj).2, fun hi =>
    ⟨h.direction, h.nonzero, h.source, fun J hj => (h.factors J hj).1,
      fun J hj => ⟨(h.surviving J hj).1, hi J hj⟩, h.distinct, h.target⟩⟩

variable [NumberField K]

theorem stable_factors_at_isogeny (hn : 2 ≤ n) (hf : Irreducible F) (hr : FullRank F)
    {U : Mat n} (hu : U.det ≠ 0) :
    ∃ l : List (Laurent K n), Outside fun a =>
      U.mulVecLin.range = lattice (modulus hr) a →
        ∀ b, U.mulVec b = a → StableFactors F a U b l := by
  obtain ⟨l,hi,ha⟩ := exists_factorization (pull_ne_zero hu hf.ne_zero)
  have hd : ∀ J ∈ l, J ∣ pull U F :=
    fun _ hj => (List.dvd_prod hj).trans ha.symm.dvd
  have hfull : ∀ J ∈ l, FullRank J :=
    fun _ hj => fullRank_factor hu hf hr (hi _ hj) (hd _ hj)
  have hs := (squarefree_pull hu hf).squarefree_of_dvd ha.symm.dvd
  have hsep := separate_fullRank_list hn hi hfull (squarefree_list hs hi)
  have he : Outside (fun b => ∀ J ∈ l, spec b J ≠ 0 ∧ ¬IsUnit (core (spec b J))) := by
    apply Outside.list
    intro J hj
    exact Outside.and ⟨collisionSet J, fun _ => spec_ne_zero (hi _ hj).ne_zero⟩
      (outside_core_nonunit hn (hi _ hj) (hfull _ hj))
  have hz : Outside (fun a => spec a F ≠ 0) :=
    ⟨collisionSet F, fun _ => spec_ne_zero hf.ne_zero⟩
  refine ⟨l, (hz.and ((he.and hsep).descend hu)).mono ?_⟩
  intro a H hU b hb
  obtain ⟨hmem,hpair⟩ := H.2 b hb
  refine ⟨hb, H.1, ha, ?_, hmem, hpair, ?_⟩
  · intro J hj
    exact ⟨hi J hj, hfull J hj, stable_of_lattice hf.ne_zero (countComparison_second hf hr)
      hu hU hb (hi J hj) (hd J hj)⟩
  · have hp := ha.map (spec b)
    rw [spec_pull, hb, map_list_prod] at hp
    exact core_prod l H.1 hp


/-- Unconditional decomposition, with the prescribed lattice and an
entire factor list for each of the finitely many residue classes. -/
theorem finite_stable_factors (hn : 2 ≤ n) (hf : Irreducible F) (hr : FullRank F) :
    let e := modulus hr
    0 < e ∧ ∃ (U : (Fin n → ZMod e) → Mat n)
      (l : (Fin n → ZMod e) → List (Laurent K n)),
      (∀ c, (U c).det ≠ 0) ∧ ∃ N : ℕ, ∀ a : Vec n, NoShortRelation N a →
        let c := fun i => (a i : ZMod e)
        (U c).mulVecLin.range = lattice e a ∧
          ∃ b, StableFactors F a (U c) b (l c) := by
  classical
  let e := modulus hr
  have he : 0 < e := (Smith.uniform_list_second.{_,0,0} (F := F) hn hr).1
  let _ : NeZero e := ⟨he.ne'⟩
  obtain ⟨U, hU, hL⟩ := residue_isogenies (n := n) he
  choose l hl using fun c => stable_factors_at_isogeny hn hf hr (hU c)
  refine ⟨he, U, l, hU, (eventually_generic_iff _).mp ?_⟩
  have h : Outside (fun a => ∀ c ∈ (Finset.univ : Finset (Fin n → ZMod e)),
      (U c).mulVecLin.range = lattice e a →
      ∀ b, (U c).mulVec b = a → StableFactors F a (U c) b (l c)) :=
    Outside.all fun c _ => hl c
  refine h.mono ?_
  intro a ha
  let c := fun i => (a i : ZMod e)
  have heq : (U c).mulVecLin.range = lattice e a := hL a
  obtain ⟨b, hb⟩ := LinearMap.mem_range.mp (heq.symm ▸ mem_lattice e a)
  exact ⟨heq, b, ha c (Finset.mem_univ _) heq b hb⟩

end Schinzel

