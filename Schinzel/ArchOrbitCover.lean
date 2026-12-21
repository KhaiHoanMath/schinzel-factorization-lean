module

public import Schinzel.ArchOrbitSum
public import Schinzel.PencilHeightOrbits
public import Schinzel.PencilHeightEmbedding

@[expose] public section

/-!
# The sum over all algebraic critical pairs

The index set includes each embedding of each exact residue field.
An auxiliary common number field is used only for the pencil bound.
-/

noncomputable section
namespace Schinzel.Arch
open Real Finset NumberField Module

variable {ι : Type*} {s : Finset ι} {n : ι → ℤ} {q : Chart ι} {d : ι → ℚ}
variable {B C : ℕ} {H A : ℝ} {V : Finset (Mark ι)}

def ChartBudget (D : Critical.Chart s n q.m B C) (d : ι → ℚ) (H A : ℝ) : Prop :=
  ∀ (α L : Type) [Fintype α] [Field L] [NumberField L]
    (F : α → Type) [∀ r, Field (F r)] [∀ r, NumberField (F r)]
    (t u : ∀ r, F r) (e : ∀ r, F r →+* L),
    Function.Injective (fun r => (e r (t r),e r (u r))) →
    (∀ r, IntermediateField.adjoin ℚ {t r,u r} = ⊤) →
    (∀ r, Critical.Centre s n q.m (fun i => algebraMap ℚ (F r) (d i)) (t r) (u r)) →
    ∑ r, centreCharge D d H (t r) (u r) ≤ A

private theorem orbit_repeated (D : Critical.Chart s n q.m B C)
    (ha : Set.InjOn n s) (hd : ∀ i ∈ s, d i ≠ 0)
    (hH : 1 ≤ H) (hn : ∀ i ∈ s, ‖(n i:ℂ)‖ ≤ exp H)
    (hm : ∀ i ∈ s, ‖(q.m i:ℂ)‖ ≤ exp H)
    (o : Critical.CentreOrbit ℂ s n q.m d) :
    ∑ σ : o.E →+* ℂ, (Mark.mk q (σ o.x) (σ o.y)).cost s n
      (fun i => algebraMap ℚ ℂ (d i)) H ≤
      ∑ _σ : o.E →+* ℂ, centreCharge D d H o.x o.y := by
  rw [sum_const,card_univ,nsmul_eq_mul,Embeddings.card]
  exact sum_centre D ha hd o.centre hH hn hm

private theorem orbit_total (D : Critical.Chart s n q.m B C)
    (ha : Set.InjOn n s) (hd : ∀ i ∈ s, d i ≠ 0)
    (hH : 1 ≤ H) (hn : ∀ i ∈ s, ‖(n i:ℂ)‖ ≤ exp H)
    (hm : ∀ i ∈ s, ‖(q.m i:ℂ)‖ ≤ exp H)
    (I : Finset (Critical.CentreOrbit ℂ s n q.m d)) :
    ∑ z : Σ o : I, o.val.E →+* ℂ, (Mark.mk q (z.2 z.1.val.x) (z.2 z.1.val.y)).cost s n
        (fun i => algebraMap ℚ ℂ (d i)) H ≤
      ∑ z : Σ o : I, o.val.E →+* ℂ, centreCharge D d H z.1.val.x z.1.val.y := by
  rw [Fintype.sum_sigma,Fintype.sum_sigma]
  exact sum_le_sum fun o _ => orbit_repeated D ha hd hH hn hm o.val

theorem chart_sum (D : Critical.Chart s n q.m B C)
    (ha : Set.InjOn n s) (hd : ∀ i ∈ s, d i ≠ 0)
    (hv : ∀ R, R ∈ V ↔ R.chart = q ∧
      R.Critical s n (fun i => algebraMap ℚ ℂ (d i)))
    (hH : 1 ≤ H) (hn : ∀ i ∈ s, ‖(n i:ℂ)‖ ≤ exp H)
    (hm : ∀ i ∈ s, ‖(q.m i:ℂ)‖ ≤ exp H)
    (hb : ChartBudget D d H A) :
    ∑ R ∈ V, R.cost s n (fun i => algebraMap ℚ ℂ (d i)) H ≤ A := by
  classical
  obtain ⟨I,hi,ho⟩ := D.orbits ℂ ha hd
  let Z := Σ o : I, o.val.E →+* ℂ
  let f (z : Z) := Mark.mk q (z.2 z.1.val.x) (z.2 z.1.val.y)
  have hf : Function.Injective f := fun _ _ he =>
    hi (congrArg (fun R => (R.T,R.S)) he)
  have he : V = univ.image f := by
    ext R
    rw [hv,mem_image]
    constructor
    · rintro ⟨hr,hc⟩
      obtain ⟨o,ho,σ,hσ⟩ := ho R.T R.S (Mark.centre hc hr)
      refine ⟨⟨⟨o,ho⟩,σ⟩,mem_univ _,?_⟩
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj hσ
      dsimp only [f]
      rw [h₁,h₂,← hr]
    · rintro ⟨z,_,rfl⟩
      exact ⟨rfl,Mark.of_centre (z.1.val.image z.2)⟩
  let t (z : Z) := z.1.val.x
  let u (z : Z) := z.1.val.y
  obtain ⟨L,hL,e,hi',_⟩ := D.common_embeddings (F := fun z : Z => z.1.val.E)
    (t := t) (u := u) (fun z => z.2) ha hd hi (fun z => z.1.val.gen)
    (fun z => z.1.val.centre)
  rw [he,sum_image hf.injOn]
  exact (orbit_total D ha hd hH hn hm I).trans
    (hb Z L (fun z => z.1.val.E) t u e hi' (fun z => z.1.val.gen)
      (fun z => z.1.val.centre))

end Schinzel.Arch
