module

public import Schinzel.ToricCentralLift
public import Schinzel.ToricGraphScale
public import Schinzel.ToricCornerModel

@[expose] public section

/-!
# From local sheets to a lower bound for the contact divisor

The root at the corner determines a factor of the formal splitting
along the graph. The contact estimate for that factor uses the
auxiliary polynomial argument. No intersection pairing is required.
-/

namespace Schinzel.Toric
open Polynomial Hensel

theorem LocalSheets.contact {K : Type*} [Field K] [CharZero K]
    (h : LocalSheets K) : SurfaceContact K := by
  intro q B hB hm hd ho hn hp hs
  have hn₀ : branch q ≠ 0 := fun e => hn (by rw [e,map_zero])
  obtain ⟨j,hj,hj',P,hmodel,hcorner⟩ := h.1 q hm hd ho hn₀
  let qj := q.map (pull (scale 2 j))
  have hpow : Irreducible (qj.map (algebraMap _ (FractionRing (Laurent K 2)))) := by
    unfold qj
    rw [Polynomial.map_map]
    exact hp j hj hj'
  have he : qj.natDegree = q.natDegree := hm.natDegree_map _
  have hdeg : (P.map (graphSubstitution B)).natDegree = q.natDegree :=
    ((hmodel.1.natDegree_map _).trans hmodel.natDegree).trans he
  have hdeg' := hd.trans_eq hdeg.symm
  have hn' := branch_scalar_nonzero hj hn
  have ho' := ordered_scalar hj ho
  have hs' := split_scalar hm hs hj
  obtain ⟨F,G,hpair,hf,hf',hg,hg'⟩ :=
    hmodel.lifted (hm.map _) (hd.trans_eq he.symm) hn' hs'
  have hi := hmodel.graph_irreducible B hpow
  obtain ⟨τ,ht,hroot⟩ := exists_graph_root (algebraMap K (AlgebraicClosure K)) hB hcorner
  refine ⟨j,hj,hj',?_⟩
  intro Δ A hA hA'
  have hl := h.2 qj P B hB (hm.map _) (hd.trans_eq he.symm) ho' hn' hmodel A hA hA'
  have hreg : RegularPair B Δ A (P.map (graphSubstitution B)) F G :=
    ⟨hpair,hf,hf',hg,hg',hl _ _ hpair hf hg,hl _ _ hpair.symm hg hf⟩
  rw [← hdeg]
  rcases lifted_formal_root hpair hroot with hF|hG
  · exact hreg.contact hdeg' hi ht hroot hF
  · exact hreg.symm.contact hdeg' hi ht hroot hG

end Schinzel.Toric
