module

public import Schinzel.ToricClosedContacts

@[expose] public section

/-!
# Auxiliary polynomials vanishing along a proper part of the graph

The variables have distinct roles. The degree in the parameter normal
to the graph is bounded by N, and the degree of each coefficient along
the graph by M. The d entries are the coefficients in the sheet
coordinate. Imposing R orders of vanishing on at most d − 1 sheets
leaves a nonzero solution, with an explicit margin in the degree bound.
-/

noncomputable section
namespace Schinzel.Toric
open Polynomial Module Finset

variable {d B a c M N R : ℕ} {K : Type*} [Field K]

section Box

variable {S : Type*} [Semiring S] [Module K S]

private def pack (K : Type*) [Field K] {S : Type*} [Semiring S] [Module K S] (n : ℕ) :
    (Fin n → S) →ₗ[K] S[X] where
  toFun v := ∑ i, monomial i.val (v i)
  map_add' x y := by simp only [Pi.add_apply,map_add,sum_add_distrib]
  map_smul' b x := by simp only [Pi.smul_apply,RingHom.id_apply,smul_sum,smul_monomial]

private lemma pack_coeff (v : Fin N → S) (i : Fin N) :
    (pack K N v).coeff i.val = v i := by
  change (∑ j : Fin N, monomial j.val (v j)).coeff i.val = _
  rw [finsetSum_coeff,sum_eq_single i]
  · simp [coeff_monomial]
  · intro j _ hji
    rw [coeff_monomial,Finsupp.single_apply,ite_eq_right (fun h => hji (Fin.ext h))]
  · simp

private lemma pack_degree (v : Fin N → S) : (pack K N v).natDegree ≤ N := by
  refine natDegree_sum_le_of_forall_le _ _ ?_
  exact fun i _ => (natDegree_monomial_le _).trans i.isLt.le

private lemma pack_outside (v : Fin N → S) (j : ℕ) (hj : N ≤ j) :
    (pack K N v).coeff j = 0 := by
  change (∑ i : Fin N, monomial i.val (v i)).coeff j = _
  rw [finsetSum_coeff]
  exact sum_eq_zero fun i _ => coeff_eq_zero_of_natDegree_lt
    ((natDegree_monomial_le _).trans_lt (i.isLt.trans_le hj))

end Box

private def packed (K : Type*) [Field K] (d N M : ℕ) :
    (Fin d × Fin N × Fin M → K) →ₗ[K] (Fin d → Polynomial (K[X])) where
  toFun v z := pack K N fun i => pack K M fun j => v (z,i,j)
  map_add' x y := by
    ext z : 1
    simp only [Pi.add_apply,← map_add]
    apply congrArg (pack K N)
    funext i
    exact map_add (pack K M) (fun j => x (z,i,j)) (fun j => y (z,i,j))
  map_smul' b x := by
    ext z : 1
    simp only [Pi.smul_apply,RingHom.id_apply,← map_smul]
    apply congrArg (pack K N)
    funext i
    exact map_smul (pack K M) b (fun j => x (z,i,j))

private lemma packed_injective : Function.Injective (packed K d N M) := by
  intro x y h
  funext ⟨z,i,j⟩
  have e : pack K N (fun i => pack K M fun j => x (z,i,j)) =
      pack K N (fun i => pack K M fun j => y (z,i,j)) := congrFun h z
  simpa only [pack_coeff] using congrArg (fun f : Polynomial (K[X]) =>
    (f.coeff i.val).coeff j.val) e

private lemma packed_degree (v : Fin d × Fin N × Fin M → K) (z : Fin d) :
    (packed K d N M v z).natDegree ≤ N ∧
      ∀ j, ((packed K d N M v z).coeff j).natDegree ≤ M := by
  let x (i : Fin N) := pack K M fun j => v (z,i,j)
  change (pack K N x).natDegree ≤ N ∧ ∀ j, ((pack K N x).coeff j).natDegree ≤ M
  refine ⟨pack_degree _, fun j => ?_⟩
  rcases lt_or_ge j N with hj|hj
  · rw [pack_coeff (K := K) x ⟨j,hj⟩]
    exact pack_degree _
  · rw [pack_outside _ _ hj,natDegree_zero]
    exact Nat.zero_le _

private lemma packed_kernel {r : ℕ} (hr : r < d*(N*M))
    (φ : (Fin d → Polynomial (K[X])) →ₗ[K] (Fin r → K)) :
    ∃ G, G ≠ 0 ∧ (∀ z, (G z).natDegree ≤ N ∧ ∀ j, ((G z).coeff j).natDegree ≤ M) ∧
      φ G = 0 := by
  have hn : ¬ Function.Injective (φ.comp (packed K d N M)) := by
    intro hinj
    have hh := LinearMap.finrank_le_finrank_of_injective hinj
    rw [finrank_pi,finrank_pi,Fintype.card_fin,Fintype.card_prod,Fintype.card_prod,
      Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at hh
    exact hr.not_ge hh
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨x,y,hxy,hne⟩ := hn
  refine ⟨packed K d N M (x-y),?_,packed_degree _ ,?_⟩
  · rw [map_sub]
    exact sub_ne_zero.mpr (fun he => hne (packed_injective he))
  · rw [map_sub,map_sub,sub_eq_zero]
    exact hxy

private lemma auxiliary_sizes (hd : 2 ≤ d) (hB : 64*d^4*a < B) (c : ℕ) :
    ∃ M N R : ℕ, d*M+c < B*(R-N) ∧ (d-1)*R*(M+c+a*R+1) < d*(N*M) := by
  let L := 8*d^2*(c+1)
  let M := B*L
  let N := 4*d^2*L
  let R := (4*d^2+2*d)*L
  have hd' : 0 < d := by omega
  have hB' : 0 < B := by omega
  have hl : c+1 ≤ L := Nat.le_mul_of_pos_left _ (by positivity)
  have hL : 0 < L := by omega
  have hM : c < d*M := hl.trans (Nat.le_trans (Nat.le_mul_of_pos_left L hB')
    (Nat.le_mul_of_pos_left _ hd'))
  have hr : R = N + 2*d*L := by unfold R N; ring
  refine ⟨M,N,R,?_,?_⟩
  · rw [hr,Nat.add_sub_cancel_left,show B*(2*d*L) = 2*(d*M) by unfold M; ring]
    omega
  have hr₁ : R ≤ 6*d^2*L := by
    apply Nat.mul_le_mul_right
    nlinarith
  have hr₂ : R*(c+1) ≤ L^2 := by
    calc
      _ ≤ (8*d^2*L)*(c+1) :=
        Nat.mul_le_mul_right _ (hr₁.trans (by gcongr; norm_num))
      _ = L^2 := by unfold L; ring
  have hr₃ : R*(a*R) ≤ (36*d^4*a)*L^2 := by
    refine (Nat.mul_le_mul hr₁ (Nat.mul_le_mul_left _ hr₁)).trans_eq ?_
    ring
  have hb : 36*d^4*a + 1 ≤ B := by
    have : 36*d^4*a ≤ 64*d^4*a := by gcongr; norm_num
    omega
  have hcost : (d-1)*R*(c+1+a*R) ≤ d*B*L^2 := by
    rw [mul_assoc (d-1),mul_add R]
    refine (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.add_le_add hr₂ hr₃)).trans ?_
    rw [← one_add_mul,add_comm 1,← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb)
  have hmain : (d-1)*R*M + 2*d*B*L^2 ≤ d*(N*M) := by
    unfold M N R
    generalize he : d-1 = e
    have hde : d = e+1 := by omega
    rw [hde]
    ring_nf
    omega
  have hpos : 0 < d*B*L^2 := by positivity
  rw [show M+c+a*R+1 = M + (c+1+a*R) by omega,mul_add]
  have htwo : 2*d*B*L^2 = 2*(d*B*L^2) := by ring
  omega

/-- More coefficients than the equations for vanishing to order R.
The strict degree inequality is the one needed after taking the norm. -/
theorem exists_graph_kernel (K : Type*) [Field K] {d B a c : ℕ}
    (hd : 2 ≤ d) (hB : 64*d^4*a < B) :
    ∃ M N R : ℕ, d*M+c < B*(R-N) ∧
      ∀ φ : (Fin d → Polynomial (K[X])) →ₗ[K] (Fin ((d-1)*R*(M+c+a*R+1)) → K),
        ∃ G, G ≠ 0 ∧ (∀ z, (G z).natDegree ≤ N ∧ ∀ j, ((G z).coeff j).natDegree ≤ M) ∧
          φ G = 0 := by
  obtain ⟨M,N,R,h₁,h₂⟩ := auxiliary_sizes hd hB c
  exact ⟨M,N,R,h₁,packed_kernel h₂⟩

end Schinzel.Toric
