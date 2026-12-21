# Schinzel’s factorization conjecture

[![Lean verification](https://github.com/KhaiHoanMath/schinzel-factorization-lean/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/KhaiHoanMath/schinzel-factorization-lean/actions/workflows/lean.yml)

**Khai-Hoan Nguyen-Dang** · Morningside Center of Mathematics, Chinese Academy of Sciences

[Manuscript (PDF)](paper/Schinzel-Theorem-A.pdf) · [LaTeX source](paper/Schinzel-Theorem-A.tex) · [Lean library](Schinzel.lean) · [Axiom audit](Audit.lean)

**Theorem A is proved in Lean for every number field and every dimension.** The main declaration in [LinkedWitt.lean](scripts/witt-link/LinkedWitt.lean) is

```lean
theorem theoremA (K : Type*) [Field K] [NumberField K] (n : ℕ) : TheoremA K n :=
  theoremA_of_witt (fun _ => InVanishingRange) rangeTop affineTheorem
```

The theorem covers nonprimitive directions and reciprocal equations. In full affine rank $n\ge 2$ it gives the prescribed lattice $\mathbb Z a+d_2\mathbb Z^n$, where $d_2$ is the second Smith invariant of the lattice of **vertex differences**. See [the expanded statement check](scripts/witt-link/CheckStatement.lean), [the statement](Schinzel/Descent.lean), [the two factorization rules](Schinzel/Specialization.lean) and [the modulus](Schinzel/TheoremA.lean).

Run `bash scripts/verify.sh` from the repository root for the complete check. The library proves the geometric estimates and reduces the arithmetic to two statements of the Witt vanishing theory. The [linked build](scripts/witt-link/README.md) replays the relevant proof terms from the public ABC export and instantiates both statements. The audit starts at `Schinzel.theoremA` and permits only `propext`, `Classical.choice` and `Quot.sound`. A plain `lake build` stops before the external proof replay.

## Guide to the proof

| Result | Lean declaration in `Schinzel` | Verification |
| --- | --- | --- |
| Two-variable Abhyankar–Jung | [`Toric.abhyankar_jung`](Schinzel/ToricAbhyankarJung.lean) and [the factorial bound](Schinzel/ToricAJTwoParameters.lean) | Library |
| [Contact estimate in the tower of fields](LOCAL-SPLITTING.md) | [`surfaceBounds`](Schinzel/ToricAbhyankarJung.lean) | Library |
| Common zeros in every dimension | [`commonZeros_all`](Schinzel/CommonAllRanks.lean) | Library |
| Reduction to Witt vanishing and interpolation | [`theoremA_of_witt`](Schinzel/ToricAbhyankarJung.lean) | Library |
| [Root-discriminant estimate](#the-root-discriminant-estimate-in-every-dimension) in all ranks at least two | `root_discriminant_lower_bound` | Linked |
| Irreducibility on general stable lines | `stable_line_irreducibility` | Linked |
| Both assertions of Theorem A | [`theoremA` and `schinzel_factorization`](scripts/witt-link/LinkedWitt.lean) | Linked |

## The question

Write $F_a(T)=F(T^{a_1},\ldots,T^{a_n})$ and let $P^\circ$ denote the quotient of $P$ by all its torsion factors, taken with multiplicity. Can a finite list of monomial substitutions account for every irreducible factor of $F_a^\circ$ when $a$ has no short integral relation?

In [Specialization.lean](Schinzel/Specialization.lean), `Induces F a U b l` uses the same list $l$ for both factorizations. It asserts that $a=Ub$, that $F_a$ is nonzero, and that the irreducible factors $J$ of $F_U$ listed in $l$ yield, after specialization and removal of torsion, pairwise nonassociate irreducibles with product associated to $F_a^\circ$. The factorizations allow Laurent units.

* `FactorizationRule F` chooses a finite set of nonsingular integral matrices and a uniform cutoff before the direction $a$.
* `FiniteRule F e` also requires the image lattice of the selected matrix to be $\mathbb Z a+e\mathbb Z^n$.
* [TorsionZeros.lean](Schinzel/TorsionZeros.lean) characterizes $P^\circ$ through its geometric zeros, including multiplicities. [TestLine.lean](Schinzel/TestLine.lean) constructs admissible directions in prescribed residue classes.

## Special cases and alternative proofs

### Support of affine rank at most two

Take the integral span of the differences of **all** exponents in the support. Its rank is the affine dimension of the Newton polytope. [SupportRank.lean](Schinzel/SupportRank.lean) proves that a unimodular change of variables followed by removal of an unused coordinate cannot increase this rank. Iteration reduces every equation of affine rank at most two to the one-variable or plane theorem. The linked result has the following statement for arbitrary ambient dimension $n$.

```lean
theorem theoremA_support_rank_le_two {F : Laurent K n}
    (hi : Irreducible F) (ht : NonTorsion F)
    (hr : Module.finrank ℤ (supportDifferences F) ≤ 2) : Conclusion F
```

The prescribed image lattice in `Conclusion` applies when the equation has full rank and $n\ge2$. For a polygon in a larger ambient space this theorem gives the finite factorization rule.


[AffineLine.lean](Schinzel/AffineLine.lean) proves `Schinzel.theoremA_onLine` when the exponents are of the form $o+md$ for fixed integral vectors $o,d$ and integers $m$. Both positive and negative exponents are allowed. For example, an equation in the single character $X^3Y^{-5}Z^2$ falls within this case, provided it is irreducible and nontorsion.

[RankDrop.lean](Schinzel/RankDrop.lean) completes the kernel of an integral weight to a unimodular basis. After translating the support, one coordinate disappears. [Extend.lean](Schinzel/Extend.lean) and [Descent.lean](Schinzel/Descent.lean) carry the finite rule back through the unused variable and the change of coordinates. Iterating gives the result from the following one-variable argument.

### One variable

[OneVariable.lean](Schinzel/OneVariable.lean) proves `Schinzel.finite_rule_one` for every irreducible nontorsion Laurent polynomial in one variable over a number field. It covers every nonzero integer exponent, including negative ones.

[RankOne.lean](Schinzel/RankOne.lean) uses a field norm and Northcott finiteness to bound the number of irreducible factors of power substitutions. At a level maximizing this number, no further substitution can split a factor. Descent through a greatest common divisor produces a finite list. [RankOneLaurent.lean](Schinzel/RankOneLaurent.lean) passes to Laurent polynomials and proves the signed version.

### Eisenstein primes at the vertices

Suppose $F$ has integral coefficients and full affine rank $n\ge 2$. For each vertex $v$ of its Newton polytope, suppose there is a prime $p_v$ which does not divide the coefficient at $v$, divides every other coefficient, and divides each other vertex coefficient to order exactly one. For example, $15+10X+6Y$ satisfies these conditions with the primes $2,3,5$.

[EisensteinRule.lean](Schinzel/EisensteinRule.lean) proves `theoremA_of_vertex_eisenstein` over $\mathbb Q$, including irreducibility of $F$ and the finite rule for **every** positive modulus. Indeed, on a line with distinct exponents, the extreme terms come from vertices. After a monomial shift, the prime attached to the leading term gives Eisenstein's criterion. [GenericIrreducibility.lean](Schinzel/GenericIrreducibility.lean) explains why this also controls every nonsingular pullback.

### One prime for the whole equation

Let $F$ be an integral Laurent polynomial of full affine rank $n\ge 2$. Suppose reduction modulo one prime $p$ leaves exactly one term, and $p^2$ divides no vertex coefficient. The surviving term may lie in the interior of the Newton polytope.

[SinglePrime.lean](Schinzel/SinglePrime.lean) proves **irreducibility of the entire generic specialization over $\mathbb Q$**, before any cyclotomic factors are removed. In particular, `theoremA_of_single_prime` gives irreducibility of $F$, both assertions of Theorem A and the finite rule for every positive modulus. Neither irreducibility nor stability is assumed.

* In a proper factorization, scale the two factors separately to be integral and nonzero modulo $p$. Each reduction is a Laurent unit. [IndependentSupports.lean](Schinzel/IndependentSupports.lean) and [PositivePair.lean](Schinzel/PositivePair.lean) give a direction in which the unique leading terms of both factors differ from their surviving terms. Their product gives a vertex coefficient divisible by $p^2$. [SurvivingTerms.lean](Schinzel/SurvivingTerms.lean) justifies the comparison after rescaling. This argument also works on every nonsingular pullback.
* A proper splitting on a generic line would now have a reciprocal factor by partial reversal. In an integral factorization the two ends of that factor agree up to sign. Since it has positive degree and reduces to a monomial, both ends are divisible by $p$. Neither end of the complementary factor can be divisible by $p$, so it must be constant. See [MonomialRule.lean](Schinzel/MonomialRule.lean) and [MonomialReduction.lean](Schinzel/MonomialReduction.lean).

For example, [PrimeFamily.lean](Schinzel/PrimeFamily.lean) covers $1+p\sum_{v\in S\setminus\{0\}} X^v$ whenever $S$ contains zero and the coordinate vectors. Taking $S=\{0,\pm e_1,\ldots,\pm e_n\}$ gives the reciprocal family

$$1+p\sum_{i=1}^n(T^{a_i}+T^{-a_i}).$$

[SinglePrimeNorm.lean](Schinzel/SinglePrimeNorm.lean) gives the same conclusions over a number field when the rational norm satisfies the single-prime criterion up to a Laurent unit.

## Higher rank

[Descent.lean](Schinzel/Descent.lean) defines `Schinzel.TheoremA K n`, including both assertions of the manuscript. Here are the two principal results for general equations.

* [StableFactors.lean](Schinzel/StableFactors.lean) proves `finite_stable_factors` **unconditionally**. For each residue class of $a$ modulo $e=d_2$, one can fix a matrix $U$ and a full list of irreducible factors $J$ of $F_U$. For all sufficiently general $a$ in that class, $U\mathbb Z^n=\mathbb Z a+e\mathbb Z^n$ and $a=Ub$. Every $J$ has full rank and stays irreducible under all nonsingular pullbacks through which $b$ factors. The polynomials $J_b^\circ$ are nonunits, are pairwise nonassociate and multiply to $F_a^\circ$ up to a unit. This intermediate construction alone does not rule out common factors. The lemma `StableFactors.induces_iff` identifies the one additional conclusion required for the same list to work in Theorem A.
* [Reduction.lean](Schinzel/Reduction.lean) proves the following **conditional** theorem over a number field $K$.

```lean
theorem theoremA_of_lines_only
    (hl : ∀ r : ℕ, 2 ≤ r → r ≤ n → LineTheorem K r) : TheoremA K n
```

For a full-rank irreducible $J$, `LineTheorem` asks that $J_b^\circ$ be irreducible outside finitely many proper rational hyperplanes whenever $J$ stays irreducible under every nonsingular pullback whose column lattice contains $b$. The exceptional hyperplanes may depend on $J$. [StableResidue.lean](Schinzel/StableResidue.lean) reduces the latter stability test to a single isogeny per residue class. The proof no longer assumes either `ComponentDescription` or `CommonZeros`. The older reductions remain available.

[Equivalence.lean](Schinzel/Equivalence.lean) proves the converse. For an irreducible full-rank equation in dimension at least two, `FullRank.nonTorsion` supplies the nontorsion hypothesis. On a stable line any source factorization in Theorem A has just one entry, so the target is irreducible. Thus, for each number field, the assertion in all dimensions is equivalent to the stable-line assertion in all ranks at least two. The linked proof gives this conclusion as `stable_line_irreducibility`.

### The second Smith invariant

The comparison `countComparison_second` is unconditional over every field of characteristic zero. It bypasses the component description in the earlier reduction [TheoremA.lean](Schinzel/TheoremA.lean). Here is the argument.

1. Over an algebraic closure, normalize the irreducible factors of $F(X^m)$ by translating the least exponent to zero and making its coefficient one. [SupportClasses.lean](Schinzel/SupportClasses.lean) groups them by support. Each group is invariant under both the deck transformations and Galois conjugation. Its product therefore descends to a divisor of $F$ over the ground field. Irreducibility forces a single group.
2. All these factors have the same stabilizer under the deck group. [OrbitIndex.lean](Schinzel/OrbitIndex.lean) and [DeckIndex.lean](Schinzel/DeckIndex.lean) relate its index to the factor count, including multiplicities. The Smith calculation bounds the exponent of the quotient.
3. Consequently, for any divisor on the cover and any two exponents $v,w$ in its support, $m$ divides every coordinate of $d_2(v-w)$. [SupportDescent.lean](Schinzel/SupportDescent.lean) uses this congruence to descend factors and compare the two factor counts.

[Smith.lean](Schinzel/Smith.lean) and [SmithBasis.lean](Schinzel/SmithBasis.lean) derive the exponent bound from the power-cover data. For a diagonalization with positive entries $a_i$, the modulus is

$$e=\gcd_{i<j}\operatorname{lcm}(a_i,a_j).$$

Lean proves that this value is independent of the diagonalization and equals $d_2$ in divisibility order. The earlier `countComparison_of_components` remains available as a separate implication.

[Reduced.lean](Schinzel/Reduced.lean) proves squarefreeness under nonsingular pullback in characteristic zero. [FullRank.lean](Schinzel/FullRank.lean) proves that nonunit divisors inherit full affine rank. [FactorCount.lean](Schinzel/FactorCount.lean) proves stability along the chosen line. [Lattice.lean](Schinzel/Lattice.lean) and [Specialization.lean](Schinzel/Specialization.lean) make the choice of isogenies finite and combine the exceptional sets for the individual factors.

### Separating the specialized factors

Let $J$ be irreducible of full affine rank at least two and $J\nmid R$. [Separation.lean](Schinzel/Separation.lean) proves that $J_a^\circ\nmid R_a$ for generic $a$.

1. [BoxDivision.lean](Schinzel/BoxDivision.lean) bounds the degree of any common divisor of two specializations, including multiplicities. For every fixed $D>0$ this degree is less than $\lVert a\rVert_\infty/D$ outside a finite exceptional set of hyperplanes. The proof compares the dimension of a box of Laurent monomials modulo two equations with the number of independent powers in a quotient of $K[T]$.
2. [TorsionGalois.lean](Schinzel/TorsionGalois.lean) constructs one equation $H$ over $K$ with $J\nmid H$ such that every torsion zero of $J_a$ belongs to $H_a$, simultaneously for all $a$. The proof uses a power conjugate or a torsion translate. [PowerAvoid.lean](Schinzel/PowerAvoid.lean), [TwistAvoid.lean](Schinzel/TwistAvoid.lean) and [TwistProduct.lean](Schinzel/TwistProduct.lean) ensure that the auxiliary product misses $J$.
3. If $J_a^\circ$ divided $R_a$, then every zero of $J_a$ on the torus would lie on $(HR)_a$. [SparseRadical.lean](Schinzel/SparseRadical.lean) bounds multiplicities by the number of terms minus one. Thus $J_a$ would divide the specialization of a fixed power of $HR$, contradicting the dimension bound and the lower bound on the width of $J_a$.
4. [CoreWidth.lean](Schinzel/CoreWidth.lean) also gives a quantitative bound for the degree lost to torsion. For large $N$ and `NoShortRelation N a`, this loss is at most $C_J\lVert a\rVert_\infty/N$.

This argument only needs to exclude divisibility by an entire nontorsion part. The stronger common-zero assertion is proved below in every dimension.

### The plane case

The linked proof of `theoremA_two` covers every irreducible nontorsion plane equation. The three arguments below are independent proofs for particular classes, using only the ordinary build.

Over any field, [PlaneElimination.lean](Schinzel/PlaneElimination.lean) constructs two nonzero one-variable eliminants by Laurent Bézout identities. For each pair of roots of the eliminants, all directions realizing that pair at a point of infinite order are proportional. [PlaneRelations.lean](Schinzel/PlaneRelations.lean) and [Plane.lean](Schinzel/Plane.lean) deduce the common-zero theorem in dimension two.

Write $F^\vee(X)=F(X^{-1})$ and let $N(F)$ be the product of the coefficient conjugates over all embeddings of $K$ into an algebraic closure of $\mathbb Q$. In divisibility tests we regard $N(F)$ as a polynomial over $K$. Each row below gives a **proved case** of Theorem A, including the prescribed lattice in full rank. The hypotheses of irreducibility and absence of torsion are understood.

| Coefficient field | Sufficient condition | Lean proof |
| --- | --- | --- |
| Totally real, including $\mathbb Q$ | $F$ is not associated to $F^\vee$. | [theoremA_plane_nonreciprocal](Schinzel/StableReciprocal.lean) |
| CM | $F$ is not associated to $\overline{F}^\vee$. | [theoremA_plane_cm_nonreciprocal](Schinzel/CMRule.lean) |
| Any number field | $F^2\nmid N(F)$ and $F\nmid N(F^\vee)$. | [theoremA_plane_normDisjoint](Schinzel/NormRule.lean) |

[NormInvolution.lean](Schinzel/NormInvolution.lean) supplies a test for the last row. Suppose $F$ is absolutely irreducible of full rank, its coefficient ratios generate $K$, and no field automorphism $\sigma$ with $\sigma^2=1$ makes $F$ associated to $\sigma(F)^\vee$. Then Theorem A holds for $F$. The identity is included in the test. Absence of a centre of symmetry of the support suffices in place of the automorphism test by [NormCriterion.lean](Schinzel/NormCriterion.lean).

Here is the argument over a totally real field. If $F_a=AB$, replace $B$ by its reciprocal to obtain $H$. The identity $HH^\vee=F_aF_a^\vee$ bounds the support size of $H$ uniformly, by integrality and the sums of coefficient squares over the embeddings. [RealFlip.lean](Schinzel/RealFlip.lean) proves this estimate. The pattern of equal differences of exponents takes only finitely many forms. [LiftPattern.lean](Schinzel/LiftPattern.lean) and [Autocorrelation.lean](Schinzel/Autocorrelation.lean) lift the identity to a nonsingular monomial substitution. Stability forces $A$ or $B$ to be reciprocal up to a unit. The same alternative holds for the core. If $F$ and $F^\vee$ are nonassociate, any nonunit reciprocal divisor of the core contradicts the plane common-zero theorem. The CM argument uses conjugate inversion. For the norm argument, [NormCorrelation.lean](Schinzel/NormCorrelation.lean) lifts the product identity for $N(F)$ while using stability only for $F$.

### Common zeros in all dimensions

[CommonAllRanks.lean](Schinzel/CommonAllRanks.lean) proves **`commonZeros_all`**. Fix two nonassociate irreducible Laurent polynomials over a number field. Outside finitely many proper rational hyperplanes in the direction, every common zero of their specializations in the multiplicative group is torsion. This includes nonprimitive directions.

The proof uses two inductions. In [CommonChartBound.lean](Schinzel/CommonChartBound.lean), partition each vanishing sum at a putative common zero into minimal vanishing subsums. Consider the differences of exponents within these blocks. If the differences span a proper subspace, projection gives a common-zero problem in smaller dimension. In full rank they control the size of the direction. [CommonPowerLower.lean](Schinzel/CommonPowerLower.lean) uses the span estimates for the individual blocks to deduce a lower bound on the degree of a common nontorsion factor. The second induction, in [RankInductionCommon.lean](Schinzel/RankInductionCommon.lean), descends through intermediate tori to exclude such a factor. Neither induction assumes Theorem A.

[CommonFactorization.lean](Schinzel/CommonFactorization.lean) applies reflection and rank descent. The endpoints are `theoremA_nonreciprocal`, `theoremA_cm_nonreciprocal` and `theoremA_normDisjoint`, under the three respective conditions in the plane table. Over totally real fields, `theoremA_iff_primitive_reciprocal` isolates the primitive stable-line assertion for full-rank reciprocal equations in ranks two through the ambient dimension. [CommonRamification.lean](Schinzel/CommonRamification.lean) also proves `squarefree_core_all` and `RamHeight.regular_all` in the full-rank setting.

### Three variables and the common-zero theorem

[ThreeZeros.lean](Schinzel/ThreeZeros.lean) proves **`commonZeros_three`**. For two nonassociate irreducible Laurent polynomials in three variables over a number field, every common zero of $F_a$ and $G_a$ in the multiplicative group is a root of unity outside finitely many exceptional hyperplanes in the direction $a$. There is no bound on $\lVert a\rVert_\infty$ here.

[ThreeLines.lean](Schinzel/ThreeLines.lean) proves both assertions of Theorem A in three variables under each of the three conditions in the plane table. The respective endpoints are `theoremA_three_nonreciprocal`, `theoremA_three_cm_nonreciprocal` and `theoremA_three_normDisjoint`. The proof includes rank descent. Over a totally real field `theoremA_three_iff_primitive_reciprocal` reduces the unrestricted three-variable problem to primitive stable lines of reciprocal equations of ranks two and three.

Write $\nu(a)$ for the least sup norm of a nonzero integral relation on $a$ and $D=\nu(a)-1$. After removing the coordinate gcd we may assume that $a$ is primitive. Suppose $\alpha$ is a common nontorsion zero of degree $d$ over $K$.

1. The argument below gives $d>D^2$ for sufficiently large $D$.
2. Choose a minimal prime $P$ of $(F,G)$ contained in the ideal of the point $\alpha^a$. There are only finitely many choices. [CurveDimension.lean](Schinzel/CurveDimension.lean) bounds the dimension of the image of the box of radius $B$ modulo $P$ by $C(B+1)$. If $P$ contains $X^w-1$ with $w\ne0$, one fixed such $w$ gives an exceptional hyperplane.
3. Otherwise take a shortest relation $v$. The binomial $X^v-1$ vanishes at the point and is nonzero modulo $P$. [CurveCut.lean](Schinzel/CurveCut.lean) iterates multiplication by this binomial in the filtered coordinate ring. Every box at the point then has image dimension at most $C(D+1)$. By [PrimitiveImage.lean](Schinzel/PrimitiveImage.lean), one box spans $K(\alpha)$ since the coordinates of $a$ are coprime. This contradicts the quadratic lower bound.

### How the degree bound works

Let $F$ be irreducible and $F\nmid G$ over a number field. In any dimension [CommonHeight.lean](Schinzel/CommonHeight.lean) proves `log_common_degree`. There is a constant $C>0$ such that, for every integer $m\ge1$,

$$\nu(a)>C m^3\quad\Longrightarrow\quad \deg p>m^m$$

for each common nontorsion irreducible factor $p$ of the two specializations, represented with nonzero constant term. [PowerCommon.lean](Schinzel/PowerCommon.lean) deduces $\deg p>D^k$ for any fixed $k$ once $D$ is large and $\nu(a)>D$.

* **Lower height bound.** [Dobrowolski.lean](Schinzel/Dobrowolski.lean) proves a version of [Dobrowolski's theorem](https://doi.org/10.4064/aa-34-4-391-401) with an integer parameter. For $m\ge 2^{20}$ and an algebraic integer of degree at most $m^m$ with distinct nonnegative powers, its Mahler measure satisfies $M^{2^{30}m^3}>2$. [BoundedAuxiliary.lean](Schinzel/BoundedAuxiliary.lean) constructs a polynomial with many vanishing derivatives by pigeonholing all conjugate values at once. [JetFrobenius.lean](Schinzel/JetFrobenius.lean) gives divisibility by a high power of a prime. [LogExtrapolation.lean](Schinzel/LogExtrapolation.lean) forces more distinct roots than the degree permits. [WeakDescent.lean](Schinzel/WeakDescent.lean) treats any prime power at which the degree drops. The height version includes nonintegral numbers via a denominator estimate.
* **Upper height bound.** Split each equation at a root into minimal vanishing subsums. Across any gap in one subsum the two partial sums are nonzero. The two expressions for their common value up to sign give the local bounds in [GapHeight.lean](Schinzel/GapHeight.lean). If $d=\deg p\le m^m$, every projected exponent difference within such a block has size at most $C_1 d m^3$.
* **Dimension comparison.** [ChartCommon.lean](Schinzel/ChartCommon.lean) uses the lattice generated by the differences inside the blocks. The translated blocks lift to a finite family in this lattice. A common nonunit divisor of all the lifts would give a common nonunit divisor of $F,G$. In the new coordinates the radius is controlled by the largest projected difference within a block. The box estimate with a sufficiently large multiple of $m^3$ now gives a contradiction.

For a single full-rank irreducible equation in rank at least two, [RelationDegree.lean](Schinzel/RelationDegree.lean) gives $D^k\le C_{F,k}d^{k+1}$ for every $k\ge1$ and $\nu(a)>D$. This holds for each nontorsion irreducible factor, independently of stability.

### Factorization in every rank with a size bound

[LogRange.lean](Schinzel/LogRange.lean) and [LogDescent.lean](Schinzel/LogDescent.lean) measure the size of $a$ after division by the gcd of its coordinates. Writing $a_0$ for this primitive part, the hypotheses are

$$m\ge C,\qquad \nu(a)>C m^3,\qquad \lVert a_0\rVert_\infty\le m^m.$$

Under each field and polynomial condition in the plane table the two conclusions hold in this range. The proofs are `theoremA_log_nonreciprocal`, `theoremA_log_cm_nonreciprocal` and `theoremA_log_normDisjoint`. The same finite set of isogenies works for all $m$ and all nonzero multiples of an admissible direction. The prescribed image lattice is still computed from $a$. Indeed, [LogCommon.lean](Schinzel/LogCommon.lean) establishes coprimality on the primitive direction and pulls the Bézout identity back by the power map. [LogTransfer.lean](Schinzel/LogTransfer.lean) tracks the change of radius and relation length under a fixed isogeny. The all-dimensional argument above removes the size restriction from these three results.

### Heights, uniqueness and simplicity

[SupportRigidity.lean](Schinzel/SupportRigidity.lean) proves uniqueness of the support relation assuming the common-zero theorem in the given rank. On a proper subset of the support, insert one monomial at a time. If the new monomial is in the span of its predecessors, its coordinates can be computed using a nonsingular minor of their conjugates. [MinimalPair.lean](Schinzel/MinimalPair.lean) supplies simultaneous bounded integral representatives. [CramerBound.lean](Schinzel/CramerBound.lean) and [RatioDescent.lean](Schinzel/RatioDescent.lean) bound the coordinate heights independently of the field of the root. Northcott leaves finitely many coefficient vectors, each excluded by the common-zero theorem. A repeated factor would supply a second relation via the Euler derivative.

[CoreRegularity.lean](Schinzel/CoreRegularity.lean) combines the degree and height bounds and proves squarefreeness of the core. The results apply unconditionally in ranks two and three to irreducible full-rank equations over every number field, **including reciprocal equations**. Simplicity alone allows several distinct factors. In every rank at least two [LogRegularity.lean](Schinzel/LogRegularity.lean) gives a further test under the same irreducibility and full-rank assumptions. Fix a box of exponents. For $\nu(a)>C m^3$ and a nontorsion factor of degree at most $m^m$, every equation in that box vanishing at the factor is divisible by $F$. The coefficients can depend on $a$ and on the factor.

### The uniform prime bound

[Uniformity.lean](Schinzel/Uniformity.lean) proves `uniform_core_prime_bound`. Fix a full-rank irreducible $J$ in dimension at least two over a number field $K$. Outside finitely many hyperplanes, suppose $J_a^\circ$ is represented by an irreducible $f\in K[T]$ with $f(0)\ne0$. Let $\alpha$ be a root. If $\alpha=z^p$ in $L=K(\alpha)$ for a prime $p$, then $p$ is bounded in terms of $J$ and $K$ alone. The direction need not be primitive or stable, and the extreme coefficients may have torsion quotient.

1. [GaussLine.lean](Schinzel/GaussLine.lean) bounds the Gauss norm of the monic associate of $f$ at every finite place, uniformly in $a$. Since $K(z)=L$, this norm is the $p$-th power of the Gauss norm of the minimal polynomial of $z$ over $K$ by [GaussPower.lean](Schinzel/GaussPower.lean). A finite-place value larger than one is at least two. Thus, above a fixed cutoff, $z$ is integral by [UnitObstruction.lean](Schinzel/UnitObstruction.lean).
2. Clear denominators and remove a Laurent monomial in $N(J)_a$ to obtain $Q\in\mathbb Z[T]$. Its coefficient sum in absolute value is bounded by a constant $B$, and $\deg Q\le C[L:\mathbb Q]$ by [NormPolynomial.lean](Schinzel/NormPolynomial.lean) and [EmbeddingProduct.lean](Schinzel/EmbeddingProduct.lean). The latter uses the lower bound on the core degree. Enlarging $B$ if necessary, the product of $\max(1,|\varphi z|)$ over the complex embeddings of $L$ is also at most $B$ by [MahlerPower.lean](Schinzel/MahlerPower.lean).
3. We have $Q(z^p)=0$ and $Q(z)\ne0$. Indeed, the nontorsion roots of $Q$ belong to one absolute conjugacy class. If $z$ and $z^p$ were conjugate, iteration would give infinitely many roots of one minimal polynomial. See [NormPowerRoot.lean](Schinzel/NormPowerRoot.lean).
4. Put $k=[K:\mathbb Q]$. The characteristic polynomials over $\mathbb Q$ of $z$ and $z^p$ acting on $L$ agree modulo $p$. The second is a power of the absolute minimal polynomial of $\alpha$, with exponent $[L:\mathbb Q(\alpha)]\le k$. Thus $Q(z)^k/p$ is integral by [FrobeniusPower.lean](Schinzel/FrobeniusPower.lean). Taking its absolute norm in [SparseNorm.lean](Schinzel/SparseNorm.lean) gives $p\le (B\,B^C)^k$.

This proof applies also at ramified primes. It uses no conjectural lower bound for Mahler measure. The separate argument in [AbsoluteReciprocal.lean](Schinzel/AbsoluteReciprocal.lean) records the restrictions on a power root furnished by the nonreciprocal Mahler gap.

### What a counterexample would require

[DegreeEscape.lean](Schinzel/DegreeEscape.lean) proves `outside_factor_degree` over **every number field**. Fix a full-rank irreducible $J$ in dimension at least two and any $D$. Outside finitely many proper rational hyperplanes every irreducible factor of $J_a^\circ$, represented with nonzero constant term, has degree greater than $D$. This holds without stability or primitivity.

The proof combines two finiteness arguments. [SparseRoots.lean](Schinzel/SparseRoots.lean) uses the rational norm to bound the conjugates and clear the denominators of roots of bounded degree. [FixedRoot.lean](Schinzel/FixedRoot.lean) excludes any one nontorsion root. At a place where its absolute value exceeds one, a vanishing sum breaks up into clusters. Short projected differences need not disappear. [ParallelGaps.lean](Schinzel/ParallelGaps.lean) shows that they all lie in one cyclic subgroup outside finitely many hyperplanes. Vanishing on its cosets would give a binomial divisor of a full-rank absolute component.

[GaloisLines.lean](Schinzel/GaloisLines.lean) proves `theoremA_iff_galois_growing`. Theorem A over all number fields in ambient dimension $n$ is equivalent to the **nonexistence** of the following data.

* Fix a finite Galois extension $K/\mathbb Q$, a rank $2\le r\le n$ and an absolutely irreducible $Q$ over $K$ whose exponent differences generate $\mathbb Z^r$.
* Fix $m$ equal to one, a prime or four. For every $D$ there is a direction $a$ with no nonzero integral relation of sup norm at most $D$, with coordinate gcd $m$, and with every relevant pullback irreducible **over the algebraic closure**.
* In that direction the ordinary representative $f$ of $Q_a^\circ$ with nonzero constant term has an irreducible divisor $q$ over $K$ with $D<\deg q$ and $2\deg q\le\deg f$.

Thus both sides of a split must grow. The quantifier order matters. The field, equation and content stay fixed as $D$ increases. [GrowingFactors.lean](Schinzel/GrowingFactors.lean) contains the precise predicate `GrowingSplits`.

Here are the two changes of equation in this reduction.

1. [GeometricLines.lean](Schinzel/GeometricLines.lean) descends irreducibility of the specialized core from one absolute component over its coefficient field. A proper split over the original field would force the whole component core to divide the specialization of its complementary product. The separation lemma excludes this generically. [AbsoluteStability.lean](Schinzel/AbsoluteStability.lean) then chooses a pullback using the geometric Smith modulus. Arithmetic stability keeps this pullback irreducible over the current field. Each absolute component is now geometrically stable along the lifted direction. One can pass to a normal closure without losing that property.
2. [SaturatedLines.lean](Schinzel/SaturatedLines.lean) writes the equation, up to a Laurent unit, as a pullback from a basis of the full difference lattice. The transformed direction may cease to be primitive. [SupportExponent.lean](Schinzel/SupportExponent.lean) bounds its content by the exponent of the quotient by that lattice. The prime and quartic tests then give the three possible forms of $m$.

### Extending the field of constants

[ConstantCriterion.lean](Schinzel/ConstantCriterion.lean) proves `theoremA_iff_rational_and_constants`. For fixed ambient dimension $n$, the universal number-field theorem is equivalent to the conjunction of the rational theorem in dimension $n$ and the following assertion in ranks $2$ through $n$.

Take $Q$ absolutely irreducible with saturated support over the field $K$ generated by its coefficient ratios. Fix $m$ as above and one $y\in\overline K\setminus K$. On generic geometrically stable lines of content $m$, every nontorsion root $x$ of $Q_a$ satisfies $y\notin K(x)$. The exceptional hyperplanes may depend on $y$. This assertion is `AvoidsNewConstants` in [NewConstants.lean](Schinzel/NewConstants.lean).

[NormTransfer.lean](Schinzel/NormTransfer.lean) uses the rational line theorem when the equation occurs simply in its absolute norm. Absolute irreducibility and generation by coefficient ratios suffice. To enlarge $K$ to a finite Galois extension $L$, irreducibility of a given core over $K$ persists precisely when $K(x)\cap L=K$. [RootIntersection.lean](Schinzel/RootIntersection.lean) proves this criterion. [FiniteConstants.lean](Schinzel/FiniteConstants.lean) reduces the intersection test to finitely many individual elements by choosing one element outside $K$ in every nontrivial intermediate field.

For saturated rational equations on primitive lines, [CyclotomicTransfer.lean](Schinzel/CyclotomicTransfer.lean) needs only the rational theorem to pass to a field generated by a root of unity $\zeta$. The translation $X_i\mapsto\zeta^{a_i}X_i$ gives only finitely many equations. Their coefficient ratios generate the required field, and the specialization changes by $T\mapsto\zeta T$. More generally it suffices that the projected differences have gcd coprime to the order of $\zeta$.

Applying this equivalence to the linked theorem gives both the rational theorem and the assertion about new constants.

### Reductions to primitive lines

[PrimitiveFactorization.lean](Schinzel/PrimitiveFactorization.lean) proves the following equivalence for each number field and each fixed ambient dimension.

```lean
theorem theoremA_iff_primitive_ranks :
    TheoremA K n ↔ ∀ r : ℕ, 2 ≤ r → r ≤ n → PrimitiveLines K r
```

The equivalent statement asks for irreducibility of $J_a^\circ$ for every full-rank irreducible $J$, on sufficiently general stable lines with $\gcd(a_i)=1$. [PrimitiveLines.lean](Schinzel/PrimitiveLines.lean) absorbs each fixed scale into the original equation. The uniform bound above leaves just finitely many scales to test, including the exceptional quartic case.

[PrimitiveFactorization.lean](Schinzel/PrimitiveFactorization.lean) also proves a second formulation. In the **first** assertion of Theorem A, restrict to primitive directions and allow a different nonsingular matrix for each direction, with no bound on its determinant. Keeping the other hypotheses and the full induced factorization, this is already equivalent to both assertions of Theorem A. The result is `theoremA_iff_primitive_factorization`. The descent uses [StableExtend.lean](Schinzel/StableExtend.lean) and [PrimitiveLift.lean](Schinzel/PrimitiveLift.lean). Adding an unused variable preserves stability, and adjoining a suitable coordinate makes an arbitrary nonzero direction primitive while avoiding the exceptional hyperplanes.

Over a totally real field [PrimitiveReciprocal.lean](Schinzel/PrimitiveReciprocal.lean) proves that it suffices to exclude reciprocal irreducible divisors of degree at most half the core degree. If $J$ is nonreciprocal, [ReciprocalDegree.lean](Schinzel/ReciprocalDegree.lean) shows that a single nonreciprocal irreducible factor accounts for an arbitrarily large proportion of the core degree. The degree estimate alone allows a small reciprocal divisor. The all-rank common-zero theorem excludes one under the nonreciprocity hypotheses above.

For the **plane over a totally real field**, [TraceLine.lean](Schinzel/TraceLine.lean) proves `theoremA_plane_iff_trace`. The trace test concerns reciprocal full-rank irreducibles on primitive stable lines. On these lines, outside finitely many hyperplanes, the core is associated to $g(T+T^{-1})$, and it is irreducible exactly when $g$ is irreducible over $K$. To see why the substitution creates no extra splitting, a factorization would give a reciprocal factor by the partial reversal argument. After centring, that factor is itself a polynomial in $T+T^{-1}$. A Bézout identity in the trace variable now rules out a proper factor when $g$ is irreducible. The forward implication of `theoremA_plane_iff_trace` now gives the trace criterion from the linked plane theorem.

For CM fields the residual plane test concerns primitive directions of conjugate-reciprocal equations. For arbitrary number fields [PrimitiveReciprocal.lean](Schinzel/PrimitiveReciprocal.lean) restricts the plane test to equations failing at least one norm separation condition.

[StripTest.lean](Schinzel/StripTest.lean) counts forbidden strips in a prescribed residue class. [TransferRelations.lean](Schinzel/TransferRelations.lean) proves the two transfers of short relations through rectangular matrices and estimates the norm after removal of the common coordinate divisor. These are steps in the rank induction of §7.5.

### From a large discriminant to irreducibility

Fix a number field $K$. In the notation of the manuscript let $F=G_0$ divide $G$, let $n=\deg_y F>0$, and suppose $F$ is divisible by neither coordinate. Write $N=nB$ and $Q=\lfloor N^{\sigma/1000}\rfloor$ for a fixed $\sigma>0$. Suppose $N$ tends to infinity, $h_1(G)$ stays bounded and $\deg_x G\le L\le B N^{-\sigma}$ with $L\ge1$. Assume that $F(x,x^{B\bmod q}z^q)$ is Laurent irreducible for $1\le q\le Q$. For a squarefree divisor $H$ of $F(T,T^B)$ with $H(0)\ne0$ and $d=\deg H>0$, the theorem `plane_degree_equivalent` gives

$D_K(H)\ge (1-o(1))d\log N \quad\Longrightarrow\quad d\sim N.$

The polynomials and degrees may vary along any filter. The proof uses a single complex embedding and a single set of root labels for all $q$. After restricting a determinant to those labels, the subset of columns and the additional points used to complete the sheets may depend on $q$.

The finite form [PlaneRange.lean](Schinzel/PlaneRange.lean) is useful for factorization. Let $r=[K:\mathbb Q]$ and choose $U\ge\max(1,rh_1(G))$. Under the explicit size conditions in `PlaneRange`, if

$r\big(d\log N-D_K(H)+2d h_1(G)\big)\le dU,\qquad
25550\cdot10^{12}U\le\log Q,$

then $d\ge 4N/5$. This excludes a divisor of degree at most half the degree of the specialization, which is at most $N+L\le 3N/2$. The constants are sufficient for the proof and have not been optimized.

[PlaneSections.lean](Schinzel/PlaneSections.lean) applies this estimate to a polynomial representing the nontorsion part on a primitive stable line. A uniform lower cutoff on divisor degrees is allowed by [DegreeEscape.lean](Schinzel/DegreeEscape.lean). The required sections are constructed [below](#from-the-surface-estimate-to-the-required-sections).

```lean
theorem theoremA_of_plane_sections
    (h : ∀ r : ℕ, 2 ≤ r → r ≤ n → PlaneSections K r) : TheoremA K n
```

[ToricReduction.lean](Schinzel/ToricReduction.lean) constructs the required sections from two explicit inputs described below. The proof of the degree comparison itself does not invoke Witt vanishing.

### Rank two and the root discriminant

Fix a full-rank irreducible Laurent polynomial $J$ in two variables over a number field $K$. Here $N=\lVert a\rVert_\infty$ denotes the size of the **original direction**. [BinaryCriterion.lean](Schinzel/BinaryCriterion.lean) proves

```lean
theorem theoremA_plane_of_discriminants
    (h : ∀ J : Laurent K 2, Irreducible J → FullRank J → BinaryDiscriminants J) :
    TheoremA K 2
```

For each $J$, the hypothesis asks that on sufficiently general primitive stable lines, every irreducible $H\in K[T]$ dividing $J_a^\circ$ with $H(0)\ne0$ satisfy

$$D_K(H)\ge (1-\delta_K)\deg(H)\log N,\qquad
\delta_K=\frac{1}{2[K:\mathbb Q]\cdot25550\cdot10^{12}\cdot10000}.$$

One fixed tolerance suffices. There is no hypothesis on the existence of a plane section. To see where the geometry enters, take $Q=\lfloor N^{1/5000}\rfloor$ and $M=Q^{1001}$. For $N$ large, [BinaryApprox.lean](Schinzel/BinaryApprox.lean) and [BinaryScale.lean](Schinzel/BinaryScale.lean) give a positive integer $B$ and a nonsingular integral matrix with columns $c,r$ such that

$$a=Bc+r,\qquad \lVert c\rVert_\infty\le 2M,\qquad
M\lVert r\rVert_\infty\le8B,\qquad N\le4MB,\qquad B\le N.$$

Primitivity rules out a zero determinant. Pull back $J$ by this matrix and translate the support to obtain a polynomial $F$ with $F(T,T^B)$ associated to $J_a$. Stability gives irreducibility on all the cyclic covers in Section 4. [BinaryModel.lean](Schinzel/BinaryModel.lean) proves the width conditions and $B\deg_y F\le C_JN$. [BinaryHeight.lean](Schinzel/BinaryHeight.lean) bounds the coefficient height uniformly, even when exponents collide in a specialization. [BinaryLoss.lean](Schinzel/BinaryLoss.lean) absorbs the change of scale and the bounded height into the allowed loss in the finite degree estimate.

**Over the rationals**, let $x\ne0$ be a root of an irreducible $H$ of degree $d$ and let $E=\mathbb Q(x)$. Lean proves

$$d\log\operatorname{rd}(E)=\log|\operatorname{Disc}(E)|\le D_{\mathbb Q}(H).$$

The primitive integral representative $P$ of $H$ need not be monic. Evaluate $1$ and the upper truncations of $P$ at $x$. The equation $P(x)=0$ gives a second expression in powers of $x^{-1}$, which yields [integrality](Schinzel/RelativeIntegral.lean). The [trace discriminant](Schinzel/RelativeTrace.lean) of this family equals the polynomial discriminant. Comparison with an integral basis gives $\operatorname{disc}(P)=m^2\operatorname{Disc}(E)$ with $m$ a nonzero integer. [RelativeRational.lean](Schinzel/RelativeRational.lean) includes the change of normalization from $P$ to $H$.

The arithmetic estimate used here is as follows. For each such $J$ over $\mathbb Q$, suppose there is a constant $C_J>0$ such that on sufficiently general primitive stable lines, every root $x$ of $J_a$ of infinite multiplicative order satisfies

$$\log\operatorname{rd}(\mathbb Q(x))\ge \log N-C_J\log\log N.$$

[BinaryRamification.lean](Schinzel/BinaryRamification.lean) proves that this estimate implies both assertions of Theorem A in the rational plane. The linked proof below supplies this estimate, even without the stability assumption.

```lean
theorem theoremA_rational_plane_of_ramification
    (h : ∀ J : Laurent ℚ 2, Irreducible J → FullRank J → BinaryRamification J) :
    TheoremA ℚ 2
```

### The root-discriminant estimate in every dimension

The linked theorem `root_discriminant_lower_bound` has the following form. Fix a number field $K$ and a full-rank irreducible Laurent polynomial $F$ over $K$ in $n\ge2$ variables. Outside finitely many proper rational hyperplanes, let $a$ be primitive and $N=\lVert a\rVert_\infty$. If $E/K$ is a number field extension and $x\in E^\times$ is a nontorsion zero of $F_a$, then

$$\log\operatorname{rd}(E)\ge\log N-C_F\log\log N.$$

The same constant works for every $E$ and $x$. Stability of the line is unnecessary. In [RamificationComplete.lean](Schinzel/RamificationComplete.lean), the proof first treats rational coefficients. [LineNorm.lean](Schinzel/LineNorm.lean) selects an irreducible rational equation divisible by $F$ after extension of scalars, even when the coefficient norm is a power. [RootTower.lean](Schinzel/RootTower.lean) then passes from the root field to $E$.

For the rational equation clear denominators and apply the product formula to the Euler derivative at the root. [FiniteContactDifferent.lean](Schinzel/FiniteContactDifferent.lean) bounds the simple contacts by the logarithm of the absolute field discriminant. The task is to bound all further losses by $O([L:\mathbb Q]\log\log N)$ in the root field $L$. The same estimate for critical values enters at both the archimedean and the finite places.

* [PencilMinor.lean](Schinzel/PencilMinor.lean) uses one nonzero minor of maximal rank. At a repeated parameter the independent evaluation functionals force a rank drop, so the minor counts the entire fibre with the needed multiplicity. [PencilHeight.lean](Schinzel/PencilHeight.lean) bounds the heights. [RamHeightTests.lean](Schinzel/RamHeightTests.lean) combines the bounds on the points and their fields with the four-chart Witt estimate.
* [ArchComplete.lean](Schinzel/ArchComplete.lean) sums over the retained charts and conjugates. At finite places [FiniteContactConclusion.lean](Schinzel/FiniteContactConclusion.lean) separates the simple contacts and the height terms from the costs assigned to critical points. [FiniteContactOrbit.lean](Schinzel/FiniteContactOrbit.lean) accounts for conjugates, and [IntermediateCostConclusion.lean](Schinzel/IntermediateCostConclusion.lean) gives the uniform estimate.
* [CriticalConclusion.lean](Schinzel/CriticalConclusion.lean) combines the two inequalities. [LinkedWitt.lean](scripts/witt-link/LinkedWitt.lean) instantiates the common vanishing input and deduces `theoremA_two`. This last theorem has conclusion `TheoremA K 2` for an arbitrary number field $K$. Primitivity and the full-rank hypothesis belong to the intermediate argument.

### The surface estimate

[SurfaceBounds](Schinzel/ToricCriterion.lean) is vacuous for $n\le2$. For $n\ge3$ it asks for [SurfaceContact](Schinzel/ToricClosedContacts.lean) over $\overline K$ and the next $n-2$ fields obtained by adjoining one transcendental variable at a time. Here is the precise two-dimensional question over any one of these fields $k$.

Take a monic $q\in k[X^{\pm1},Y^{\pm1}][Z]$ of degree $d\ge2$ in $Z$. Write $\Delta=\operatorname{Res}_Z(q,q_Z)$ and suppose its support is totally ordered coordinatewise. Fix an integer $B>0$ with $\Delta(T,T^B)\ne0$. Assume $q(X^j,Y^j,Z)$ is irreducible over $k(X,Y)$ for $1\le j\le d$, whereas $q(T,T^B,Z)$ is reducible over $k(T)$.

The required conclusion is that for some $1\le j\le d$, putting $\Delta_j=\Delta(X^j,Y^j)$, **every** Laurent polynomial $A$ with $A\mid\Delta_j$ and $\Delta_j\mid A^m$ for some $m$ admits a polynomial $f\in k[T]$ such that

$$f(0)\ne0,\qquad f\mid\Delta_j(T,T^B),\qquad B\le128d^5\deg f,$$

and every geometric root of $f$ is a multiple zero of $A(T,T^B)$. The divisibility is in the Laurent ring. The multiplicities used in the degree of $f$ come from $\Delta_j$, even when $A$ is reduced.

[ToricSurfaceBound.lean](Schinzel/ToricSurfaceBound.lean) compares this lower bound with the upper bound for contacts on lines without short relations. [ToricRestriction.lean](Schinzel/ToricRestriction.lean) and [ToricTower.lean](Schinzel/ToricTower.lean) carry out the induction over rational function fields. The theorem [`surfaceBounds`](Schinzel/ToricAbhyankarJung.lean) supplies this estimate in every rank and in characteristic zero.

### Local splitting

At the corner, at zero and infinity, and at a transverse intersection we need formal branches with different integrality properties. The [local proof guide](LOCAL-SPLITTING.md) gives the details and the corresponding Lean declarations. The common input is the two-variable Abhyankar–Jung theorem. The proof first constructs splittings in the two orders of iterated series. A norm polynomial for each successive derivative of a root detects the possible poles in both orders. The normal-crossing discriminant then forces every coefficient of the root to be integral.

[ToricLocalSheets.lean](Schinzel/ToricLocalSheets.lean) derives this estimate without an intersection pairing. Put $Y=X^B(1+t)$ and lift two coprime central factors in the parameter $t$. A sheet through the corner lies on one of these factors. Three local assertions suffice.

| Local result | What it gives |
| --- | --- |
| [`GeometricBranch`](Schinzel/ToricSplittingCriterion.lean) | An irreducible monic equation of degree at least three over the two-variable complete local ring, with normal-crossing discriminant and no simple residual root, has one root after a power substitution. |
| [`TwoEndSplitting`](Schinzel/ToricLocalSplitting.lean) | When the derivative resultant retains its support in the longitudinal variable upon setting $t=0$, the roots split locally with regular coefficients at zero and a common pole bound at infinity. |
| [`CrossingSplitting`](Schinzel/ToricMovingSplit.lean) | At a transverse intersection there is a local coordinate change preserving $t$ in which the roots split with integral coefficients. |

[ToricAbhyankar.lean](Schinzel/ToricAbhyankar.lean) combines the three results over the tower of ground fields. [ToricPointwise.lean](Schinzel/ToricPointwise.lean) proves that only contacts can contribute to the denominator. [ToricSheetDenominator.lean](Schinzel/ToricSheetDenominator.lean) clears the first $R$ transverse coefficients by $f^{2R}$, with numerator degrees at most $c+2R\deg f$. If the contact divisor were too small, [ToricApproximation.lean](Schinzel/ToricApproximation.lean) would produce a nonzero auxiliary polynomial of degree less than $d$ in the integral generator and high transverse order on the sheet. [ToricGraphGap.lean](Schinzel/ToricGraphGap.lean) transfers this vanishing to the corner, forcing the order of a nonzero eliminant to exceed its degree. This proves the factor $128d^5$ in the estimate.

### From the surface estimate to the required sections

[ToricAbsolute.lean](Schinzel/ToricAbsolute.lean) isolates a purely geometric question. Over the algebraic closure suppose $F$ has full rank, width bounded by $D\ge2$ and remains irreducible under every nonsingular monomial substitution. For $0<\lVert d\rVert_\infty\le D$ and $r$ having no nonzero integral relation of sup norm at most $D^A$, one needs irreducibility of $F(x^r Z^d)$ in the Laurent variable $Z$ over the rational function field in $x$. The exponent must work uniformly in the coefficients. The proof of `GeometricToricBertini.descend` passes from this assertion to the arithmetic statement in [ToricBertini.lean](Schinzel/ToricBertini.lean) via the second Smith cover, separation of geometric components and descent. [ToricBinary.lean](Schinzel/ToricBinary.lean) handles rank two unconditionally.

Three steps connect this statement with the plane criterion.

1. [LiftSectionUniform.lean](Schinzel/LiftSectionUniform.lean) chooses one decomposition $w=r+Bc$ working for all $1\le q\le Q$. A count of the forbidden values of $B$ ensures that none of the directions $r+(B\bmod q)c$ has a short relation. The augmented isogeny in [ToricFibre.lean](Schinzel/ToricFibre.lean) supplies irreducibility before specialization.
2. [FibrePlane.lean](Schinzel/FibrePlane.lean) gives ordinary plane equations and controls their degrees. The line discriminant bound forces every relevant factor to have degree greater than the degree of the content in $x$. Thus removing this content preserves the whole core, with multiplicities. [FibreSections.lean](Schinzel/FibreSections.lean) combines this observation with Gauss's lemma on every cover.
3. [RankInduction.lean](Schinzel/RankInduction.lean) descends through intermediate tori. The proof of [test_detects](Schinzel/DetectBound.lean) differs from the proof in the manuscript. If all the zeros of a visible factor on the chosen line were torsion, each would also vanish on one of finitely many power substitutions. Indeed, a prime from each of $k$ disjoint dyadic intervals above $D$ cannot all divide an order of totient less than $D^k$. The product of these substitutions gives an auxiliary equation. The sparse multiplicity bound for the original polynomial controls repeated roots. The common-divisor estimate then contradicts the width of the factor on the test line.

### The comparison with the field discriminant

For every number field $K$, let $H\in K[T]$ be irreducible of degree $d$, let $x\ne0$ be a root and put $E=K(x)$. [RelativeComparison.lean](Schinzel/RelativeComparison.lean) proves `relative_log_index`. There is a positive integer $m$ such that

$$[K:\mathbb Q]D_K(H)+d\log|\operatorname{Disc}(K)|-\log|\operatorname{Disc}(E)|=2\log m.$$

In particular, `relative_root_discriminant_le` gives

$$d\big(\log\operatorname{rd}(E)-\log\operatorname{rd}(K)\big)\le D_K(H).$$

Here is a global proof of the comparison in Section 4.1. Choose an integral multiple $P$ of $H$ with coefficient ideal $I$ of absolute norm $c$. The truncations at $x$ are integral. Multiplying them by an integral basis of $K$ produces an integral family of size $[E:\mathbb Q]$. By [the tower formula](Schinzel/RelativeTower.lean) and [the index calculation](Schinzel/RelativeIndex.lean), its discriminant is both $\operatorname{Disc}(K)^d\operatorname{Norm}_{K/\mathbb Q}(\operatorname{disc}P)$ and $b^2\operatorname{Disc}(E)$ for a nonzero integer $b$.

[RelativeContent.lean](Schinzel/RelativeContent.lean) accounts for the Gauss norms at all finite places. Thus the left side of the identity is $2\log(|b|/c^{d-1})$, independent of $P$. By [changing the ideal representative](Schinzel/RelativeBounded.lean) one can make a second choice whose content norm is coprime to $c$. The two positive fractions agree and have coprime denominators. [RelativeCancellation.lean](Schinzel/RelativeCancellation.lean) proves that their common value is an integer. This works even when the content ideal is nonprincipal.

### From estimates on covers to factorization

[FromCovers.lean](Schinzel/FromCovers.lean) gives a second route, used in `theoremA_of_covers_only`. This theorem replaces the line assertion with explicit sufficient estimates.

1. [CoverCriterion.lean](Schinzel/CoverCriterion.lean) shows that the cover estimates force every irreducible factor to have more than half the total degree. This rules out both distinct factors and repeated factors.
2. [Capelli.lean](Schinzel/Capelli.lean), [Binomial.lean](Schinzel/Binomial.lean) and [PowerTest.lean](Schinzel/PowerTest.lean) prove the prime and quartic tests for the substitution $T\mapsto T^g$. The proof includes the exceptional case $-4z^4$.
3. [SmallPowers.lean](Schinzel/SmallPowers.lean) proves that a fixed irreducible nontorsion equation with nonzero constant term admits a finite cutoff for these tests. For a fixed full-rank equation and its varying irreducible line cores, [Uniformity.lean](Schinzel/Uniformity.lean) supplies a common cutoff. This alternative reduction is independent of the surface proof used here. [CorePower.lean](Schinzel/CorePower.lean) proves that removing torsion commutes, up to a unit, with every nonzero signed power substitution.

## Arithmetic and analytic parts of the proof

* **Section 2.** [WittCoordinates.lean](Schinzel/WittCoordinates.lean) proves the two-step obstruction for actual length-two Witt vectors. [WittNonzero.lean](Schinzel/WittNonzero.lean) uses a determinant of successive derivatives for the elimination step. [WittLocal.lean](Schinzel/WittLocal.lean) and [WittHeight.lean](Schinzel/WittHeight.lean) give local estimates and the numerical height deduction. [WittTransfer.lean](Schinzel/WittTransfer.lean) connects the six coordinates of the Witt point to the obstruction. [WittApproximation.lean](Schinzel/WittApproximation.lean) derives the asymmetric bound with exponent $32^{18}$ for the weighted data in [WittPlaces.lean](Schinzel/WittPlaces.lean). [WittArithmetic.lean](Schinzel/WittArithmetic.lean) proves an exact order statement for ideal cosets and constructs a small prime-power denominator avoiding a prescribed integer. [WittApproxIdeal.lean](Schinzel/WittApproxIdeal.lean) constructs the number-field places and the prescribed finite orders. [WittGeometry.lean](Schinzel/WittGeometry.lean) and [WittCovering.lean](Schinzel/WittCovering.lean) prove the archimedean approximation over every number field. In the real subspace of the complex embeddings, a vector pairing integrally with an ideal projects to a trace-dual element. The different gives a lower bound for its norm. Euclidean transference then supplies the required translate. The polynomial loss in the covering radius contributes only a logarithmic term in the degree.

  [WittAtlasData.lean](Schinzel/WittAtlasData.lean) records the selected definitions for the application of Witt vanishing. [WittAtlas.lean](Schinzel/WittAtlas.lean) checks the polynomial sizes, the choice of charts and the first clearing step. In particular `integral_first` proves integrality on the first successor set using the Witt obstruction. In [WittRadical.lean](Schinzel/WittRadical.lean), `asymmetric_height_prime_sums` expresses the estimate using the divisor radical of $x$ and the numerator radical of $x-1$. [WittSpecialization.lean](Schinzel/WittSpecialization.lean) verifies the range, size and multiplier conditions for the four charts. [WittAbsoluteHeight.lean](Schinzel/WittAbsoluteHeight.lean) proves the change of field and singleton height identities. The endpoint `Witt.LineAtlas.asymmetric_of_range_and_vanishing` takes two explicit arguments, `RangeTop` and `AffineTheorem`, corresponding to `inVanishingRange_top` and `Atlas.affineAbsLogHeight_lt` in the upstream project. The separate [linked build](scripts/witt-link/README.md) supplies both arguments by replaying the upstream proof terms in Lean. [LinkedWitt.lean](scripts/witt-link/LinkedWitt.lean) proves the resulting height estimate over every number field.

  The geometry of numbers, trace duality and selected Witt definitions use material from [lsernau/abc-lean](https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16). The source headers identify the changes. See the upstream [license](third_party/abc-lean/LICENSE), [notice](third_party/abc-lean/NOTICE) and [attribution](third_party/abc-lean/ATTRIBUTION.md).

* **Section 3.** [WittCriticalValues.lean](Schinzel/WittCriticalValues.lean) applies the estimate to a monomial at each critical point and sums the losses. The points may have different fields of definition. [WittAsymptotic.lean](Schinzel/WittAsymptotic.lean) bounds the total by $O(d/(\log N)^2)$ for boundedly many families satisfying the point count, degree, height and root-discriminant bounds. In the linked build, `critical_values_isLittleO` supplies the resulting $o(d)$ estimate without either upstream hypothesis. `surviving_contacts_isLittleO` extends this to surviving contacts under the hypotheses detailed in the [linked proof guide](scripts/witt-link/README.md). The [proof of the root-discriminant bound](#the-root-discriminant-estimate-in-every-dimension) constructs the required families.

### Discriminants and the cyclic evaluation matrices

* **Section 4.1.** Let $H$ be a squarefree divisor of $P\ne0$ over a number field $K$, of degree $d>0$, with $H(0)\ne0$. In [OnePlaceFactor.lean](Schinzel/OnePlaceFactor.lean), `discriminantHeight_le_factor` proves
  $$D_K(H)\le d\log d+2d h_1(P).$$
  Neither a list of roots nor a splitting assumption over $K$ is required. [FiniteDeterminant.lean](Schinzel/FiniteDeterminant.lean) treats the direct and reciprocal charts separately. [RootDiscriminant.lean](Schinzel/RootDiscriminant.lean) computes their chordal product, including the leading coefficient. The square of an evaluation determinant descends to $K$ by reduction modulo $H$ and the Vandermonde formula in [EvaluationDeterminant.lean](Schinzel/EvaluationDeterminant.lean). This permits the product formula to be applied in $K$.
* **Section 4.2.** Write $F=G_0$, $P=G(T,T^B)$ and $B=qt+a$ with $0\le a<q$. The hypotheses of `CyclicData` in [CyclicSystem.lean](Schinzel/CyclicSystem.lean) require Laurent irreducibility only for the chosen cover. [CoverLaurentPull.lean](Schinzel/CoverLaurentPull.lean) supplies it from stability when that stronger hypothesis is available. The proof also works when the number of prescribed rows is zero.

  Instead of computing a relative norm, [SylvesterWidth.lean](Schinzel/SylvesterWidth.lean) tracks the two endpoints of the range of $qr-ai$ on the monomials $x^r z^i$. The row and column shifts of the Sylvester matrix cancel in the width of its determinant. [StripIntersection.lean](Schinzel/StripIntersection.lean) bounds the number of common points with distinct nonzero first coordinates. This rules out every nontrivial relation over $K$ among the prescribed rows. [EvaluationCompletion.lean](Schinzel/EvaluationCompletion.lean) then completes their remainder vectors modulo $H$ over $K$. The same rows work in every splitting field. [CoverCut.lean](Schinzel/CoverCut.lean) identifies them with ordinary upper truncations of $P$.
* **Section 4.3.** In [CyclicFamily.lean](Schinzel/CyclicFamily.lean), `PlaneData.cover_family` fixes any infinite place and a squarefree divisor $H$ as above of $F(T,T^B)$, with $N\ge d$. Suppose the covers are irreducible for $1\le q\le Q$. One ordering of the roots works simultaneously for every such $q$ and every set $S$ of admissible columns. There is a nonsingular normalized minor $M$ using only prescribed cyclic rows and columns $I\subseteq S$, with
  $$d-|I|\le nq(4(L+q+1)+1)+d-|S|,$$
  $$2\log|\det M|\ge d\log N-[K:\mathbb Q]\big(d\log N-D_K(H)+2d h_1(G)\big)-2(d-|I|)\log d.$$
  For the deletion argument see [EvaluationRestriction.lean](Schinzel/EvaluationRestriction.lean). [CoverRootHeightExtension.lean](Schinzel/CoverRootHeightExtension.lean) also proves $(B-L)h(\alpha)\le h_1(G)$ whenever $G(\alpha,\alpha^B)=0$ and $G(\alpha,Y)\ne0$ in a number field extension. The coefficient sum at infinity absorbs the usual root-bound constant. [OnePlaceComplex.lean](Schinzel/OnePlaceComplex.lean) removes the at most $L$ exceptional fibres and bounds the sum of the absolute logarithms of the remaining root moduli over the chosen complex embedding.
* **Section 4.4.** If the specialized polynomial loses $b$ degrees and has a gcd of degree $g$ with its derivative, [FibreResultant.lean](Schinzel/FibreResultant.lean) proves the resultant vanishes to order at least $b+g$. [FibreCountPlane.lean](Schinzel/FibreCountPlane.lean) bounds the total algebraic loss on finite sets of overlap at most $r$ by $r(4n-1)L$.

  [FibreResultantInduction.lean](Schinzel/FibreResultantInduction.lean) constructs the remaining holomorphic branches on a convex domain. For one puncture it continues a simple germ on half-planes and glues the lifts. With several punctures one cuts the domain into overlapping convex regions, matches the branches over a regular point of the overlap and adds the losses. [FibreBranchPlane.lean](Schinzel/FibreBranchPlane.lean) combines this count with the logarithmic bound from the coefficient height of $G$ to select bounded branches on the discs.

  [FibrePatchAssign.lean](Schinzel/FibrePatchAssign.lean) solves the logarithmic equation on the patches and counts the grid points lost at the boundaries and on missing branches. [IndexedDivisor.lean](Schinzel/IndexedDivisor.lean) restricts this assignment to the roots of $H$. The resulting theorem `PlaneData.indexed_family` places the lower bound for every minor on this common indexing.
* **Section 4.5.** [FibreCutNorm.lean](Schinzel/FibreCutNorm.lean) bounds the upper truncations using the complementary expression when the second coordinate has modulus greater than one. [FibreApprox.lean](Schinzel/FibreApprox.lean) constructs one Laurent polynomial for the whole family of patches by joining cutoffs, estimating the Fourier tail and using a complex barrier. [FibrePatchEntry.lean](Schinzel/FibrePatchEntry.lean) verifies the hypotheses on the actual branches. [IndexedEntry.lean](Schinzel/IndexedEntry.lean) recovers the shifts and the sheet characters. [EvaluationSheetEstimate.lean](Schinzel/EvaluationSheetEstimate.lean) then gives the completed Vandermonde estimate by perturbation, Gram determinants and a choice of additional points on regular polygons.
* **Section 4.6.** [GridEnergy.lean](Schinzel/GridEnergy.lean) gives the logarithmic energy and duality arguments. [GridSampling.lean](Schinzel/GridSampling.lean) proves the direct and dual sampling estimates, with constant $360RM$ for occupancy $R$ at scale $1/M$ and frequencies up to $3M$. [GridSamplingLoss.lean](Schinzel/GridSamplingLoss.lean) uses them for the error from omitted and added points. [GridGainIndexed.lean](Schinzel/GridGainIndexed.lean) controls the radial and angular displacements of the retained roots and returns to the original grid labels.
* **Section 4.7.** [GridConvolutionPhase.lean](Schinzel/GridConvolutionPhase.lean) corrects the fractional shift using a finite de la Vallée Poussin multiplier. Its operator norm is at most two and its support lies within radius $3P$ of zero. Summing the error over a period avoids a pointwise approximation assumption at the cut. [GridWeighted.lean](Schinzel/GridWeighted.lean) compares the input and output weights by integrating their level sets.

  [GridRoundedSheets.lean](Schinzel/GridRoundedSheets.lean) proves both frequency estimates, including the window across zero. [GridSheetConclusion.lean](Schinzel/GridSheetConclusion.lean) gives the asymptotic degree estimate and a finite criterion excluding a factor of half the total degree or less. [PlaneDiscriminant.lean](Schinzel/PlaneDiscriminant.lean) combines these estimates for the actual divisor. [PlaneSmallErrors.lean](Schinzel/PlaneSmallErrors.lean) controls the errors by the loss in the discriminant. [PlaneAsymptotic.lean](Schinzel/PlaneAsymptotic.lean) uses the order cutoff from [IndexedOrder.lean](Schinzel/IndexedOrder.lean) to obtain the asymptotic theorem above.
* **Higher dimensions.** The [local splitting argument](#local-splitting) establishes the [surface estimate](#the-surface-estimate) required by the linked theorem.

## Reproduce the checks

On Linux, install [elan](https://github.com/leanprover/elan), Git, Bash, a C++17 compiler, curl, zstd and GNU coreutils. From the repository root run

```bash
bash scripts/verify.sh
```

This is also the command used by GitHub Actions. It downloads the required mathlib cache, builds the library, runs the audit and checks [the linked proof](scripts/witt-link/README.md), including the digest of the upstream export. The Lean toolchain and mathlib revision are pinned in [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json). Use `bash scripts/verify.sh --library-only` to skip the ABC export. After fetching the dependencies one can repeat the library checks with

```bash
lake build Schinzel
lake env lean Audit.lean
```

The audit rejects transitive axiom dependencies outside `propext`, `Classical.choice` and `Quot.sound`. It also prints dependencies for selected endpoints. A successful build checks the statements as written, including every hypothesis of a conditional theorem.

For an additional check of compiled declarations, including private auxiliary lemmas, run the following after the build.

```bash
ulimit -s 65536
LEAN_NUM_THREADS=1 lake env lean --run scripts/Replay.lean
```

[Replay.lean](scripts/Replay.lean) reads the project modules and replays them against their external imports using Lean’s own kernel. It does not independently recheck mathlib.

For an independent kernel check of the library **and Theorem A**, run the following after the complete verification.

```bash
bash scripts/witt-link/nanoda.sh
```

[The script](scripts/witt-link/nanoda.sh) uses the compiler and Nanoda binary bundled with the pinned Linux Lean toolchain. [Export.lean](scripts/Export.lean) selects declarations by project module and includes their transitive dependencies, including the mathlib proofs used. Compiler-generated unsafe or partial runtime declarations are listed separately and omitted from the proof export. The temporary export requires about a gigabyte of space. Nanoda rejects axioms outside the same three-name list. This checks the exported proof terms. The scope of the formal guarantee is the Lean statement. The exposition in the manuscript and its correspondence with the Lean definitions remain matters for mathematical review.

## Manuscript

The [PDF](paper/Schinzel-Theorem-A.pdf) was built from the [source](paper/Schinzel-Theorem-A.tex) with pdfLaTeX. Run pdfLaTeX three times in the `paper` directory to resolve the table of contents and cross-references.

The Lean formalization was developed with assistance from OpenAI Codex.
