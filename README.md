# Schinzel’s factorization conjecture

[![Lean verification](https://github.com/KhaiHoanMath/schinzel-factorization-lean/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/KhaiHoanMath/schinzel-factorization-lean/actions/workflows/lean.yml)

**Khai-Hoan Nguyen-Dang** · Morningside Center of Mathematics, Chinese Academy of Sciences

[Manuscript (PDF)](paper/Schinzel-Theorem-A.pdf) · [LaTeX source](paper/Schinzel-Theorem-A.tex) · [Lean library](Schinzel.lean) · [Axiom audit](Audit.lean)

**Status.** This is a partial Lean 4 formalization. In arbitrary dimension over a number field, Lean proves the finite decomposition in full affine rank, with the prescribed lattice, nonunit nontorsion parts and pairwise nonassociation. Irreducibility of each of those parts is still open in general. Theorem A is proved for support on an affine line and for a full-rank family over $\mathbb Q$ described below.

## The question

Write $F_a(T)=F(T^{a_1},\ldots,T^{a_n})$ and let $P^\circ$ denote the quotient of $P$ by all its torsion factors, taken with multiplicity. Can a finite list of monomial substitutions account for every irreducible factor of $F_a^\circ$ when $a$ has no short integral relation?

In [Specialization.lean](Schinzel/Specialization.lean), `Induces F a U b l` uses the same list $l$ for both factorizations. It asserts that $a=Ub$, that $F_a$ is nonzero, and that the irreducible factors $J$ of $F_U$ listed in $l$ yield, after specialization and removal of torsion, pairwise nonassociate irreducibles with product associated to $F_a^\circ$. The factorizations allow Laurent units.

* `FactorizationRule F` chooses a finite set of nonsingular integral matrices and a uniform cutoff before the direction $a$.
* `FiniteRule F e` also requires the image lattice of the selected matrix to be $\mathbb Z a+e\mathbb Z^n$.
* [TorsionZeros.lean](Schinzel/TorsionZeros.lean) characterizes $P^\circ$ through its geometric zeros, including multiplicities. [TestLine.lean](Schinzel/TestLine.lean) constructs admissible directions in prescribed residue classes.

## Unconditional cases in any dimension

[AffineLine.lean](Schinzel/AffineLine.lean) proves `Schinzel.theoremA_onLine` when the exponents are of the form $o+md$ for fixed integral vectors $o,d$ and integers $m$. Both positive and negative exponents are allowed. For example, an equation in the single character $X^3Y^{-5}Z^2$ falls within this case, provided it is irreducible and nontorsion.

[RankDrop.lean](Schinzel/RankDrop.lean) completes the kernel of an integral weight to a unimodular basis. After translating the support, one coordinate disappears. [Extend.lean](Schinzel/Extend.lean) and [Descent.lean](Schinzel/Descent.lean) carry the finite rule back through the unused variable and the change of coordinates. Iterating gives the result from the following one-variable argument.

### One variable

[OneVariable.lean](Schinzel/OneVariable.lean) proves `Schinzel.finite_rule_one` for every irreducible nontorsion Laurent polynomial in one variable over a number field. It covers every nonzero integer exponent, including negative ones.

[RankOne.lean](Schinzel/RankOne.lean) uses a field norm and Northcott finiteness to bound the number of irreducible factors of power substitutions. At a level maximizing this number, no further substitution can split a factor. Descent through a greatest common divisor produces a finite list. [RankOneLaurent.lean](Schinzel/RankOneLaurent.lean) passes to Laurent polynomials and proves the signed version.

### Eisenstein primes at the vertices

Suppose $F$ has integral coefficients and full affine rank $n\ge 2$. For each vertex $v$ of its Newton polytope, suppose there is a prime $p_v$ which does not divide the coefficient at $v$, divides every other coefficient, and divides each other vertex coefficient to order exactly one. For example, $15+10X+6Y$ satisfies these conditions with the primes $2,3,5$.

[EisensteinRule.lean](Schinzel/EisensteinRule.lean) proves `theoremA_of_vertex_eisenstein` over $\mathbb Q$, including irreducibility of $F$ and the finite rule for **every** positive modulus. Indeed, on a line with distinct exponents, the extreme terms come from vertices. After a monomial shift, the prime attached to the leading term gives Eisenstein's criterion. [GenericIrreducibility.lean](Schinzel/GenericIrreducibility.lean) explains why this also controls every nonsingular pullback.

## Higher rank

[Descent.lean](Schinzel/Descent.lean) defines `Schinzel.TheoremA K n`, including both assertions of the manuscript. Here are the two principal results for general equations.

* [StableFactors.lean](Schinzel/StableFactors.lean) proves `finite_stable_factors` **unconditionally**. For each residue class of $a$ modulo $e=d_2$, one can fix a matrix $U$ and a full list of irreducible factors $J$ of $F_U$. For all sufficiently general $a$ in that class, $U\mathbb Z^n=\mathbb Z a+e\mathbb Z^n$ and $a=Ub$. Every $J$ has full rank and stays irreducible under all nonsingular pullbacks through which $b$ factors. The polynomials $J_b^\circ$ are nonunits, are pairwise nonassociate and multiply to $F_a^\circ$ up to a unit. They may still have common factors. The lemma `StableFactors.induces_iff` identifies the one additional conclusion required for the same list to work in Theorem A.
* [Reduction.lean](Schinzel/Reduction.lean) proves the following **conditional** theorem over a number field $K$.

```lean
theorem theoremA_of_lines_only
    (hl : ∀ r : ℕ, 2 ≤ r → r ≤ n → LineTheorem K r) : TheoremA K n
```

For a full-rank irreducible $J$, `LineTheorem` asks that $J_b^\circ$ be irreducible outside finitely many proper rational hyperplanes whenever $J$ stays irreducible under every nonsingular pullback whose column lattice contains $b$. The exceptional hyperplanes may depend on $J$. [StableResidue.lean](Schinzel/StableResidue.lean) reduces the latter stability test to a single isogeny per residue class. The proof no longer assumes either `ComponentDescription` or `CommonZeros`. The older reductions remain available.

[Equivalence.lean](Schinzel/Equivalence.lean) proves the converse. For an irreducible full-rank equation in dimension at least two, `FullRank.nonTorsion` supplies the nontorsion hypothesis. On a stable line any source factorization in Theorem A has just one entry, so the target is irreducible. Thus, for each number field, the assertion in all dimensions is equivalent to the stable-line assertion in all ranks at least two. This equivalence pinpoints the outstanding problem.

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

This argument only needs to exclude divisibility by an entire nontorsion part. The stronger common-zero assertion in higher dimensions is still open in this formalization and occurs elsewhere in the manuscript.

### The plane case

The common-zero assertion in dimension two is unconditional over any field. [TowerLocalization.lean](Schinzel/TowerLocalization.lean) and [PlaneElimination.lean](Schinzel/PlaneElimination.lean) produce a Laurent Bézout identity with a nonzero one-variable eliminant. Interchanging the coordinates gives a second such identity. For each pair of roots of the two eliminants, all directions realizing this pair at a point of infinite order are proportional. [PlaneRelations.lean](Schinzel/PlaneRelations.lean) and [Plane.lean](Schinzel/Plane.lean) turn this into a finite exceptional set. Accordingly, `theoremA_plane_of_line` requires only the stable-line assertion.

### What remains on stable lines

[UniformPrimes.lean](Schinzel/UniformPrimes.lean) proves `lineTheorem_iff_primitive_and_torsion` for $n\ge 2$. The stable-line assertion is equivalent to the conjunction of these two statements.

1. **Primitive directions.** For each fixed full-rank irreducible $J$, the nontorsion part is irreducible on every sufficiently general stable line whose coordinates have gcd one.
2. **Uniform prime bound in the torsion-ratio case.** Write the nontorsion part on such a line as an irreducible ordinary polynomial $f$ with nonzero constant coefficient, up to a Laurent unit. Suppose the quotient of its constant and leading coefficients is a root of unity. If a root $\alpha$ of $f$ is a $p$-th power in $K(\alpha)$ for a prime $p$, bound $p$ in terms of $J$ and $K$ alone, outside a fixed exceptional set.

The theorem `theoremA_all_iff_primitive_and_torsion` combines this splitting with the converse above. Both statements remain open in general. [PrimitiveLines.lean](Schinzel/PrimitiveLines.lean) absorbs any fixed scale into the Laurent equation and proves that the full line assertion would force each obstructing prime to divide $d_2$. [LineScaling.lean](Schinzel/LineScaling.lean) proves the prime and quartic reduction. When the endpoint quotient has infinite order, the uniform bound is proved in `uniform_of_nontorsion_ratio`. Indeed, [EndRatio.lean](Schinzel/EndRatio.lean) shows that removal of the torsion part changes the quotient by a root of unity, and [RootNorm.lean](Schinzel/RootNorm.lean) takes norms down to the fixed ground field.

[StripTest.lean](Schinzel/StripTest.lean) counts forbidden strips in a prescribed residue class. [TransferRelations.lean](Schinzel/TransferRelations.lean) proves the two transfers of short relations through rectangular matrices and estimates the norm after removal of the common coordinate divisor. These are steps in the rank induction of §7.5.

### From estimates on covers to factorization

[FromCovers.lean](Schinzel/FromCovers.lean) gives a second route, used in `theoremA_of_covers_only`. This theorem replaces the line assertion with explicit sufficient estimates.

1. [CoverCriterion.lean](Schinzel/CoverCriterion.lean) shows that the cover estimates force every irreducible factor to have more than half the total degree. This rules out both distinct factors and repeated factors.
2. [Capelli.lean](Schinzel/Capelli.lean), [Binomial.lean](Schinzel/Binomial.lean) and [PowerTest.lean](Schinzel/PowerTest.lean) prove the prime and quartic tests for the substitution $T\mapsto T^g$. The proof includes the exceptional case $-4z^4$.
3. [SmallPowers.lean](Schinzel/SmallPowers.lean) proves that a fixed irreducible nontorsion equation with nonzero constant term admits a finite cutoff for these tests. For an equation varying with the direction, the key missing estimate is a cutoff within the available range of covers. [CorePower.lean](Schinzel/CorePower.lean) proves that removing torsion commutes, up to a unit, with every nonzero signed power substitution.

## Arithmetic and analytic parts of the proof

* **Section 2.** [WittCoordinates.lean](Schinzel/WittCoordinates.lean) proves the two-step obstruction for actual length-two Witt vectors. [WittNonzero.lean](Schinzel/WittNonzero.lean) uses a determinant of successive derivatives for the elimination step. [WittLocal.lean](Schinzel/WittLocal.lean) and [WittHeight.lean](Schinzel/WittHeight.lean) give local estimates and the numerical height deduction. [WittTransfer.lean](Schinzel/WittTransfer.lean) connects the six coordinates of the Witt point to the obstruction. [WittApproximation.lean](Schinzel/WittApproximation.lean) derives the asymmetric bound with exponent $32^{18}$ for the weighted data in [WittPlaces.lean](Schinzel/WittPlaces.lean). [WittArithmetic.lean](Schinzel/WittArithmetic.lean) proves an exact order statement for ideal cosets and constructs a small prime-power denominator avoiding a prescribed integer. [WittApproxIdeal.lean](Schinzel/WittApproxIdeal.lean) constructs the number-field places and the prescribed finite orders. It proves the approximation statement over the rationals. For general number fields the asymmetric estimate still assumes an archimedean covering bound and arithmetic Witt transfer. The latter is also needed over the rationals. The manuscript cites [the Witt-vanishing development at its specified revision](https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing). This project does not import that development.
* **Section 4.** [Grid.lean](Schinzel/Grid.lean), [GridHarmonic.lean](Schinzel/GridHarmonic.lean), [GridEnergy.lean](Schinzel/GridEnergy.lean) and [GridCover.lean](Schinzel/GridCover.lean) prove weighted Parseval, harmonic estimates, logarithmic energy identities and the deduction of the degree bound from cover estimates. Constructing the completed sheets, proving the discriminant comparison and deriving the sampling and convolution estimates remain open.
* **Sections 3, 5–7.** The ramification estimates, effective toric Bertini argument, geometric choice of a plane section and the rest of the higher-rank induction are not yet formalized. The verified estimates above are separate results. The general stable-line assertion remains open in this development.

## Reproduce the checks

With [elan](https://github.com/leanprover/elan) and Git installed, run the following from the repository root on Linux or with Bash 4 or later.

```bash
bash scripts/verify.sh
```

The script downloads the required mathlib cache, builds the library and runs the audit. The Lean toolchain and mathlib revision are pinned in [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json). To repeat the last two steps after downloading the dependencies, run

```bash
lake build Schinzel
lake env lean Audit.lean
```

The audit rejects transitive axiom dependencies outside `propext`, `Classical.choice` and `Quot.sound`. It also prints dependencies for selected endpoints. A successful build checks the statements as written, including every hypothesis of a conditional theorem.

## Manuscript

The [PDF](paper/Schinzel-Theorem-A.pdf) was built from the [source](paper/Schinzel-Theorem-A.tex) with pdfLaTeX. Run pdfLaTeX three times in the `paper` directory to resolve the table of contents and cross-references.

The Lean formalization was developed with assistance from OpenAI Codex.
