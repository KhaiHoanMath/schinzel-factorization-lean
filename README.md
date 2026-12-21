# Schinzel’s factorization conjecture

[![Lean verification](https://github.com/KhaiHoanMath/schinzel-factorization-lean/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/KhaiHoanMath/schinzel-factorization-lean/actions/workflows/lean.yml)

**Khai-Hoan Nguyen-Dang** · Morningside Center of Mathematics, Chinese Academy of Sciences

[Manuscript (PDF)](paper/Schinzel-Theorem-A.pdf) · [LaTeX source](paper/Schinzel-Theorem-A.tex) · [Lean library](Schinzel.lean) · [Axiom audit](Audit.lean)

This is a **partial formalization** of the manuscript in Lean 4. Theorem A is proved over every number field for equations whose support lies on an affine lattice line, in any number of variables. In higher rank the final factorization argument has explicit hypotheses that remain to be discharged.

## The question

Write $F_a(T)=F(T^{a_1},\ldots,T^{a_n})$ and let $P^\circ$ denote the quotient of $P$ by all its torsion factors, taken with multiplicity. Can a finite list of monomial substitutions account for every irreducible factor of $F_a^\circ$ when $a$ has no short integral relation?

In [Specialization.lean](Schinzel/Specialization.lean), `Induces F a U b l` uses the same list $l$ for both factorizations. It asserts that $a=Ub$, that $F_a$ is nonzero, and that the irreducible factors $J$ of $F_U$ listed in $l$ yield, after specialization and removal of torsion, pairwise nonassociate irreducibles with product associated to $F_a^\circ$. The factorizations allow Laurent units.

* `FactorizationRule F` chooses a finite set of nonsingular integral matrices and a uniform cutoff before the direction $a$.
* `FiniteRule F e` also requires the image lattice of the selected matrix to be $\mathbb Z a+e\mathbb Z^n$.
* [TorsionZeros.lean](Schinzel/TorsionZeros.lean) characterizes $P^\circ$ through its geometric zeros, including multiplicities. [TestLine.lean](Schinzel/TestLine.lean) constructs admissible directions in prescribed residue classes.

## Unconditional case in any dimension

[AffineLine.lean](Schinzel/AffineLine.lean) proves `Schinzel.theoremA_onLine` when the exponents are of the form $o+md$ for fixed integral vectors $o,d$ and integers $m$. Both positive and negative exponents are allowed. For example, an equation in the single character $X^3Y^{-5}Z^2$ falls within this case, provided it is irreducible and nontorsion.

[RankDrop.lean](Schinzel/RankDrop.lean) completes the kernel of an integral weight to a unimodular basis. After translating the support, one coordinate disappears. [Extend.lean](Schinzel/Extend.lean) and [Descent.lean](Schinzel/Descent.lean) carry the finite rule back through the unused variable and the change of coordinates. Iterating gives the result from the following one-variable argument.

### One variable

[OneVariable.lean](Schinzel/OneVariable.lean) proves `Schinzel.finite_rule_one` for every irreducible nontorsion Laurent polynomial in one variable over a number field. It covers every nonzero integer exponent, including negative ones.

[RankOne.lean](Schinzel/RankOne.lean) uses a field norm and Northcott finiteness to bound the number of irreducible factors of power substitutions. At a level maximizing this number, no further substitution can split a factor. Descent through a greatest common divisor produces a finite list. [RankOneLaurent.lean](Schinzel/RankOneLaurent.lean) passes to Laurent polynomials and proves the signed version.

## Higher rank

[Descent.lean](Schinzel/Descent.lean) defines `Schinzel.TheoremA K n`, including both assertions of the manuscript. [Isogeny.lean](Schinzel/Isogeny.lean) proves

```lean
theorem theoremA_of_lines [NumberField K]
    (hz : ∀ r : ℕ, 3 ≤ r → r ≤ n → CommonZeros K r)
    (hl : ∀ r : ℕ, 2 ≤ r → r ≤ n → LineTheorem K r) : TheoremA K n
```

The proof reduces the general case to full affine rank. The hypotheses concern common nontorsion zeros and the irreducibility of the nontorsion part on general lines along which the equation stays irreducible under all compatible isogenies.

### The second Smith invariant

The comparison `countComparison_second` is unconditional over every field of characteristic zero. It bypasses the component description in the earlier reduction [TheoremA.lean](Schinzel/TheoremA.lean). Here is the argument.

1. Over an algebraic closure, normalize the irreducible factors of $F(X^m)$ by translating the least exponent to zero and making its coefficient one. [SupportClasses.lean](Schinzel/SupportClasses.lean) groups them by support. Each group is invariant under both the deck transformations and Galois conjugation. Its product therefore descends to a divisor of $F$ over the ground field. Irreducibility forces a single group.
2. All these factors have the same stabilizer under the deck group. [OrbitIndex.lean](Schinzel/OrbitIndex.lean) and [DeckIndex.lean](Schinzel/DeckIndex.lean) relate its index to the factor count, including multiplicities. The Smith calculation bounds the exponent of the quotient.
3. Consequently, for any divisor on the cover and any two exponents $v,w$ in its support, $m$ divides every coordinate of $d_2(v-w)$. [SupportDescent.lean](Schinzel/SupportDescent.lean) uses this congruence to descend factors and compare the two factor counts.

[Smith.lean](Schinzel/Smith.lean) and [SmithBasis.lean](Schinzel/SmithBasis.lean) derive the exponent bound from the power-cover data. For a diagonalization with positive entries $a_i$, the modulus is

$$e=\gcd_{i<j}\operatorname{lcm}(a_i,a_j).$$

Lean proves that this value is independent of the diagonalization and equals $d_2$ in divisibility order. The earlier `countComparison_of_components` remains available as a separate implication.

[Reduced.lean](Schinzel/Reduced.lean) proves squarefreeness under nonsingular pullback in characteristic zero. [FullRank.lean](Schinzel/FullRank.lean) proves that nonunit divisors inherit full affine rank. [FactorCount.lean](Schinzel/FactorCount.lean) proves stability along the chosen line. [Lattice.lean](Schinzel/Lattice.lean) and [Specialization.lean](Schinzel/Specialization.lean) make the choice of isogenies finite and combine the exceptional sets for the individual factors.

### The plane case

The common-zero assertion in dimension two is unconditional over any field. [TowerLocalization.lean](Schinzel/TowerLocalization.lean) and [PlaneElimination.lean](Schinzel/PlaneElimination.lean) produce a Laurent Bézout identity with a nonzero one-variable eliminant. Interchanging the coordinates gives a second such identity. For each pair of roots of the two eliminants, all directions realizing this pair at a point of infinite order are proportional. [PlaneRelations.lean](Schinzel/PlaneRelations.lean) and [Plane.lean](Schinzel/Plane.lean) turn this into a finite exceptional set. Accordingly, `theoremA_plane_of_line` requires only the stable-line assertion.

### From estimates on covers to factorization

[FromCovers.lean](Schinzel/FromCovers.lean) gives a second route, used in `theoremA_of_cover_estimates`. This theorem replaces the line assertion with explicit sufficient estimates.

1. [CoverCriterion.lean](Schinzel/CoverCriterion.lean) shows that the cover estimates force every irreducible factor to have more than half the total degree. This rules out both distinct factors and repeated factors.
2. [Capelli.lean](Schinzel/Capelli.lean), [Binomial.lean](Schinzel/Binomial.lean) and [PowerTest.lean](Schinzel/PowerTest.lean) prove the prime and quartic tests for the substitution $T\mapsto T^g$. The proof includes the exceptional case $-4z^4$.
3. [SmallPowers.lean](Schinzel/SmallPowers.lean) proves that a fixed irreducible nontorsion equation with nonzero constant term admits a finite cutoff for these tests. For an equation varying with the direction, the key missing estimate is a cutoff within the available range of covers. [CorePower.lean](Schinzel/CorePower.lean) proves that removing torsion commutes, up to a unit, with every nonzero signed power substitution.

## Arithmetic and analytic parts of the proof

* **Section 2.** [WittCoordinates.lean](Schinzel/WittCoordinates.lean) proves the two-step obstruction for actual length-two Witt vectors. [WittNonzero.lean](Schinzel/WittNonzero.lean) uses a determinant of successive derivatives for the elimination step. [WittLocal.lean](Schinzel/WittLocal.lean) and [WittHeight.lean](Schinzel/WittHeight.lean) give local estimates and the numerical height deduction. [WittTransfer.lean](Schinzel/WittTransfer.lean) connects the six coordinates of the Witt point to the obstruction. [WittApproximation.lean](Schinzel/WittApproximation.lean) derives the asymmetric bound with exponent $32^{18}$ for the weighted data in [WittPlaces.lean](Schinzel/WittPlaces.lean). [WittArithmetic.lean](Schinzel/WittArithmetic.lean) proves an exact order statement for ideal cosets and constructs a small prime-power denominator avoiding a prescribed integer. Instantiating the places of a number field, constructing the auxiliary number with the stated approximation properties and deriving the vanishing input remain open here. The manuscript cites [the Witt-vanishing development at its specified revision](https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing). This project does not import that development.
* **Section 4.** [Grid.lean](Schinzel/Grid.lean), [GridHarmonic.lean](Schinzel/GridHarmonic.lean), [GridEnergy.lean](Schinzel/GridEnergy.lean) and [GridCover.lean](Schinzel/GridCover.lean) prove weighted Parseval, harmonic estimates, logarithmic energy identities and the deduction of the degree bound from cover estimates. Constructing the completed sheets, proving the discriminant comparison and deriving the sampling and convolution estimates remain open.
* **Sections 3, 5–7.** The ramification estimates, effective toric Bertini argument, geometric choice of a plane section and higher-rank line induction are not yet formalized. The verified estimates above are separate results. The general stable-line assertion remains open in this development.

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
