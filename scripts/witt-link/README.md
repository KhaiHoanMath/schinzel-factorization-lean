# Replaying the Witt vanishing theorem

[LinkedWitt.lean](LinkedWitt.lean) closes the two arithmetic hypotheses in the four-chart argument. The theorems in the table are in `Schinzel.Witt.LineAtlas`. Their statements contain no hypothesis about Witt vanishing or interpolation.

| Theorem | Statement |
| --- | --- |
| `rangeTop` | The two numerical inequalities suffice for the order of all algebraic integers. |
| `affineTheorem` | The affine height criterion holds for every atlas in the prescribed range. |
| `affineVanishing` | The criterion applies to the four charts in the paper. |
| `asymmetric_height_unconditional` | The asymmetric radical estimate holds over every number field. |
| `critical_loss_unconditional` | The summed estimate holds for a family of points over possibly different number fields, under the stated bounds on the family. |
| `critical_values_isLittleO` | The total loss in Section 3, including the sum of the terms $(N/V_i)\log N$, is $o(d)$ and hence $o(d\log\log N)$. |
| `surviving_contacts_isLittleO` | After removal of simple good contacts, the remaining finite contacts together with twice the archimedean contribution give the same two little-o bounds. |

[WittAsymptotic.lean](../../Schinzel/WittAsymptotic.lean) proves the uniform estimate $O(d/(\log N)^2)$ for a bounded number of families. The argument works for arbitrary filters along which $N$ tends to infinity. It uses the cutoff $V_i\ge (\log N)^{10(C_*+10)}$ of the manuscript, with $C_*=32^{18}$.

[WittOtherContacts.lean](../../Schinzel/WittOtherContacts.lean) bounds the charge for each contact of order at least two by twice its excess. The theorem `Schinzel.Witt.ArithmeticPlaces.grouped_contact_le` sums the local inequality for grouped roots at the finite places. [WittBadPrimes.lean](../../Schinzel/WittBadPrimes.lean) charges ramified primes to the different and nonunits to the heights of the specified elements.

The intermediate result `surviving_contacts_isLittleO` takes the point counts, the degree, height and root-discriminant estimates and the simple-contact criterion as hypotheses. The complete arithmetic proof constructs the critical points and bounds their contributions. See the [proof guide](../../RESULTS.md#the-root-discriminant-estimate-in-every-dimension).

The linked module also checks the following declarations.

| Declaration | Conclusion |
| --- | --- |
| `Schinzel.Critical.Chart.critical_values_on_chart` | Uniform excess bound for distinct centres on a reduced plane. |
| `Schinzel.rational_ramification` | Root-discriminant estimate for rational equations of full rank at least two. |
| `Schinzel.root_discriminant_lower_bound` | The estimate over arbitrary number fields and in every number field containing the root. |
| `Schinzel.theoremA_two` | Both assertions of Theorem A for two variables over any number field. |
| `Schinzel.theoremA_support_rank_le_two` | Theorem A for equations of affine support rank at most two in any dimension. |
| `Schinzel.theoremA_of_surface_contacts` | Both assertions in arbitrary dimension under the geometric hypothesis `Schinzel.SurfaceBounds K n`. |
| `Schinzel.theoremA_of_local_geometry` | The same conclusion given a corner root and regularity at the ends and transverse crossings. |
| `Schinzel.theoremA_of_local_splitting` | The same conclusion given local splitting conditions on the original cover. |
| `Schinzel.stable_line_irreducibility` | Generic stable-line irreducibility without a primitivity assumption. |
| `Schinzel.theoremA` | Theorem A for every number field in every dimension. |
| `Schinzel.schinzel_factorization` | The same conclusion with both the finite rule and the prescribed modulus displayed. |

The three implications with explicit local or surface hypotheses document intermediate stages. The library now [proves the geometric estimate](../../LOCAL-SPLITTING.md). The main declaration uses that proof and the replayed Witt declarations.

## Reproduce the link

Start in the repository root with the pinned Lean toolchain and the mathlib cache installed. The script uses Bash, a C++17 compiler, curl, zstd and GNU coreutils. On Linux run

```bash
bash scripts/witt-link/verify.sh
```

The script builds the `Schinzel` library, downloads a compressed export of about 482 MiB and checks its uncompressed SHA-256 digest. An existing copy is accepted as a command-line argument. The cache and the generated modules are in `.lake/witt-link/`. Rerun the script after changing the imported modules. Keeping this step separate allows the ordinary project build to run without downloading the proof archive.

A second check with the independent Nanoda kernel bundled with the pinned Linux Lean toolchain is available after the first command.

```bash
bash scripts/witt-link/nanoda.sh
```

The [exporter](../Export.lean) with `--linked` selects all safe declarations of the project and `LinkedWitt` by module. This checks their proof terms, the imported Witt proofs and their library dependencies together. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Proof source and checks

The source is [lsernau/abc-lean at commit 6b1a33c](https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16). See [Range.lean](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/Range.lean) for the interpolation instance and `inVanishingRange_top`, and [Main.lean](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/Main.lean) for `Atlas.affineAbsLogHeight_lt`. See also the [license and attribution](../../third_party/abc-lean/).

The [MIT verification page](https://math.mit.edu/~drew/abc-lean/) publishes the [Lean proof export](https://math.mit.edu/~drew/abc-lean/exports/abc-solution.ndjson.zst). The digest of the uncompressed file is `fb00ea29eb203478d20426f1186a111804c7858e67c73b8dc361f705be690d91`.

1. [Select.cpp](Select.cpp) follows the types and proof terms of the three upstream declarations. It stops at constants already present in the local Lean environment. A second pass copies the selected records verbatim, keeping the original expression identifiers.
2. [WittLink.lean](WittLink.lean) parses the records using `LeanExport.parseStream`. It rejects postulates, partial declarations, unsafe declarations and duplicate names. Lean's `Kernel.Environment.replay` checks the declarations in the environment of the full `Schinzel` library. An incompatible local definition or missing dependency causes kernel checking to fail when the corresponding term is used.
3. Lean elaborates [LinkedWitt.lean](LinkedWitt.lean) against this checked module. The two hypotheses are instantiated with the same range predicate. The proof of `rangeTop` supplies the number-field interpolation instance explicitly. The first dependency traversal starts from `Schinzel.theoremA` alone. It requires all three upstream declarations and the proofs of `Schinzel.Toric.abhyankar_jung` and `Schinzel.surfaceBounds` to occur. A second traversal checks the linked group of results. Both reject unsafe or partial dependencies and axioms outside the list above.

4. [CheckStatement.lean](CheckStatement.lean) imports the resulting module and checks Theorem A against both its named type and a version spelling out the quantifiers, excluded relations, and column lattice.

The selector is specific to this pinned proof export. It neither constructs Lean terms nor adds declarations to an environment. The generated binary modules and the proof archive are local build products.
