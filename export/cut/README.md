# Composing the two checked parts

The final proof of `GlnComparison.sectionConjectureFor` here has one application. The long names of the propositions are spelled out in [CheckSlice.lean](../slice/CheckSlice.lean). In Lean notation the proof is

```lean
GlnComparison.ofLocalToGlobal
  MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.localToGlobal
```

[The last five records](application.ndjson) encode this term and its name and type. No theorem becomes an opaque constant in this version. The mathematical conclusion is [AnabLab's number-field statement](https://github.com/AnabLab/section-conjecture/blob/55043b837/SectionConjecture/Statement.lean#L20-L22) with its initial `OpenAIInputs` argument removed. The proof uses neither of the two conjectural fields of that argument. The restricted local result in the same file still requires good reduction and p at least five.

[GlnCut.lean](../../GlnCut.lean) gives the source counterpart of the final two steps. The [solution mode](../../verify_direct.py) also checks this version on a complete gln build. The recorded checks here use the exported terms. The preparation script renders the two final proofs and matches them against the listing after normalizing whitespace. The source counterpart has yet to be compiled with all 114,523 project modules.

## Evidence

1. Let A be the [MIT solution export](https://math.mit.edu/~drew/gln/). MIT's [Lean 4.36.0 paranoid run](https://math.mit.edu/~drew/gln/record/check-gln/Results-lean-paranoid/log) reports successful replay of A. The theorem with name id 18506675 has no universe parameters. Its type is expression 1319600739, the constant with name id 16078379 (`LocalToGlobal`) at the empty universe list.
2. Let B be the [selection](../slice/README.md) including the comparison and all the proof dependencies of the implication. Both [stock Lean 4.36.0 checkers](../slice/kernels.txt) accepted B locally. [The results](results.txt) identify the exact streams. In B, theorem 20531456 (`ofLocalToGlobal`) has no universe parameters. Its domain, expression 1692882639, is the same constant 16078379 at the empty universe list. Its codomain is expression 1692882322. [CheckSlice.lean](../slice/CheckSlice.lean) checks that this expression is closed and equals the global target. [CheckExact.lean](../CheckExact.lean) compares that target against the compiled AnabLab statement and the 49 project declarations it uses.
3. Write B as an ordered selection from A followed by an extension D. [cut.cpp](cut.cpp) authenticates both streams and checks equality of each selected base record, including whole mutual blocks, with unchanged ids. [prepare.py](prepare.py) recovers D and collects all its declaration names, including constructors and recursors, and all prefixes of those names. The C++ pass checks the required paths against the full name table of A. It distinguishes numeric and string components and checks the old paths at their exact ids. New paths may not occur in A. The same checks include the final theorem. New table indices are above the corresponding maxima in A. D introduces no axioms, quotient primitives, unsafe or partial declarations.
4. Consequently the declarations used by B are still available unchanged when D is appended to A. By weakening, its implication can be used alongside A's proof of the domain. Ordinary function application yields the declared conclusion. The codomain is closed, so substitution for the argument leaves it unchanged. [closure.py](closure.py) computes the required number of surrounding binders for all 1,119,602 expressions in the extension and final application. It checks closure for all declaration types, proof and definition values and recursor rules and verifies the final function and argument ids. The final proof argument is a reference to the original proved theorem in A.

This is a compositional argument relying on MIT's check of A, local kernel checking of B, and the export audit. Only the two parts have separate kernel verdicts here. A single stock kernel run on the concatenation would remove the need to rely on the composition audit. The separate [bounded replay](../replay/README.md) checks a different version.

## Reproduce the composition

Use the base archive and selected proof from [the selection instructions](../slice/README.md). Install the OpenSSL development library in addition to the listed prerequisites. The audit reads the full solution, requires the digests above, and writes a new suffix `direct.ndjson.zst`. The original suffix and `extra.ndjson` must not be added again.

```bash
set -euo pipefail
bash "$D/export/cut/audit.sh" "$work/selected/base" \
  "$work/selected/selected.ndjson.zst" "$work/cut"
```

For a single full replay, use the original compressed MIT solution and this suffix. These commands need enough memory for the whole export. They require only the two data files, Bash, the zstd command, OpenSSL, elan and Lean 4.36.0. Use a different output directory if redoing the preceding audit.

```bash
set -euo pipefail
bash "$D/export/cut/stock.sh" "$work/Results.ndjson.zst" "$work/cut/direct.ndjson.zst" leanchecker
bash "$D/export/cut/stock.sh" "$work/Results.ndjson.zst" "$work/cut/direct.ndjson.zst" leanchecker-paranoid
```

The suffix by itself references declarations in the authenticated base. It cannot be checked or imported alone.

## Dependency traces for the two number-field statements

The Langlands project already proves [the section conjecture](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/AnabelianGeometry/SectionConjecture/Statement/Main.lean#L10-L12). Its [scheme formulation](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/AnabelianGeometry/SectionConjecture/Statement/Schemes.lean#L88-L96) establishes the rational point and section class bijection for smooth proper geometrically connected curves of genus at least two over number fields. [Selected records](scheme-evidence.ndjson) identify the original theorem, the constant in its type and the final application of its proof. These excerpts are for inspection only.

The [two dependency traces](dependencies.txt) follow values, declaration types and recursor rules starting from each theorem separately. The original theorem in the MIT export reaches 1,498,608,351 expressions. The direct application proving the AnabLab conclusion reaches 1,499,551,476 expressions. Both traversals resolve all references and find only `Classical.choice`, `Quot.sound` and `propext`. The comparison reuses the intermediate function-field argument in gln. It does not depend on the final scheme conversion. Tracing records checks dependencies, separate from checking proof terms in the kernel.

Run after the composition audit above with the same authenticated base. The command rebuilds the dependency tracer, verifies the direct suffix hash and compares both inventories with the recorded results.

```bash
bash "$D/export/cut/trace.sh" "$work/selected/base" \
  "$work/cut/direct.ndjson.zst" "$work/dependencies"
```
