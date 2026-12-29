# The frozen AnabLab theorem

The Langlands project proves the [section conjecture over number fields](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/AnabelianGeometry/SectionConjecture/Statement/Main.lean#L10-L12). The [direct comparison](../cut/README.md) uses its intermediate field argument to prove the conclusion of [AnabLab's theorem](https://github.com/AnabLab/section-conjecture/blob/4e88fec95/SectionConjecture/Statement.lean#L20-L22). This directory adds the exact original name and type of the theorem. It preserves the first argument for compatibility.

```lean
theorem SectionConjecture.section_conjecture :
    ∀ (oai : SectionConjecture.OpenAIInputs) (K : Type) [Field K] [NumberField K]
      (F : Type) [Field F] [Algebra K F]
      (hF : SectionConjecture.IsCurveFunctionField K F)
      (hg : 2 ≤ SectionConjecture.genus K F), SectionConjecture.SectionConjectureFor K F :=
  GlnShared.restore GlnComparison.sectionConjectureFor
```

[The restoration proof](SharedConsumer.lean) takes the stronger theorem as its first argument. After reduction, the proof above is `fun _ => GlnComparison.sectionConjectureFor`. It never reads either field of `OpenAIInputs`. In particular this construction neither supplies the general p-adic section theorem nor proves relative abelian Zilber–Pink. The independent manuscript formalization still has its own obligations.

## Evidence

1. The [direct audit](../cut/results.txt) covers the original MIT export and the comparison. The law, the implication and their application retain their original proof terms.
2. [restore.ndjson](restore.ndjson) has 2,522 records. The first 2,517 supply 39 declarations, including the actual `OpenAIInputs` structure and `GlnShared.restore`. They were selected from a Lean export of [SharedConsumer.lean](SharedConsumer.lean), stopping at names already present in the direct version. The five final records name the result and apply the restoration theorem. They introduce no premise or new axiom.
3. [The audit](assemble.cpp) checks the original and direct hashes, matches all 11,021,882 shared records of the restoration selection in order, compares the added records literally, and checks index bounds and structural name freshness. Both Lean 4.36.0 stock kernel executables accepted that selection. Its declaration types and values refer to the same declarations in the larger environment. Ordinary weakening therefore supplies the restoration theorem in that environment.
4. [CheckRestored.lean](CheckRestored.lean) reads the original compiled statement as data. It checks the locked theorem fingerprint, expression equality for the full type and its body, the proof ignoring the extra binder, and the exact two final applications. It compares 79 reachable declarations in the project and its abelian variety input, including constructor types and definition bodies. The old theorem's proof never enters the checked derivation.
5. [Results](results.txt) give the verification logs and the dependency trace from the restored theorem alone. The trace reaches 1,499,553,813 expressions, resolves every reference and encounters only `propext`, `Quot.sound` and `Classical.choice`.

This is a proof assembled from separately checked components. A single stock replay of the combined export and compilation against the complete gln source tree are still outstanding. The ordinary application rule and the structural audits are part of the argument.

## Reproduce the separate checks

Use the AnabLab checkout with its existing build, the indexed solution and the direct comparison from the [earlier procedure](../cut/README.md). Run from the AnabLab checkout with the same absolute `D` and `work` paths. The exporter is the scratch lean4export clone from [fragment.sh](../fragment.sh). The commands build tools in the scratch directories and leave both upstream checkouts alone.

```bash
set -euo pipefail
bash "$D/export/frozen/replay.sh" "$work/selected/base" \
  "$work/cut/direct.ndjson.zst" "$work/frozen"
bash "$D/export/frozen/exact.sh" "$work/fragment/exporter" \
  "$work/frozen/readback.ndjson"
```

The first command runs both stock Lean 4.36.0 checkers on the selection. It also constructs a small file for syntactic comparison. That file contains name records and the two extensions only. The second command uses Lean 4.34.1 and the pinned exporter to parse it.

## Joint check of the passage from gln to the frozen statement

The stock Lean 4.36.0 kernel [accepted the implication](results.txt) in 1,329 seconds. Its input has 94,278,214 expressions and SHA-256 `85ccf1120f38f2e0f433caf0c92615a2f372a279d107d5ff84ecb54f7769c578`.

The [joint proof](fromLaw.ndjson) binds just the gln local-to-global law. In Lean notation its body is

```lean
fun law =>
  let proved := GlnComparison.ofLocalToGlobal law
  GlnShared.restore proved
```

Its target after the first binder is the complete frozen type, including the unused `OpenAIInputs` binder. The law itself is [a proved theorem in the MIT export](../cut/README.md). The joint run checks the implication, including its two applications. It leaves the law's proof to MIT's kernel run.

[The union check](joint.py) compares the two original selections against the joint input, retaining their orders and requiring all three SHA-256 digests. It accounts for every record. Beyond those selections it allows exactly the two constant references already present in the closed applications and the seven records of the joint proof. [The Lean comparison](CheckRestored.lean) checks the domain, intermediate and final types, verifies the binding structure and substitutes the two theorem names into the proof. This recovers both original closed application bodies exactly. This extra theorem is used for testing only. The closed export above is unchanged.

To run this [check](joint.sh) after the separate checks, use a new output directory. An optional sixth argument selects `leanchecker-paranoid` in place of `leanchecker`.

```bash
bash "$D/export/frozen/joint.sh" "$work/selected/base" \
  "$work/selected/selected.ndjson.zst" "$work/frozen" \
  "$work/fragment/exporter" "$work/joint"
```

## Check all the original proof bodies together

On a large machine, concatenate the uncompressed MIT solution, the direct suffix, and the uncompressed restoration records in that order. The scripts verify the individual digests and stream the result. Neither the earlier three-target supplement nor the separately checked selections should be appended.

```bash
bash "$D/export/frozen/stock.sh" "$work/Results.ndjson.zst" \
  "$work/cut/direct.ndjson.zst" leanchecker
bash "$D/export/frozen/stock.sh" "$work/Results.ndjson.zst" \
  "$work/cut/direct.ndjson.zst" leanchecker-paranoid
```

The SHA-256 of the complete stream is `c2a1d11c3d16b711f2576a5c4a5392513a9d6501dbdf986984efce9d855f6520`.

## Check the source with shared AnabLab definitions

[The source check](native.py) shares AnabLab's original input, curve and fundamental group modules. It replays the comparison with only the other support declarations renamed. It checks module origins, reads the frozen statement separately, and verifies that the original proof module is absent. The first command tests only the comparison and the consumer. The local run replayed 2,163 dependencies, confirmed the origins of the shared declarations, and matched both sides of the consumer to the original compiled statement. The second command additionally requires trusted compiled gln modules and checks [SharedSection.lean](SharedSection.lean) and its axiom report.

```bash
python3 "$D/export/frozen/native.py" "$work/modules"
python3 "$D/export/frozen/native.py" "$work/modules" --solution "$GLN"
```
