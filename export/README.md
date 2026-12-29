# Linking the comparison to a proof export

[The comparison](../DIRECT.md) needs one global theorem from `constantterm/gln`. The [MIT solution export](https://math.mit.edu/~drew/gln/) contains the declarations used to build it in [OpenCurves/Main.lean](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/AnabelianGeometry/SectionConjecture/OpenCurves/Main.lean#L6-L12). The export route can use the original proof terms without building gln from source. It is separate from the AnabLab build.

**The combined theorem requires kernel verification.** The checks of the fragment establish the two implications with their external hypotheses. Only a successful replay of the linked solution and an independent check of its conclusions can certify the specialization.

## Build and check the fragment

Start in the AnabLab checkout with its dependency cache, using Lean 4.34.1. Let `D` point to the directory containing `DIRECT.md` on the comparison branch and `GLN` to a local gln source checkout containing `9924a353b78b2920c20fdf585ae0e302d6206451`. The [comparison of the two revisions](https://github.com/constantterm/gln/compare/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474...9924a353b78b2920c20fdf585ae0e302d6206451) shows only a README change. Both procedure and results are specific to this version.

```sh
work=$(mktemp -d)
python3 "$D/verify_direct.py" isolate "$GLN" --save-isolate "$work/modules"
curl -fL -o "$work/graph.tar" https://github.com/leenathomas01/gln-proof-forensics/releases/download/v0.1.0/gln-dependency-graph.tar
bash "$D/export/fragment.sh" "$work/modules" "$work/graph.tar" "$work/fragment"
```

[Delta.lean](Delta.lean) uses only the names in the [declaration index](https://github.com/leenathomas01/gln-proof-forensics/releases/tag/v0.1.0) to avoid exporting already shared dependencies. The script verifies the archive checksum and reads one data member. All terms come from Lean. The linker independently checks the external references against the actual base export.

[CheckDelta.lean](CheckDelta.lean) parses the fragment with the pinned [lean4export reader](https://github.com/leanprover/lean4export/blob/076e8e57707e813375e8f9da8bf989799ace9680/Export/Parse.lean). It compares types and available bodies after the exporter's metadata normalization. It replays the new declarations in a Lean environment containing only the original gln statements and their imports. It compares the two resulting theorem types with the source. Neither external theorem is available as a proof in this test.

## Link and replay

For a separate test of the linker on small propositions about natural numbers, pass the stock Lean 4.36.0 `leanchecker` executable as the second argument. This test also checks rejection of a deliberately ill-typed proof.

```sh
checker=$(ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 elan which leanchecker)
python3 "$D/export/test_merge.py" "$work/fragment/exporter/.lake/build/bin/lean4export" "$checker"
```

Run the following only with enough resources for the large solution. The MIT page gives the measured memory requirements. The original compressed file is about 12.2 GB and the uncompressed file is about 99.7 GB. Use a fresh output path. The `--mit` option verifies the [uncompressed SHA-256](https://math.mit.edu/~drew/gln/exports/SHA256SUMS) before adding the fragment.

```bash
set -euo pipefail
curl -fL -o "$work/Results.ndjson.zst" https://math.mit.edu/~drew/gln/exports/Results-solution.ndjson.zst
zstd -dc "$work/Results.ndjson.zst" | python3 "$D/export/merge.py" --mit - "$work/fragment/delta.ndjson" "$work/linked.ndjson"
"$checker" --from-export "$work/linked.ndjson"
```

To generate just the suffix, use `--mit --append-only` and a new filename. Concatenate the original uncompressed bytes with that suffix for replay. A suffix alone is not a Lean proof environment.

[merge.py](merge.py) preserves the base bytes. It remaps names, universe levels, expressions, constructors and recursors, then builds three theorem terms. The two implication proofs are applied to closed arguments. Their first binders are the external hypotheses and their remaining types are independent of those proof variables.

| New declaration in `GlnComparison` | Expected conclusion |
| --- | --- |
| `globalFixedPlace` | `SectionsAndComplements.FunctionField₂.FieldForm` |
| `sectionConjectureFor` | [The AnabLab number-field conclusion](https://github.com/AnabLab/section-conjecture/blob/87343f930/SectionConjecture/Statement.lean#L20-L22) with the same binders after removing `OpenAIInputs` |
| `goodReduction` | The local specialization retaining the good reduction and prime-at-least-five hypotheses |

The original MIT check does not include these new declarations. A successful scan, a matching hash, a source-level comparison or a small test cannot stand in for the final check.
