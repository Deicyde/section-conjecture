# Linking the comparison to a proof export

[The comparison](../DIRECT.md) needs one global theorem from `constantterm/gln`. The [MIT solution export](https://math.mit.edu/~drew/gln/) contains the declarations used to build it in [OpenCurves/Main.lean](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/AnabelianGeometry/SectionConjecture/OpenCurves/Main.lean#L6-L12). The export route can use the original proof terms without building gln from source. It is separate from the AnabLab build.

[The two-part proof](cut/README.md) ends with a single application of the locally checked implication to the local-to-global theorem in MIT's checked base. [The composition audit](cut/results.txt) verifies the shared records, name separation and matching domain. A single stock check of the concatenated export remains outstanding.

[Selected proof terms](slice/README.md) gives a smaller test using the original proof bodies for ten of the eleven gln inputs. Its global conclusions are implications. [The complete dependency trace](slice/closure.txt) for the closed global theorem includes all eleven and reaches only the three standard axioms. This records the dependency graph independently of checking the terms.

[Streaming replay](replay/README.md) tests a second export on smaller machines. Selected theorem declarations become safe opaque constants with the original proof values. The full run is pending.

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

## Separate checks of the imports and the linked terms

The [original solution](https://math.mit.edu/~drew/gln/) is much larger than the comparison. The following tests separate three questions.

1. Do the actual declarations used by the adapter agree with its imports? [manifest.py](manifest.py) derives a signature exporter from the pinned lean4export. It traverses types, definitions, inductive blocks and recursor rules. It omits theorem and opaque bodies. [compare.py](compare.py) adds the eleven expected types of the gln theorems used in the specialization. These expectations are comparison data only. Lean never loads them as proof declarations.
2. Did the linker preserve the adapter and apply the intended theorems? [validate_tail.py](validate_tail.py) independently checks the pinned fragment and all reindexed records, the closed conclusions and the three application trees. It uses the name table and offsets measured by the scan. [prepare_tail.py](prepare_tail.py) runs that check and prepends the referenced name records to the original suffix for Lean's sparse reader.
3. What did Lean verify? [CheckTarget.lean](CheckTarget.lean) checks the new conclusion against the [original interface fingerprints](https://github.com/AnabLab/section-conjecture/blob/458484985c9839bf041e96a861ca4a77d08579be/scripts/interfaces.lock). It restores the old first binder in syntax for this comparison only. [CheckExact.lean](CheckExact.lean) also compares the expressions directly against the compiled AnabLab modules. It reads the theorem's type, removes the initial binder and checks project definitions and constructor types. The compiled source supplies no proofs to the replay. [CheckTail.lean](CheckTail.lean) compares the transferred declarations with the independent source build and replays them over the statement imports. It checks the three actual applications by abstracting the external signatures as explicit variables. No theorem from gln's solution is postulated in this environment.

[match.cpp](match.cpp) uses separate tables for Lean names, universe levels and expressions. It stores matches with the reference graph and discards expressions outside it. Each match requires equal structural keys, including all child references. The comparison uses de Bruijn indices and ignores binder spelling, binder visibility and the let-expression nondependency flag. It retains the scope and order of binders. The declaration comparison includes definition bodies, constructor types and recursor rules. Theorems and opaque constants are compared by signature. Their bodies require verification in the original solution.

### Reproduce the smaller checks

Use the directories from the fragment build above, Python 3.10 or later, a C++17 compiler, pkg-config and simdjson. The test build used simdjson 4.6.4. Start in the AnabLab checkout with the compiled modules for `SectionConjecture.Statement`, `SectionConjecture.Curves.Pi1` and `SectionConjecture.Curves.Places`. Use the exact compressed file from the replay instructions, a new output directory and check all exit codes.

```bash
set -euo pipefail
zstd -dc "$work/Results.ndjson.zst" |
  bash "$D/export/audit.sh" "$work/modules" "$work/fragment" "$work/audit"
```

[link.py](link.py) forwards the same stream to both parsers and requires the MIT digest. The independent matcher and the linker must agree on the ids of all referenced external constants and projections. The separate audit requires the exact fragment digest in [checks.txt](checks.txt). If rebuilding changes it, investigate the source or toolchain differences before using any output. The suffix for a large-machine replay is `$work/audit/link/tail.ndjson.zst`. The temporary sparse input is unsuitable for that replay.

### Interpretation

For the global application the conditional kernel test abstracts nine intermediate propositions and eleven functions or proofs with those signatures. It inlines the fixed-place argument, verifies that substituting the original names recovers the exported proof term, and compares the conclusion to the imported comparison theorem with its first binder removed. The analogous local application abstracts one proof of the restricted good-reduction statement. These are separate checks of compatibility and of the new derivation. Full replay requires reading the solution and suffix together as described above. MIT's checks cover the original base only.

### Replaying the comparison separately

For a smaller kernel test, export the three derivations with their external results bound as parameters. This includes the transitive proof dependencies of the comparison itself. It excludes the gln proofs of the parameters. Run the suffix and statement checks above first. From the same AnabLab checkout, use the same directories.

```bash
set -euo pipefail
(
  export ELAN_TOOLCHAIN=leanprover/lean4:v4.34.1 LEAN_NUM_THREADS=1
  export PATH="$(lean --print-prefix)/bin:$PATH"
  export LEAN_PATH="$work/modules:$(lake env printenv LEAN_PATH)"
  "$work/fragment/exporter/.lake/build/bin/checkTail" --export "$work/audit/sparse.ndjson" > "$work/applications.ndjson"
  "$work/fragment/exporter/.lake/build/bin/checkTail" --compare "$work/audit/sparse.ndjson" "$work/applications.ndjson"
)
python3 "$D/export/inventory.py" < "$work/applications.ndjson"
checker=$(ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 elan which leanchecker)
"$checker" --from-export "$work/applications.ndjson"
"$(dirname "$checker")/leanchecker-paranoid" --from-export "$work/applications.ndjson"
```

The `--compare` step reads both files from disk. All 2,265 transferred declarations must agree. Substituting the original gln names for the extra binders must recover the three linked types and proof terms, with the fixed-place proof inlined at its use.

The three names start with `CheckedBoundary.GlnComparison`. Both global declarations quantify over 20 variables. The local one has a single extra hypothesis. The inventory counts the axioms of this conditional export. A kernel accepting this file verifies the derivations for all such inputs. To check the input proofs as well, use the full linked export.
