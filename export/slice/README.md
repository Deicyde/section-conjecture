# Four smaller kernel checks from the Langlands export

This directory extracts proof terms from the [MIT solution](https://math.mit.edu/~drew/gln/) and [the linked comparison](../README.md). The selected file is a Lean NDJSON export. It contains the proofs required by its targets, including those imported from gln. A stock kernel can read it without the original build, the extractor or an AnabLab installation.

The [local verification log](kernels.txt) records successful runs of both stock Lean 4.36.0 kernel executables over the same 90,146,946-expression selection. Both programs print the same acceptance message. The default run took 993 seconds and the paranoid run took 1,959 seconds.

## Statements

The goals below are in the `GlnComparison` namespace. The global target uses exactly the AnabLab curve, genus and point-to-section predicate for a number field, without the `OpenAIInputs` argument. See [CheckExact.lean](../CheckExact.lean) for the comparison with compiled declarations.

| Target | Mathematical scope |
| --- | --- |
| `goodReduction` | Over a finite extension of the p-adics for a prime p at least 5, under gln's good reduction hypothesis, the point map for the given curve of genus at least two is bijective. |
| `almostAllPlaces` | The intermediary `SectionsAndComplements.FunctionField₂.PAe` from gln, using the same good reduction theorem. |
| `ofOncePunctured` | The AnabLab global conclusion given `SectionsAndComplements.FunctionField₂.OncePuncturedCaseAlmostEverywhere`. |
| `ofLocalToGlobal` | The same conclusion given only `MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LocalToGlobal`. |

The last two are implications. Neither premise is introduced as an axiom. The selected export deliberately leaves out the proof of `localToGlobal`. The complete export includes it. [CheckSlice.lean](CheckSlice.lean) substitutes the original proofs, inlines the fixed-place argument, and compares the resulting terms and types to the closed global application in the supplement. The comparison checks syntax. The kernel must still check the terms.

The argument follows the intermediate field theorem in [OpenCurves/Main.lean](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/AnabelianGeometry/SectionConjecture/OpenCurves/Main.lean#L6-L12). The local conclusion keeps all local conditions. It does not imply the unrestricted p-adic input of the AnabLab manuscript.

## Reproduce

Run the [fragment and audit steps](../README.md) first. Use the same bash variables and directories. Install a C++17 compiler with pkg-config, libzstd and simdjson, the zstd CLI, OpenSSL, Python 3.10 or newer and the Lean 4.36.0 toolchain. The local archive index uses the byte order and layout of the host. Rebuild the archive before changing machines.

```bash
set -euo pipefail
bash "$D/export/slice/replay.sh" "$work/selected" \
  "$work/audit/link/tail.ndjson.zst" "$work/audit/sparse.ndjson" \
  "$work/fragment/exporter/.lake/build/bin/checkSlice" < "$work/Results.ndjson.zst"
```

This checks the supplement hash, recovers the original derivation by substitution and compares the unpacked base with the published digest. [archive.cpp](archive.cpp) groups the original NDJSON records into seekable compressed blocks. [slice.cpp](slice.cpp) traces references backwards from the four target names, including types, proof bodies, recursor rules, constructors and literal primitives. It repeats the pass if a reference predates its declaration, then copies the selected rows unchanged in their original order. [check_slice.py](check_slice.py) independently checks the targets, external inputs, axiom inventory and the order of the supplemental records. Both kernel executables must succeed.

To recheck a selected export directly, check its hash against the reported value and run the following commands with pipe failure propagation enabled.

```bash
set -euo pipefail
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 LEAN_NUM_THREADS=1
bin=$(dirname "$(elan which leanchecker)")
for checker in leanchecker leanchecker-paranoid; do
  zstd -dc "$work/selected/selected.ndjson.zst" | "$bin/$checker" --from-export /dev/stdin
done
```

For a smaller positive and negative test, use [test_slice.py](test_slice.py) with the earlier conditional comparison export. It checks lossless decoding, replays an extracted proof of commutativity of addition, requires a deliberately incorrect proof to fail, and verifies the conditional local application. It also re-extracts the sparse arithmetic proof byte for byte and checks that a missing proof expression causes the dependency trace to fail.

```bash
python3 "$D/export/slice/test_slice.py" "$work/applications.ndjson" \
  "$work/selected/archive" "$work/selected/slice" "$bin/leanchecker"
```

## Trace the global theorem

The smaller kernel check omits local-to-global. To trace the complete global theorem, use the archives retained by the preceding script. This reads all reachable proof bodies without writing another large file.

```bash
"$work/selected/slice" --stats "$D/export/slice/global.txt" \
  "$work/selected/base" "$work/selected/tail"
```

[closure.txt](closure.txt) gives the result, with name indices resolved against the authenticated base. It includes 1,499,551,471 expression nodes. It groups mutual inductive types, constructors and recursors as in the export. This establishes the dependency count and the axiom inventory for the global term. It does not replace kernel replay.
