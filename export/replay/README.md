# Streaming replay of a second version of the proof

The first choice on a machine with sufficient memory is the [unmodified proof and supplement](../README.md#link-and-replay) in the stock checker. This experimental driver tests a distinct export on smaller machines. It starts from the entire [MIT solution](https://math.mit.edu/~drew/gln/), the comparison supplement, and the three intermediate results in [extra.py](../slice/extra.py). The mathematical target is `GlnComparison.sectionConjectureFor`. See [CheckExact.lean](../CheckExact.lean) for the separate comparison of its conclusion with the AnabLab statement.

## What changes

Lean's kernel can unfold theorem bodies. Deleting a proof dependency merely because the proof has already been checked can therefore break later computations. [Frontier.adapt](Frontier.lean) redeclares selected imported theorems as safe opaque constants. It preserves the name, universe parameters, type, value and mutual group. The kernel [checks each opaque body](https://github.com/leanprover/lean4/blob/v4.36.0/src/kernel/environment.cpp#L210-L222) against its type. That body then [stays closed during reduction](https://github.com/leanprover/lean4/blob/v4.36.0/src/kernel/declaration.h#L447-L466). If a later proof requires transparency at one of these constants, the kernel may reject the result.

The six final declarations stay theorems, including both the unconditional number-field application and the two implications. Every input proof value is required. A byte per original theorem in `replay.plan.tags` records the decision in stream order. [opaque_export.py](opaque_export.py) reconstructs a standalone NDJSON file by changing just those headers. This gives an independent way to check the exact variant with a stock executable.

## Checks and trust boundary

* [StreamCheck.lean](StreamCheck.lean) uses the [Lean 4.36 parser](https://github.com/leanprover/lean4/blob/v4.36.0/src/LeanExport/Parse.lean). It requires consecutive fresh ranges of name and expression ids. [transfer.py](transfer.py) hashes the original input streams during replay.
* [lifetime.cpp](lifetime.cpp) scans the archive backwards to suggest parser releases and requests to drop constants. It supplies no proof terms. Live references can delay a request indefinitely.
* [Frontier.lean](Frontier.lean) starts from an empty kernel environment and calls the native [replay API](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Replay.lean) for each batch. It checks uniqueness, safety, references and the kernel's returned declarations. Constructors, recursors and the four quotient constants must agree. It compares the signatures of the only three allowed axioms and selected logical primitives with the installed Lean distribution.
* The driver uses a private environment constructor to delete old entries. Names can never be reused. Reference counts protect all retained types, definitions, transparent proof bodies and inductive reduction rules. Opaque proof dependencies have to be present at the time of checking. They can subsequently be evicted when no computational reference requires them.
* This custom cache management needs independent review. Never serialize or import the reduced cache or use it for an axiom count. The complete export contains the derivation. The [dependency trace](../slice/closure.txt) is a separate inventory of the original closed term.

## Reproduce

Use [the archive and selection steps](../slice/README.md) first. Keep the original `base` and `tail` archives. The latter includes the three intermediate declarations. A small test uses the conditional comparison file from the [previous build](../README.md#replaying-the-comparison-separately).

```bash
set -euo pipefail
cd "$D/export/replay"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 LEAN_NUM_THREADS=1
export PATH="$(lean --print-prefix)/bin:$PATH"
lake build streamCheck testFrontier
bash prepare.sh "$work/selected/base" "$work/selected/tail" "$work/check"
python3 test_stream.py "$work/check/archive" "$work/check/lifetime" \
  .lake/build/bin/streamCheck .lake/build/bin/testFrontier "$work/applications.ndjson"
bash check.sh "$work/selected/base" "$work/selected/tail" "$work/check"
```

The small test checks the conditional application and exercises rejection of incorrect proofs, duplicate ids, reused names, references to evicted proofs and invalid deletion requests. The complete run must exit successfully, report both pinned digests, read 1,715,755,138 rows, check 2,378,080 declarations and report all six targets. A partial tag file from a failed or interrupted run is unusable. Save the completed tag file before repeating the check.

## Stock verification of the derived file

A stock verification on a large machine uses the following pipeline. The Python step emits original and derived SHA-256 digests on standard error. To recreate the original linked stream from downloaded files instead of the two archives, concatenate the decompressed solution, the decompressed comparison suffix and the uncompressed `extra.ndjson`, in that order.

```bash
set -euo pipefail
x="$work/check"
(
  "$x/archive" unpack "$work/selected/base" || exit 1
  "$x/archive" unpack "$work/selected/tail" || exit 1
) | python3 opaque_export.py "$x/replay.plan.tags" | leanchecker --from-export /dev/stdin
```

Replace the last executable with `leanchecker-paranoid` for a second check. Both commands still need enough memory for the full export.

## Small control

Local checks on the conditional comparison read 9,107,975 rows and 57,542 declarations. The driver changed 8,290 of 43,168 theorem headers. The resulting file also passed the default stock Lean 4.36.0 checker.

| File | SHA-256 of uncompressed export |
| --- | --- |
| Original control | `bc7c6a1b7d59c7c741b01248765cc030e99533a9b03674325f2be17190a78953` |
| Derived control | `79a3da066ba117defbba9e9f14ad95d76e03c50baf27bf767231e4fa9d84147e` |

This control has explicit external hypotheses. It cannot establish the global theorem. Full replay is pending.
