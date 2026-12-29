# Comparing the number-field section conjectures

The target is `SectionConjecture.SectionConjectureFor K F` for an AnabLab curve function field over a number field with divisor genus at least two. [GlnToSection.lean](GlnToSection.lean) gives the proposed specialization without an `OpenAIInputs` argument. It leaves the frozen manuscript development untouched.

## Status

The [frozen version](export/frozen/README.md) now adds `SectionConjecture.section_conjecture` with the original name and full type. The extra binder is unused. Both stock checkers accepted the restoration selection, and [the readback](export/frozen/results.txt) matched 79 supporting declarations, the proof applications and the compiled theorem. This uses the separate kernel checks and the two assembly audits. The manuscript proof remains unchanged.

[The export comparison](export/cut/README.md) now gives a proof in two checked parts. The local run checked the global implication with the actual proof dependencies up to local-to-global. The remaining argument is the original theorem in the independently checked MIT export. The composition audit passed. A single stock check of the two parts together is pending. The source build described below is a separate route.

* The interface test reads the exact [function-field definitions](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/SectionConjecture/Statement/FunctionFields.lean) and [local definitions](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/PadicSection/Statement.lean). The generator checks both source hashes. The global implication takes `FieldForm` as its only external theorem. The local implication takes `GoodReductionForm` and retains the restrictions to good reduction and primes at least five.
* The ten axiom queries in [the interface check log](DirectAxioms.txt) were run with the AnabLab imports and pinned statement fragments. Each reported only `propext`, `Classical.choice` and `Quot.sound`. The [standalone Lean replay](NativeAxioms.txt) repeated all six direct comparison checks.
* [The isolated check](IsolatedAxioms.txt) used the two unchanged, compiled gln statement modules. Lean replayed 2,230 declarations. Reversing the qualification recovered all 2,230 types and bodies. Both theorem types matched the originals. Lean then checked both applications from the saved module alone, and again with gln’s `Module.depth` and `Valuation.ord` present. Both runs reported only the standard axioms. `leanchecker -v GlnTransport` also replayed the saved module successfully.
* The solution check imports the actual [solution module](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/SectionConjecture/Statement/Main.lean). It requires the compiled gln solution. A source checkout or the challenge file cannot substitute for that build. The last three axiom reports cover the restricted local result, the global field statement and the AnabLab conclusion.

### Proof export route

[Export and linking instructions](export/README.md) use MIT’s archived proof terms as an alternative to building the full gln solution. [The fragment check](export/checks.txt) compared all 2,265 declarations with the compiled sources and replayed 2,236 in the original statement environment. The other 29 already belonged to that environment. The resulting theorems have the same types as the original implications. Lean checked the 29 overlapping declarations again under fresh names.

Two passes over the [MIT solution](https://math.mit.edu/~drew/gln/) produced the same proof supplement byte for byte. A structural comparison matched all 14,983 reference declarations, including the eleven gln theorem signatures. The resulting declaration `GlnComparison.sectionConjectureFor` has the AnabLab conclusion without the initial `OpenAIInputs` premise. The statement check recovered the frozen fingerprint and matched the 46 project interfaces used in the conclusion.

The default and paranoid Lean 4.36 kernels both accepted a separate export of the comparison and the three applications **with the external signatures bound as variables**. These checks do not include the gln proofs of the variables. The complete combined solution still needs kernel replay.

## How the comparison works

1. [KahlerGenus.lean](KahlerGenus.lean) works over the original constant field. Fix a separating function x. At every horizontal valuation choose a uniformizer t. The map given by t has ramification index one there and is tame in characteristic zero. Thus dt has order zero. The chain rule identifies the coefficient of the canonical divisor of dx with the order of dx/dt. For z in the associated Riemann–Roch space, z times dx/dt belongs to the valuation ring. Hence z dx is regular in the sense of gln. Multiplication by dx is injective, so the rank of gln's regular differentials is at least AnabLab's genus. This proves exactly the inequality needed to transfer the lower bound of two.
2. [FixedValuationBridge.lean](FixedValuationBridge.lean) identifies the two fixed fields using horizontal inertia. It transports the section to the automorphism group of the unramified extension, including the action on the embedded constants. The unique invariant valuation restricts to a rational place. Uniqueness is compared after restriction. Only the first five theorems are needed here.
3. [GlnDirect.lean](GlnDirect.lean) combines these results with the supplied fixed-place theorem. No external genus comparison or Riemann–Roch dimension formula is needed by this implication.
4. [GlnToSection.lean](GlnToSection.lean) follows the intermediate argument in [OpenCurves/Main.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/SectionConjecture/OpenCurves/Main.lean#L7-L12). It invokes the proof of [fieldForm_of_ae](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/SectionConjecture/AlmostAllPlaces/Main.lean#L41-L52) with the six results used in gln. This step still needs gln's proof of Riemann–Roch internally. It uses the almost-everywhere local result, which is sufficient for that global argument.

## Why the solution uses a separate module

The projects share a compiler and a Mathlib revision. Their full import trees contain unrelated declarations with identical names. For example, [Stacks](https://github.com/AxiomMath/Stacks/blob/012108f61d7f92a6ffc35ec3f263b6da5d438125/StacksFrontier/RingTheory/Depth/Defs/Defs.lean#L53) takes an ideal in `Module.depth`, while [gln](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AlgebraicGeometry/CurvesAndAbelianSchemes/Definitions/CommutativeAlgebra/PatchingSystem.lean#L34) uses the maximal ideal. [TauCeti](https://github.com/TauCetiProject/TauCeti/blob/3bed7e37f3c504a99e8c07e9f309540812a7aa90/TauCeti/RingTheory/Valuation/Discrete/Order.lean#L32) and [gln](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ForMathlib/Valuation/Discrete/Basic.lean#L9) both introduce `Valuation.ord`. A direct union of the imports in the first adapter would have failed.

The revised adapter has two inputs, `GlnTransport` and the actual gln solution. [emit_transport.py](emit_transport.py) takes the five required comparison lemmas from the original bridge and compiles them with the genus proof, the final implications and the unchanged gln statement imports. [PackComparison.lean](PackComparison.lean) follows the proof dependencies of the two implications. It retains the shared modules and the original `SectionConjecture` and `GlnComparison` names. It qualifies the remaining dependencies under `AnabProof`, including references in projections, constructors and recursors. No tactic extensions, global instance tables from AnabLab, or unused modules need to be combined with gln.

The program rejects new axioms, partial and unsafe dependencies. It reverses the name changes and compares the types and bodies to the originals. Lean's [kernel replay](https://github.com/leanprover/lean4/blob/5045d0056413266e57c625dcd7c365b10e377c52/src/Lean/Replay.lean) checks the transferred declarations. Both resulting theorem types must agree with their original types before the program writes `GlnTransport.olean`. The script invokes `leanchecker -v GlnTransport` to replay the saved declarations from the module's imports. [PackedCheck.lean](PackedCheck.lean) reimports that file, restates both implications and prints their axiom dependencies. The resulting module contains no proof of either external premise.

## Reproduction

Use the AnabLab checkout with its compiled dependencies and run from its root. Let `D` be the directory containing this document and `GLN` a checkout at `9924a353b78b2920c20fdf585ae0e302d6206451`. The comparison used [AnabLab 458484985](https://github.com/AnabLab/section-conjecture/tree/458484985c9839bf041e96a861ca4a77d08579be). Both projects pin Lean 4.34.1 and Mathlib revision `d13f23b723b8a846827a245b89c10fc7d3f11612`.

```sh
sh "$D/test_collision.sh"
python3 "$D/verify_direct.py" interface "$GLN"
python3 "$D/verify_direct.py" isolate "$GLN"
```

* The smoke test uses two small modules that deliberately introduce incompatible constants. The theorem imported after replay has no axioms.
* The interface check is the fastest mathematical test. It does not require a compiled gln library.
* The isolation check compiles the original gln statement modules from hash-checked sources. It builds the comparison, replays its proof dependencies and checks the resulting applications. It also imports the actual patching module and introduces the original definition of `Valuation.ord` from the pinned file with the shared Mathlib imports. The check then repeats both applications and axiom queries. No gln solution is used.

For the combined run, use a compatible, complete build of gln at the pinned revision. It must include `AnabelianGeometry.SectionConjecture.Statement.Main` in the standard output directory. The [source import count](ImportSummary.json) is 114,523 project modules, including 114,015 under the local-to-global dependency. Use freshly built or independently trusted compiled files. Check that the working trees and dependency versions match before running.

```sh
python3 "$D/verify_direct.py" solution "$GLN"
```

This last command checks the revision and presence of the compiled solution, uses the statement modules from that build, repeats the isolation check, then checks [GlnToSection.lean](GlnToSection.lean) with the proof. Each mode requires successful Lean exits, rejects missing or duplicate target reports and rejects additional axioms. The scripts use one Lean thread, build in a temporary directory and do not install a dependency in either repository. The solution check still needs to run successfully before the final theorem can be described as verified.

The comparison is separate from the frozen manuscript development. Incorporation in AnabLab depends on [the maintainers' decision on reuse](https://github.com/AnabLab/section-conjecture/issues/5862).
