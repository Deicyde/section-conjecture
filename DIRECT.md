# Comparing the number-field section conjectures

The target is `SectionConjecture.SectionConjectureFor K F` for an AnabLab curve function field over a number field with divisor genus at least two. [GlnToSection.lean](GlnToSection.lean) gives the proposed specialization without an `OpenAIInputs` argument. It leaves the frozen manuscript development untouched.

## Status

**Lean checked the direct implication. The combined solution is unverified.** The interface check and the solution check answer different questions. An axiom report for an implication does not certify its premise.

* The interface test reads the exact [function-field definitions](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/SectionConjecture/Statement/FunctionFields.lean) and [local definitions](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/PadicSection/Statement.lean). The generator checks both source hashes. The global implication takes `FieldForm` as its only external theorem. The local implication takes `GoodReductionForm` and retains the restrictions to good reduction and primes at least five.
* The ten axiom queries in [the interface check log](DirectAxioms.txt) were run with the AnabLab imports and pinned statement fragments. Each reported only `propext`, `Classical.choice` and `Quot.sound`.
* The solution check imports the actual [solution module](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/SectionConjecture/Statement/Main.lean). It requires the compiled gln solution. A source checkout or the challenge file cannot substitute for that build. The last three axiom reports cover the restricted local result, the global field statement and the AnabLab conclusion.

## How the comparison works

1. [KahlerGenus.lean](KahlerGenus.lean) works over the original constant field. Fix a separating function x. At every horizontal valuation choose a uniformizer t. The map given by t has ramification index one there and is tame in characteristic zero. Thus dt has order zero. The chain rule identifies the coefficient of the canonical divisor of dx with the order of dx/dt. For z in the associated Riemann–Roch space, z times dx/dt belongs to the valuation ring. Hence z dx is regular in the sense of gln. Multiplication by dx is injective, so the rank of gln's regular differentials is at least AnabLab's genus. This proves exactly the inequality needed to transfer the lower bound of two.
2. [FixedValuationBridge.lean](FixedValuationBridge.lean) identifies the two fixed fields using horizontal inertia. It transports the section to the automorphism group of the unramified extension, including the action on the embedded constants. The unique invariant valuation restricts to a rational place. Uniqueness is compared after restriction. Only the first five theorems are needed here.
3. [GlnDirect.lean](GlnDirect.lean) combines these results with the supplied fixed-place theorem. No external genus comparison or Riemann–Roch dimension formula is needed by this implication.
4. [GlnToSection.lean](GlnToSection.lean) follows the intermediate argument in [OpenCurves/Main.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/SectionConjecture/OpenCurves/Main.lean#L7-L12). It invokes the proof of [fieldForm_of_ae](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/SectionConjecture/AlmostAllPlaces/Main.lean#L41-L52) with the six results used in gln. This step still needs gln's proof of Riemann–Roch internally. It uses the almost-everywhere local result, which is sufficient for that global argument.

## Reproduction

Run from the AnabLab checkout with its compiled dependencies. Let `D` be the directory containing this document and `GLN` the gln checkout at `9924a353b78b2920c20fdf585ae0e302d6206451`. The comparison used [AnabLab 458484985](https://github.com/AnabLab/section-conjecture/tree/458484985c9839bf041e96a861ca4a77d08579be). The two projects use Lean 4.34.1 and Mathlib revision `d13f23b723b8a846827a245b89c10fc7d3f11612`.

```sh
python3 "$D/verify_direct.py" interface "$GLN"
```

For the combined test use a compatible, complete build of gln at that revision, with `AnabelianGeometry.SectionConjecture.Statement.Main` available in its standard output directory. Only do this in an environment prepared to load both libraries. The script checks the checkout revision and the presence of the solution module. Use freshly built or independently trusted compiled files.

```sh
python3 "$D/verify_direct.py" solution "$GLN"
```

The script runs Lean with one thread, requires a successful exit and rejects missing or duplicate target reports and additional axioms. To inspect the exact source before compiling, run `python3 "$D/emit_direct.py" solution`. The interface and solution checks do not modify either project.

This separate comparison does not fill the manuscript's open goals. Any use in the upstream project is subject to [the maintainers' decision on reuse](https://github.com/AnabLab/section-conjecture/issues/5862).
