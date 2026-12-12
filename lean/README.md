# Dimension calculations and selection

[SpecMain.lean](SpecMain.lean) imports the full development, in the namespace DensitySpectrum.

- [SpecPrime.lean](SpecPrime.lean) proves uniform_error and prime_rank_formula. PrimeScales supplies the first-order prime asymptotics, positivity, eventual range coverage and the weight ceiling. ImageScales supplies the rank and higher-layer bounds for one subgroup.
- [SpecGrid.lean](SpecGrid.lean) and [SpecDepth.lean](SpecDepth.lean) describe the three coordinate families as arrays with the unused middle entries set to zero. They check the shifts, inactive coordinates and tails. [SpecSelect.lean](SpecSelect.lean), [SpecPulse.lean](SpecPulse.lean), [SpecProduce.lean](SpecProduce.lean) and [SpecOrigin.lean](SpecOrigin.lean) prove the extraction at index i, its propagation, support control for words in the operators and the exact ambient degree. [SpecOverlap.lean](SpecOverlap.lean) proves the overlap identity on a cyclic permutation of any length greater than 18 for group-valued entries.
- [SpecStretch.lean](SpecStretch.lean), [SpecTransfer.lean](SpecTransfer.lean) and their dependencies construct the endpoints, floor increments on even positions and repeated prefix sums. [SpecRemainder.lean](SpecRemainder.lean) supplies the index comparison. The theorem realization in SpecMain works for every sequence in the closed unit interval and every number d of additional prefix sums. For the paper take d = 4 and M = n + 2. The logarithmic sizes divided by the fixed permutation order must satisfy IndexBounds, which bounds errors in both sizes by a constant times vol d M.

The arguments relating these quantities to subgroups and geometric dimensions, the computation of the finite quotients, the prime number theorem and the classification of rational cuts are in the paper or its references. The formal development uses real sequences and does not include a Turing-machine coding.

## Reproduction

The toolchain is Lean 4.19.0. The Lake configuration pins mathlib to the commit for v4.19.0. From this directory, with Lean installed through elan and Python 3.10 or later, run

```sh
lake update
lake exe cache get
lake build
lake env python verify.py
```

The final command rebuilds every local module in a fresh object directory with warnings as errors, records SHA-256 hashes and checks the axioms reported for 105 declarations. The [record](verification.txt) allows only propositional extensionality, classical choice and quotient soundness. Neither a prebuilt project object nor an additional mathematical axiom is needed.

