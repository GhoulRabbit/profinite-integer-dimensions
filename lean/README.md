# Dimension calculations and selection

[SpecMain.lean](SpecMain.lean) imports the full development, in the namespace DensitySpectrum.

- [SpecPrime.lean](SpecPrime.lean) proves uniform_error and prime_rank_formula. PrimeScales supplies the first-order prime asymptotics, positivity, eventual range coverage and the weight ceiling. ImageScales supplies the rank and higher-layer bounds for one subgroup.
- [SpecGrid.lean](SpecGrid.lean) and [SpecDepth.lean](SpecDepth.lean) describe the three coordinate families as arrays with the unused middle entries set to zero. They check the shifts, inactive coordinates and tails. [SpecSelect.lean](SpecSelect.lean), [SpecPulse.lean](SpecPulse.lean), [SpecProduce.lean](SpecProduce.lean) and [SpecOrigin.lean](SpecOrigin.lean) prove the extraction at index i, its propagation, support control for words in the operators and the exact ambient degree. [SpecOverlap.lean](SpecOverlap.lean) proves the overlap identity on a cyclic permutation of any length greater than 18 for group-valued entries.
- [SpecStretch.lean](SpecStretch.lean), [SpecTransfer.lean](SpecTransfer.lean) and their dependencies construct the endpoints, floor increments on even positions and repeated prefix sums. [SpecRemainder.lean](SpecRemainder.lean) supplies the index comparison. The theorem realization in SpecMain works for every sequence in the closed unit interval and every number d of additional prefix sums. For the paper take d = 4 and M = n + 2. The logarithmic sizes divided by the fixed permutation order must satisfy IndexBounds, which bounds errors in both sizes by a constant times vol d M.

The arguments relating these quantities to subgroups and geometric dimensions, the computation of the finite quotients, the prime number theorem and the classification of rational cuts are in the paper or its references. The formal development uses real sequences and does not include a Turing-machine coding.

## Lean 4.37.1

25 source files compiled with 0 warnings. The [record](verification-4.37.1.json) gives the source hashes, build order, warning counts and dependency revisions. The [toolchain](lean-toolchain) and [Lake configuration](lakefile.toml) fix Lean and [mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf).

The following 5 declarations now depend on `Classical.choice`.

* `DensitySpectrum.isolated`
* `DensitySpectrum.raises`
* `DensitySpectrum.reach_deep`
* `DensitySpectrum.shift_regular`
* `DensitySpectrum.wall_inc`

100 previously checked axiom sets are unchanged.

The direct build used the default warning policy. The logs were checked separately for warnings. The earlier scripts and verification records refer to Lean 4.19.0. The current run used direct compilation and separate axiom checks.

From this directory, with Elan, Git and Python 3.11 or later installed, run

```sh
lake update
lake exe cache get
python verify-4.37.1.py
```

The [rebuild script](verify-4.37.1.py) checks the pinned revisions and source hashes, compiles the files in a fresh directory and compares the axiom reports by name. Use `python verify-4.37.1.py --inputs-only` for a source and configuration check without compilation. For the original commands and evidence, check out the [Lean 4.19.0 snapshot](https://github.com/GhoulRabbit/profinite-integer-dimensions/tree/95aa80dc0a2572e481da0bb87326840ce18771ce).
