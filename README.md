# Two Extra Generators Let Zonotopes Beat Stationary-Segment Projections in Normalized Covariance Determinant Linearly with Dimension

Dave Goel

Copyright (C) Dave Goel 2026–now. New Lean code and documentation licensed under CC-BY-NC-SA-4.0. See the [third-party notices](lean/NOTICE).

An origin-symmetric convex body can have a larger normalized covariance determinant than its projection along a stationary segment. The supremum of the ratio grows linearly with dimension. In all sufficiently large dimensions n, examples with n+2 generators achieve this order. In dimension n ≥ 3, a spanning list of at most n+1 generators precludes strict reversal at a stationary length of one of them.

The [Lean proofs](lean/README.md) accompany [version 1 of the paper](https://doi.org/10.5281/zenodo.25690862). Both main theorems take [Goel’s quadratic variance inequality](https://doi.org/10.5281/zenodo.25677927) as an explicit hypothesis. Theorem 1.2 also assumes [Goel’s projection volume bound](https://doi.org/10.5281/zenodo.25681778). These two cited results are not proved here.

Lean 4 and nanoda checked the proofs. The command `lake comparator` matched the six proved theorems with their stated Lean declarations in `RegistryChallenge.lean`.

## What is in this repository

The [Lean folder](lean/README.md) contains the proofs, their six specifications and the verification script.

Lean 4 source: https://github.com/david44hello/paper_stationary_segment_projection/tree/main/lean
