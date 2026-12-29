<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved, given the cited theorems listed below. Five of the six statements use published inputs. Proposition 6.1 requires neither input. There are no custom Lean axioms.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The six proofs check inside Lean's kernel. | passed |
| nanoda | An independent proof checker accepts the exported solution. | passed |
| Comparator | The six proved theorems match their stated Lean declarations in `RegistryChallenge.lean`. | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_stationary_segment_projection/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

Lean 4 source: https://github.com/david44hello/paper_stationary_segment_projection/tree/main/lean

# Stationary segments and projection

[Paper, version 1](https://doi.org/10.5281/zenodo.25690862) · [Lean source](https://github.com/david44hello/paper_stationary_segment_projection/tree/main/lean) · [Proof guide](WHAT_TO_READ.md) · [Claim map](CLAIM_MAP.tsv)

Isotropic means that the uniform covariance matrix is the identity. For an origin-symmetric convex body K of dimension n, let I(K) be 12ⁿ times the determinant of its uniform covariance, divided by its squared volume. Vary the length of one segment summand. At a stationary length the derivative of I(K) is zero. Let B be the orthogonal projection along the segment. A strict reversal means I(K) > I(B).

## Statements

| Result | What the proof establishes | Published inputs |
| --- | --- | --- |
| Theorem 1.1 | In dimension n ≥ 3, for nonprisms at stationarity with I(K) ≥ I(B), the infimum dₙ of the volume fraction left after deletion satisfies 2.064 < 2s₀/√0.596 ≤ liminf √n dₙ ≤ limsup √n dₙ < 4.38. The same upper bound holds for strict reversals at unique global length maxima, even requiring the body left after deletion to have interior. Here s₀ is the unique solution of 2s = −log(1−s) in (0,1). | Variance |
| Theorem 1.2 | At every stationary positive length in dimension n ≥ 2, I(K)/I(B) ≤ Cn for an absolute constant C. For all large n, examples with n+2 generators have unique global length maxima with I(K) tending to one and ratio asymptotic to n/exp(2). Five generators give a strict reversal at a unique global length maximum in dimension three, with less than 0.976 of the volume remaining. With at most n+1 generators in dimension n ≥ 3 there is no strict reversal at a stationary generator length. | Variance, projection |
| Proposition 2.1 | For a family of compact, full-dimensional, origin-symmetric convex bodies of dimension h ≥ 1 satisfying interpolation on an open interval, take a parameter in that interval with a second-order log-volume expansion and differentiable covariance. In the original coordinates, for every real symmetric test matrix M the sum in (2.1) is at most 5.49 tr((MC)²), with C the section covariance. A zero denominator forces a zero numerator. | Variance |
| Proposition 3.1 | For X uniform on an origin-symmetric convex body in dimension h with identity covariance, h − E[f(X)‖X‖²] is bounded by (√0.596 + o(1))√h uniformly over these bodies and nonnegative even concave f of mean one. | Variance |
| Proposition 5.1 | Both inequalities (5.1) hold for any isotropic origin-symmetric convex body of dimension n ≥ 2 and every unit direction, with the derivative of log I taken from the right. For V origin-symmetric in dimension n ≥ 2 at a stationary length b > 0, `Stationary.stationary_bound` gives the linear bound in any linear position. Comparator checks this consequence as the `LinearBound` conjunct of `Stationary.theorem_1_2`. The helper `Stationary.stationary_bound` has no separate entry in `comparator.json`. | Variance for (5.1), also projection for the consequence |
| Proposition 6.1 | For a list of at most n+1 generators spanning dimension n, varying a nonzero generator gives prisms for all positive lengths or a unique positive stationary length, a strict minimum below the quotient value. | None |

## Inputs and scope

(a) **Variance** is `Inputs.QuadraticVariance`, [Goel, Theorem 1.1, version 2](https://doi.org/10.5281/zenodo.25677927). For an even log-concave probability density of identity covariance with its upper semicontinuous representative and any real symmetric matrix M, the variance of XᵀMX is at most 5.49 tr(M²).

(b) **Projection** is `Inputs.ProjectionVolume`, [Goel, Theorem 5.1 and the uniform case of Theorem 4.1](https://doi.org/10.5281/zenodo.25681778). For an isotropic origin-symmetric body in dimension n ≥ 2 and an orthogonal projection in codimension one, the projected volume divided by the original volume is at most A√n with one absolute constant A.

These published estimates are explicit hypotheses. They are not proved here. The six specifications cover the numbered results. The separate repeated-block example with limiting fraction 325/331 and the almost-everywhere regularity discussion following Proposition 2.1 are outside the comparison. Sharp constants and convergence of √n dₙ remain open.

## Checking the proof

Use Lean 4.37.1 with the pinned Mathlib revision. From this directory run

```sh
lake exe cache get
./scripts/check.sh
```

The script builds the solution, prints and checks its axiom dependencies, then runs `lake comparator`. The [proof guide](WHAT_TO_READ.md) describes the additional checks. The six open proof slots in [RegistryChallenge.lean](RegistryChallenge.lean) mark the statements for comparison. The separate solution imports the complete proofs. The proofs use only the three standard Lean axioms.

Copyright (C) Dave Goel 2026–now. Licensed under CC-BY-NC-SA-4.0 for new work. See [NOTICE](NOTICE) for the adapted third-party sources.
