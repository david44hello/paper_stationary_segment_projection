# Reading the proof of the stationary projection estimates

Start with the [six specifications](RegistryChallenge.lean). The proofs of [Theorem 1.1](Stationary/Main.lean) and [Theorem 1.2](Stationary/Reversal.lean) assemble independent parts of the argument. [Definitions](Stationary/Definitions.lean) uses the real coordinate space `Fin n → ℝ` with Lebesgue measure. For each origin-symmetric body the second-moment matrix is the covariance. In each dimension d use I(K) = 12ᵈ det(Cov U_K) / vol(K)². Isotropic means that the covariance matrix equals the identity.

## The dimension and the segment

The specifications in RegistryChallenge.lean give the full statements, including the inputs. Comments on supporting lemmas describe their role and may omit hypotheses. Read the Lean declaration below each comment for the precise conditions.

In `Family h` the ambient dimension is n = h+1. A family fixes a compact, convex, origin-symmetric set V, a nonzero direction w and a matrix P with h orthonormal rows annihilating w. Thus P gives coordinates on the perpendicular hyperplane. Uniform averages on B use its own volume. At a regular length, the functions `value`, `fraction` and `ratio` refer respectively to I(K), the fraction left by deletion, and I(K)/I(B). The fraction uses ambient volume even for a flat V. Compactness, convexity and origin symmetry of V are required fields of `Family`. The projection conditions alone do not define an admissible family.

A stationary length b is positive. The sum has interior and the derivative of I with respect to length exists and equals zero at b. A strict global maximum beats every other finite nonnegative length. In the examples it also beats the infinite-length limit I(B), proved in [Ray](Stationary/Ray.lean). The maximum varies only this segment. To count generators add one to the number generating V.

## The two inputs

[Published](Stationary/Inputs/Published.lean) names the two assumptions described in the [README](README.md). The density formulation of the variance bound is in [Segments.Inputs.Published](Segments/Inputs/Published.lean). [Raw](Stationary/Raw.lean) uses whitening to derive the unnormalized version for compactly supported, even, upper semicontinuous log-concave densities of positive mass. The projection estimate enters the last step of [Linear](Stationary/Linear.lean). The two hypotheses are uniform over dimensions.

## From sections to a deletion threshold

(a) [Drift](Stationary/Drift.lean) proves the section estimate after the perspective change. [Amplify](Stationary/Amplify.lean) integrates conditionally independent copies over a common parameter. Given the parameter, the variance of the sum of N copies of XᵀMX is N times the variance within that section. Applying the quadratic variance bound to this sum and dividing by N leaves the average within-section variance plus N times the variance of the section means, so the first term still contributes Var(XᵀMX) in the limiting section. [Marginal](Stationary/Marginal.lean) proves log-concavity by integrating the exponential over interval fibers. [VarianceLimit](Stationary/VarianceLimit.lean) and [Truncation](Stationary/Truncation.lean) pass to the Gaussian limit and treat zero curvature. [Optimize](Stationary/Optimize.lean) combines the perspectives.

For Proposition 2.1 the sections are compact origin-symmetric convex bodies of dimension h ≥ 1 with interior. They interpolate on an open parameter interval. At the specified parameter in this interval, log volume has a second-order expansion and covariance is differentiable. The real symmetric test matrix M in `Drift` acts in the initial coordinates. At covariance C the corresponding whitened test is C^(1/2) M C^(1/2). This congruence ranges over all symmetric tests because C is positive definite. Cyclicity of trace gives the two traces tr(MC) and tr((MC)²) and the derivative pairing tr(MC′). `Expansion` is the second-order Peano expansion, with no assumption of twice continuous differentiability.

(b) [Weighted](Stationary/Weighted.lean) treats every nonnegative even concave function with uniform mean one on an isotropic origin-symmetric convex body. [Cost](Stationary/Cost.lean) combines the two derivative bounds, including the singular variation and the endpoint case x = 1. [Tail](Stationary/Tail.lean) controls the cutoff and the tail. The statement uses any positive error tolerance and one dimension threshold for all qualifying bodies and functions.

(c) [Normalize](Stationary/Normalize.lean) reduces to vertical chords without requiring V to have interior. [Corner](Stationary/Corner.lean) and [Realize](Stationary/Realize.lean) construct the moment data for each feasible family. [Lower](Stationary/Lower.lean) proves the scalar contradiction, uniqueness of the root in (0,1) and the strict decimal bound. The lower-bound argument uses the published variance estimate directly in the reverse trace test as well as through the weighted estimate. [Threshold](Stationary/Threshold.lean) compares the ordinary infimum and its restriction to strict examples. Inserting one implements the empty-class convention. The upper construction supplies the eventual bound for the real liminf and limsup. The proof gets this bound directly from the interval containing the maximizing parameter. It does not require convergence of the maximizing parameters.

(d) [Facet](Stationary/Facet.lean) derives the probability law on the projected cube. [CubeCLTConditional](Stationary/CubeCLTConditional.lean) and [CubeEval](Stationary/CubeEval.lean) give the conditional limits. [Perturb](Stationary/Perturb.lean) derives the exact ratio. [Coefficients](Stationary/Coefficients.lean) proves coefficient convergence, and [CubeLaw](Stationary/CubeLaw.lean) proves the numerical enclosures. [Peak](Stationary/Peak.lean) and [PeakLimit](Stationary/PeakLimit.lean) factor the derivative into a positive power and a cubic. For all sufficiently large dimensions, the cubic has two sign changes on the admissible interval. Its factorization and the value at two give a unique interior global maximum. [`strict_examples`](Stationary/Example.lean) constructs the examples. [`strict_threshold_examples`](Stationary/Main.lean) supplies the numerical bounds. The comparison statement records the resulting infimum bound without fixing a particular maximizing sequence.

## The ratio and the number of generators

(a) [Endpoint](Stationary/Endpoint.lean) proves the two-sided estimate using the right derivative and [Loss](Stationary/Loss.lean) supplies spectral bounds. [Linear](Stationary/Linear.lean) sets the derivative to zero after normalization and applies the uniform projection estimate.

(b) [OneBridge](Stationary/OneBridge.lean) separates the prism case from an invertible cube image. [OneCube](Stationary/OneCube.lean) computes the determinant from the tiles, including directions with zero coordinates. [One](Stationary/One.lean) proves the symmetric polynomial identity and uniqueness of the stationary minimum.

(c) [ProductsBody](Stationary/ProductsBody.lean) realizes the planar block times m intervals with ε = 1/(m+1) for sufficiently large m. [Products](Stationary/Products.lean) proves the asymptotic ratio and unique maximum. [FiveBodyTiling](Stationary/FiveBodyTiling.lean) splits the three-dimensional integral into nine pieces. [FiveBodyMoment](Stationary/FiveBodyMoment.lean) evaluates their contributions. [FiveBody](Stationary/FiveBody.lean) uses the resulting volume and covariance formulas. [Five](Stationary/Five.lean) checks the exact polynomial, strict maximum and fraction below 0.976.

## Verification

The six theorems in the separate statement file end in open proof slots by design. The solution supplies actual proofs and uses only the three standard kernel axioms. The script checks the names in the axiom reports against the six targets in `comparator.json`. Lake Comparator checks their types and the definitions behind them against the statement file. It cannot establish correspondence with the prose of the paper.

The standard command in the README uses Lean 4.37.1. An additional run checked the same proof export with Lean's default and paranoid kernel modes, lean4lean, con-leche, con-ron and nanoda. The bundled nanoda 0.4.31 and standalone nanoda 0.4.32 runs use two versions of the same checker. For those extra checks the configuration added the following `external_kernels` object to `comparator.json`, with the corresponding binaries on the search path. Here `nanoda0432` denotes the standalone executable.

```json
{
  "leanchecker-paranoid": ["leanchecker-paranoid", "--from-export"],
  "lean4lean": ["lean4lean", "--import"],
  "con-leche": ["con-leche", "--jobs=4"],
  "con-ron": ["con-ron", "--jobs=4"],
  "nanoda": ["nanoda_bin"],
  "nanoda0432": ["nanoda0432"]
}
```

[Segments](Segments) contains supporting results on convex bodies and chord integrals adapted from the companion work on stationary segments. See [NOTICE](NOTICE) for attribution and licenses. The [claim map](CLAIM_MAP.tsv) connects the six compared statements with their printed counterparts.
