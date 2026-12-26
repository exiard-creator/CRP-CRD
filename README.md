# CRP-CRD Lean

A Lean 4 project formalizing selected mathematical statements from the
Complementary Relational Principle (CRP) and Complementary Relational
Dynamics (CRD) papers. The formalizations are deliberately scoped to
the hypotheses and mathematical structures actually encoded in Lean.

## Source papers

1. **Yoshida, “Complementary Relational Dynamics and Three-Dimensional Closure: From the CRP to Pair Exchange, Phase Flux, and Same-Type Hodge Return” (September 4, 2026).**  
   DOI: [10.5281/zenodo.22313447](https://doi.org/10.5281/zenodo.22313447)

2. **Yoshida, “Omnidirectional Complementary Relational Dynamics: Sphere-Indexed Kernels, Gauge Transport, Memory, and Two-Turn Return” (September 21, 2026).**  
   DOI: [10.5281/zenodo.23114723](https://doi.org/10.5281/zenodo.23114723)

## Archived LaTeX source files

The repository contains readable UTF-8 LaTeX sources under `paper/`:

- `paper/crp_crd_three_dimensional_closure.tex` — 189,717 bytes, 4,871 lines. The title, author, cover date (September 4, 2026), and DOI (10.5281/zenodo.22313447) match the Library PDF `crp_crd_three_dimensional_closure(1).pdf` (64 pages). Its two-part, 26-section contents structure agrees with the PDF contents pages. The theorem-family structure and inspected theorem/equation passages are consistent with the PDF.
- `paper/crp_crd_omnidirectional_relational_dynamics.tex` — 84,462 bytes, 2,251 lines. The title, author, and DOI (10.5281/zenodo.23114723) match the Library PDF `crp_crd_omnidirectional_relational_dynamics.pdf` (31 pages), and the 16-section contents structure agrees. **Date discrepancy:** this TeX source declares October 3, 2026, while the Library PDF cover says September 21, 2026. Exact edition identity is unresolved; the paper text has not been changed to conceal or resolve this difference.

Neither PDF cover nor TeX source declares a numbered version; the DOI and cover dates are the available identifiers. Both sources are readable as text from GitHub. Both conditionally input `phase_papers/common_phase_preamble.tex`, which is absent from this repository tree. Thus text readability is confirmed, but standalone XeLaTeX compilation from this repository alone is not. This check does not certify byte-for-byte source/PDF identity or independently validate every mathematical claim.

## Latest Muse build follow-up (2026-12-26)

Muse reported five known Lean errors at base commit `914c00f`, with no
new or regressed errors. This update restructures the finite complex
orthogonality and Pauli-product proofs without changing definitions,
theorem statements, or assumptions. The repaired changes are **UNVERIFIED**
until Muse performs the next build. No local build or GitHub Actions run
was performed.

The Pythagoras result remains a finite-coordinate theorem under explicit
pairwise orthogonality; it does not formalize the projector-range
equivalence in Proposition 16.3. The Pauli calculation remains a
finite two-component spinor identity used in the algebra behind
Proposition 16.4, not the paper's full general classification theorem.

## Current build status (2026-12-25)

The user has confirmed that the full local Lean 4.19.0 / Mathlib 4.19.0
build passed at the base revision before this update. The additions in
this update are **UNVERIFIED** pending the next user-run full build.
No build or GitHub Actions were run.

### Positive-dimension premise removal (2026-12-25)

The user confirmed the preceding repository build passed. This change
removes the independent positive-dimension premise from the public
finite affine-effect theorem (Theorem 8.17) and the finite
density-domain POVM constructor (Corollary 8.18). The supporting lemma
`FiniteGeneralDensityState.card_pos` proves that any actual
trace-one density state forces the finite index type to be nonempty:
if its cardinality were zero, the trace would be the empty sum zero,
contradicting trace one. When the index type is empty, the density-state
domain is empty, the matrix and vector spaces are singletons, the
complexified readout is the zero functional, and the effect/POVM
statements are discharged in that zero-dimensional branch.

The internal positive-dimensional affine-extension helpers retain an
explicit `hn` because their construction uses the maximally mixed
reference state `I / dim H`. The public theorems do not require this
as an independent hypothesis: any density state in a goal supplies it
via `FiniteGeneralDensityState.card_pos`, while zero dimension is
handled separately. No premise is added to `FiniteDensityDomainAffineReadout`,
and no theorem conclusion is weakened. This is a finite-dimensional
completion only, not an infinite-dimensional or continuity theorem.
The original paper's §8.4, Theorem 8.17 and Corollary 8.18 (PDF p.17)
are the source correspondence. This change is **UNVERIFIED** pending
the user's next local Lean 4.19.0 / Mathlib 4.19.0 build. No build or
GitHub Actions were run.

### Current Section 8.4 formalization status

- **Theorem 8.17 (finite-dimensional, including dimension zero):** `FiniteDensityDomainAffineReadout` supplies only a real-valued function on finite density states, the binary affine law (53), and the probability bounds. The chain through `FiniteHermitianRealLinearReadout`, `FiniteHermitianReadoutComplexification`, `FiniteHermitianReadoutDensityAgreement`, and `FiniteDensityAffineReadoutEffect` constructs the real-linear Hermitian extension and complex-linear extension, proves star compatibility and pure-vector bounds, and reconstructs an effect (E) with (0\le E\le I), the trace representation on every density state, and uniqueness. This closes the finite-dimensional affine-density-to-effect route; it is not an infinite-dimensional or continuity theorem.
- **Corollary 8.18:** `FiniteDensityAffineReadoutPOVM.lean` derives the finite POVM effect family from a finite family of density-domain affine readouts normalized on every density state. The effects sum to the identity. This is the finite-outcome, finite-matrix version.
- **Theorem 8.19:** `FiniteGeneralNaimarkIsometry.lean` bundles the square-root Kraus amplitude as a complex-linear isometry, constructs a fixed input-sector embedding and its restricted local isometry, extends it to a unitary equivalence on the finite enlarged coordinate space, and proves agreement on the embedded input and the per-outcome effect compression (K_k^\dagger K_k=E_k). The outcome-sector probability identity is also present. The implementation is a finite coordinate/direct-sum realization; it does not claim an infinite-dimensional dilation.
- **Proposition 8.20:** `FiniteGeneralKrausInstrument.lean` treats arbitrary finite outcome and Kraus indices. It proves the effects sum to identity, selective and nonselective positivity, trace/probability identification, conditional density normalization for positive probability, trace preservation of the nonselective operation, and trace-nonincreasing outcome maps. Positivity is checked after every finite-dimensional ancilla amplification. `FiniteGeneralNaimarkIsometry.lean` also constructs the corresponding outcome × Kraus × system isometry, fixed-sector embedding, finite unitary extension, coordinate agreement, and the summed branch-effect/readout compression. The finite-dimensional algebraic content is represented; no infinite-dimensional trace-class claim is made.

**Dimension-zero completion (Theorem 8.17 / Corollary 8.18):** the public affine-effect theorem and density-domain POVM constructor no longer take an independent positive-dimension premise. `FiniteGeneralDensityState.card_pos` proves that an actual trace-one density state forces `0 < Fintype.card ι`; in dimension zero, `Fintype.card_eq_zero_iff` gives `IsEmpty ι`, so the density-state domain is empty and every matrix/vector space indexed by ι is a singleton. The complexified readout is then the unique zero functional, the effect is the unique zero-dimensional matrix, and the POVM normalization is the equality of the empty-index identity with zero. The positive-dimensional affine-extension helpers still take `hn` internally because they use the maximally mixed reference state I/dim H; public theorems derive `hn` from an actual density state or dispatch the zero-dimensional case. Thus `hn` is no longer an independent assumption of the paper-facing claims, and it is not inserted into the readout definition.

### Current finite spectrum-broadcast construction status

In `FinitePointerSpectrumBroadcast.lean`, the trace-one identity for
`finiteSpectrumBroadcastGlobalMatrix` is now proved directly from
the local trace-one fields and normalized branch weights. The proof
uses the finite product-of-sums identity to factor the sum over all
fragment-coordinate assignments. The redundant `trace_one` field
has been removed from `FiniteSpectrumBroadcastGlobalDensity`; the
density-state constructor obtains trace-one from the theorem rather
than accepting it as an input.

Global positivity is now derived rather than supplied as a
structure field. For each fragment and branch, the local density
matrix is embedded into the corresponding pointer block by a
congruence; summing these block-supported lifts preserves positivity.
The finite entrywise (Hadamard) product of these positive matrices is
proved positive by an explicit Gram-factor argument, using only
Mathlib declarations available in Lean 4.19.0. The pointer-weight
matrix is the pullback of a nonnegative diagonal matrix and is
positive as well. Their Hadamard product is exactly
`finiteSpectrumBroadcastGlobalMatrix`. Consequently
`FiniteSpectrumBroadcastGlobalDensity` now stores only the local
data, and `finiteSpectrumBroadcastGlobalDensityState` derives both
global positivity and trace-one. This is a finite matrix construction;
the proof does not assume global positivity or hide it in the data.

The unused `support_complete` requirement was also removed from
`FiniteSpectrumBroadcastDensityData`. Definition 8.27 requires
orthogonal supports for distinct records, not that the support
projectors exhaust the entire fragment space. The unused complement
may be treated as a residual measurement outcome. The supplied
projectors remain witnesses for orthogonality and for support of the
local density records; they are not claimed to be constructed
automatically from the density matrices.

This is a finite-matrix version associated with Definition 8.27 and
Theorem 8.28, with Proposition 8.29 providing the separate pure
branching derivation. It is not an infinite-dimensional or general
continuous spectrum-broadcast theorem. The code changes are
unverified pending the user's next Lean 4.19.0 / Mathlib 4.19.0 build.

The older Section 8 batch notes below are retained as development
history; this section is the authoritative current status.

## Formalization implemented so far
- `CRPCRD/FiniteOverlapGluing.lean` — finite-index counterpart of Proposition 4.4. A normalized unitary transition cocycle with exact triple-overlap composition is reconstructed from reference-relative frame factors, and the resulting finite transition system is explicitly trivialized; diagonal transitions are identities and reversed transitions are mutual inverses. This is an algebraic finite-patch result, not a construction of a continuous line bundle or a topological gluing theorem.
- `CRPCRD/FiniteSingletProbabilities.lean` — Finite binary singlet Born-readout model. It proves nonnegative joint probabilities for unit directions, exactly uniform 1/2 marginals independent of the remote setting, and recovery of the two-qubit singlet correlation from the four outcomes.
- `CRPCRD/SingletCorrelation.lean` — Explicit finite two-qubit Pauli action for arbitrary real measurement directions. It proves a Pauli observable squares to |a|² times the identity (hence is an involution for unit directions), the computational singlet has squared norm 2, and its normalized tensor-factor expectation is exactly −a·b.
- `CRPCRD/SingletUniqueness.lean` — Computational-basis finite two-qubit result for Proposition 16.5. It proves that the common kernel of all three total Pauli-spin generators (x, y, and z) is exactly the one-dimensional singlet line, and that every real linear combination of the three generators annihilates that line. This is the infinitesimal simultaneous-rotation statement; the full exponentiated SU(2) action is not formalized.
- `CRPCRD/FiniteBranchWeight.lean` — Finite-coordinate formalization of Proposition 8.13: every quadratic form on the real pair plane invariant under all normalized planar rotations and normalized at (1,0) is the Euclidean squared norm. It also proves nonnegativity, orthogonal additivity, scalar homogeneity, the parallelogram identity, recovery of the pair inner product by polarization, symmetry, additivity and real scalar linearity in both inner-product arguments, and the squared Cauchy–Schwarz inequality. Lagrange's identity identifies the exact remainder as the squared coordinate determinant, so equality holds exactly when that determinant vanishes. This uses only the quarter-turn member of the rotation family and does not prove the full continuous Hilbert-space functional-equation theorem 8.14.
- `CRPCRD/FiniteCHSHOperator.lean` — Noncommutative proof of the CHSH square identity and its commuting-party reductions. The theorem `finiteCHSHOperator_norm_le_two_sqrt_two` proves the 2√2 operator-norm bound in any unital complex C⋆-algebra for four self-adjoint involutions whose cross-party actions commute. It derives norm one from the binary-observable hypotheses and does not restrict dimension, basis, or observables to Pauli matrices. The theorem is in the commuting-representation form; it does not itself construct the tensor-product algebra.
- `CRPCRD/BellCHSH.lean` — It proves the exact CHSH value ±2 for four predetermined binary outcomes and the classical bound |S| ≤ 2 for any finite probability mixture of such local assignments. Using the explicit two-qubit Pauli expectation derived in SingletCorrelation.lean, it proves the sharp 2√2 CHSH bound for unit measurement directions. The bound is attained by an explicit coplanar 45-degree setting, which strictly exceeds the classical local bound 2. The general CHSH operator identity is formalized in FiniteCHSHOperator.lean; its general operator-norm derivation of the 2√2 bound remains open.
- `CRPCRD/FiniteDiagonalPOVM.lean` — Two-level diagonal effects and finite diagonal POVMs, including probability bounds, uniqueness within the diagonal class, normalized outcome sums, and a finite square-root Naimark lift. It also proves coarse-grained event linearity, additivity for disjoint outcome classes, complementary-event normalization, and nonselective reconstruction: when every outcome has positive probability, the probability-weighted conditional populations sum to the input populations. General non-diagonal effects remain outside this specialization.
- `CRPCRD/FiniteSpectralSectors.lean` — Finite coordinate analogue of Theorem 9.4 and Corollary 9.5. It proves nonnegativity, strict monotonicity, injectivity, and that only degree zero has zero scalar eigenvalue for ℓ(ℓ+1), then proves that diagonal-operator eigenvectors are supported only on the matching spectral level set and that a coupling matrix with no cross-sector entries preserves each spectral sector. The continuum spherical-harmonic eigenfunctions and full spectrum are not formalized.
- `CRPCRD/TypedGlobalUpdate.lean` — Type-level encoding of the promoted global update composition from Proposition 12.2 and Corollary 15.1. It makes the observation, promotion, re-insertion, and evolution maps explicit and proves the resulting update has the state space as its codomain. It does not establish existence of physical maps or global well-posedness.
- `CRPCRD/FiniteVectorCalculus.lean` — Discrete analogue of the current-curl identity in Theorem 24.1. For three pairwise-commuting linear operators representing abstract discrete differences, it proves both that the curl of a gradient vanishes and that the divergence of a curl is identically zero. The continuum differential operators and physical current construction are not formalized.
- `CRPCRD/FiniteWinding.lean` — Finite phase-increment analogue of Theorem 24.1. It proves that consecutive increments telescope to the endpoint difference and that an endpoint-preserving perturbation preserves the associated integer winding label. It does not define the topological degree of a continuous circle-valued field.
- `CRPCRD/FiniteShearCreationExample.lean` — Pointwise coordinate calculation for Proposition 22.11: the transverse Gaussian-density and potential gradients produce the nonzero shear-generation component λ/(ℏe). The PDE evolution and derivation of the time-derivative formula are not formalized.
- `CRPCRD/FiniteTwoPathInterference.lean` — Finite complex-amplitude formalization of Propositions 15.1 and 15.3 in the three-dimensional-closure paper. It proves that a positive-amplitude pair `(A,−A)` is nonzero despite having zero coherent readout, and that applying any nontrivial unit-modulus phase factor to the second path produces a nonzero readout while the zero state remains zero. The exact shifted amplitude `A(1−u)`, the general two-path interference cross-term expansion, and the unit-phase intensity formula `2A²(1−Re(u))` are proved. It also formalizes composition of controlled phase shifts and invariance of the coherent intensity under a common unit-modulus phase. The angular parametrization is also formalized: for `u=(cos δ,sin δ)`, the recovery intensity is exactly `4A² sin²(δ/2)`, matching equation (163), and the readout is nonzero exactly when `δ` is not an integer multiple of `2π`.
- `CRPCRD/FiniteStereoDisparity.lean` — Coordinate formalization of the rectified pinhole-stereo equations (155)–(157) and Proposition 14.1 of the three-dimensional-closure paper. It proves disparity `d=fB/Z`, reversal of its sign when the viewpoints are exchanged, invariance of its magnitude, double-exchange return, positivity under positive focal length/baseline/depth, and the inverse depth formula for nonzero disparity. At finite nonzero depth, it also proves zero disparity is equivalent to a degenerate zero focal-length/baseline product. Disparity is independent of the horizontal scene coordinate and is invariant when baseline and depth are scaled by the same nonzero factor.
- `CRPCRD/FiniteTransverseShear.lean` — Three-coordinate Euclidean specialization of Theorem 22.7 and Proposition 22.8. With v the gauge-invariant phase velocity and j=ρv, it proves C=(m/(2ℏ))∇ρ×v=(m/(2ℏ))∇logρ×j, orthogonality to both input directions, and, for a nonzero prefactor, that C vanishes exactly when the two input directions are linearly dependent. Manifold Hodge and current-curl/vorticity identities remain outside the module.
- `CRPCRD/FiniteHermitianCurrent.lean` — Finite graph Schrödinger vector field and current built from complex vertex amplitudes and pair couplings. It derives the exact discrete local continuity equation; under Hermitian coupling, the edge current is antisymmetric, self-edge current vanishes, oppositely oriented edge currents cancel, and total divergence vanishes. For every finite vertex region, the density-rate sum equals the negative outward cut flux; replacing the region by its complement reverses that flux, so the two complementary regional density-rate sums cancel exactly. Hermiticity also forces real diagonal coupling entries. These are finite-graph conservation identities; the continuum covariant Schrödinger current and PDE remain outside the model.
- `CRPCRD/FiniteContinuity.lean` — Finite directed-graph continuity equation. It proves that antisymmetric edge currents have zero total divergence and that the induced density derivative conserves total density. This is a discrete conservation identity, not the continuum current equation or its curl decomposition.
- `CRPCRD/CoordinateExteriorDerivative.lean` — Pointwise antisymmetrized Fréchet derivative of a real one-form. It proves alternation and real bilinearity in tangent arguments, vanishing for constant and exact one-forms of C² potentials, invariance under adding a differentiable exact gauge term generated by a C² potential, naturality under affine pullback, and closedness of pulled-back exact one-forms under the stated C² composition condition. General nonlinear pullback naturality and Stokes' theorem remain outside scope.
- `CRPCRD/CoordinateAbelianCurvature.lean` — Packages the preceding operation as local abelian curvature. In addition to alternation, tangent bilinearity, exact/constant vanishing, and C² exact-gauge invariance, it proves additivity, negation, and subtraction in the connection potential. It proves full real scalar homogeneity in the connection potential as well as additivity, negation, and subtraction. It proves curvature naturality for affine pullbacks, including continuous linear maps, via the Fréchet chain rule. For globally differentiable maps and potentials, the pullback of an exact one-form is also proved to have zero local curvature when the composed potential is C² at the point. Naturality for general nonlinear smooth maps, Stokes' theorem, and integrated holonomy remain open.
- `CRPCRD/FiniteDirichlet.lean` — Finite weighted-graph analogue of Proposition 9.3. It proves nonnegativity of the directional Dirichlet energy for nonnegative edge weights, exact equality with the expanded off-diagonal kernel form, and zero energy for constant profiles. For complete finite graphs with strictly positive weights, it also proves the converse: zero energy occurs exactly for constant profiles. The continuum sphere-indexed Laplacian is not formalized.
- `CRPCRD/FiniteComplexDirichlet.lean` — Complex-amplitude version of Proposition 9.3. In addition to the diagonal-population/off-diagonal-coherence identity, positivity, zero-energy characterization, and global phase invariance, it gives an explicit two-direction counterexample: two fields have identical pointwise intensities but different relational dissipation. This isolates the role of off-diagonal phase relations in the finite model.
- `CRPCRD/PhaseContrast.lean` — Exact four-cell double-odd phase contrast from Proposition 14.1. It proves cancellation of preparation-only and loop-only terms, leaving the prepared-flow term plus the residual interaction contrast; either one-sign-independent residual has zero contrast.
- `CRPCRD/FiniteUnitaryFeedback.lean` — Finite two-level, discrete-time analogue of Theorem 11.1. Diagonal unitary phase conjugation preserves Hermitian trace-one positivity and composes by phase addition. Its coupled iterative evolution preserves admissible density states at every finite step. The scalar connection update includes an explicit-Euler specialization of ȧ = −κka + λj for scalar stiffness k>0. A diagonal two-level observable supplies a readout bounded directly by the density-state trace and positivity conditions. If 0<δκk≤1, the Euler trajectory has the step-independent bound |a₀| + |λ|C/(κk). The infinite-dimensional trace-class ODE, general operator-valued H(a), and continuous-time global well-posedness are not formalized.
- `CRPCRD/FiniteStochasticEvolution.lean` — Separate finite stochastic-channel model, not the paper's unitary kernel–connection feedback. Column-stochastic kernels preserve finite probability states, compose associatively, and act compatibly with successive evolution.
- `CRPCRD/FiniteNonlinearMemory.lean` — Finite discrete analogue of Theorem 10.3. It proves that nonlinear forcing depends only on the history available through the current step and that every trajectory decomposes exactly into homogeneous evolution plus accumulated nonlinear memory. The continuum Volterra equation and Fréchet-derivative kernel are not formalized. It now also proves a uniform sensitivity estimate: if the unresolved self-feedback factor is below one and two resolved histories differ by at most δ at every step, then their unresolved trajectories differ by at most (|B|+Lx)δ/(1−|A|−Ly). This is a discrete counterpart of estimate (100), not the continuous Banach-space Volterra theorem.
- `CRPCRD/FiniteBlockMemory.lean` — A finite discrete-time resolved–unresolved scalar system. It proves an exact decomposition of the resolved state into free propagation of its initial value plus a causal memory accumulator driven by the unresolved trajectory, and shows that the memory term vanishes when the unresolved component is identically zero. This is a discrete finite-dimensional analogue, not the continuous-time operator theorem.
- `CRPCRD/FiniteReturnEnergyLedger.lean` — Finite orthogonal energy-ledger analogue of Proposition 10.4. Defining return work as the residual in the resolved energy balance and assuming the full-state energy balance, it derives the exact identity as minus the acquired unresolved energy and unresolved dissipation, and proves nonpositivity for nonnegative dissipation. A generalized identity covers nonzero initial unresolved data; it shows that return work can instead be positive when stored unresolved energy is released into the resolved sector, so the zero-initial-state hypothesis is essential to the unconditional sign. It is an algebraic finite ledger, not a Navier–Stokes or continuum PDE proof. The module also gives a two-coordinate counterexample showing that a fixed positive weighted metric can assign opposite instantaneous energy-rate signs at different states for the same Euclidean-skew rotation generator; the unweighted Euclidean rate remains zero.
- `CRPCRD/AnisotropicMemoryEstimate.lean` — Normed-algebra formalization of Proposition 9.6's estimates. It proves that the memory-kernel product is second order in the anisotropic coupling bound and that the unresolved-initial-state forcing is first order, conditional on the stated propagator and coupling norm bounds.
- `CRPCRD/FiniteGeneratorFactorization.lean` — Finite real matrix specialization of Theorem 8.2. Under orthogonal-complex-structure, skew-symmetry, and commutation hypotheses, it proves that Ω = JK is symmetric, K = −JΩ, and Ω is the unique factor. This does not cover unbounded operators, domain invariance, or the full Hilbert-space theorem.
- `CRPCRD/PairExchange.lean` — Coordinate model of the oriented exchange on the real pair plane. It proves orthogonality through preservation of the positive quadratic norm, the square-minus-identity law, determinant-one orientation, and correspondence with multiplication by the imaginary unit. It also proves that every real 2×2 skew-symmetric generator is a unique scalar multiple of the exchange matrix and that the explicit trigonometric exchange flow obeys the one-parameter composition law and preserves the norm. The generator classification is a coordinate result on ℝ², not the general Hilbert-space field-generator factorization.

### Three-dimensional closure and vector algebra

- `CRPCRD/SpatialClosure.lean` — The degree-counting core of Theorem 13.7: a Hodge dual of a 2-form has degree `n - 2`, which is one exactly when `n = 3` for `n ≥ 2`. This is degree arithmetic, not a construction of the Hodge star.
- `CRPCRD/CrossProduct.lean` — Coordinate cross product on `Fin 3 → ℝ`, orthogonality, antisymmetry, bilinearity, Lagrange's norm identity, cyclic and alternating scalar triple-product identities, the general BAC-CAB identity, Cauchy–Schwarz and its exact equality condition, the equivalence between zero cross product and linear dependence of the two input directions, the vector triple-product identities corresponding to equations 153–154, and span membership of repeated cross products.
- `CRPCRD/CrossProduct.lean` also proves that a linearly independent input pair generates a nonzero third direction orthogonal to both inputs, including strict positivity of its squared length (the coordinate content of Proposition 13.9).
- `CRPCRD/NondegenerateGeneration.lean` — Equivalence between a nonzero coordinate cross product and a nonzero 2×2 coordinate minor; orthogonality and degenerate-input cases.
- `CRPCRD/ThirdDirection.lean` — Under the nonzero-minor condition, the generated cross product is outside the explicit linear-combination set of the two inputs.
- `CRPCRD/LinearIndependence.lean` and `CRPCRD/AbstractIndependence.lean` — Bridge from linear independence of the input pair to a nonzero coordinate minor, then prove that the indexed family `(A, B, A × B)` is linearly independent and its span has finrank three. The combined coordinate-model result corresponds to the algebraic conclusion of Proposition 13.9.
- `CRPCRD/Minimality.lean` — The Hodge-degree consequence used in Proposition 20.2. It does not formalize the primitive-free naturality classification or the full proposition.

These results use the standard coordinate model over `ℝ³`. They do not establish the existence of a physical three-dimensional space, nor do they formalize arbitrary oriented inner-product spaces, exterior algebra, or the Hodge-star construction in full.

### Observation and information loss

- `CRPCRD/ComplementaryZeroReadout.lean` — Finite real two-component model of Proposition 4.8 and Corollary 4.9. It characterizes the pair-sum kernel exactly and proves that equal-readout fibers are translates of the complementary kernel.
- `CRPCRD/ObservationKernel.lean` — In addition to the linear observation-kernel results, it formalizes the set-level predictive-closure criterion: a deterministic reduced evolution on the image of a readout exists exactly when equal present readouts imply equal future readouts. It also proves the two-state prediction-error lower bound: if two states share a readout but have different targets, every deterministic predictor has maximum error at least half their target separation. The same module contains the linear-map versions of Theorem 6.2 and Proposition 6.3: it characterizes invariant kernels by universal future-readout vanishing, proves that a separating evolution breaks invariance, and characterizes each observation fiber as a translate of the kernel. The time index is abstract; positivity of time, continuity, a semigroup law, differential equations, and physical realizations are not formalized.
- `CRPCRD/SingleReadout.lean` — A finite real three-coordinate analogue of the single-scalar-readout obstruction in Proposition 5.1, plus rank-nullity theorems over ℝ and arbitrary division rings: a scalar-valued linear map from a finite-dimensional space of dimension at least two is non-injective. The division-ring version includes complex-linear scalar readouts.
- `CRPCRD/FiniteDiagonalDensity.lean` — A three-level diagonal density-state simplex (three nonnegative populations summing to one). It proves that every real scalar linear detector on this state space is non-injective, by constructing a trace-preserving perturbation orthogonal to the detector coefficients; it also characterizes exactly when the detector is constant (all three coefficients agree). The same result is applied to every complex three-component rank-one intensity detector after restricting it to diagonal states. This is a finite real diagonal-state specialization, not the full arbitrary-dimensional complex density-operator theorem.
- `CRPCRD/FiniteDiagonalPOVM.lean` — Two-level diagonal specialization of Theorem 8.17 and Corollary 8.18. It proves [0,1] probability bounds, uniqueness of a diagonal effect from its readout, normalization of finite diagonal POVM outcome probabilities, and a square-root Naimark lift whose pointer-sector weights reproduce the effects and preserve the input norm. Coarse-grained event probabilities are linear, disjoint event classes are additive, and an event plus its complement has total probability one. It also defines the normalized conditional post-measurement state for a positive-probability outcome and proves positivity and trace-one normalization, and recovers each unnormalized selective population after multiplication by the outcome probability, giving a finite diagonal-instrument specialization of Proposition 8.20. General non-diagonal effects and arbitrary instruments remain outside this module.
- `CRPCRD/FiniteCCRObstruction.lean` — Proves that no finite complex matrices can satisfy [X,P] = iℏI with nonzero ℏ, using cyclicity of the finite matrix trace. This is a finite-dimensional obstruction, not a construction of the continuum canonical commutator.
- `CRPCRD/FiniteFisherInformation.lean` — Finite weighted-sum specialization of Theorem 10.7. It proves the momentum-variance split into phase-gradient variance and the nonnegative amplitude Fisher term (ℏ²/4)Σ(ρ′)²/ρ for positive normalized density weights. The continuum differential operator, integration-by-parts argument, and uncertainty inequality remain unformalized.
- `CRPCRD/FiniteDensityReadout.lean` — Finite real 2×2 density matrices (symmetric, positive semidefinite, trace one). It proves non-injectivity for every real linear combination of the three matrix entries on the trace-one state space, characterizes exactly when such a detector is constant, and treats every normalized real rank-one detector `(u,v)ρ(u,v)ᵀ`. An abstract three-coordinate unit-ball model proves non-injectivity for every real linear scalar detector and every normalized complex two-component rank-one intensity detector written in Bloch coordinates, and proves that the associated three-dimensional Bloch coefficient vector has unit norm. The module also encodes 2×2 complex Hermitian trace-one density states by their real matrix coordinates, using the exact equivalence between the 2×2 determinant criterion and quadratic-form positive semidefiniteness; it also proves two-way conversion with the Bloch ball. It proves non-injectivity for both arbitrary complex rank-one intensity detectors and arbitrary Hermitian 2×2 observables, without a normalization restriction. It also characterizes the only observables with constant expectation on all states: scalar multiples of the identity. The arbitrary-dimensional complex theorem remains outside the current formalization.

### Finite kernels, cocycles, and gauge transport

- `CRPCRD/FiniteGramKernel.lean` — General finite real Gram kernels. It proves symmetry and factors every quadratic form into a sum of squares, establishing positive semidefiniteness for arbitrary finite feature maps. It also characterizes the quadratic-form nullspace exactly: a coefficient vector has zero quadratic value iff all of its feature-space coordinates vanish, and every diagonal kernel entry is nonnegative. The continuum complex-valued kernel theorem remains outside this module.
- `CRPCRD/FinitePointerCommutant.lean` — Algebraic specialization of Theorem 8.22. For an idempotent projector, commutation with an interaction generator is equivalent to invariance of both its range and kernel. The continuous unitary-group statement and spectral pointer classification are not formalized.
- `CRPCRD/FiniteRepeatableRecords.lean` — Finite two-component analogue of Theorem 8.26. It derives the system/apparatus overlap identity from inner-product preservation and proves that any record overlap of magnitude below one forces orthogonality of unchanged system states.
- `CRPCRD/AbstractRepeatableRecords.lean` — Abstracts the same overlap argument to arbitrary system and apparatus types equipped with complex overlap kernels and an interaction preserving their factorized product. It proves the repeatability overlap identity and orthogonality for distinguishable records. This is an abstract overlap-kernel result; it does not construct tensor-product Hilbert spaces or derive the preservation condition from Hilbert-space unitarity.
- `CRPCRD/FiniteBroadcastRecords.lean` — Finite-fragment specialization of Proposition 8.29 and a finite shared-label pointer model for Theorem 8.28. It proves that branch coherence is multiplied by the product of record overlaps and vanishes when any discarded fragment has orthogonal records for distinct labels. The pointer projectors are idempotent, orthogonal for distinct outcomes, commute across fragments, form a complete family, and their nonselective action preserves each diagonal branch population. All observers read the same branch label. For normalized self-record overlaps, it also proves that the diagonal reduced coherence equals the branch amplitude times its complex conjugate. General density-operator spectrum-broadcast states and arbitrary fragment Hilbert spaces are not formalized.
- `CRPCRD/FiniteDecoherence.lean` — Two-branch finite apparatus-overlap model of Proposition 8.21. It proves exact factorization of reduced off-diagonal coherence by the record overlap, a quantitative suppression bound, vanishing for orthogonal records, and preservation of total correlated branch norm for normalized apparatus states. It is not a general partial-trace theorem.
- `CRPCRD/FinitePureKernel.lean` — Finite real specialization of the factorized pure kernel related to Proposition 4.2. It proves symmetry, quadratic-form factorization and nonnegativity, operator range and kernel characterizations, mixed-pairing symmetry, rank-one composition `Kψ² = ||ψ||² Kψ`, the eigenvector identity for ψ, the exact generated-range span `span{ψ}` for nonzero ψ, and the normalized projection properties: state fixation, idempotence, and residual orthogonality.
- `CRPCRD/Cocycle.lean` — The triple-overlap scalar cocycle identity related to Proposition 4.4, propagation of nonzero local representatives and transition factors, and a counterexample showing why the nonzero representative hypothesis is needed. It does not formalize line bundles, open covers, continuity, or global gluing.
- `CRPCRD/TwoTurnReturn.lean` — A finite two-component complex spinor model for the half-angle action in Sections 3.1–3.4. It proves the half-angle composition law, identity at zero angle, sign reversal after a 2π frame turn, and return after 4π. The module now also makes the parameter distinction explicit: the ordinary complex-exchange action is the half-angle action evaluated at twice the phase parameter, so it returns after a 2π phase cycle while the physical-frame half-angle lift changes sign at 2π and returns at 4π. A unit Pauli direction supplies an explicit complex-structure generator Jₙ = −iσ(n) for the lift. With a coherent reference spinor, the module proves the intensity expansion and shows that one-turn and zero-turn readouts differ exactly when the real cross term is nonzero. The topological double cover SU(2) → SO(3), spin structure, and principal/associated bundle are not constructed.
- `CRPCRD/FiniteGaugeCovariantDerivative.lean` — Discrete link-variable analogue of Theorem 22.5. It proves that the complex covariant difference transforms by the target-vertex phase under simultaneous field and connection gauge transformations, and that multiplication by a unit complex scalar preserves the real/imaginary wedge. The manifold one-form wedge and Hodge output remain outside the model.
- `CRPCRD/FiniteHolonomyFeedback.lean` — finite discrete-path analogue of Proposition 22.23. It decomposes edgewise connection velocity into damping, returned-source, and exact temporal-gauge terms; the exact term cancels on closed paths. For an affine-in-time finite connection, the loop-phase increment is exactly the time interval times the initial loop rate. It also proves source-reversal sign change and a null control when the returned source has zero loop integral. It does not prove the continuum PDE Taylor expansion or the operational identification of connection holonomy with an interferometric phase.
- `CRPCRD/FiniteCurvatureEnergy.lean` — finite inner-product-space analogue of Proposition 22.22. Assuming the curvature map and codifferential are adjoints, it proves the instantaneous curvature-energy pairing for `Ȧ = −ηδF + λC` and the Young-inequality dissipation/source bound. Differential forms, the Hodge operator, manifold PDE solutions, and boundary analysis are not formalized.
- `CRPCRD/FinitePullbackConnection.lean` — Discrete cochain analogue of Proposition 11.2: pullback commutes with gauge transformation, the discrete phase-gradient form dS−ℏA is gauge invariant, triangle curvature and path integrals pull back naturally, exact gauge changes leave curvature and closed-loop additive holonomy invariant, and pullback is functorial under composition. Path transport is additive under concatenation, and concatenating two based closed loops preserves closure and adds their loop integrals. Smooth bundle connections and continuum holonomy are not formalized.
- `CRPCRD/GaugeTransport.lean` — Group-valued finite gauge transport. It proves that vertex-wise frame changes preserve the transition cocycle, compose according to pointwise group multiplication, and prove for every finite vertex path that transport is conjugated by the frame changes at its endpoints. For closed paths this gives conjugacy of holonomy at the base vertex; the three-edge result is a special case. Path concatenation is also formalized: the transport of a concatenated path is the second-segment transport multiplied by the first-segment transport. Finally, every conjugacy-invariant observable of closed-path holonomy is gauge-invariant; for an abelian structure group, the holonomy element itself is unchanged. It additionally proves preservation of the inverse-edge law g(j,i) = g(i,j)⁻¹ under gauge transformation and gives the one-edge loop conjugation identity. For arbitrary finite paths satisfying the inverse-edge law, it constructs the reversed vertex sequence and proves that reverse-path transport is the inverse of forward transport; the single-edge and immediate-roundtrip results follow as special cases. This is the algebraic covariance core only; no bundle topology, continuity, or analytic connection is formalized.

- `CRPCRD/FinitePureStateRay.lean` — Finite complex formalization of Proposition 9.4 in the omnidirectional paper. It proves that equality of every entry of two pure Hermitian relation kernels is equivalent, provided one vector is nonzero, to equality of the generating vectors up to one common unit-modulus phase. It also identifies each diagonal kernel entry with the squared magnitude of its component, proves equality of component supports, and proves preservation of total squared population. This is a finite-dimensional ray-reconstruction theorem; no infinite-dimensional projective-space topology is asserted.
- `CRPCRD/FiniteComplexPureKernel.lean` — Finite complex Hermitian specialization of the pure relation kernel in Proposition 4.2. It proves the absolute-square quadratic-form identity, positivity and Hermiticity, invariance under common unit-modulus phases (with exact squared-magnitude scaling for arbitrary common scalars), rank-one operator factorization, exact one-dimensional range and nullspace characterizations for nonzero feature vectors, the eigenvalue and composition identities, and normalized idempotent-projector behavior. It also proves that nonnegative sampling preserves the pure-kernel form, identifies the sampled diagonal and trace, and bounds the normalized sampled trace in [0,1]. For general finite positive kernels, the actual sampled-matrix trace is proved nonnegative and nonincreasing when all weights are at most one. In the code, the feature parameter is the conjugate of the source field: ψ_code = conj(Ψ_source). Consequently conj(ψ_code(i))ψ_code(j) is exactly Ψ_source(i)conj(Ψ_source(j)), and the operator range generated by conj(ψ_code) is the source-field direction. The continuum integral operator remains unformalized.
- `CRPCRD/FiniteComplexPositiveKernel.lean` — Finite complex-valued weighted sampling for Proposition 4.3 of the omnidirectional paper. It states positivity with the Hermitian quadratic form `Σᵢⱼ conj(cᵢ) Kᵢⱼ cⱼ`, proves that weighting the sampled kernel by `√wᵢ` and `√wⱼ` preserves Hermiticity, and reduces its quadratic form exactly to the original one with coefficients `√wᵢ cᵢ`. This is a finite sampled-kernel result; weak convergence of discrete measures and the continuum integral limit are not formalized. The displayed equations (34) and (36) use the Hermitian sesquilinear convention with conjugation on the first coefficient/function; the module follows that convention.

## Source convention and scope limitations

The source convention has been checked against the rendered page, not only extracted text. Proposition 4.2 defines ΓΨ(Ω,Ω') = Ψ(Ω)conj(Ψ(Ω')) and uses the Hermitian quadratic form with conjugation on the first coefficient. In `FiniteComplexPureKernel.lean`, the code parameter ψ is explicitly the conjugate feature, ψ = conj(Ψ); therefore its Gram expression conj(ψ(i))ψ(j) is exactly the source kernel, and the operator range direction conj(ψ) is the source field Ψ. Proposition 4.3 likewise displays the Hermitian conjugation in its finite quadratic form and weighted limit. The earlier audit note claiming that the source formulas omitted these conjugations was incorrect and has been withdrawn. The finite modules still do not establish the continuum integral-operator statement or weak-convergence limit. The repository does not formalize the full Theorem 24.1 conditional package, the complete naturality classification, global CRD dynamics, continuum kernel and connection theory, the full line-bundle construction, or the global closure result of Proposition 12.2.

## Verification

Lean 4: `v4.19.0`  
Mathlib: `v4.19.0`

A full `lake build` succeeded at an earlier verification checkpoint. The project remains in progress: the subsequent extensions listed above still require a new full local build.

A formal proof establishes only the encoded statement under its formalized assumptions. It does not by itself establish a physical interpretation or empirical validity.

## Detailed source audit

See [SOURCE_AUDIT.md](SOURCE_AUDIT.md) for proposition-by-proposition correspondence and formalization boundaries.


### Necessity of the dimension bound in Theorem 8.14

`CRPCRD/FiniteDimensionalBranchWeightOneDimCounterexample.lean` formalizes why the source theorem requires complex dimension at least two. On the one-dimensional space ℂ, the ordinary norm is nonnegative, normalized at 1, invariant under every complex-linear isometry, and additive on orthogonal pairs because one factor of every orthogonal pair is zero. Nevertheless, its value at 2 is 2 rather than 4, so it is not the squared norm. This verifies that the dimension hypothesis is mathematically essential, rather than merely a convenience of the proof.

## Explicitly outstanding source theorems
- **Theorem 8.14 (continuous Hilbert-space branch weights)** is formalized for finite-dimensional complex Hilbert spaces of dimension at least two, and in an abstract dimension-independent form conditional on unitary transitivity and an orthogonal unit witness. The scalar uniqueness argument is stronger than the source's continuity-based route: nonnegativity and the Pythagorean additive equation yield monotonicity, and Mathlib's rational-density result is formalized internally, so continuity and an external density premise are not needed for this scalar step. The remaining gaps are constructing the required unitary equivalences in arbitrary infinite-dimensional Hilbert spaces and formalizing the general projective-measurement probability conclusion (50).
- **Theorem 13.4 (natural same-type return)** has dimension-specific coordinate formalizations: the two-dimensional obstruction, the full proper-rotation three-dimensional Hodge classification with unique scalar and injectivity criterion, and the n ≥ 4 coordinate stabilizer obstruction. The remaining gap is the fully abstract packaging for arbitrary oriented Euclidean spaces, including the exterior-square and Hodge transport that identifies these coordinate results with the source's intrinsic statement.


### Additional finite branch-weight result
`CRPCRD.FiniteThreeDimensionalBranchWeight` extends the orthogonal-additivity calculation to three real coordinates: nonnegativity, degree-two homogeneity, additivity for orthogonal inputs, positive definiteness, the parallelogram identity, polarization, inner-product symmetry and bilinearity, and squared Cauchy–Schwarz. This remains a finite real-coordinate result, not the general complex-Hilbert-space uniqueness theorem 8.14.

`CRPCRD.Finite3DRotationCovariance` proves that the coordinate cycle (x,y,z) ↦ (y,z,x) preserves the inner product and squared norm and commutes with the coordinate cross product. This checks covariance under one explicit orientation-preserving rotation only; it is not the full SO(3)-equivariance theorem 13.4.

`CRPCRD.AbstractRadialBranchWeight` proves a general normed-real-space factorization: if a weight is already invariant under equal norms, it factors through the norm using any chosen unit reference vector, and the resulting radial profile is independent of that choice. This isolates one step of Theorem 8.14; it does not derive equal-norm invariance from unitary invariance or prove the continuous additive functional equation.


### Further finite symmetry, spinor-readout, and kernel-support results

- `CRPCRD.FiniteSO3HalfTurns` formalizes the three coordinate-axis half-turns. Each is involutive, preserves the coordinate inner product and squared norm, and commutes with the oriented cross product. Their compositions give the three nonidentity elements of the coordinate Klein-four subgroup of SO(3). This is a finite subgroup check, not full SO(3) equivariance or the classification in Theorem 13.4.
- `CRPCRD.TwoTurnReturn` additionally states that the retained-reference intensities after 2π and 4π differ if and only if the real reference-state pairing is nonzero. The result is the finite spinor/readout consequence in Sections 3.2–3.4; it does not construct the global SU(2) double cover or a spin bundle.
- `CRPCRD.FiniteWeightedKernelZeros` proves that a zero sampling weight produces a zero row and column in the finite weighted kernel, and that an entry vanishes if either endpoint has zero weight. This sharpens the finite matrix statement of Proposition 4.3 but does not formalize weak convergence or the continuous double-integral limit.


### Abstract branch-weight functional equation

`CRPCRD.AbstractBranchWeightEquation` formalizes the substitution used in the proof of Theorem 8.14: from the Pythagorean profile equation for `f`, the squared-radius profile `g(x) = f(sqrt x)` is additive for nonnegative `x,y`. Unit-radius normalization and nonnegativity also transfer to this profile. The profile is also proved monotone from nonnegativity and additivity, agrees with the identity on nonnegative integer inputs, is homogeneous under natural-number scaling, and agrees with the identity at every fraction with natural numerator and positive natural denominator. Continuity of the original profile transfers to the squared-radius profile through continuity of the square-root map. A sequential limit theorem then extends rational-input equality to the limit whenever a convergent sequence of nonnegative rationals is supplied. The nonnegative-rational density is now proved internally, so the scalar identity-profile conclusion no longer requires a supplied convergent sequence. Deriving radiality in arbitrary infinite-dimensional Hilbert spaces remains open.


### Latest formalization additions

- `CRPCRD/FiniteTwoDimensionalReturn.lean` formalizes the planar (`n = 2`) stabilizer obstruction from Theorem 13.4: the oriented area coordinate is fixed by a proper quarter-turn, while the only fixed output vector is zero. This proves the corresponding equivariant map is zero in this coordinate model.
- `CRPCRD/CrossProduct.lean` now also proves that an independent pair in `ℝ³` generates a nonzero third direction orthogonal to both inputs, with strictly positive squared length (the coordinate content of Proposition 13.9).
- `CRPCRD/AbstractBranchWeightEquation.lean` proves scalar uniqueness without continuity: nonnegative additivity gives monotonicity, and internally established rational density forces the squared-radius profile to be the identity. Finite-dimensional radiality is also established; arbitrary infinite-dimensional unitary transitivity remains open.


The squared-radius uniqueness argument is now complete internally. `nonneg_rational_density` derives density of nonnegative rational values from the Archimedean property; nonnegative additivity supplies monotonicity; and `radialBranchProfile_eq_sq` yields `f(r)=r^2` without assuming continuity or an external density hypothesis. The finite-dimensional complex Hilbert-space version of Theorem 8.14 is also closed for dimension at least two. The remaining gaps are arbitrary infinite-dimensional unitary transitivity and the general projection-measurement consequence (50).


### Theorem 8.14 — rational density discharged

AbstractBranchWeightEquation.lean proves `nonneg_rational_density` internally using Mathlib's Archimedean property and derives `f(r)=r^2` without an externally supplied density hypothesis. Together with finite-dimensional unitary transitivity and orthogonal-unit-vector construction, this completes the finite-dimensional complex Hilbert-space case of Theorem 8.14 for dimension at least two. Arbitrary infinite-dimensional unitary transitivity and the general projection-measurement consequence remain open. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.

### Theorem 8.14 — unitary-to-radiality reduction

AbstractRadialBranchWeight.lean retains the dimension-independent group-action bridge conditional on equal-norm transitivity. FiniteDimensionalIsometryExtension.lean discharges that premise in finite dimension by constructing a local isometry between the one-dimensional spans of nonzero equal-norm vectors and extending it to a global linear isometric equivalence. The arbitrary infinite-dimensional case remains open.

### Finite-dimensional local-isometry extension

FiniteDimensionalIsometryExtension.lean constructs the local complex-linear isometry between the one-dimensional spans of any two nonzero equal-norm vectors, extends it to the full finite-dimensional space, and upgrades it to a linear isometric equivalence. It exposes norm and inner-product preservation, injectivity, and surjectivity, and handles the zero-vector case separately. This closes finite-dimensional unitary transitivity; the infinite-dimensional extension case remains open. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.



### Finite rotation covariance — cross-product consequences

`Finite3DRotationCovariance.lean` now carries the cyclic coordinate rotation through the cross product: the squared norm of the generated cross-product vector is unchanged, and the two orthogonality identities remain valid after rotation. `FiniteSO3HalfTurns.lean` adds the corresponding squared-cross-product-norm invariance for the three coordinate half-turns. These are additional exact checks for the finite subgroup elements represented in the files; they do not establish covariance under arbitrary rotations in SO(3), nor the full classification of Theorem 13.4. The additions have not been checked by a Lean build.


### Further coordinate-rotation invariants

The coordinate half-turn module now proves preservation of both cross-product orthogonality relations and of the scalar triple product under each of the three coordinate-axis half-turns. The cyclic-rotation module also proves scalar-triple-product preservation and packages the two orthogonality identities with oriented-volume preservation. These are explicit finite subgroup checks in the coordinate model; they do not establish covariance under arbitrary elements of SO(3), nor the classification in Theorem 13.4. The additions have not been verified by a repository-wide Lean build.


The coordinate half-turn module additionally verifies the complete multiplication relations of the three nonidentity coordinate half-turns: each is an involution, they commute pairwise, the product of any two distinct ones is the third, and the product of all three is the identity. Together with the inner-product, cross-product, orthogonality, and scalar-triple-product identities, this gives a concrete verification of the coordinate Klein-four subgroup. It remains a finite subgroup result, not a proof for all of SO(3).


The coordinate half-turn module now also formalizes the conjugation action of the cyclic coordinate rotation: it permutes the three coordinate-axis half-turns cyclically. This records the semidirect interaction between the order-three cyclic rotation and the Klein-four half-turn subgroup at the explicit coordinate level. It remains a finite generated subgroup calculation, not a classification of all proper rotations.


### Four-dimensional stabilizer fixed-vector obstruction

`CRPCRD/FiniteFourDimensionalStabilizer.lean` formalizes a coordinate n = 4 fragment of the stabilizer argument in Theorem 13.4. The oriented area coordinate of the 12-plane is invariant under quarter-turns in the 12-plane and its complementary 34-plane. A vector fixed by both rotations has all four coordinates zero; consequently any output invariant under both stabilizer actions vanishes. The module does not yet define the full exterior-square representation or prove that an arbitrary equivariant linear map must satisfy these invariance hypotheses. It is therefore a stabilizer lemma, not the complete n ≥ 4 theorem. This addition was included in the successful repository-wide build at `ed97643`; later code changes remain unverified pending the next full build.


The four-dimensional stabilizer module has been extended to verify that both quarter-turns are Euclidean isometries, preserve squared norm, and commute. This makes the two independent plane rotations explicit as a commuting pair of proper coordinate isometries, in addition to their preservation of the 12-plane area coordinate and their trivial common fixed-vector space. The full equivariant-map argument remains open.


A further theorem, `equivariant_area_coordinate_map_eq_zero`, packages the fixed-vector argument for a real-linear map from the stabilized 12-plane area coordinate (modeled by ℝ) into the four-dimensional vector representation. If its output is invariant under both stabilizer quarter-turns, the linear map is zero. This is a concrete one-coordinate model of the equivariance obstruction; it is not yet the full map from Λ²V* to V*.


The four-dimensional stabilizer development now includes an explicit six-coordinate model of Λ²(ℝ⁴), with the induced actions of the two independent plane quarter-turns. The distinguished 12-plane bivector is fixed by both actions. Both induced actions preserve the Euclidean inner product and squared norm and commute. The formalized equivariance lemma states that any bivector fixed by both actions must have zero image under an equivariant linear map into the four-dimensional vector representation; in particular, the 12-plane bivector maps to zero. This is a genuine finite-dimensional representation fragment, but it still does not establish the full classification of all equivariant maps Λ²V* → V* for every n ≥ 4.


### Coordinate-rotation commutant in three dimensions

`CRPCRD/FiniteRotationCommutant.lean` proves that a real-linear endomorphism of the three-dimensional coordinate representation commuting with all three coordinate half-turns and the cyclic coordinate rotation is a scalar multiple of the identity. The half-turn conditions force the matrix to be diagonal, and the cyclic condition equates its three diagonal coefficients. This is a finite-generator commutant theorem and provides a concrete algebraic step toward the n = 3 uniqueness part of Theorem 13.4; it does not yet establish equivariance under every element of SO(3), nor does it itself identify the bivector representation with the vector representation.


### Three-dimensional bivector-to-vector intertwiner classification

`CRPCRD/FiniteThreeDimensionalBivectorClassification.lean` defines the three-coordinate bivector model and its Hodge identification with the vector representation. Beyond the four-generator reduction, it proves the classification under the full proper-rotation predicate `IsProperRotation3`: every equivariant real-linear map is a scalar multiple of the Hodge identification. The scalar is unique, and the map is nonzero and injective exactly when the scalar is nonzero. This closes the SO(3)-level coordinate classification; the general oriented-Euclidean-space exterior-power statement of Theorem 13.4 remains to be established.


The three-dimensional classification module now adds the bivector-side Hodge coordinate maps and transports the coordinate rotation generators to the bivector representation. Under the four generator-intertwining hypotheses, it reduces a bivector-to-vector linear map to an endomorphism of the vector representation and applies the scalar-commutant result. The resulting statement is that the map is a scalar multiple of the coordinate Hodge identification. The new Lean declarations have not yet been checked by a local Lean build; the result is restricted to the chosen finite set of coordinate generators.


### General n ≥ 4 coordinate stabilizer lemma

`CRPCRD/FiniteGeneralDimensionalStabilizer.lean` extends the fixed-vector argument from the explicit four-dimensional model to every finite coordinate dimension n ≥ 4. It defines quarter-turns in arbitrary coordinate planes and proves that a vector fixed by the 12-plane turn and by the family of turns mixing the third coordinate with every coordinate from the fourth onward must be zero. Consequently, a linear map from the one-dimensional oriented-area coordinate into the n-dimensional vector representation vanishes under these stabilizer-invariance hypotheses. This is the general-dimensional coordinate fixed-vector core; the remaining step is to construct the full exterior-square action and derive the invariance hypotheses from arbitrary equivariance in Theorem 13.4.


The three-dimensional bivector classification module now also gives explicit coordinate formulas for the induced exterior-square actions of all four rotation generators and proves that the Hodge coordinate identification preserves the Euclidean inner product and squared norm. This makes the finite-generator classification's representation correspondence explicit rather than leaving it only as an abstract transported action.


### Minimal Hodge-degree restriction and the seven-dimensional boundary

`CRPCRD/FiniteHodgeDegree.lean` formalizes the degree calculation behind Proposition 20.2: in dimension n, the Hodge dual of a two-form has degree n−2. For n ≥ 2, this is a one-form exactly when n = 3; in dimension seven it is a five-form. This establishes the degree mismatch for a Hodge-only same-type return and records why the seven-dimensional vector cross product requires additional algebraic structure outside the minimal primitive class. It does not formalize the exceptional three-form or classify seven-dimensional cross products.


### Four-dimensional coordinate-equivariant map vanishes identically

`CRPCRD/FiniteFourDimensionalBivectorNoReturn.lean` strengthens the single-plane stabilizer result. It defines all six coordinate bivector basis elements as explicit wedge products in ℝ⁴ and the six coordinate-plane quarter-turns. For each bivector basis element, the turn in its own plane and the turn in the complementary plane both preserve that wedge; equivariance forces the output to be fixed by two turns covering all four coordinates, hence zero. Since the six wedge basis elements span the six-coordinate bivector model, linearity gives the zero map. This proves the complete n = 4 coordinate-generator nonexistence statement. The corresponding coordinate-generator result for every n ≥ 4 is formalized separately in `FiniteGeneralDimensionalBivectorNoReturn.lean`. The passage from arbitrary SO(4) equivariance on an abstract oriented Euclidean space to this coordinate representation remains open.


The four-dimensional bivector module also now verifies the coordinate wedge product's alternating and bilinear laws: self-wedge vanishes, swapping inputs negates the bivector, and the operation is additive and homogeneous in each input. These lemmas provide the basic exterior-algebra structure used by the coordinate nonexistence proof.


All six four-dimensional coordinate-plane quarter-turns now also have explicit proofs of inner-product preservation and fourth-power identity. This records their orthogonal and order-four behavior alongside the wedge-fixing and equivariant-map arguments. The current formalization still uses the finite coordinate generator family and does not claim a full SO(4) group classification.


Verification status: the repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0, covering all 113 modules and the root import; later code changes remain unverified pending the next full build. Their mathematical scope is deliberately stated at the finite coordinate-generator level; they were covered by the successful repository-wide build at ed97643; subsequent code changes remain unverified pending the next full build.


### Finite-dimensional unitary transitivity and radiality

`FiniteDimensionalIsometryExtension.lean` now constructs the local complex-linear isometry between the one-dimensional spans of any two nonzero equal-norm vectors: c·x is sent to c·y. The coefficient is extracted uniquely from membership in the singleton span, and equal norms give norm preservation. The existing finite-dimensional extension theorem then produces a global linear isometric equivalence. The zero vector is handled separately. `AbstractRadialBranchWeight.lean` uses this construction to remove the previously explicit transitivity hypothesis and prove that every unitary-invariant weight on a finite-dimensional complex inner-product space depends only on the norm, then factors through a radial profile. This closes the finite-dimensional radiality bridge for Theorem 8.14; the infinite-dimensional case remains open in this formalization. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


### Finite-dimensional quadratic branch-weight result

`CRPCRD/FiniteDimensionalBranchWeightQuadratic.lean` combines finite-dimensional unitary transitivity, radial factorization, and the squared-radius additive equation. It retains a theorem with an explicit orthogonal unit witness and also proves the dimension-bounded form `finiteDimensional_unitaryInvariant_branchWeight_eq_normSq_of_dim_ge_two`. The latter uses `CRPCRD/FiniteDimensionalOrthogonalUnit.lean` and the orthogonal-complement dimension formula to construct a unit vector orthogonal to any given unit vector whenever the complex dimension is at least two. Thus the finite-dimensional complex Hilbert-space version of Theorem 8.14 no longer requires an auxiliary orthogonal vector as input. The infinite-dimensional case and Lean build verification remain open.


The three-dimensional intertwiner result has been strengthened from four explicit generator assumptions to a proper-rotation hypothesis. `IsProperRotation3` is defined by preservation of the Euclidean inner product together with preservation of the oriented cross product, encoding an orientation-preserving orthogonal linear map in the coordinate model. The coordinate cyclic rotation and three half-turns are proved to satisfy this predicate. Consequently, a bivector-to-vector linear map equivariant under every such proper rotation is a scalar multiple of the Hodge identification. This closes the SO(3)-level coordinate classification in the stated representation model; the remaining generalization is to arbitrary oriented Euclidean spaces and the paper's abstract formulation.


### Finite complex Gram-kernel positivity

`CRPCRD/FiniteComplexGramKernel.lean` adds a complex-valued finite feature-map construction. For feature vectors φ(i,·), the kernel is `K(i,j)=Σₖ conj(φ(i,k)) φ(j,k)`. Its Hermitian property is proved directly, and the sesquilinear quadratic form factors exactly as `Σₖ normSq(Σᵢ c(i)φ(i,k))`, giving nonnegativity and reality. The construction is packaged as `FiniteComplexPositiveKernel`. The diagonal of every such finite positive kernel is also proved real and nonnegative by testing its quadratic form on coordinate vectors; finite and weighted traces are consequently nonnegative, with a sharp multiplicative upper bound from a uniform sampling-weight bound. The trace of the actual square-root-weighted sample matrix is proved equal to this weighted diagonal trace. Common and coordinatewise unit-modulus phases preserve the Gram kernel; more generally, every finite unitary feature-basis change satisfying the row-orthonormality identity preserves it. The same invariance is proved after nonnegative weighted sampling. The result is extended beyond square unitary matrices to rectangular isometric embeddings into a larger finite feature space; both the unweighted and weighted Gram kernels retain positive semidefiniteness under these embeddings. This is a finite algebraic Gram-kernel result supporting the reference-fiber positivity mechanism; it does not establish the continuous line-bundle or path-transport theorem. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


### Finite complex pure-kernel rank-one structure

`CRPCRD/FiniteComplexPureKernel.lean` formalizes the finite complex Hermitian specialization of Proposition 4.2. The kernel `Γ(i,j)=conj(ψ(i))ψ(j)` has quadratic form exactly `normSq(Σᵢ c(i)ψ(i))`, so positivity is an explicit absolute-square identity. Its associated finite operator factors through one scalar pairing, and for nonzero ψ its range spans exactly the one-dimensional space generated by the conjugate feature vector. Nonnegative sampling weights preserve the pure-kernel form after replacing ψ(i) by `sqrt(wᵢ)ψ(i)`; the sampled diagonal is `wᵢ normSq(ψᵢ)`. The associated operator satisfies the rank-one composition law `Kψ² = (Σᵢ normSq(ψᵢ))Kψ`, so a normalized state gives an idempotent rank-one projector; its conjugate feature vector is fixed. For normalized ψ and weights in [0,1], the sampled trace lies in [0,1]. The code parameter is the conjugate of the source field, so its conjugate-factor kernel matches the source's displayed kernel. The continuum integral operator remains unformalized.

### Finite reference-routed transport and path changes

`CRPCRD/FiniteReferenceRoutedKernel.lean` specializes Theorem 8.5 to a finite family of complex feature vectors. Each endpoint is multiplied by its own selected transport phase into a common reference fiber; the resulting relation kernel is exactly a complex Gram kernel and is therefore Hermitian and positive semidefinite even when the phases vary with direction. A change of path at endpoint i by a unit phase ρᵢ changes the kernel by `conj(ρᵢ) K(i,j) ρⱼ`; diagonal populations remain invariant. This formalizes the finite algebraic content of coherent reference routing and its endpoint-holonomy covariance, not continuous path integrals or bundle topology. The module also directly formalizes Proposition 8.3 at the edge level: simultaneous unitary transformation of endpoint fields and edge transport leaves the transported two-point relational amplitude exactly invariant. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


The reference-routed finite kernel is now also packaged as a `FiniteComplexPositiveKernel`, and `finiteWeightedReferenceRoutedKernel_positive` combines it with the nonnegative finite quadrature-weight theorem. Thus both coherent endpoint transport and nonnegative finite sampling preserve the sesquilinear positive-kernel condition in the finite model. Continuous-measure limits remain outside the current formalization.


The weighted reference-routed kernel is now also given an explicit Gram-feature representation, with both route transport and square-root sampling weights included in each feature. Endpoint path-change covariance and the full detector-readout gauge-invariance law are proved after sampling as well; the finite weighted readout is unchanged when detector coefficients transform contragrediently.

The finite reference-routed kernel now also includes a gauge-invariance theorem for the actual sesquilinear detector readout. When each endpoint route changes by a unit phase ρᵢ, the kernel transforms as `conj(ρᵢ)Kᵢⱼρⱼ`; transforming the detector coefficients contragrediently by `conj(ρᵢ)` leaves the full finite quadratic readout unchanged. This is stronger than diagonal-population invariance and records cancellation of endpoint gauge phases in the measured relational quantity. It remains a finite algebraic statement, not a continuous detector-integral theorem.


### General-dimensional stabilizer: alternating bilinear return maps

`FiniteGeneralDimensionalStabilizer.lean` has been extended beyond the fixed-vector lemma. It now defines the standard coordinate basis and proves that the 01-plane quarter-turn and all complementary 2k-plane quarter-turns preserve the canonical oriented-area coordinate. It then shows that any alternating bilinear map `T : ℝⁿ × ℝⁿ → ℝⁿ` equivariant under this stabilizer family must satisfy `T(e₀,e₁)=0` for every n≥4. This formalizes the stabilizer calculation at the canonical oriented coordinate pair. It does not yet prove transitivity on all oriented two-frames or the full exterior-power classification. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


### Nonnegative phase variance and Fisher lower bound

`FiniteFisherInformation.lean` now proves that for normalized nonnegative finite density weights, the weighted phase-gradient variance is a sum of weighted squares and hence nonnegative. Combining this with the finite amplitude–phase decomposition yields `finiteMomentumVariance_ge_amplitudeFisher`: the momentum variance is bounded below by the amplitude Fisher-information contribution `(ℏ²/4) Σᵢ (ρᵢ')²/ρᵢ`. This is a finite weighted-sum result; the continuum operator-domain and integration-by-parts assumptions remain unformalized. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


### Anisotropic-coupling memory bounds

`CRPCRD/AnisotropicMemoryEstimate.lean` treats the memory kernel as the product of the two off-diagonal coupling blocks and the unresolved propagator in a normed algebra. From the explicit assumptions `‖L_PQ‖, ‖L_QP‖ ≤ |ε| C_V` and `‖V_Q(t,s)‖ ≤ M exp(−α(t−s))`, it proves the `|ε|² M C_V² exp(−α(t−s))` kernel bound. It also proves the corresponding first-order bound for the unresolved-initial-state forcing. The module does not prove the decay estimate for the propagator or construct the continuous-time evolution. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


### Finite complex relational Dirichlet identity

`CRPCRD/FiniteComplexDirichlet.lean` extends the finite graph energy model to complex amplitudes and their rank-one relational kernel. It proves the exact identity `|ψᵢ−ψⱼ|² = |ψᵢ|²+|ψⱼ|²−2 Re Γᵢⱼ`, summed with arbitrary finite weights, and proves nonnegative energy for nonnegative coupling and edge weights. With strictly positive pair weights and positive coupling, zero energy is equivalent to a constant complex amplitude field. A two-direction example proves that constant and phase-alternating unit-amplitude fields have identical pointwise intensities but respectively zero and positive relational energy. This is the finite algebraic specialization of Proposition 9.3; it does not establish the continuous S² integral or L² operator theory. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


### Exact finite spectral-tail energy identity

`FiniteSpectralSectors.lean` now defines a finite diagonal mode energy, the energy retained by an arbitrary decidable mode selection, and its discarded tail. It proves that total energy splits exactly into retained plus discarded contributions, that the truncation error equals the discarded tail, and that the tail is nonnegative whenever all mode eigenvalues are nonnegative. This is the finite algebraic analogue of the exact omitted-tail identity in Theorem 9.4; it does not construct spherical harmonics or the continuum Funk–Hecke operator. The module additionally proves that retained energy, discarded-tail energy, and total spectral energy are each nonincreasing under diagonal heat evolution when damping and all mode eigenvalues are nonnegative. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build. A further spectral-gap estimate proves that if every discarded mode has eigenvalue at least μ, then for κ,t≥0 the discarded energy at time t is bounded by exp(−2κtμ) times its initial value. This gives an explicit decay rate for the omitted tail, conditional on a uniform lower spectral bound; it remains a finite diagonal result.


### Abstract (dimension-independent) quadratic branch-weight theorem

`CRPCRD/AbstractBranchWeightQuadratic.lean` now formalizes the full functional-analytic conclusion of Theorem 8.14 without a finite-dimensional assumption. Its explicit geometric inputs are (i) transitivity of the complex-linear isometry group on equal-norm spheres and (ii) a unit vector orthogonal to the chosen unit reference vector. From these, unitary invariance, orthogonal additivity, normalization, and nonnegativity imply `w(x)=‖x‖²` for every state. The finite-dimensional modules construct both geometric inputs when the complex dimension is at least two. The abstract theorem itself is conditional on those inputs and does not claim a general infinite-dimensional extension construction. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


The finite complex Dirichlet module now also proves that its rank-one relational kernel is itself a positive semidefinite Gram kernel, by representing each amplitude as a single complex feature coordinate. It is packaged directly as `FiniteComplexPositiveKernel`; this links the coherence kernel in Proposition 9.3 to the already formalized finite Gram-positivity machinery.


The abstract quadratic proof also does not require the continuity hypothesis stated in the paper's Theorem 8.14: after radial reduction, nonnegativity and the Pythagorean additivity equation imply monotonicity of the squared-radius profile, and rational density then forces the identity profile. Thus the formal theorem is stronger in this respect, while keeping the unitary-transitivity and orthogonal-unit-vector inputs explicit.


The finite complex relational Dirichlet energy is also now proved invariant under a common unit-modulus phase applied to the entire amplitude field. This records the expected global U(1) gauge invariance of the finite energy, alongside the Hermitian positive-kernel and diagonal/off-diagonal decomposition results.


### General finite-dimensional n ≥ 4 same-type return obstruction

`CRPCRD/FiniteGeneralDimensionalBivectorNoReturn.lean` extends the fixed-stabilizer argument from the four-dimensional coordinate example to every finite coordinate dimension `n ≥ 4`. For each pair of distinct coordinate axes, two further axes exist; quarter-turns in the input plane and in the complementary stabilizer family force the output vector to vanish. Alternation and bilinearity then force the entire pair-to-vector map to be zero. The theorem is stated for an explicit coordinate representation and equivariance under all coordinate-plane quarter-turns; identifying this with the full abstract `SO(V)` exterior-power representation remains a separate step. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


### Coordinate universal property of the alternating pair carrier

`CRPCRD/FiniteAlternatingPairFactorization4.lean` formalizes the four-dimensional coordinate form of Theorem 13.1. It defines the unique linear factor map from the six bivector coordinates to any real module-valued readout and proves that its composition with the coordinate wedge reproduces the original bilinear alternating pair relation. A separate uniqueness theorem uses the six coordinate bivectors as a basis. The algebraic hypotheses are stated explicitly as vanishing on equal inputs and skew-symmetry. General arbitrary-dimensional exterior-power packaging remains open. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


### General finite-dimensional universal property of the exterior square

`CRPCRD/FiniteAlternatingPairFactorizationGeneral.lean` extends the coordinate factorization beyond four dimensions. It models the finite exterior square as the submodule of skew-symmetric `n × n` real coordinate matrices. Every bilinear skew-symmetric pair readout into an arbitrary real module factors through this model, with an explicit factor map using the ordered-pair sum and the factor `1/2`; the skew-matrix basis expansion proves uniqueness. This is a finite-dimensional coordinate realization of Theorem 13.1 for every finite `n`. The abstract construction for arbitrary real vector spaces remains separate. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


### Arbitrary finite dimension: skew-matrix model of the exterior square

`CRPCRD/FiniteAlternatingPairFactorizationGeneral.lean` now gives a second, dimension-independent coordinate model of Theorem 13.1. The exterior-square carrier is represented by the submodule of skew-symmetric `n × n` real matrices. It proves a basis expansion with the ordered-pair factor `1/2`, constructs the canonical factor map for a bilinear skew readout into any real module, and proves existence and uniqueness of the factorization for every finite `n`. This complements the four-dimensional six-coordinate presentation. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


The finite spectral module now also includes a diagonal heat evolution `finiteModeHeatEvolution`. It proves the semigroup law, exact commutation with every decidable coordinate cutoff, and an explicit formula for the discarded-tail energy at time `t`. This is the finite diagonal analogue of Corollary 9.5: a rotation-invariant diagonal generator does not transfer information between retained and discarded mode sectors. It now also proves that the retained energy, discarded-tail energy, and total spectral energy are each nonincreasing in time when the damping coefficient and all spectral values are nonnegative. It does not construct the continuum spherical-harmonic semigroup. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


### Finite multiview normal-equation promotion and error bound

`CRPCRD/FiniteMultiviewPromotion.lean` formalizes the finite-dimensional core of Propositions 6.2 and 6.4. For a self-adjoint information operator H and normal-equation solution `H x₀ = b`, positive definiteness makes x₀ the unique minimizer of the quadratic reconstruction objective. A coercivity lower bound `m‖e‖² ≤ ⟨He,e⟩` yields the squared error estimate `m²‖x̂−x*‖² ≤ ‖H x̂−b‖²`. This isolates the linear-algebraic promotion and stability argument; the calibrated-ray projector assembly, visibility likelihood, and Gaussian covariance interpretation are not yet formalized. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


### Factorial phase contrast and nuisance cancellation

`CRPCRD/FiniteFactorialPhaseContrast.lean` formalizes Proposition 14.1's four-cell double-odd contrast. It proves that the bilinear prepared-flow × loop-orientation term contributes exactly `k₀ A`, while loop-only and preparation-only terms cancel. The full contrast equals `k₀ A` plus the residual interaction contrast; residual terms even in either factor cancel as well. Flow reversal and loop reversal each reverse the ideal signal, and the aligned-gradient setting `A = 0` is an algebraic null. The module also treats arbitrary prepared-flow and loop amplitudes, proves additivity and real homogeneity of the double-odd projection, its sign laws under either or both reversals, and the complete four-sector parity reconstruction. A deterministic residual-error bound is obtained from the mean absolute residual at the four sampled corners, including a uniform cornerwise ε bound. These are finite algebraic identities only; the physical short-time radial profile, stochastic noise model, and experimental validation remain outside the proof. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


### Finite vector-valued connection feedback

`CRPCRD/FiniteVectorConnectionFeedback.lean` extends the scalar discrete feedback estimate to any finite number of diagonal connection modes. Each coordinate has its own damping factor `rᵢ`; with `0 ≤ rᵢ < 1` and a bounded modewise readout, the module proves both a finite-time geometric estimate and a time-uniform coordinate bound `|aᵢ(n)| ≤ |aᵢ(0)| + |λ| Cᵢ/(1-rᵢ)`. A common readout bound can be shared across all modes. This is a finite diagonal-damping analogue of the connection estimate in Theorem 11.1; non-diagonal positive-definite coupling and the continuous trace-class ODE remain open. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


### Coupled finite vector kernel–connection dynamics

`CRPCRD/FiniteVectorKernelConnectionDynamics.lean` connects the finite vector feedback estimate to an evolving positive density state. The current connection vector determines the phase of a unitary density-state update; the updated connection modes receive damped readouts from the current density state. The module proves positive-semidefinite and unit-trace preservation at every step, and a coordinatewise time-uniform bound for each connection mode when its damping factor lies in `[0,1)` and its state readout is bounded. This is a closed finite discrete-time coupled model. It does not establish the continuous trace-class ODE or general non-diagonal coupling matrix in Theorem 11.1. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


The vector feedback module now also gives an exact constant-readout solution. The accumulated memory factor is rewritten as `(1-rⁿ)/(1-r)` for `r ≠ 1`, and the deviation from the fixed point `λc/(1-r)` is exactly `rⁿ` times its initial deviation. The same formulas are lifted coordinatewise to every finite diagonal connection mode. This distinguishes boundedness from actual relaxation: convergence follows when the damping factor additionally satisfies `|r| < 1`; the present stability bounds assume `0 ≤ r < 1`.


### Parity projections and vector relaxation energy

The factorial-contrast module now defines the odd projections under prepared-flow reversal and loop reversal, proves that these projections commute and are idempotent, and identifies the four-cell contrast with the double-odd component. Linearity and invariance under adding terms even in either variable are explicit. The vector feedback module also gives an exact finite-sum identity for total squared deviation from the constant-readout equilibrium, mode by mode; under common damping this is expressed as the squared geometric factor times the initial squared deviation. These are algebraic finite-dimensional statements; they do not supply a physical noise model or a continuous-time limit. The repository-wide build at ed97643 passed with Lean 4.19.0 / Mathlib 4.19.0; subsequent code changes remain unverified pending the next full build.


The factorial contrast is now placed within a full four-sector parity decomposition of an arbitrary two-sign phase table: even-even, even-odd, odd-even, and odd-odd. The four components reconstruct the original table exactly, and the double-odd sector is identified with the composition of the commuting flow-odd and loop-odd projections. This makes explicit which symmetry sector the four-cell experimental contrast selects; it does not by itself establish that a physical phase signal obeys the assumed parity structure.


### Common-damping Lyapunov estimate for vector feedback

The vector feedback module now also proves a discrete Lyapunov inequality: under a common damping factor `0 ≤ r ≤ 1` with `r ≠ 1` and constant readout, the total squared deviation from equilibrium cannot increase. Combined with the exact identity, the result is the explicit contraction factor `r^(2n)` multiplying the initial squared deviation. This is a finite-dimensional, constant-readout statement; it does not establish convergence for arbitrary state-dependent readouts. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


### Mode-dependent damping Lyapunov estimate

The same discrete Lyapunov inequality is now proved for heterogeneous diagonal damping: each mode may use its own factor `rᵢ ∈ [0,1]`, provided `rᵢ ≠ 1`, while the readout is constant in time. The total squared deviation from the modewise equilibrium is nonincreasing without requiring a common damping rate. This remains a finite-dimensional diagonal result, not a theorem for coupled non-diagonal operators. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


### Stepwise Lyapunov energy monotonicity

The diagonal-mode feedback module now proves the one-step Lyapunov inequality as well: for constant readout and every mode factor `0 ≤ rᵢ ≤ 1` with `rᵢ ≠ 1`, the total squared deviation from the modewise equilibrium at step `n+1` is no greater than at step `n`. This is stronger in form than a bound only against the initial energy, while retaining the same finite-dimensional diagonal and constant-readout scope. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.

### Coupled finite-dimensional connection contraction

The vector feedback module now also defines a general finite real coupling matrix, its induced linear update, and the sum-of-squares connection energy. Off-diagonal matrix entries are permitted. Under an explicit one-step hypothesis that the matrix update contracts this energy by a factor q², it proves both one-step nonincrease when q² ≤ 1 and the iterated bound Eₙ ≤ q^(2n) E₀. This is a genuine coupled-matrix result, but the contraction inequality is an assumption: the module does not yet derive it from the paper's symmetric positive-definite stiffness matrix K, and it does not formalize the continuous trace-class ODE. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.

### Uniform stability with bounded forcing in a coupled connection system

The same module now defines a finite coupled recurrence with a time-dependent forcing vector. If every absolute row sum of the coupling matrix is bounded by r<1 and every forcing coordinate is bounded by C, it proves the time-uniform coordinate estimate `|aᵢ(n)| ≤ M + |λ|C/(1-r)` from the initial coordinate bound `|aᵢ(0)| ≤ M`. This permits off-diagonal coupling and time-varying forcing. Its stability condition is an absolute row-sum contraction in the sup norm; it is not yet derived from the symmetric positive-definite stiffness matrix in Theorem 11.1, nor does it prove the continuous-time estimate (114). The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.

The coupled forced-system result also now has a finite-time estimate: `|aᵢ(n)| ≤ rⁿ M + |λ|C Sₙ(r)`, where `Sₙ(r)` is the existing finite geometric-memory factor. The two terms separate the decayed initial condition from accumulated forcing. The uniform bound follows as a corollary when `0 ≤ r < 1`.

### Non-diagonal kernel–connection feedback with density invariants

`CRPCRD/FiniteVectorKernelConnectionDynamics.lean` now adds a second coupled model in which an arbitrary finite real matrix updates the connection vector and the current connection determines the phase of the next two-level density-state conjugation. It proves positive-semidefinite and unit-trace preservation at every finite step, identifies the connection trajectory with the general forced matrix recurrence, and imports the row-sum stability estimate to bound all connection coordinates when the state readouts are uniformly bounded. This closes the finite discrete coupling between the density state and non-diagonal connection modes. The state update is a commuting diagonal-Hamiltonian specialization, not a general noncommuting H(a). It remains distinct from the paper's continuous trace-class ODE and does not derive the row-sum condition from positive definiteness of K. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.

The non-diagonal coupled kernel–connection model now also has a concrete detector specialization. Each connection coordinate can be driven by the expectation of its own diagonal two-level observable. The readout bound is derived from the density type's positivity and unit-trace properties and a common coefficient envelope, so a separate trajectory-wise readout-bound hypothesis is no longer needed for this specialization. The resulting uniform connection estimate still requires the absolute row-sum contraction of the coupling matrix.

The coupled forced recurrence also has a finite-time initial-data sensitivity theorem. For two trajectories with the same forcing sequence, an initial coordinatewise difference bounded by M contracts to at most `rⁿ M` in every coordinate. This is a discrete Lipschitz estimate in the initial connection data under the row-sum condition; it does not yet cover perturbations of the density state or the forcing law itself.

### Positive diagonal stiffness: implicit-Euler contraction

The connection module now derives a strict damping factor from a positive diagonal stiffness coefficient: `rᵢ = 1/(1+τκᵢ)` for `τ>0` and `κᵢ>0`. It proves `0<rᵢ<1`, gives the exact `rᵢⁿ` mode solution, and establishes nonincrease of each mode's absolute value. This removes the free contraction-factor assumption in the diagonal positive-stiffness case. It does not establish the corresponding result for a general non-diagonal positive-definite matrix K; The repository-wide build at ed97643 passed with Lean 4.19.0 / Mathlib 4.19.0; subsequent code changes remain unverified pending the next full build.

The positive-diagonal result has been extended to the forced equation. The module defines the implicit-Euler step for `aᵢ' = -κᵢaᵢ + λjᵢ`, with the readout sampled at the previous time level. It proves the exact update and finite-time and uniform coordinate bounds for bounded readouts. Thus the discrete forced feedback estimate is now derived from positive diagonal stiffness, rather than from a separately supplied damping factor.


### General symmetric implicit connection energy

`CRPCRD/GeneralSymmetricImplicitConnection.lean` treats a self-adjoint positive-semidefinite linear operator on a real inner-product space, without diagonalizing it or imposing an absolute row-sum contraction. For an implicit-Euler resolvent relation (x=y+\\tau Ky), it proves the exact identity
`E_K(x) = E_K(y) + 2τ‖Ky‖² + τ² E_K(Ky)`,
where (E_K(z)=\\langle Kz,z\\rangle), and hence (E_K(y)≤E_K(x)) for (τ≥0). This is a general non-diagonal finite-step Lyapunov result. It does not construct the resolvent, establish a Euclidean operator-norm bound from the smallest eigenvalue, or prove the continuous trace-class ODE, global existence, uniqueness, or finite-time Lipschitz dependence in Theorem 11.1. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


The same general self-adjoint positive-semidefinite operator now also has an ambient Hilbert-norm estimate for the implicit step: `⟪y,y⟫ ≤ ⟪y+τKy,y+τKy⟫` for (τ≥0). The proof expands the squared norm and identifies the two cross terms by self-adjointness. This is the non-diagonal resolvent's finite-step nonexpansiveness statement; it is separate from the continuous semigroup estimate (114). The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


The general symmetric implicit-connection module also proves monotonicity of the resolvent relation and uniqueness of a solution for each fixed right-hand side, assuming a positive-semidefinite self-adjoint operator and (τ≥0). The uniqueness theorem is conditional on existence of the candidate solutions; it does not prove that a solution exists for every right-hand side. The continuous-time and trace-class parts of Theorem 11.1 remain open.

### Nonexpansiveness and right-hand-side stability of the general resolvent

`CRPCRD/GeneralSymmetricImplicitConnection.lean` now proves `‖dy‖ ≤ ‖dx‖` directly from the resolvent relation `dx = dy + τ K dy` for a positive-semidefinite operator and `τ ≥ 0`. Applying this to differences of two solutions gives a Lipschitz-one estimate with respect to the right-hand side, conditional only on the compared solutions existing. This strengthens uniqueness to quantitative stability; it still does not construct a solution for every right-hand side or establish the continuous-time estimate in Theorem 11.1. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.

The resolvent result is now stated directly for two candidate solutions: if `x₁ = y₁ + τKy₁` and `x₂ = y₂ + τKy₂`, then `‖y₁−y₂‖ ≤ ‖x₁−x₂‖`. Thus the right-hand-side Lipschitz estimate is explicit at the solution-pair level, not merely an estimate for an abstract difference relation. Existence for arbitrary right-hand sides remains unproved. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.

### Resolvent decay from a coercive stiffness bound

The general symmetric implicit module now proves a spectral-gap estimate without diagonalizing the operator. If `⟨Kz,z⟩ ≥ κ₀‖z‖²` with `κ₀>0`, then every solution of `x = y + τKy`, for `τ≥0`, satisfies `(1+τκ₀)‖y‖ ≤ ‖x‖`. This gives the implicit-step contraction factor `1/(1+τκ₀)` associated with a positive lower stiffness bound. The estimate is conditional on a solution of the resolvent equation; surjectivity and the continuous-time variation-of-constants estimate are still not established. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.

The coercive estimate is also iterated over an arbitrary discrete trajectory. If every step satisfies `uₙ = uₙ₊₁ + τKuₙ₊₁`, the module proves `(1+τκ₀)ⁿ‖uₙ‖ ≤ ‖u₀‖`. This yields geometric decay at every discrete time, with the rate derived from the coercivity lower bound rather than assumed as an independent contraction constant. It remains an implicit discrete-time theorem, not the continuous semigroup result.

### Finite-dimensional existence and uniqueness of the general resolvent

The general symmetric implicit connection module now defines the linear resolvent operator `Rτ = I + τK` and proves that, in a finite-dimensional real inner-product space, positive semidefiniteness of `K` and `τ≥0` make `Rτ` injective. The finite-dimensional theorem `LinearMap.injective_iff_surjective` then gives surjectivity. Consequently, for every right-hand side `x`, there exists exactly one `y` satisfying `x = y + τKy`. This closes the existence gap for the finite-dimensional implicit step, rather than merely proving uniqueness conditional on existence. The theorem does not establish surjectivity in infinite-dimensional Hilbert spaces, nor the continuous-time trace-class evolution of Theorem 11.1. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.

### Resolvent as an explicit linear equivalence

The finite-dimensional result is now packaged as `symmetricImplicitConnectionResolventEquiv`: the map `I + τK` is a linear equivalence under the positive-semidefinite hypothesis and `τ≥0`. Its inverse is the solution operator, and the module proves directly that this inverse is nonexpansive: `‖Rτ⁻¹x₁ − Rτ⁻¹x₂‖ ≤ ‖x₁−x₂‖`. This makes the finite-dimensional solution map an actual Lean object rather than only an existence theorem. The inverse stability is for the positive-semidefinite case; the coercive spectral-gap estimate gives the sharper decay bound for a positive lower bound. Infinite-dimensional surjectivity and continuous-time well-posedness remain open in this formalization. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.

### Sharp inverse-resolvent stability under coercivity

The finite-dimensional inverse resolvent now also has the sharper estimate `‖Rτ⁻¹x₁ − Rτ⁻¹x₂‖ ≤ ‖x₁−x₂‖/(1+τκ₀)` whenever `⟨Kz,z⟩ ≥ κ₀‖z‖²` with `κ₀>0`. The proof obtains positive semidefiniteness from the coercivity premise, applies the two-solution resolvent estimate to the difference, and divides by the strictly positive spectral-gap factor. This makes the finite-step contraction rate explicit at the solution-operator level.

### Constant-forcing convergence to an equilibrium

The general symmetric implicit module now handles a constant-forcing trajectory after subtracting an equilibrium `q`. For the recurrence `uₙ = uₙ₊₁ + τK(uₙ₊₁−q)`, it proves `(1+τκ₀)ⁿ‖uₙ−q‖ ≤ ‖u₀−q‖`. This is the coercive, constant-readout forced implicit-Euler case: the equilibrium offset decays geometrically without diagonalizing `K` or assuming a row-sum contraction bound. The result assumes an equilibrium is supplied and does not cover time-varying forcing or the continuous-time trace-class equation.

### Time-dependent forcing: finite-horizon variation-of-constants bound

The finite-dimensional implicit scheme now includes a bound for arbitrary time-dependent forcing increments. If `uₙ₊₁ = Rτ⁻¹(uₙ + τfₙ₊₁)`, the module proves `‖uₙ‖ ≤ ‖u₀‖ + τ∑ₖ₌₁ⁿ‖fₖ‖`. The proof uses nonexpansiveness of the inverse resolvent and the triangle inequality, so it does not require the forcing to be constant or to have a preselected equilibrium. This is a finite-horizon discrete variation-of-constants estimate; it is not yet the continuous-time integral estimate of Theorem 11.1.


### Sharp one-step estimate with time-dependent forcing

The coercive inverse-resolvent estimate is now applied directly to a forced step. For uₙ₊₁ = Rτ⁻¹(uₙ + τfₙ₊₁), the module proves ‖uₙ₊₁‖ ≤ (‖uₙ‖ + τ‖fₙ₊₁‖)/(1+τκ₀). Thus the homogeneous part contracts by the spectral-gap factor while the forcing contribution is attenuated by the same resolvent. This is a one-step finite-dimensional estimate; a fully iterated weighted discrete-convolution bound and the continuous-time formula remain separate targets. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


### Coercive discrete variation of constants with weighted forcing history

The general symmetric implicit module now iterates the coercive one-step estimate for arbitrary time-dependent forcing. With `ρ = 1/(1+τκ₀)`, it proves `‖uₙ‖ ≤ ρⁿ‖u₀‖ + τ∑ₖ₌₀ⁿ⁻¹ ρ^(n−1−k)‖fₖ₊₁‖` for `uₙ₊₁ = Rτ⁻¹(uₙ + τfₙ₊₁)`. Each earlier forcing increment is weighted by the number of subsequent implicit steps, while the initial state decays geometrically. This is the finite-dimensional discrete convolution form of variation of constants. It does not yet establish the continuous-time integral estimate or trace-class evolution in Theorem 11.1. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


### Cumulative coercive Lyapunov dissipation

The general symmetric implicit module now also proves a cumulative energy-loss estimate along an arbitrary implicit trajectory. Under self-adjointness and the coercivity bound `⟨Kz,z⟩ ≥ κ₀‖z‖²`, each step satisfies `2τκ₀‖uₙ₊₁‖² ≤ ‖uₙ‖²−‖uₙ₊₁‖²`. Summing gives `2τκ₀∑ₖ₌₀ⁿ⁻¹‖uₖ₊₁‖² ≤ ‖u₀‖²−‖uₙ‖²`. This is a discrete Lyapunov dissipation bound that controls the accumulated squared state, not only the endpoint contraction. It remains a finite-step result and does not establish the continuous trace-class dynamics. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


### Coercive discrete variation of constants with weighted forcing history

The finite-dimensional implicit scheme now has an iterated forcing estimate. With `ρ = 1/(1+τκ₀)`, it proves `‖uₙ‖ ≤ ρⁿ‖u₀‖ + τ∑ₖ₌₀ⁿ⁻¹ ρ^(n−1−k)‖fₖ₊₁‖`. Earlier forcing increments are attenuated according to the number of subsequent implicit steps. This is a discrete finite-dimensional convolution bound; it is not the continuous-time integral formula or trace-class evolution in Theorem 11.1. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.

### Cumulative coercive Lyapunov dissipation

Under self-adjointness and `⟨Kz,z⟩ ≥ κ₀‖z‖²`, each implicit step satisfies `2τκ₀‖uₙ₊₁‖² ≤ ‖uₙ‖²−‖uₙ₊₁‖²`. Summing gives `2τκ₀∑ₖ₌₀ⁿ⁻¹‖uₖ₊₁‖² ≤ ‖u₀‖²−‖uₙ‖²`. This controls the accumulated squared state along the discrete trajectory. It remains a finite-step result, not the continuous trace-class dynamics. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


### Sharp coercive forcing convolution

The discrete variation-of-constants estimate is now available in its sharp resolvent-weighted form. With ρ = 1/(1+τκ₀), the recurrence uₙ₊₁ = Rτ⁻¹(uₙ + τfₙ₊₁) satisfies ‖uₙ‖ ≤ ρⁿ‖u₀‖ + τ∑ₖ₌₀ⁿ⁻¹ρ^(n−k)‖fₖ₊₁‖. Unlike the earlier, deliberately looser estimate with exponent n−1−k, this bound retains the contraction factor from the step in which each forcing increment enters. It remains a finite-dimensional discrete estimate, not the continuous-time integral formula or trace-class evolution of Theorem 11.1. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


### Uniform bound for bounded time-dependent forcing

A further corollary now controls the entire forced trajectory uniformly in discrete time. If `‖fₙ‖ ≤ C` and the coercive implicit recurrence is `uₙ₊₁ = Rτ⁻¹(uₙ + τfₙ₊₁)`, then `‖uₙ‖ ≤ ‖u₀‖ + C/κ₀` for every n. The proof uses the one-step contraction factor `ρ = 1/(1+τκ₀)` and the balance `ρ(C/κ₀ + τC) = C/κ₀`. No summability of the forcing sequence is required. This is a finite-dimensional discrete bound; it is not the continuous trace-class evolution of Theorem 11.1. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


### Stability of two forced trajectories with common input

For two finite-dimensional coercive implicit trajectories driven by the same time-dependent forcing sequence, the difference contracts geometrically: `‖uₙ−vₙ‖ ≤ ρⁿ‖u₀−v₀‖`, where `ρ = 1/(1+τκ₀)`. The proof applies the sharp inverse-resolvent Lipschitz estimate to the two forced inputs; the common forcing cancels before the contraction estimate. This establishes stability with respect to initial data for the discrete forced system, without requiring diagonalization. It does not address perturbations of the forcing law or the continuous-time trace-class problem. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


### Input-to-state stability under perturbed forcing

The finite-dimensional coercive implicit scheme now compares two trajectories with different initial states and different time-dependent forcing sequences. With `ρ = 1/(1+τκ₀)`, it proves `‖uₙ−vₙ‖ ≤ ρⁿ‖u₀−v₀‖ + τ∑ₖ₌₀ⁿ⁻¹ρ^(n−k)‖fₖ₊₁−gₖ₊₁‖`. The estimate separates the decaying initial discrepancy from the resolvent-weighted history of input perturbations. It is a discrete finite-dimensional input-to-state stability result; it does not establish the continuous-time trace-class formula in Theorem 11.1. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


### Sharp uniform bound for diagonal implicit feedback

The diagonal specialization of Theorem 11.1 now has a closed-form
uniform bound. For mode stiffness κᵢ > 0 and time step τ > 0, the
implicit-Euler forcing radius simplifies exactly:
`|τ λ (1+τκᵢ)⁻¹| Cᵢ / (1−(1+τκᵢ)⁻¹) = |λ| Cᵢ/κᵢ`.
Consequently, a readout bounded by Cᵢ gives
`|aₙ,ᵢ| ≤ |a₀,ᵢ| + |λ| Cᵢ/κᵢ` at every discrete time. This removes
the apparent time-step dependence from the earlier geometric-series
bound and matches the scale of the continuous estimate (114) in the
diagonal case. It remains a discrete diagonal specialization; it
does not prove the general matrix-valued trace-class ODE theorem.
The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


### Exact response to constant readout

For a constant detector readout in each diagonal mode, the implicit-Euler
trajectory now has the closed form
`aₙ,ᵢ = ρᵢⁿ a₀,ᵢ + (λ jᵢ/κᵢ)(1−ρᵢⁿ)`, with
`ρᵢ = (1+τκᵢ)⁻¹`. Thus the discrete mode interpolates geometrically
between its initial value and the forced equilibrium `λjᵢ/κᵢ`.
This is an exact finite-mode identity, not a continuous-time solution
of the full coupled trace-class system. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


The constant-readout formula also identifies the exact stationary
case: when every initial mode is already `a₀,ᵢ = λjᵢ/κᵢ`, the entire
discrete trajectory remains at that equilibrium for all n. This is
an algebraic invariance result for the diagonal recurrence.


### Feature-space structure of weighted complex Gram kernels

The finite Gram-kernel formalization now records an explicit
factorization for nonnegative weighted sampling: the weighted kernel
is the Gram kernel of feature vectors multiplied by the square root
of their sample weights. It also proves invariance under arbitrary finite unitary changes of
feature basis, characterized by row orthonormality of the change-of-basis
matrix. Independent unit-modulus phases on individual feature coordinates
are the diagonal special case; the earlier common-phase result is a
further special case. The transformed kernel is also packaged with
a direct Hermitian positive-semidefinite proof. These are
finite-dimensional algebraic results and do not
establish the continuous-kernel or measure-convergence claims in
Proposition 4.3. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


### Existence and uniqueness of the finite multiview reconstruction

The positive-definite information operator is now shown to be
injective: a vector in its kernel would contradict strict positivity
of the quadratic form. Since the model is finite-dimensional and the
operator is an endomorphism, injectivity implies surjectivity.
Therefore every right-hand side has exactly one normal-equation
solution. Together with the existing strict objective expansion,
this supplies the existence side of the finite-dimensional
least-squares reconstruction. The visibility/ray construction of
the information operator remains outside this module. Lean build
verification is pending.

The formalization now also identifies that unique normal-equation
solution as the unique global minimizer of the quadratic objective;
thus the algebraic least-squares existence, characterization, and
uniqueness steps are connected in one theorem.


### Two-dimensional same-type return obstruction

The higher-dimensional result in `CRPCRD/FiniteGeneralDimensionalBivectorNoReturn.lean` generalizes the stabilizer proof from the fixed pair (e₀,e₁) to every distinct coordinate pair. For n ≥ 4, two complementary axes are constructed for each pair, and the alternating bilinear return is proved to vanish when equivariance holds for all distinct-axis coordinate-plane quarter-turns. This is still the coordinate model; the abstract exterior-power and oriented-isometry packaging remains open.


The alternating bilinear formulation of the n = 2 obstruction has
been added alongside the existing scalar-area presentation. Under
equivariance with the proper coordinate quarter-turn, the image of
the canonical oriented basis pair must be a fixed vector; the only
such vector is zero. Bilinearity and the coordinate basis expansion
then force the entire return map to vanish. This is the finite
coordinate version of the two-dimensional case of Theorem 13.4.
The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


The three-dimensional classification now also characterizes the
nonzero case: an equivariant bivector-to-vector map is nonzero exactly
when its scalar Hodge coefficient is nonzero. This completes the
nondegeneracy clause of the finite-coordinate SO(3) classification.
The Hodge scalar is now also proved unique, and injectivity of the
intertwiner is shown equivalent to a nonzero Hodge scalar. The
classification is therefore unique at the level of the finite
coordinate model.


### Finite-dimensional branch-weight theorem (Theorem 8.14)

The finite-dimensional complex inner-product-space version now discharges the unitary-transitivity premise internally. The one-dimensional local isometry is extended to a global linear isometric equivalence, so invariance under every unitary implies dependence only on norm. Combined with orthogonal additivity, nonnegativity, unit normalization, and an explicit orthogonal unit direction, the squared-radius additive equation yields `w(x) = ‖x‖²`. A separate dimension-at-least-two theorem now constructs the orthogonal unit direction internally from the finite-dimensional orthogonal-complement result, so that witness is not required as input in the dimension-bounded version. The infinite-dimensional unitary-extension case remains open. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


### Factorial-contrast residual error envelope

Proposition 14.1's finite four-cell contrast now has a deterministic absolute-error bound: the magnitude of the residual contrast is no greater than the arithmetic mean of the four corner residual magnitudes. This makes the algebraic cancellation result quantitative without assuming a statistical noise model. It is an exact finite-sample inequality, not an experimental uncertainty estimate.

A corollary now turns this into a uniform guarantee: if each of the four corner residuals is bounded in absolute value by ε, then the normalized contrast error is also bounded by ε. The same mean-corner and uniform-ε bounds are now proved for the full double-odd projection at arbitrary prepared-flow and loop amplitudes, not only the normalized loop settings ±1. The bilinear signal is also recovered exactly as k·s·A at arbitrary amplitudes; preparation-only and loop-only terms cancel, and the aligned-null case leaves only the residual double-odd component.


### Finite complete dephasing and loss of relational information

Added `CRPCRD/FiniteDiagonalDephasing.lean`, a finite-matrix formalization of the diagonal reduction in Theorem 9.7, equations (96)–(98). The map preserves every diagonal population, annihilates every off-diagonal relation, and is idempotent. A two-component pair of pure kernels has identical diagonal entries but different off-diagonal entries; its diagonal reductions therefore coincide although the original kernels differ. This gives an explicit finite witness that diagonal reduction is non-injective and loses relative-phase information. The witness uses equal-magnitude components with a relative sign, which is sufficient for the algebraic non-injectivity statement; the paper's normalized complex-phase example remains the cited presentation. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


### First variation of transverse shear

Added `CRPCRD/FiniteTransverseShearEvolution.lean` as a finite-coordinate counterpart of Proposition 22.9, equations (231)–(232). The cross-product representation of the Hodge-dual shear is expanded exactly under simultaneous finite increments of the density-gradient and phase one-form inputs. The identity separates the linear source term from the quadratic remainder. At a zero-shear state, the first-order coefficient is therefore the sum of the two input-variation contributions. This is an algebraic directional-variation theorem; it does not assert differentiability, existence, or stability of solutions to the coupled PDE. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


### Explicit transverse-shear creation source

Added `CRPCRD/FiniteTransverseShearCreation.lean`, formalizing the pointwise coordinate evaluation in Proposition 22.11, equations (234)–(239). For the Gaussian density gradient at the selected point and the gradient of the transverse potential (V(x,y,z)=λxy), the module computes the exact source vector ((0,0,λ/(ℏe))) and proves it is nonzero when (λ), (ℏ), and (e) are nonzero. This verifies the local algebraic source calculation only; the Schrödinger evolution and Madelung-equation derivation are not formalized here. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.

- `CRPCRD/FiniteOneCoordinateShear.lean` — Finite-coordinate formalization of Proposition 22.10 and the pointwise algebraic part of Theorem 22.13. It proves that when the density and gauge-invariant phase gradients share one coordinate direction, their cross-product shear vanishes for every value of time-dependent scalar slopes. It also proves that at a regular node, independent real- and imaginary-part gradients generate a nonzero direction orthogonal to both. Smooth level-set regularity and manifold geometry are not formalized.
- `CRPCRD/FiniteNodalVelocity.lean` — Finite Euclidean-coordinate formalization of the algebraic normal-velocity formula in Proposition 22.14. For independent real and imaginary gradients, it constructs the velocity orthogonal to the nodal direction and proves both differentiated nodal constraints. Smooth nodal-line existence, transport, and the full manifold statement are not formalized.
- `CRPCRD/FiniteAngularHodgeDegree.lean` — Finite degree formalization of Proposition 2.2. It separates angular parameter-space dimension from physical dimension and proves that an angularly indexed two-form family has one-form Hodge output at every direction exactly when the physical dimension is three (under dimension at least two). It also records the distinct dimensions of S¹, S², and SO(3) without treating them as physical dimensions.
- `CRPCRD/FiniteObservationFiberClosure.lean` — Set-theoretic formalization of Theorem 9.1. It proves that a deterministic evolution on the image of a readout exists exactly when states with equal current readouts have equal evolved readouts. It also proves the obstruction from a fiber collision with distinct futures, the injective-readout case, and identity evolution.
  The same module also formalizes Proposition 9.2: any predictor receiving only a shared readout for two states has worst-case target error at least half the distance between their two target values.
  The predictive-closure criterion is also extended from a single update to an arbitrary indexed family of admitted evolutions, with exact reduced dynamics required at every time.


### Finite-horizon nonlinear-memory sensitivity

`FiniteNonlinearMemory.lean` now also proves a finite-horizon perturbation bound when the two unresolved trajectories may start from different initial values. The bound separates the propagated initial discrepancy, `(|A|+Ly)^n D₀`, from the accumulated resolved-input discrepancy, represented by an exact finite geometric sum. Unlike the uniform contraction estimate, this finite-time statement does not require `|A|+Ly<1`; it only uses nonnegative Lipschitz constants and the stated uniform input bound. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.

Under the same strict contraction condition, a second estimate now allows a nonzero initial discrepancy bounded by D₀. The uniform bound becomes D₀ + (|B|+Lx)δ/(1−|A|−Ly), separating the initial-state contribution from the persistent input sensitivity.


### Discrete path reversal

`CRPCRD/FinitePullbackConnection.lean` now also defines path reversal and proves that the reversed path returns to its starting vertex. For an antisymmetric real edge connection, reversing a finite path negates its additive transport. This complements the existing gauge invariance, pullback, and path-concatenation laws. The result is a finite Abelian graph analogue, not a proof for smooth or non-Abelian connections. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


The discrete connection module also proves that traversing a finite path and then its reverse gives zero net transport. For an antisymmetric edge connection, transport around an oriented triangle equals the discrete triangle curvature and is invariant under exact gauge changes. These are finite Abelian graph identities; smooth Stokes theory and non-Abelian holonomy remain outside this module. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


`FiniteNodalVelocity.lean` now also proves uniqueness of the normal solution: any velocity satisfying both differentiated nodal constraints and orthogonality to the nodal tangent equals the constructed formula. This completes the finite pointwise algebraic uniqueness statement, but not smooth nodal-line existence or transport. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


### Nodal pair-creation normal form

`CRPCRD/FiniteNodalCreation.lean` formalizes the family ψₜ(x,y,z)=x²−t+iy from Proposition 22.16. It proves absence of nodes for t<0, a singular node at t=0, and two distinct branches x=±√t for t>0 with opposite transverse Jacobian signs. The complete three-dimensional zero-set classification is also proved: the longitudinal coordinate is unrestricted, the branch separation is exactly 2√t, and the product of the two transverse Jacobians is −4t. These are exact identities for the displayed normal form; global topological degree balance and derivation from physical dynamics remain outside the formalization. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


### Finite winding and circulation

`CRPCRD/FiniteWinding.lean` now also formalizes a finite sampled-path circulation. It separates the lifted phase increment, scaled by ℏ/m, from the sampled connection transport; under a finite winding label N, the phase contribution is exactly (ℏ/m)·2πN. A further equivalence identifies the finite winding label exactly with the endpoint-difference condition for the real-valued phase lift. This remains a finite sampled-path statement, not a construction of the degree of a continuous circle-valued field. This is the discrete analogue of equation (251), not the smooth Stokes/curvature-flux statement or a proof of continuous topological degree. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


The nodal normal-form module has also been strengthened with an exact existence criterion: a transverse zero exists precisely when the parameter is nonnegative. Every zero is classified as the singular origin at the critical parameter or one of the two distinct square-root branches after it. This completes the algebraic classification of the displayed finite normal form, without extending it to a global continuous-field degree theorem. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


For constant state readout (J), `FiniteUnitaryFeedback.lean` now gives the exact connection trajectory: it approaches the algebraic equilibrium (lambda J/(1-r)) through a deviation multiplied by (r^n) after (n) updates. This is an exact discrete recurrence result, not a solution of the continuous trace-class feedback equation.


The discrete connection formalization now makes the pullback holonomy relation explicit: a path transported with the pulled-back connection has the same additive transport as its image path, and exact gauge changes do not alter closed-path holonomy. This is the finite path-level counterpart of Proposition 11.2; the smooth differential-form statement remains outside the current formalization.


The constant-readout result also gives the exact absolute error from equilibrium. When (0 le r < 1), that error is nonincreasing and equals (r^n) times its initial value after (n) steps. This is a contraction result for the finite scalar recurrence only.


The finite feedback evolution now also has an accumulated-phase theorem: after (n) updates, the density state is the initial state conjugated by the sum of all connection-dependent phase increments. This records the exact composition of the finite unitary updates.


For the created pair, the two signed transverse Jacobians sum exactly to zero and have equal absolute magnitude. This is the local orientation-balance identity of the normal form, not a global degree theorem for arbitrary fields.

- CRPCRD/GeneralCocycleGluing.lean — Algebraic extension of Proposition 4.4 to an arbitrary (not necessarily finite) index type and an arbitrary group of transition factors. The cocycle composition law gives an exact factorization through any chosen reference index; it also forces identity diagonal transitions and inverse transitions in opposite directions. Compatible local representatives are reconstructed from their value at the reference index. The reference potential represents every transition as an ordered ratio; any two potentials for the same transition system differ by a common right factor, and changing the reference index changes the potential by such a factor. This removes the finite-index restriction from the pointwise algebraic statement, but it does not construct a topological open cover, continuous transition functions, a line bundle, or a sheaf gluing theorem. The declarations for the potential representation were moved inside the module namespace to correct their scope. The new module has not yet been checked by a local Lean build.


### Group-valued transported relational comparison

`CRPCRD/GeneralTransportedRelationalComparison.lean` formalizes an algebraic extension of the gauge-invariant transported two-point comparison in the omnidirectional paper, Section 8.2, Proposition 8.3, equation (60). It allows an arbitrary group-valued edge transport and vertex-dependent gauge action. The path transport transforms by the gauge factors at its endpoints, and the transported comparison is invariant under the simultaneous change of representatives and connection. This is a finite-path group-algebraic theorem; it does not construct a continuous Hermitian line bundle, smooth connection one-form, or the continuum holonomy ratio in equation (61). The repository-wide build at ed97643 passed with Lean 4.19.0 / Mathlib 4.19.0; subsequent code changes remain unverified pending the next full build.


### Group-valued pullback of finite-path transport

`CRPCRD/GeneralGroupTransportPullback.lean` formalizes a finite-path group-valued analogue of Proposition 11.2, equations (117)--(119). Pulling back an edge transport along a map of vertex sets commutes with gauge transformation and composition, and transport along a pulled-back path equals transport along the mapped path. This is not a construction of smooth one-forms, exterior derivatives, or continuum holonomy.


### Finite non-Abelian triangular holonomy

`CRPCRD/GeneralGroupTriangleHolonomy.lean` defines the holonomy of
an oriented finite triangle i → j → k → i for arbitrary group-valued
edge transport. It proves closedness, conjugation at the base vertex
under gauge transformation, compatibility with pullback, and the
corresponding conjugation law when both the connection and gauge field
are pulled back. It also proves the cyclic basepoint-change
identities: moving the base vertex conjugates the triangle holonomy by
the transport along the intervening edge or two-edge path. Reversing
the orientation inverts the holonomy when reverse-edge transports are
inverses. These are finite non-Abelian graph identities, not the smooth
curvature 2-form, exterior derivative, surface integral, or a continuum
non-Abelian Stokes theorem. The repository-wide build at ed97643 passed with Lean 4.19.0 / Mathlib 4.19.0; subsequent code changes remain unverified pending the next full build.


The pullback module also proves that a closed finite path remains
closed under the vertex map, and that gauge-transformed transport along
the pulled-back closed path is conjugated at the mapped base vertex.
These are finite-path endpoint and gauge identities only.



### Complete finite nodal-velocity parametrization

`FiniteNodalVelocity.lean` now proves the tangential freedom stated
after equations (246)--(247) of Proposition 22.14. Under independence
of the two spatial gradients, every velocity satisfying both
differentiated nodal constraints decomposes into the specified normal
velocity and a unique scalar multiple of the nodal tangent. The scalar
is recovered by projection onto the nonzero tangent. This remains
pointwise Euclidean algebra and does not prove a smooth nodal-set
existence theorem or a time-dependent flow. Lean build verification
remains pending.


### Functoriality of group-valued path transport

`CRPCRD/GeneralGroupTransportPullback.lean` now also proves that
finite-path transport is compatible with composition of vertex maps:
pulling an edge transport back along a composite map gives the same
path transport as applying the two pullbacks successively. This is an
algebraic consequence of the edge-level composition identity. It does
not extend Proposition 11.2, equations (117)--(119), to smooth
pullbacks or exterior differentiation. Lean build verification remains
pending.


### Uniqueness of the nodal tangential coefficient

`FiniteNodalVelocity.lean` now states the uniqueness of the
tangential coefficient separately. Whenever a velocity is represented
as the normal velocity plus a scalar multiple of the nodal tangent,
that scalar equals the projection coefficient defined in the module.
The proof uses orthogonality of the normal component and non-vanishing
of the regular nodal direction. This remains pointwise Euclidean
algebra for Proposition 22.14 and does not prove existence of a
smooth time-dependent nodal line. Lean build verification remains
pending.


### Discrete curvature cancellation on a tetrahedral boundary

`FinitePullbackConnection.lean` now proves that the alternating sum
of the discrete curvatures on the four oriented triangular faces of a
tetrahedron is zero. This is the finite simplicial identity
\(\partial^2=0\), expressing a discrete Stokes/Bianchi-type
consistency law. Compatibility with vertex-map pullback and invariance
under exact discrete gauge transformations are also formalized. This
is not Stokes' theorem for differential forms on a smooth manifold and
does not establish a continuum surface-integral identity.


A further theorem shows that, for an antisymmetric edge connection,
the alternating sum of the four triangular loop transports on a
tetrahedral boundary is zero. This is the path-integral formulation
of the finite simplicial boundary identity, not a proof of the
continuum Stokes theorem relating smooth curvature and boundary
line integrals.


### Global conservation from the finite Hermitian current

`CRPCRD/FiniteHermitianCurrent.lean` now derives vanishing of the
total instantaneous vertex-density derivative from the local discrete
continuity equation and Hermiticity of the coupling matrix. The proof
sums the local balance law over all vertices; antisymmetry cancels the
internal edge-current contributions. This is a finite-graph result,
not a continuum norm-conservation theorem for a differential
evolution equation. The repository-wide build at ed97643 passed with Lean 4.19.0 / Mathlib 4.19.0; subsequent code changes remain unverified pending the next full build.


### Finite-region boundary-flux conservation

`CRPCRD/FiniteContinuity.lean` now defines the outward current
across the cut of an arbitrary finite vertex region. For an
antisymmetric edge current, all contributions from edges internal to
the region cancel, so the sum of density derivatives inside the
region equals the negative outward boundary flux. This is a finite
control-volume conservation identity; it does not claim a continuum
divergence theorem or resolve boundary conditions for the smooth
field theory.


The finite-region identity is also specialized to the Hermitian
quantum current in `FiniteHermitianCurrent.lean`: the density-rate
sum over any chosen vertex region equals the negative current crossing
its boundary. The Hermitian assumption supplies the antisymmetry
needed for cancellation of internal edges.


### Further quantitative consequences of the nodal pair normal form

The finite normal-form development now also records that the squared separation of the two regular branches is exactly (4t), and that the absolute transverse Jacobian on either branch is (2\sqrt t). A further identity equates the signed Jacobian product with the negative squared branch separation. These are exact consequences of the displayed normal form, not a general theorem about arbitrary nodal sets or global topological degree.

### Endpoint-preserving perturbations and circulation

The finite winding module now proves that an endpoint-preserving perturbation leaves the covariant circulation unchanged when the sampled connection is fixed. It also proves the equivalence of the finite winding label before and after such a perturbation. These results concern real-valued phase lifts on a finite sampled path; they do not construct the degree of a continuous circle-valued map.


### Linearity and composition laws for finite operators

The finite vector-calculus module now records additivity and real homogeneity of the discrete curl and divergence. The discrete connection module also proves additivity and scalar homogeneity of path transport and triangle curvature with respect to the connection. These are linear-operator/cochain properties of the finite model; they do not introduce continuum differential forms.

### Algebra of finite winding labels

The sampled phase-increment sum is additive under pointwise addition of lifted paths. Consequently, finite winding labels add under addition of phase lifts and change sign when the lifted path is negated. This is an algebraic statement for real-valued finite lifts, not a construction of the degree of a continuous map from a circle to a circle.


### Secant dynamics of the nodal-pair normal form

`FiniteNodalCreation.lean` now proves exact finite-difference formulas for both regular branches at any two distinct positive parameter values. The positive and negative branches have equal-magnitude, opposite secant slopes, with magnitude given by the reciprocal of the sum of the two square-root scales. It also proves that the product of the absolute transverse Jacobians equals the squared separation of the branches. These identities sharpen the quantitative analysis of the displayed normal form; they do not assert differentiable branch dynamics for general nodal sets. The repository-wide build at ed97643 passed with Lean 4.19.0 / Mathlib 4.19.0; subsequent code changes remain unverified pending the next full build.


### Complementary-region flux balance

`FiniteContinuity.lean` now proves that, for an antisymmetric finite edge current, the outward flux of a region is the negative of the outward flux of its complement. The density-rate sums over the two complementary regions therefore cancel exactly. This makes the partition form of finite global conservation explicit; it remains a finite-graph statement rather than a continuum boundary theorem. The repository-wide build at ed97643 passed with Lean 4.19.0 / Mathlib 4.19.0; subsequent code changes remain unverified pending the next full build.


### Orientation and uniqueness identities

The discrete connection module now records orientation reversal and cyclic invariance of triangle curvature, together with vanishing curvature for a degenerate triangle under edge antisymmetry. The finite winding module proves uniqueness of the integer label and invariance under a constant phase offset. The arbitrary-index cocycle module additionally proves the reverse transition product identity and uniqueness of compatible local representatives once their value at a reference index is fixed. These are algebraic/discrete consequences and do not assert the corresponding smooth bundle or continuous-degree theorems. The repository-wide build at ed97643 passed with Lean 4.19.0 / Mathlib 4.19.0; subsequent code changes remain unverified pending the next full build.


## Further group-valued path identities

- `CRPCRD/GeneralGroupPathLaws.lean` — Extends the finite non-Abelian transport model with the inverse law for reversed paths, identity transport for a path followed by its reverse, ordered composition of closed-loop holonomies, and composition/reversal laws for transported relational comparisons. The multiplication order is stated explicitly to respect the convention that the first traversed edge acts first. These remain finite algebraic path identities; continuum parallel transport and Stokes' theorem are not claimed.


- `CRPCRD/FiniteNodalVelocity.lean` — Extends the finite-coordinate model of Proposition 22.14. It proves that adding an arbitrary tangential velocity preserves both differentiated nodal constraints, that the tangential coefficient shifts by exactly the added amount, and that removing the tangential projection recovers the unique normal velocity.
- `CRPCRD/FiniteWinding.lean` — Defines phase increments on finite intervals with arbitrary starting indices and proves telescoping and subdivision identities. Integer winding labels on consecutive segments add to the label on the combined interval. This is a finite sampled model of real-valued phase lifts, not the topological degree of a continuous circle-valued map.


- `CRPCRD/FiniteWinding.lean` — Adds arbitrary-start finite connection increments and covariant circulation. It proves exact subdivision of connection transport and additivity of covariant circulation across consecutive path segments, including the expression in terms of the sum of the two integer winding labels. This remains a finite sampled phase-lift and edge-increment model.


## Reference potentials and non-Abelian triangle orientation

The arbitrary-index transition module now makes the reference-potential representation explicit: every transition is the ordered ratio of two values of a reference-index potential. Conversely, transitions constructed from any group-valued potential satisfy the cocycle composition law. The reference potential is independent of the chosen reference index up to a common right factor, and any two potentials representing the same transition system differ by such a factor. The triangle-holonomy module also records how cyclic changes of base vertex act by edge-transport conjugation and how reversing triangle orientation inverts holonomy when reverse edges carry inverse transports. These are algebraic finite-index/group identities, not continuous bundle or differential-form results. The repository-wide build at ed97643 passed with Lean 4.19.0 / Mathlib 4.19.0; subsequent code changes remain unverified pending the next full build.


## Cancellation of finite path backtracks

The group-valued path module now proves that inserting an immediately reversed edge pair at the endpoint of a finite path leaves its ordered transport unchanged. The corresponding transported relational comparison is also unchanged. The result is conditional on reverse-oriented edges carrying inverse group elements; it is a finite path-reduction identity, not a statement about arbitrary continuous path homotopies. The repository-wide build at ed97643 passed with Lean 4.19.0 / Mathlib 4.19.0; subsequent code changes remain unverified pending the next full build.


## Internal backtrack reduction

The additive and non-Abelian finite-path modules now prove cancellation of an immediately reversed edge pair inserted at any internal vertex, not only at the final endpoint. The non-Abelian result also preserves the endpoint and the transported relational comparison. The hypotheses explicitly require antisymmetric additive edge values or inverse-valued reverse group edges. This is a local finite-path reduction rule; it does not identify arbitrary homotopic continuous paths. The repository-wide build at ed97643 passed with Lean 4.19.0 / Mathlib 4.19.0; subsequent code changes remain unverified pending the next full build.


The internal backtrack reduction is also recorded at the level of path endpoints and closed-loop holonomy: inserting the spur preserves the endpoint, and therefore preserves closedness and the based loop transport whenever the original path is closed.


### Nodal-pair balance and general Hodge degree
- `CRPCRD/FiniteNodalDegreeBalance.lean` — Extends the explicit normal form of Proposition 22.16. It proves exact cancellation of the two regular branches' signed transverse Jacobians, equal speed magnitudes, the reciprocal square-root speed scale obtained from the branch constraint, and cancellation of the two branches' secant slopes between any two positive parameter values. These are identities for the displayed normal form, not a general moving-nodal-line theorem or global topological degree conservation.
- `CRPCRD/GeneralHodgeDegree.lean` — General natural-number degree bookkeeping for the Hodge complement of a k-form in n dimensions. It proves degree-complement involution, the same-degree condition n=2k, the three-dimensional two-form-to-one-form criterion, and the seven-dimensional degree-five contrast. It does not construct the geometric Hodge-star operator.


### Path-transported relational kernels
- CRPCRD/GeneralPathTransportedKernel.lean — A group-valued finite-path formalization of Definitions 8.2 and Proposition 8.3. It proves exact gauge invariance of the path-declared two-point relation, its ordered factorization under path concatenation, inversion under path reversal, and the conjugated-holonomy form for closed paths. This remains an algebraic finite-path model, not continuum bundle or differential-form theory.

### Finite simplicial curvature and boundary cancellation

- `CRPCRD/FiniteSimplicialCurvature.lean` — Defines oriented triangle curvature as the sum of an edge connection and proves exact gauge invariance, compatibility with vertex-map pullback, and orientation reversal under antisymmetry. It also proves cancellation of the alternating sum over the four faces of a tetrahedron. These are finite simplicial cochain identities related to the circulation-curvature and pullback statements in Propositions 22.17 and 11.2. They do not formalize differential forms, the continuum Stokes theorem, or continuum holonomy.

### Quadrilateral triangulation and closed-path holonomy

- `CRPCRD/FiniteSimplicialCurvature.lean` now proves that the boundary circulation of a quadrilateral is recovered from either of its two diagonal triangulations, and hence that the summed triangle curvature is independent of the chosen diagonal. It also exposes gauge invariance of additive holonomy on an arbitrary finite closed path. These are finite cochain identities, not a continuum Stokes theorem.


### Non-Abelian quadrilateral holonomy subdivision

- `CRPCRD/GeneralGroupQuadrilateralHolonomy.lean` — Defines based holonomy around an oriented four-edge loop and proves that it factors, in the correct non-commutative order, into the two based triangular holonomies formed by a chosen diagonal. It also proves base-vertex gauge conjugation, compatibility with pullback along a vertex map, and compatibility of the diagonal factorization with pullback. The reverse-edge inverse law is an explicit hypothesis. This is a finite graph identity; it is not a continuum non-Abelian Stokes theorem or a smooth surface-holonomy construction. The repository-wide build at ed97643 passed with Lean 4.19.0 / Mathlib 4.19.0; subsequent code changes remain unverified pending the next full build.


The same quadrilateral module also proves the second diagonal factorization. For the diagonal j--l, the triangle based at j must first be transported back to the quadrilateral base vertex i; the resulting conjugation by the edge transport i → j is retained explicitly. This makes the non-Abelian order and basepoint dependence visible rather than incorrectly treating holonomies as commuting scalars.


The non-Abelian quadrilateral results now include pullback compatibility for both diagonal subdivisions, including the basepoint-conjugation correction in the j--l decomposition. Gauge conjugation of the quadrilateral holonomy is also shown to commute with pullback of the edge and gauge data. These are still identities for finite vertex maps and group-valued edge transports, not a construction of smooth principal bundles or differential-form curvature.

### Continuous real one-form pullback

`CRPCRD/GeneralOneFormPullback.lean` formalizes the Fréchet-calculus part of Proposition 11.2, equation (118). Real one-forms are represented by pointwise continuous linear functionals, and pullback is defined by composition with the Fréchet derivative. The module proves additivity, real scalar homogeneity, vanishing on the zero form, the explicit affine pullback formula, functoriality under composition, and the exact gauge-shift identity q*(A + dχ) = q*A + d(χ ∘ q), under the stated differentiability assumptions. This is a continuous-calculus result rather than a finite graph identity. It does not yet define the exterior derivative of a general one-form, curvature, loop or surface integration, principal bundles, or Stokes' theorem; equation (119) and the curvature equality in (118) remain unformalized.


A source-order review also corrected the declaration order in `GeneralGroupTransportPullback.lean`: the general pullback gauge-covariance theorem now precedes the closed-loop corollary that uses it. This is a Lean declaration-scope correction; the theorem statements and assumptions are unchanged.


The closed-path pullback result was tightened to return both facts it names: the mapped path is closed at the mapped basepoint, and its ordered transport equals the transport along the image path. The previous statement only returned the transport equality and did not use its closedness premise.


### Continuous real two-form pullback

`CRPCRD/GeneralTwoFormPullback.lean` represents a continuous real two-form as a continuous alternating bilinear map. It defines pullback by applying the Fréchet derivative to both tangent-vector arguments, proves the evaluation formula, additivity and real scalar homogeneity in the form, vanishing on the zero form, an explicit affine pullback formula, scalar homogeneity and the zero-form law on the degree-two interface, and functoriality under composition of differentiable maps. This advances the continuous geometry beyond the one-form pullback module. It still does not define the exterior derivative of a general one-form or prove that a connection's curvature is its exterior derivative; therefore it does not yet establish the paper's full curvature pullback identity or holonomy equality.


The continuous differential-form pullback module has also been generalized from degree two to arbitrary finite degree. `RealDifferentialForm E k` and `pullbackDifferentialForm` represent k-forms as continuous alternating k-linear maps and pull them back by applying the Fréchet derivative to every argument. The evaluation, additivity, and composition laws are proved for every finite degree; the degree-two interface remains available as the curvature-oriented specialization. This is still only the pullback operation: no exterior derivative, curvature-from-connection theorem, or holonomy integral is claimed.


### Coordinate exterior derivative of a one-form

`CRPCRD/CoordinateExteriorDerivative.lean` defines the antisymmetrized Fréchet derivative of a real one-form,
`(D A(x)[u])(v) - (D A(x)[v])(u)`. It proves antisymmetry, vanishing on repeated tangent vectors, additivity and real homogeneity in both tangent arguments, and vanishing for constant one-forms. This is a pointwise coordinate-free formula for the first exterior derivative. It also proves (d(d\\chi)=0) for C² potentials, exact-gauge invariance, and pullback naturality for affine maps. General nonlinear pullback naturality, Stokes' theorem, and the curvature identity for a general bundle connection remain outside scope.


For potentials of class C², the module now also proves the local identity (d(d\\chi)=0): the exact one-form (d\\chi) has zero exterior derivative because the second Fréchet derivative is symmetric. This is a genuine second-derivative result, not merely a formal cancellation.

The module additionally proves local abelian gauge invariance: adding the exact one-form (d\\chi) to a differentiable one-form (A) leaves the antisymmetrized derivative unchanged, provided the potential is C² and its exact one-form is differentiable at the point. The proof reduces the added term to the symmetry of the second Fréchet derivative.

### Local abelian curvature package

`CRPCRD/CoordinateAbelianCurvature.lean` packages the antisymmetrized Fréchet derivative as the local curvature of an abelian connection potential. It exposes the alternating and bilinear laws in both tangent arguments and proves additivity in the potential, vanishing for exact C² potentials, vanishing for constant potentials, and invariance under a C² exact gauge shift. The result is local on real normed spaces; it proves curvature pullback naturality for affine maps, including continuous linear maps, and closure of pulled-back exact one-forms under the stated C² condition. It does not construct a principal-bundle connection or prove general nonlinear curvature pullback naturality, Stokes' theorem, or integrated holonomy. The module has not yet been build-verified with the pinned Lean toolchain.


- `CRPCRD/FinitePairwiseKernelCounterexample.lean` — a concrete two-point counterexample relevant to Proposition 12.2. The kernel is defined on every ordered pair, is Hermitian, and has unit positive diagonal, but its sesquilinear quadratic form equals −2 on the coefficient vector (1,−1). Thus pairwise availability and Hermiticity alone do not imply positive semidefiniteness. This is a finite admissibility counterexample, not a statement that every physically constructed relation kernel fails positivity. The new module has not yet been build-verified with Lean 4.19.0.


- `CRPCRD/FinitePairwiseCocycleCounterexample.lean` — a three-index group-valued example for Proposition 12.2. Every ordered pair is assigned a transition, diagonal transitions are identities, and every off-diagonal transition is non-identity. The triple-composition (cocycle) law nevertheless fails. This isolates cocycle consistency as a requirement independent of merely having pairwise data. The example uses the permutation group of a three-element set and a fixed transposition; it is not a model of a continuous line bundle. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


- `CRPCRD/TypedLocalToGlobalClosure.lean` — a type-explicit model of the update chain in equation (120) and the type-compatibility requirements in Definition 12.1. Extraction, promotion, optional embedding into the evolution domain, and evolution are separate typed maps. The complete update is proved covariant when every stage is covariant. The type signature prevents a promoted object from being supplied to an evolution with an incompatible input type. This is an abstract composition theorem; it does not construct a physical promotion map or prove analytic well-posedness. Build verification with Lean 4.19.0 is pending.


The finite admissibility counterexamples also separate local entrywise conditions from global constraints: the two-point kernel has strictly positive entries and positive diagonal but is not positive semidefinite, while the three-index permutation transition data are symmetric under pair reversal but violate triple cocycle composition.

### Linear operations on abelian connection potentials

CRPCRD/CoordinateAbelianCurvature.lean additionally proves that negating a differentiable connection potential negates its local curvature, and that subtracting two differentiable potentials subtracts their curvatures. Together with the existing addition law, this records the real-linear behavior of the local abelian curvature in its connection-potential argument. These remain pointwise Fréchet-calculus identities; affine curvature pullback naturality is proved in the coordinate curvature module, while integration and holonomy remain outside scope.


The finite Hermitian-current development also proves that the flux across a region boundary reverses sign when the region is replaced by its complement, and that the instantaneous density-rate sums of the two complementary regions cancel. These are partition-level consequences of the finite discrete continuity equation; they are not a continuum PDE proof.


### Global functoriality of continuous pullbacks

The one-form and arbitrary-degree differential-form pullback modules
now lift their pointwise composition identities to equalities of
whole form fields when both maps are globally differentiable. This
field-level interface is useful for subsequent derivative arguments:
it avoids treating a pointwise identity as though it were already an
identity between fields. The result remains a pullback-functoriality
statement and does not assert commutation with exterior differentiation.
The new declarations were included in the successful repository-wide build at ed97643; subsequent code changes remain unverified pending the next full build. with Lean 4.19.0.


### Field-level exact-gauge pullback identities

The one-form module now provides global field equalities for pullbacks
of exact one-forms and for exact gauge shifts, assuming the map and
potential are globally differentiable. The exact-form closure result
uses the field-level chain-rule theorem directly before differentiating
the resulting one-form. This makes the equality scope explicit and
avoids relying on a pointwise identity as a field identity.


### Field-level affine pullback formulas

The affine pullback formulas for one-forms and arbitrary finite-degree
forms are now also available as equalities of complete fields, rather
than only pointwise statements. The affine map's translation affects
the base point, while its fixed linear part acts on tangent arguments.
These are structural identities for pullback; they do not extend the
exterior-derivative naturality theorem beyond the affine case.


### Field-level linearity of continuous pullback

The one-form and arbitrary finite-degree pullback interfaces now expose
additivity, real scalar homogeneity, and zero preservation as equalities
of complete fields. Alongside the previously added field-level identity,
composition, exact-gauge, and affine formulas, this gives a consistent
field-level algebraic interface for subsequent differential-form work.
These identities concern pullback itself and do not claim the missing
nonlinear exterior-derivative or holonomy theorems.


### Specialized degree-two field interface

The degree-two curvature pullback alias now mirrors the arbitrary-degree
interface at field level: composition, additivity, scalar homogeneity,
zero preservation, and identity-map invariance are exposed directly
for `RealTwoForm`. This keeps the curvature-facing API usable
without repeatedly unfolding the arbitrary-degree specialization.


### Constant-map and identity laws for arbitrary-degree pullbacks

The arbitrary finite-degree pullback interface now includes both
identity-map invariance and vanishing under a constant map, with
field-level versions of each result. The constant-map result follows
from the zero Fréchet derivative. These are pointwise structural
pullback laws; the module does not impose base-point continuity on
the form field and does not prove exterior-derivative naturality.
The additions were included in the successful repository-wide build at ed97643; subsequent code changes remain unverified pending the next full build.


### Degree-two identity and constant-map pullback laws

The specialized degree-two interface now exposes pointwise identity
invariance and vanishing under a constant map, as well as a
field-level constant-map theorem. These are direct specializations
of the arbitrary-degree results and introduce no additional
regularity or curvature claims. The declarations have not been
build-verified with Lean 4.19.0.


### Build-error corrections (2026-12-13)

The arbitrary-degree and degree-two form aliases now explicitly include
the base-point argument, so a differential form is a field assigning
a continuous alternating multilinear map to each point. The one-form
exact-pullback and composition proofs now explicitly close the
continuous-linear-map application goals after the Fréchet chain rule.
These changes address the corresponding diagnostics recorded in
`error/error.md`; a fresh Lean build is still required.


### Additional Lean build repairs (2026-12-13)

The discrete path module now avoids using an antisymmetry rewrite as
a global simplifier rule in the internal-spur proof, preventing
recursive rewriting. The nonlinear unresolved-memory step now uses
the two-input type of its nonlinear term consistently
(`ℕ → ℝ → ℝ → ℝ`). Several Lean-reserved or unsupported identifier
spellings were also replaced with ordinary identifiers in the
spectral, density-readout, stereo-disparity, and implicit-connection
modules. These changes target diagnostics in `error/error.md` and
still require a fresh build.


- `CRPCRD/FiniteGraphSchrodingerPropagation.lean` — Section 12, Propositions 12.2–12.4 of the first paper. In addition to the finite Hermitian-current conservation and regional-balance results, the module now explicitly defines the finite undirected weighted graph in equation (133): symmetric nonnegative couplings supported on adjacent vertices, real on-site potential, Hamiltonian diagonal `Vᵢ + ∑ₖ κᵢₖ`, and off-diagonal `−κᵢⱼ`. The diagonal includes the weighted graph-Laplacian degree term; self-couplings vanish by irreflexivity. The positive-ℏ-scaled generator is connected to the general Hermitian results and its edge current is identified with equation (134). The matrix-power graph-distance vanishing result remains. The finite matrix-exponential entry identity (138) is now formalized: `Matrix.tsum_apply` extracts the coefficient, `Summable.sum_add_tsum_nat_add` splits off the finite prefix, and the graph-distance power-vanishing theorem removes that prefix. The norm is explicitly Mathlib's L-infinity induced operator norm, equal to the maximum absolute row-sum norm; `Matrix.norm_apply_le_norm` and `norm_pow` provide the entry and power estimates. The paper states `‖H‖ ≤ M` but does not further specify the operator-space norm in Proposition 12.4; the implementation explicitly chooses Mathlib's L-infinity induced operator norm (maximum absolute row-sum norm) using `Matrix.Norms.Operator`. Equation (139) is now formalized by `finiteGraphP124_real_factorial_tail_le_exp` and `finiteGraphP124_schrodingerPropagator_norm_le`. The propagator is defined with exponent `A = −i(t/ℏ)H`, assumes `ℏ > 0` and `‖H‖ ≤ M`, and yields `exp(|t|M/ℏ)(|t|M/ℏ)^r/r!` for graph distance `r`. The scalar proof uses `Nat.factorial_mul_factorial_dvd_factorial_add`, `Summable.tsum_le_tsum`, `Summable.tsum_mul_left`, `Real.summable_pow_div_factorial`, `Real.exp_eq_exp_ℝ`, and `NormedSpace.exp_eq_tsum_div`. Proposition 12.5's continuum limit is excluded. The new additions remain unverified pending the next full build.

## Second batch — finite multiview ray reconstruction (in progress)

CRPCRD/FiniteMultiviewRayReconstruction.lean is the finite Fin n-camera, ℝ³ specialization of Section 6 of the second paper (Definition 6.1, Proposition 6.2, Definition 6.3, and Theorem 6.4). It defines the calibrated unit-ray transverse projector P_q = I - r_q r_qᵀ, the ray residual, the visibility-weighted least-squares objectives, and the information/right-hand-side expressions in equations (45) and (48). Visibility probabilities π_q ∈ [0,1], transverse precision operators W_q, and calibrated transverse corrections e_q are represented separately; π_q = 0 removes a certified-occluded view.

The conditional normal-equation uniqueness theorems reuse FiniteMultiviewPromotion and require self-adjointness and positive definiteness of the assembled information operator. The coercive squared-error theorem uses an explicit lower spectral bound m; the equation-(51) forcing vector is defined explicitly. The finite Gaussian covariance operator is defined as the inverse information operator and its inverse identity is proved.

This batch is not complete yet. The proof that the ray-residual objectives expand to the declared normal equations, derivation of positive definiteness from a geometric ray-coverage condition, the identification of m with the smallest eigenvalue, and the Gaussian likelihood/covariance derivation remain open. The error bound is currently formalized in squared-norm/coercivity form. The new module and root import have not been build-verified; no claim is made that the full Theorem 6.4 has been completed.


### Second batch — follow-up proof work (pending Lean build)

The finite multiview module now includes exact expansions of the two residual objectives. Equation (44) is expressed as the normal-equation quadratic plus the explicit constant
`Σ_q w_q ‖P_q c_q‖²`. Equation (47) is expressed as the visibility-weighted normal-equation quadratic plus
`Σ_q π_q (W_q(P_q c_q+e_q))·(P_q c_q+e_q)`.
The corresponding square-completion difference identities are stated at a normal-equation solution; strict minimization follows from positive definiteness.

The explicit finite geometric coverage condition is: every nonzero displacement has nonzero transverse projection in at least one strictly positive-weight (or strictly positive-visibility) view. Two positively weighted (respectively positively visible) unit ray directions with nonzero cross product are proved sufficient. This is a sufficient nondegeneracy condition stated explicitly; the source's positive-definiteness requirement is not replaced by the weaker phrase "multiple views".

The Gaussian result is now an algebraic independent-score covariance interface. It represents independent ray-score covariance by finite additivity and assumes each whitened ray score covariance equals its Fisher-information contribution. Under these explicit model fields, the covariance of the inverse-information linear estimator is proved to equal `H⁻¹`; the inverse estimator's self-adjointness is also exposed. No Gaussian density normalization or probability integration is claimed.

The least-eigenvalue bridge and norm form of equation (50) have now been added. The module transports `Vec3` to `EuclideanSpace ℝ (Fin 3)`, proves self-adjointness of the transported information operator, and uses Mathlib's `LinearMap.IsSymmetric.eigenvalues` / orthonormal eigenbasis to prove the Rayleigh lower bound. It defines the least eigenvalue as the last entry of the decreasing eigenvalue list, proves it positive under positive definiteness, and states both the multiplied and divided square-root norm bounds. These additions are still unverified pending the user's pinned Lean 4.19.0 / Mathlib 4.19.0 build.


The Gaussian algebraic interface is now instantiated directly for the visibility-weighted data by `finiteVisibilityGaussianInformationModel`: its per-ray information and whitened score-covariance contributions are exactly `π_q P_qᵀ W_q P_q`. The precision map is represented as a self-adjoint extension to `ℝ³`, with strict positivity required only on the transverse plane; the projected information operator does not use its action outside that plane.


The two minimizer characterizations are now explicit: `finiteMultiviewRayObjective_minimizer_iff_normal_equation` and `finiteVisibilityRayObjective_minimizer_iff_normal_equation` prove that, under the stated self-adjointness and positive-definiteness assumptions, global minimization is equivalent to the respective normal equation.

- `CRPCRD/FiniteGeneralQuantumMeasurement.lean` — New finite-dimensional matrix formulation for general complex Hermitian effects, finite POVMs, their pure-vector Born readouts, and normalized outcome sums. It uses Mathlib's positive-semidefinite square root to define the general Kraus family and outcome-labelled Naimark lift, and defines positive-probability normalized conditional pure-state updates. The model retains basis-sensitive scalar readout and does not identify one scalar result with complete state observation. The general affine-functional representation theorem for arbitrary mixed-state readouts and the full density-operator instrument formulation remain to be completed; infinite-dimensional extensions are excluded. The new code has not yet been verified by the pinned Lean 4.19.0 / Mathlib 4.19.0 build.


The finite measurement module now also derives that each outcome effect in a normalized positive POVM has positive complement (hence is a contraction), proves the corresponding upper readout bound, records the Kraus completeness relation `Σ Kₖ†Kₖ = I`, and defines idempotent outcome pointer projections. The existing `FiniteDiagonalEffect2` is embedded as a diagonal matrix effect; its two computational-basis readouts are proved to reproduce the existing eigenvalue readouts. The full affine-functional representation on arbitrary mixed density matrices remains open.


The outcome-labelled pointer projections are also pairwise orthogonal: applying two distinct outcome selectors in succession gives the zero sector. This remains an algebraic direct-sum construction; the full affine-readout representation and mixed-state instrument gaps noted above are unchanged.


### Section 8 follow-up: finite affine readout and mixed-state instruments (historical note; affine-extension gap superseded)

- `CRPCRD/FiniteAffineQuantumReadout.lean` reconstructs a matrix from a complex-linear extension of a finite-dimensional readout, proves the trace-pairing representation `L(A)=Tr(AE)`, derives Hermiticity from star-compatibility, derives positivity and the upper effect bound from pure-state inequalities, and gives a coordinate polarization identity recovering every matrix unit from four rank-one pure-state matrices. The density-domain affine extension is now constructed in `FiniteDensityAffineReadoutEffect.lean`, including the zero-dimensional case; the finite theorem is not an infinite-dimensional or continuity result.
- `CRPCRD/FiniteGeneralMixedInstrument.lean` defines the selective mixed-state Kraus map `KₖρKₖ†`, proves positivity, identifies its trace with `Tr(ρEₖ)`, normalizes the conditional mixed state for positive outcome probability, and proves trace preservation and positivity of the nonselective sum.
- The Naimark amplitude map is still only represented by the outcome-labelled lift and its total norm-square identity in `FiniteGeneralQuantumMeasurement.lean`. A bundled linear isometry into the direct-sum Hilbert space and its extension to a unitary on the enlarged space using `finiteDimensional_localIsometry_extends` remain to be completed. All new code is unverified by the pinned Lean 4.19.0 / Mathlib 4.19.0 build.


- `CRPCRD/FiniteGeneralNaimarkIsometry.lean` — Bundles the square-root Kraus amplitude family as a complex-linear map between finite-dimensional Euclidean Hilbert spaces and states the norm-preserving `LinearIsometry` construction, with inner-product preservation. The existing local-isometry extension theorem is reused in a generic extension step. The remaining task is to construct the embedded input-sector submodule and identify its restricted Naimark map with this isometry, so the actual unitary dilation is not yet complete.


The finite affine-readout module now also proves the trace-pairing formula for the scalar value on every density matrix and its probability interval [0,1], using positive square roots of the effect and its complement. A pure-state polarization uniqueness theorem identifies the representing matrix uniquely from all rank-one pure-state restrictions.


The finite Naimark isometry module additionally proves the per-outcome compression identity (K_k^dagger K_k=E_k), complementing the already defined orthogonal pointer-sector selectors and sector probability identity.


### Section 8 — arbitrary finite Kraus instruments (pending build)

New module: `CRPCRD/FiniteGeneralKrausInstrument.lean`. It generalizes the earlier square-root-POVM instrument from one Kraus operator per outcome to an arbitrary finite family `Mₖα` with independent outcome and Kraus indices. The module defines the outcome effects `Eₖ = Σα Mₖα† Mₖα`, proves their sum is identity from the global Kraus completeness relation, defines selective mixed-state outputs `Σα Mₖα ρ Mₖα†`, proves positivity of selective and nonselective outputs, identifies each selective trace with `Tr(ρEₖ)`, defines the normalized conditional density matrix for positive-probability outcomes, and proves trace preservation of the nonselective sum.

Scope remains finite-dimensional. The fully ancilla-amplified complete-positivity theorem and a unitary apparatus dilation for arbitrary multi-Kraus instruments are not claimed in this module. The existing Naimark POVM lift is separately bundled as a complex-linear `LinearIsometry` in `FiniteGeneralNaimarkIsometry.lean`, with its pointer-sector Kraus compression identity; the generic finite-dimensional local-isometry extension lemma is reused there. No changes were made to existing mathematical definitions or the user-managed `error/error.md`. This new module and its import have not been verified by a Lean build.


### Section 8 follow-up — spectral density data and general Kraus complete positivity (pending build)

New module `CRPCRD/FiniteDensitySpectralDecomposition.lean` uses Mathlib 4.19.0's `Matrix.IsHermitian.spectral_theorem`, `eigenvectorUnitary`, and `PosSemidef.eigenvalues_nonneg` to expose unitary diagonalization of every finite density matrix, nonnegative eigenvalues, and the identity that the eigenvalues sum to one. This establishes the spectral-data part of the proposed proof route for Theorem 8.17. The remaining step is to package eigenvector columns as rank-one density states, prove their finite convex-mixture identity, and derive the finite-mixture formula from the paper's binary affine law (53); the unrestricted affine-readout theorem is not yet claimed.

The arbitrary finite Kraus instrument module now additionally proves complete positivity by showing positivity after amplification with the identity on every finite-dimensional ancilla, and proves that each selective outcome map is trace-nonincreasing. Together with the already proved nonselective trace preservation, this covers the CP and trace claims in Proposition 8.20 at the finite-dimensional matrix level. The unitary apparatus extension for the general multi-Kraus isometry and the full-space unitary extension of the Naimark isometry remain open. The exact missing construction is an explicit isometric embedding of the input system as a subspace of an enlarged apparatus-system Euclidean space, followed by a bundled local isometry from that subspace to the Naimark/Kraus image, to which `finiteDimensional_localIsometry_extends` can be applied. No existing definitions or claims were modified, and `error/error.md` was not changed. These additions have not been verified by a Lean build.


## Section 8 spectral decomposition follow-up (unverified)

`CRPCRD/FiniteDensitySpectralMixture.lean` constructs normalized rank-one density matrices from the columns of the Hermitian spectral unitary and states the exact finite spectral convex decomposition. It also derives the finite eigenvalue-weighted readout formula for the existing `FiniteAffineQuantumReadout`, whose complex-linear extension is part of that structure.

This is not yet the unrestricted Theorem 8.17: the binary affine condition (53) for an arbitrary function defined only on density matrices has not yet been extended by finite induction, and the construction of its representing Hermitian effect from those affine data remains open. The Naimark and arbitrary multi-Kraus full-space unitary extensions also remain open. This module and its root import are unverified pending a full Lean 4.19.0 / Mathlib 4.19.0 build. No files under `error/` are changed.


## Section 8 — Batches 3 and 4 status (2026-12-16)

The verified historical baseline remains commit `ed97643`: the repository-wide Lean 4.19.0 / Mathlib 4.19.0 build passed there (113 modules plus the root import, zero reported errors). This is not verification of later commits. The third-batch finite-dimensional general quantum-measurement additions, including the affine readout/POVM route, finite Kraus instruments, Naimark isometries, fixed input-sector embeddings, and global unitary extensions, are committed in later revisions and remain **unverified** pending a new full build.

For the fourth batch, the existing finite specializations already cover:
- Proposition 8.21: `FiniteDecoherence.lean`, two system branches and a two-coordinate apparatus; overlap factorization, suppression bound, orthogonal-record decoherence, and preservation of the correlated branch norm.
- Theorem 8.22: `FinitePointerCommutant.lean`, the algebraic equivalence between commutation of an idempotent with a finite interaction generator and invariance of its range and kernel. It does not construct the continuous unitary group.
- Theorem 8.26: `FiniteRepeatableRecords.lean`, the two-component product-overlap identity and orthogonality of unchanged system states when records have overlap magnitude below one.
- Theorem 8.28 and Proposition 8.29: `FiniteBroadcastRecords.lean`, finite branch labels and finite fragments, product-overlap suppression, diagonal branch populations, commuting local pointer selectors, same-label observer agreement, and nonselective preservation of branch populations.

The finite Proposition 8.23 pointer argument is developed in `FiniteProductPointerCoupling.lean` and `FinitePointerSpectrumBroadcast.lean`. Under a finite injective real diagonal spectrum, a nonzero environment matrix entry, nonzero coupling, and a normalized rank-one vector, the commutant condition forces support on one coordinate; the new theorem `finiteProductPointer_rankOne_eq_spectralProjector` identifies the rank-one matrix itself with the corresponding coordinate spectral projector `Matrix.stdBasisMatrix k k 1`. The finite controlled exponential/block-propagator identity and unitarity are proved in `FiniteControlledInteractionExponential.lean`. These are finite eigenbasis/matrix results only, not the general bounded-operator spectral theorem or infinite-dimensional functional calculus. Remaining extensions include arbitrary-branch partial-trace treatment for 8.21, continuous-time unitary-group equivalence for 8.22, and general density-operator spectrum-broadcast derivations for 8.28–8.29.

All additions after `ed97643`, including Batches 3 and 4, are unverified. No existing mathematical declarations were changed. The user-managed `error/` directory was not modified.


### Status correction for the finite Naimark extension

Earlier historical paragraphs in this document that describe the embedded input sector, local isometry, or global unitary extension as still outstanding are superseded by the later code in `CRPCRD/FiniteGeneralNaimarkIsometry.lean`. The finite POVM case now has an explicit fixed-sector embedding, restricted local isometry, global finite-dimensional unitary equivalence, agreement on the embedded input, and effect compression. The multi-Kraus case has corresponding constructions on the outcome × Kraus-branch × system coordinate space. These are code-level additions only and remain **unverified** by Lean 4.19.0 / Mathlib 4.19.0. The unrestricted affine-density representation gap for Theorem 8.17 remains open.


### §8 Proposition 8.21 — arbitrary finite branches (pending build)

`CRPCRD/FiniteMultiBranchDecoherence.lean` generalizes the two-branch/two-coordinate example to arbitrary finite system-label and apparatus-coordinate types. It defines the correlated amplitudes, the finite apparatus-overlap sum, and the reduced matrix entries as an explicit finite partial trace; it proves the factorization into branch coherence times apparatus overlap and exact disappearance for orthogonal records. This remains a pure-branch finite-coordinate result, not a general mixed-state partial-trace or trace-class theorem. It is unverified pending a full Lean 4.19.0 / Mathlib 4.19.0 build.

The finite algebraic Proposition 8.23 extension, general mixed-state spectrum-broadcast structure for Theorem 8.28 / Proposition 8.29, and the continuous-time unitary-group equivalence in Theorem 8.22 remain outstanding. The latter is an analytic statement and is not inferred from the finite commutant criterion.


### §8 Proposition 8.23 and mixed finite spectrum-broadcast records (pending build)

`CRPCRD/FinitePointerSpectrumBroadcast.lean` extends the finite product-coupling calculation. For a rank-one pointer represented by a vector, the commutant condition forces pairwise products of distinct coordinates to vanish; a normalized vector therefore has exactly one nonzero coordinate, identifying its ray with a coordinate spectral ray of the nondegenerate diagonal observable. The module also records the finite controlled propagator as a pointer-block-diagonal matrix with conditional environment propagators given by the finite matrix exponential formula. Conditional records are perfectly distinguishable in the projective-readout sense when orthogonal.

For Theorem 8.28, the same module defines finite spectrum-broadcast density data: arbitrary finite density matrices for every branch and fragment, normalized branch weights, and mutually orthogonal support projectors for each fragment; the support projectors are not required to exhaust the fragment space. It proves unit conditional readout probability and invariance of each mixed record under the nonselective local projective measurement. This is a fragmentwise finite mixed-state support formulation; it does not claim an infinite-dimensional result or construct a general tensor-product global state from the data. Proposition 8.29's full branching-unitary-to-spectrum-broadcast derivation for arbitrary mixed states remains open. Theorem 8.22's continuous-time unitary-group equivalence remains a separate analytic item. All additions remain unverified after baseline `ed97643`.

The mixed-record extension also provides an explicit global matrix on the pointer label and all fragment coordinates. Its diagonal pointer blocks are the tensor products of the fragment density matrices, weighted by the branch probabilities; off-diagonal pointer blocks vanish. `FiniteSpectrumBroadcastGlobalDensity` now stores only the local data: both global positivity and trace-one are derived from the local density matrices and normalized branch weights. The positivity proof uses finite pointer-block congruence lifts, sums of positive matrices, a Gram-factor proof of the finite Schur product theorem, and the nonnegative diagonal branch-weight matrix. This is a finite-dimensional construction only.


### §8 Proposition 8.23 — finite controlled interaction exponential (pending build)

New module `CRPCRD/FiniteControlledInteractionExponential.lean` adds a finite-dimensional interaction Hamiltonian on environment × pointer coordinates. The Hamiltonian is block diagonal with blocks g a_i B; its generator is -i H_int / hbar. The module states the full exponential/block-diagonal identity using `Matrix.exp_blockDiagonal`, proves skew-Hermiticity from the Hermiticity of the environment matrix, and derives both unitary identities for the full propagator. Thus the conditional finite matrix exponentials are unitary and assemble into the full controlled propagator.

This is a finite-matrix result only. It does not prove the bounded-operator/infinite-dimensional version of Proposition 8.23. The new module and all post-`ed97643` additions remain unverified pending a local Lean 4.19.0 / Mathlib 4.19.0 build. No existing mathematical declarations were edited; the user-managed `error/` directory was not changed.


### §8 Proposition 8.29 — finite pure partial trace and a separate mixed extension (pending build)

New module `CRPCRD/FinitePureBranchingBroadcast.lean` defines the full pure branching vector on pointer × retained × discarded coordinates and defines the discarded-fragment partial trace by summing over its diagonal coordinate. Under normalized branch amplitudes, normalized pure retained/discarded record vectors, and an orthonormal Gram matrix for the discarded records, it states the reduced spectrum-broadcast matrix as a sum of rank-one branch blocks. The local pure record density matrices are constructed from their vectors; positivity follows from `Matrix.posSemidef_vecMulVec_self_star`, and local trace one is derived from vector normalization. The reduced state's positivity is derived as a finite sum of rank-one positive matrices, and trace one is intended to follow from the normalized branch amplitudes and retained records.

The mixed extension is a distinct finite classical mixture of the pure branching inputs. It explicitly assumes a common retained record vector for each branch across mixture components, while allowing component-dependent amplitudes and discarded orthogonal records. Under that condition the reduced state is the convex mixture of pure spectrum-broadcast outputs, with positivity and trace one derived from the component theorems and mixture weights. This is not an unrestricted mixed-state branching theorem: correlated mixing that changes retained records requires additional factorization assumptions to preserve the product form of Definition 8.27.

The model uses one retained composite finite space and one discarded finite fragment; a product-basis identification can encode multiple retained fragments, but separate observer-fragment tensor factors are not yet individually exposed by this module. All new code is unverified pending a local Lean 4.19.0 / Mathlib 4.19.0 build. The user-managed `error/` directory is unchanged.


## 第4バッチ・有限次元版の範囲完了（コード追加済み／ビルド未検証）

第4バッチの有限座標モデルについて、以下のコード範囲を揃えた。これはコード上の範囲完了であり、Lean 4.19.0 / Mathlib 4.19.0 の再ビルド成功を意味しない。

- Proposition 8.21：任意有限分岐ラベル・有限装置座標での純粋分岐コヒーレンスと装置重なり因子。
- Theorem 8.22：有限行列生成子に対する射影の可換性と像・核不変性の代数的同値。
- Proposition 8.23：有限行列のポインタ対角性、制御相互作用指数関数のブロック表示、およびユニタリ性。
- Theorem 8.26：有限二分岐の反復記録と直交性。
- Theorem 8.28：有限スペクトル放送記録の局所読出し・非擾乱性。
- Proposition 8.29：純粋分岐状態の部分トレース、保持・破棄フラグメントを個別座標として保持する有限テンソル積モデル、各保持フラグメントの直交記録、少なくとも一つの破棄フラグメントの直交記録、スペクトル放送形、局所観測者測定の射影性・完全性・可換性・同一分岐ラベルの識別。

Proposition 8.29 の新規 fragmentwise モジュールは、各フラグメントの記録を局所計算基底のベクトルとして表す有限座標正規形である。保持フラグメントごとに分岐ラベルから局所基底ラベルへの単射を仮定し、破棄側では指定した少なくとも一つのフラグメントに同じ単射条件を置く。これにより各保持記録の直交性と、破棄側テンソル積記録の直交性をコード化する。局所観測者の測定は保持テンソル座標上の対角射影として実装し、残余「該当記録なし」結果を加えて完全性を表す。局所次元は共通の有限型であり、任意の直交ベクトルを任意の局所基底から明示的にユニタリ変換する一般基底版や異なる局所次元は、このモジュールの対象外。

**Theorem 8.22 の未実装解析項目：** 有界自己共役生成子に対する可換性と、全ての連続時間ユニタリ群との可換性／不変性の同値は、有限行列の代数的結果とは分離して残す。連続時間群の解析的証明は本バッチの完了範囲に含めない。

全ての追加コードは、検証済みベースライン `ed97643` より後の変更であり、ユーザーによるローカル全体ビルドが通るまで未検証である。既存モジュールの数学的定義・主張は変更していない。ユーザー管理の `error/` 配下は変更していない。


### §18 Definition 18.1 / Propositions 18.2 and 18.4; §19 Proposition 19.2 — continuous pure-power closure and integer boundary (pending build)

New module `CRPCRD/PurePowerClosureAndFermatBoundary.lean` defines the continuous pure-power closure `(x ^ n + y ^ n) ^ n⁻¹` for nonnegative real inputs and a strictly positive real exponent. It proves that raising this closure to the exponent returns the sum of the two powers (Proposition 18.2). It proves zero insertion in the power sum (Proposition 18.4) and the stronger degenerate closure identities `C_n(x,0)=x` and `C_n(0,y)=y`. The proof uses the real-power inverse-exponent identity; it does not restrict the exponent to natural numbers.

For Section 19, the module defines the integer Fermat equation, its nonzero-solution predicate, and the statement of Fermat's Last Theorem for integer exponents greater than two. It records the nonzero `3²+4²=5²` example. It does **not** prove Fermat's Last Theorem. Proposition 19.2 is formalized conditionally on the Fermat statement: a model stores that arithmetic statement and a spatial dimension as independent fields, and for every proposed finite dimension bound a model with the same arithmetic statement and a larger dimension is constructed. This formalizes the logical point that the arithmetic statement alone contains no spatial-dimension bound.

No theorem connects the pure-power algebra or Fermat equation to a spatial-dimension conclusion. The existing Hodge-degree results in `SpatialClosure.lean` and `Minimality.lean` remain separate and unchanged. All additions after verified baseline `ed97643` remain unverified pending a local Lean 4.19.0 / Mathlib 4.19.0 build. The user-managed `error/` directory is unchanged.


### §16 有限テンソル座標の一般化（追加コード／ビルド未検証）

`CRPCRD/FiniteTensorCoordinates.lean` は有限次元複素振幅の二因子テンソルをペア添字の係数配列として定義し、ペア座標基底による展開、積振幅の内積の因子分解（式 (166) の有限座標版）、および双線形合成から得られる有限座標線形拡張を形式化する。この実装は Theorem 16.1 の有限次元・代数的部分に限り、無限次元 Hilbert 完備化とユニタリ同定の一般定理は含まない。


### §16 有限 qubit テンソル上の Pauli 作用

`CRPCRD/FiniteQubitPauliTensor.lean` は有限個の qubit の計算基底を bit-string で表し、任意の選択サイトに作用する Pauli X・Y・Z を定義し、それぞれの二乗が恒等作用になることを証明する。既存の `SingletUniqueness.lean` は二量子ビットの全スピン生成子の共通核、`SingletCorrelation.lean` と `FiniteSingletProbabilities.lean` は二量子ビットの任意方向 Pauli 相関と Born 確率を扱う。任意個の qubit の同時 SU(2) 不変 singlet sector の分類と異なるサイト間の局所演算子の交換則は未形式化である。

### §13 / §20 抽象幾何パッケージングの条件と限界

Theorem 13.1 の有限座標版は既存の `FiniteAlternatingPairFactorizationGeneral.lean` にあり、任意有限座標次元で交代双線形関係が skew-coordinate bivector carrier を通じて一意に因子化する。Theorem 13.4 については、既存の n≥4 obstruction と3次元 SO(3) 座標 intertwiner 分類に加え、`FiniteTwoDimensionalBivectorNoReturn.lean` で n=2 の quarter-turn stabilizer obstruction を追加した。座標非依存の任意 oriented Euclidean space への抽象パッケージングは未実装。

Theorem 13.4 は Definition 13.3 の非零線形 return `Λ²V* → V*` が全ての orientation-preserving isometry に equivariant であり、同型 one-form に戻るという条件付き定理である。bilinearity・exchange antisymmetry を物理的に導くものではない。Proposition 20.2 も Definition 20.1 の minimal primitive-structure 条件下に限る。独立の multiplication table や stable 3-form を許す一般 vector cross product を排除しない。


### §16 有限テンソル合成・局所 Pauli・singlet 多重度（追加コード／ビルド未検証）

- `FiniteTensorCompositionUniversalProperty.lean`：独立振幅の双線形合成を仮定し、有限座標線形拡張が全ての純テンソル上で元の合成を再現すること、およびその性質を満たす線形写像の一意性を証明する。Theorem 16.1 の有限代数部分に限り、無限次元 Hilbert 完備化とユニタリ同定は含まない。
- `FiniteQubitPauliCommutation.lean`：既存の bit-string qubit テンソル表現において、異なるサイトに作用する任意の Pauli 軸の組（9通り）が可換であることを証明する。
- `FiniteQubitSingletMultiplicity.lean`：偶数 2k qubit の標準 SU(2) 整数スピン既約分解と重み空間の二項係数次元を仮定した有限 character-counting 結果として、singlet 多重度が C(2k,k)−C(2k,k+1) になることを証明する。奇数 qubit では中心元 −I の作用から singlet が存在しないことを示す。

重要な範囲制限：原論文 Proposition 16.5 が直接扱うのは二量子ビットのみであり、任意個の qubit への拡張は標準 SU(2) テンソル表現を追加仮定する数学的拡張である。今回の多重度モジュールは完全可約性・Clebsch–Gordan 分解と重み空間次元をデータとして明示的に受け取る条件付き character-counting であり、bit-string 上の具体的な同時 SU(2) 作用の分解や singlet 部分空間の基底を構成したものではない。この解析・表現論的接続は未実装として区別する。


### §16 有限 qubit 上の具体的 SU(2) 作用と singlet 不変性（追加コード／ビルド未検証）

- `FiniteQubitSU2Action.lean`：`Matrix.specialUnitaryGroup (Fin 2) ℂ` を具体的な SU(2) 行列群として使用し、Mathlib から群演算を継承する。二量子ビット計算基底上の対角作用を Kronecker 積 (U\otimes U) で定義する。
- 混合積性質 `(UV)⊗(UV)=(U⊗U)(V⊗V)` と、それに対応する作用の合成則（`U*V` の作用は `V` の作用の後に `U` の作用を適用したもの）を証明する。
- 計算基底 singlet `|01⟩−|10⟩` を定義し、任意の SU(2) 元がこれを不変に保つことを `det U=1` と 2×2 行列式の公式から証明する。
- 任意個の qubit における不変部分空間の基底構成・分類は、この二量子ビット結果には含まれない。
- この追加は Lean 4.19.0 / Mathlib 4.19.0 の全体ビルド前であり、**未検証**である。


### §16 任意有限 qubit の成分表示 SU(2) 作用 — 第1段階（未検証）

`FiniteQubitTensorSU2Action.lean` は bit-string `x y : Fin n → Fin 2` を添字とし、
`A(U) x y = ∏ i, U (x i) (y i)` で対角 SU(2) 作用行列を成分表示により定義する。
この段階では単位元 `U = 1` に対して `A(1)=1` を証明する。
合成則および偶数 qubit の標準ペアリング singlet は次段階で扱い、ここでは未実装である。
本モジュールは Lean 4.19.0 / Mathlib 4.19.0 のローカルビルド前であり、**未検証**。


### §16 任意有限 qubit の SU(2) 作用 — 合成則（未検証）

`FiniteQubitTensorSU2Action.lean` に合成則
`A(U * V) = A(U) * A(V)` を追加する。成分計算では
`Fin n → Fin 2` 上の和を `Finset.prod_univ_sum` と
`Fintype.piFinset_univ` によってサイトごとの積和に交換し、
各サイトの行列積に戻す。単位元恒等性と合成則を含む追加全体は
Lean 4.19.0 / Mathlib 4.19.0 のローカルビルド前であり、**未検証**。


### §16 標準隣接ペアリング singlet（定義段階・未検証）

`finiteQubitStandardPairingSinglet` を追加し、2k qubit の bit-string 成分を
隣接ペア `(2j,2j+1)` ごとの singlet 成分の積として定義する。
各ペアのビットが等しければ成分は 0、`|01⟩` なら +1、`|10⟩` なら -1。
k=1 で既存の二量子ビット singlet 成分と一致することを定理化する。

この追加は Lean 4.19.0 / Mathlib 4.19.0 のローカルビルド前で**未検証**。
一般 k の対角 SU(2) 不変性は未実装である。原論文 Proposition 16.5 の二量子ビット結果と、
任意の偶数 qubit への標準ペアリング拡張は区別して記録する。


### §16 標準ペアリング singlet 不変性 — 局所縮約補題（未検証）

`finiteQubitPairSinglet_contraction` を追加した。任意の SU(2) 元について、
一つの二量子ビット・ペアに関する二重和が元の singlet 成分に戻ることを、
既存の `finiteTwoQubitDiagonalSU2Action_singlet` から導く。
これは一般 k の不変性をペアごとに証明する際の局所因子に対応する。

一般 k の全 bit-string 和をペアごとの二重和へ分解する添字再編成
`Fin (2*k) ≃ Fin k × Fin 2` と、その再編成下での積和交換は未実装。
したがって一般 k の不変性はまだ証明していない。本追加は未検証。
原論文 Proposition 16.5 の二量子ビット結果と、任意偶数 qubit への拡張を区別する。


### §16 標準ペアリング添字再編成・和分解の実装状況

後続コミットで添字同値と和分解補題を追加した。直前の「未実装」は
コミット dc53c92 時点の記録であり、現在は `finiteQubitPairing_sum_prod`
までコード上追加済みである。一般 k の singlet 不変性は引き続き未実装。


### §16 ペア局所作用項の因数分解（未検証）

`finiteQubitPairing_actionTerm_factorization` を追加した。
成分作用に現れる全座標の行列係数の積と標準ペアリング singlet 成分の積を、
隣接する二座標ごとの局所因子の積に書き換える補題である。
これは一般 k 不変性証明において和分解補題を適用する前段階に当たる。
Lean 4.19.0 / Mathlib 4.19.0 で未ビルド。


### §16 — arbitrary even-qubit standard-pairing singlet invariance (pending build)

`finiteQubitStandardPairingSinglet_invariant` connects the previously added pairwise action-term factorization, the finite sum/product decomposition, and the local two-qubit singlet contraction. For each component x, it expands the matrix-vector product as a sum over y, rewrites each summand as a product over adjacent pairs, separates the sum into a product of pairwise double sums, and applies the local contraction at each pair. The resulting product is exactly the standard-pairing singlet component at x.

This is a finite-dimensional algebraic result for the explicitly defined componentwise diagonal action and the adjacent-pairing singlet. It is an extension beyond the paper's two-qubit Proposition 16.5. The theorem has **not** been checked by a Lean 4.19.0 / Mathlib 4.19.0 build; all additions after verified baseline `ed97643` remain unverified. Existing declarations are unchanged and the user-managed `error/` directory remains untouched.


### §16 中央重み層の E-kernel と無限小不変部分空間（コード追加・未検証）

FiniteQubitLadderOperators.lean に、2k qubit の重み層 k で
E v = 0 なら F v = 0 となる補題を追加した。既存のノルム恒等式
‖Fv‖² − ‖Ev‖² = ⟨Hv,v⟩ と、中央重み層で H v = 0 となる事実を用いる。
さらに、重み層 k における E の核が E・F・H 全ての共通核
（無限小不変部分空間）と一致すること、およびその次元が
C(2k,k) − C(2k,k+1) であることを形式化した。

既存 FiniteQubitSingletMultiplicity.lean の公式は、完全可約性と
重み多重度データを仮定する条件付き character-counting のままである。
今回の具体 bit-string 計算は、その仮定のうち重み多重度
（中央重みと隣接重みの二項係数次元）を具体的に与える。
一方、完全可約性そのものや、具体的 SU(2) 表現の既約分解は今回証明していない。
したがって条件付き公式の完全可約性仮定まで除去したとは扱わない。

また、原論文 Proposition 16.5 が直接述べるのは二量子ビットの場合である。
任意の 2k qubit への一般化はその命題の範囲を超える追加の表現論的拡張であり、
本モジュールの有限 bit-string / E・F・H 計算と、群全体の SU(2) 表現論上の
完全可約性の証明を混同しない。追加コードは Lean 4.19.0 / Mathlib 4.19.0
で未ビルドのため、未検証である。


### 一般の完全ペアリングとsingletベクトル（定義追加・未検証）

FiniteQubitLadderOperators.lean に、2k 個のサイトを k 個のラベル付き二点集合に分ける
FiniteQubitPerfectPairing を追加した。これは各サイトを (ペア番号, ペア内位置) に対応させる
同値で表現し、そこから固定点のない対合 partner を定義する。対合性と固定点なしを補題化した。
非交差条件は、i < j < p(i) < p(j) となる i,j が存在しないこととして定義した。

各ペアの第一端点・第二端点のビットが異なる場合だけ局所因子を非ゼロとし、
第一端点が 0 なら +1、1 なら -1 とする局所符号の積として一般singletベクトルを定義した。
既存の標準隣接ペアリングをこの構造に埋め込み、一般定義が既存の
finiteQubitStandardPairingSinglet と一致する定理を追加した。

次段階の基底構成の見通し：
非交差ペアリングでは各弧の左端を 0、右端を 1 とした標準支持ビット列がDyck語となり、
非交差ペアリングとDyck語（したがってCatalan個）を対応づけられる。
singletベクトルの線形独立性は、各ベクトルの支持条件とこの標準支持ビット列を用い、
非交差ペアリングの包含・入れ子関係に沿う順序で係数行列を三角化し、
対角成分が各局所因子の積 ±1 であることを示す方針である。
この三角性自体はまだLeanで証明していない。
既に得た不変部分空間の次元
C(2k,k)-C(2k,k+1) がCatalan数 C_k=(1/(k+1))C(2k,k) と一致することを示せば、
線形独立なCatalan個の不変ベクトルは次元一致により基底となる。
この線形独立性・Catalan数との一致・基底定理は未実装である。


### 一般完全ペアリング singlet の E・F・H 不変性（コード追加・未検証）

任意のラベル付き・向き付き完全ペアリングが誘導するサイト置換を定義し、
一般 singlet を標準隣接ペアリング singlet のサイト置換として表した。
サイト置換が E と H の作用と可換であることを補題化し、標準ペアリングで既に証明した
ペアごとの符号反転・相殺から、一般ペアリング singlet に対する E 消滅を導いた。

また、一般 singlet の非零成分が中央重み層 k にのみ存在することを示し、
H 消滅を成分ごとの重み評価から導いた。F 消滅は、既存の中央重み層の補題
「E v = 0 なら F v = 0」に接続した。

この追加は Lean 4.19.0 / Mathlib 4.19.0 で未ビルドであり、**未検証**である。
既存の定義・主張は変更していない。


### 非交差ペアリングのDyck語（定義・証明追加、未検証）

各サイト i について、相手 p(i) より左にある場合を 0、右にある場合を 1 とする
`finiteQubitPerfectPairingDyckWord` を追加した。ペアの二端点ではビットが必ず異なるため、
この語を一般singletの成分に代入すると、各局所因子は ±1 となり成分は非零である。

左端集合は語の0の位置集合そのものであることを定理化した。したがって左端集合が異なる
ペアリングの語は異なる。これは左端集合から非交差ペアリング全体を復元する完全な証明ではなく、
指定された弱い形の識別性である。

Dyck語の定義として、全体の0と1の個数が等しく、任意の接頭辞で1の個数が0の個数を
超えない条件を追加した。相手写像は0位置と1位置の間の全単射を与え、各接頭辞では
右端をその左端へ写す単射を与えるため、総数一致と接頭辞条件を示す定理を追加した。
この接頭辞の証明は非交差性を必要とせず、任意の完全ペアリングに成立する。

Lean 4.19.0 / Mathlib 4.19.0 で未ビルドのため、今回の追加は**未検証**である。


### Dyck-prefix dominance and the triangularity lemma (added, unverified)

For pairings P and Q, define P ≤ Q when every prefix has at least as many
left endpoints of P as left endpoints of Q. This is the dominance order
on their Dyck paths. The relation is reflexive and transitive; mutual
dominance gives equality of the complete prefix-count profiles, so the
induced order on those profiles is antisymmetric.

If the P-singlet coefficient at Q's left-endpoint word is nonzero, every
P-pair must contain one Q-left endpoint and one Q-right endpoint. Map each
Q-left endpoint in a prefix to the earlier endpoint of its P-pair. The image
is a P-left endpoint in the same prefix. The map is injective because a
P-pair cannot contain two Q-left endpoints under the pair-splitting
condition. Hence every prefix count for P is at least the corresponding
count for Q, which is the triangular support condition. This implication
does not require noncrossing hypotheses.

The additions have not been checked by the Lean 4.19.0 / Mathlib 4.19.0
build and are **unverified**. No existing declarations or theorem
statements were changed.


### Noncrossing interval closure (added, unverified)

Added the interval-closure lemma: if P is noncrossing and P pairs i with
j, then every site strictly between i and j is paired to another site
strictly between i and j. A partner outside the interval would create
one of the forbidden crossing patterns with (i,j).

This is the key closure fact behind the requested first-return
characterization: the interior of a paired interval is a union of whole
pairs, so its left/right endpoint counts balance. The minimality of the
right endpoint and the full uniqueness theorem from equal Dyck words
have not yet been formalized in this change.

The new Lean declaration is **unverified**; Lean 4.19.0 / Mathlib 4.19.0
build was not run. No existing declarations or theorem statements were
changed.


### 非交差ペアリングの閉区間における左右端数（追加・未検証）

非交差ペアリング P が i と j（i < j）を結ぶとき、閉区間 [i,j] を相手写像が保つことを追加した。
端点 i,j は互いに写り、区間内部の点は既存の区間内部閉性補題により内部へ写る。
この制限された対合が左端（Dyck語の0）と右端（1）を交換するため、
閉区間内の左右端数が等しいことを有限集合の全単射として形式化した。

i ≤ t < j の各部分区間での厳密不等式（最初の釣り合い点の最小性）は今回の追加に含まれない。
追加コードは Lean 4.19.0 / Mathlib 4.19.0 で未ビルドのため**未検証**である。
既存の定義・主張は変更していない。


### 非交差ペアリングの最初の釣り合い点の最小性（追加・未検証）

非交差ペアリング P が i と j（i < j）を結ぶ場合、i ≤ t < j なら区間 [i,t] の右端を相手へ写す単射を構成した。相手は左端であり、区間 [i,t] に属する。さらに i 自身は左端だが、この写像の像には入らない。有限集合の濃度の厳密不等式から、区間 [i,t] の左端数が右端数より多いことを定理化した。

追加コードは Lean 4.19.0 / Mathlib 4.19.0 で未ビルドのため**未検証**である。既存の定義・主張は変更していない。


### 非交差ペアリングのDyck語による一意性（コード追加・未検証）

同じDyck語を持つ二つの非交差ペアリングについて、各サイトの相手写像が一致する定理
finiteQubitPerfectPairingNoncrossing_partner_eq_of_DyckWord_eq を追加した。
左端 i の相手 j は、区間 [i,j] の左右端数が一致し、j より前の各 t では
[i,t] の左端数が右端数を厳密に上回るという最初の釣り合い点の特徴で決まる。
Dyck語の一致により区間内の各端数が一致するため、相手 j も一致する。
右端の相手は対合性から一致する。

なお、現行の FiniteQubitPerfectPairing はペア番号と各ペアの向きも保持する表現である。
Dyck語はこれらの任意のラベル・向きまでは決めないため、定理は構造体の文字どおりの
等式ではなく、相手写像（ラベルなしのペア集合）の一致を主張する。
Lean 4.19.0 / Mathlib 4.19.0 のビルドは未実行であり、追加は未検証である。

## §16 — noncrossing singlet basis construction (unverified)

The finite bit-string development now contains the middle-weight
infinitesimal-invariant subspace and its dimension
\(\binom{2k}{k}-\binom{2k}{k+1}\). The Dyck-word subtype is counted by
the Catalan number, and the new theorem
`finiteQubitDyckWordType_card_eq_middleInvariant_finrank` connects
these two quantities for `k > 0`.

The combinatorial side includes a recursive Dyck pairing plan, its
noncrossing property, the equality between its left endpoints and the
U-positions of the source Dyck word, and a construction into the
labelled perfect-pairing type using the endpoint-list equivalence.
The singlet vectors for arbitrary perfect pairings are already shown
to lie in the infinitesimal-invariant subspace. A triangular-support
argument proves linear independence for any finite noncrossing family
whose Dyck-prefix profiles are injective.

**Not yet completed:** the conversion from the recursive plan to a
finite family has not yet been connected by proved lemmas to (i) the
pairing's left-endpoint set, (ii) injectivity of the prefix-profile map,
and (iii) the Catalan cardinality of that concrete family. Consequently
the hypotheses of the conditional family theorem are not yet discharged,
and no unconditional basis theorem for the plan-generated singlets is
claimed. The new dimension bridge and the conditional family-dimension
criterion are source-level additions only.

All additions in this §16 batch are **unverified**: no Lean 4.19.0 /
Mathlib 4.19.0 build was run after them.


### Latest spectrum-broadcast repair (2026-12-25)

The latest user-reported Lean 4.19.0 build had one error in
`FinitePointerSpectrumBroadcast.lean`, at the factorization of the
finite sum over fragment-coordinate assignments. The original reverse
rewrite did not match the target. The proof now instantiates
`Fintype.prod_sum` with the explicit function
`fun r i => (S.record r k).matrix i i` and applies the resulting equality
symmetrically. This keeps the mathematical statement and all definitions
unchanged. The corresponding error line in `error/error.md` is marked
`[x]`. This repair is **unverified** until the user's next build; the
remaining linter warnings in the supplied log were not build errors.


### Global spectrum-broadcast positivity update (2026-12-25)

The user confirmed that the preceding product-sum repair builds. The
current unverified change derives positivity of the global finite
pointer × fragment matrix from the local density matrices and
nonnegative branch weights. The proof decomposes the global matrix as
a Hadamard product: each fragment factor is a sum of congruence lifts
supported on individual pointer blocks, and the pointer factor is a
submatrix of a nonnegative diagonal matrix. Since the pinned Lean
4.19.0 Mathlib does not provide the later
`Matrix.PosSemidef.hadamard` theorem, a local finite Schur-product
lemma is proved by factoring both PSD matrices as Gram matrices via
`Matrix.posSemidef_iff_eq_transpose_mul_self` and using
`Matrix.posSemidef_conjTranspose_mul_self`. The global-density
structure no longer asks the caller for a positivity field; its state
constructor derives positivity and trace-one. No build was run for
this change; it is **unverified** pending the user's next build.


### Six-error global positivity repair (2026-12-25)

The latest user-reported build found six errors in
`FinitePointerSpectrumBroadcast.lean`. The source has been restructured
at all six sites: supply the missing fragment index to each branch lift;
commute the two finite Gram sums explicitly; reduce the empty product
before its Gram representation; use a distinct product binder and the
finite product insertion identity; state pointer-weight nonnegativity
pointwise over `ℂ`; and prove the diagonal-block entry identity through
an explicit fragment-lift entry lemma. Exactly six matching error lines
in `error/error.md` are marked `[x]`. These source changes are
**unverified** until the next local Lean 4.19.0 / Mathlib 4.19.0 build.
No other file under `error/` was changed.


### Three-error follow-up (2026-12-25)

The user-reported rebuild isolated three remaining goals. The Gram
factorization now expands the product of sums explicitly with
`Finset.sum_mul` and `Finset.mul_sum`, then swaps the two finite-sum
indices before normalizing the scalar factors. The fragment-product
induction now states its products with explicit `Finset.prod` terms
before applying the insert decomposition, avoiding reliance on the
binder presentation. The fragment-lift entry identity now selects the unique
matching pointer label with `Finset.sum_eq_single`; all other branch
terms vanish by the pointer-block condition. The earlier use of
`eq_comm` in a broad simp set had also reversed the outer equality,
leaving the residual goal in the wrong direction. The revised proof
avoids that global rewrite and uses `Ne.symm` only for the off-branch
condition. The three current error lines are marked `[x]`. These changes preserve all existing
definitions and theorem statements and add no hypotheses. The Lean
build remains **unverified** until the user's next full build.


### Three-error follow-up (2026-12-25, second rebuild)

The second rebuild showed that the previous proof rewrites had not
matched the elaborated goals. In the Gram factorization, the product of
sums is expanded and kept in the same outer/inner index order as
`Fintype.sum_prod_type`; the previous `Finset.sum_comm` caused the
residual reversed-order equality. The fragment product now establishes
an explicit matrix identity with the Hadamard product, proving its
entries directly by `Finset.prod_insert` instead of rewriting under
the matrix-valued lambda. The fragment-lift entry proof first changes
the matrix equality into an entrywise Fintype sum, then uses
`Fintype.sum_eq_single` to isolate the unique pointer branch. The three
current error lines are marked `[x]`. No definitions, theorem
statements, or assumptions were changed. The build remains
**unverified** pending the user's next full build.


### One-error follow-up (2026-12-25)

The latest rebuild left one error in the fragment-lift entry proof. The
actual target was an entry of a matrix-valued finite sum, while the failed
`change` attempted to treat it as a finite sum of scalar entries. The proof
now applies the Mathlib 4.19.0 theorem `Matrix.sum_apply` to perform that
conversion explicitly, then isolates the unique matching pointer branch
with `Fintype.sum_eq_single`. Exactly the one current diagnostic line in
`error/error.md` is marked `[x]`. No definitions, theorem statements, or
assumptions were changed. This repair is **unverified** until the user's
next local build; no GitHub Actions run was started.


### Two-error follow-up (2026-12-25)

The two remaining diagnostics were both in the fragment-lift entry proof.
The selected branch was not reduced from its congruence-defined lift to the
local matrix entry, and the nonselected branch was not reduced to zero.
The proof now applies `finiteSpectrumBroadcastBranchLift_apply` explicitly
in each branch after `Matrix.sum_apply` and `Fintype.sum_eq_single`, then
uses the corresponding pointer equality or inequality. Exactly the two
current diagnostics are marked `[x]` in `error/error.md`. No definitions,
theorem statements, or assumptions changed. Build status remains
**unverified** pending the user's local build; no Actions were run.


### Pair-coordinate correction (2026-12-25)

A deeper inspection of the two branch-entry goals identified why merely
listing `finiteSpectrumBroadcastBranchLift_apply` for simplification was
insufficient: that lemma is stated for explicit pair arguments `(l, x)`
and `(m, y)`, whereas the proof goal used abstract pair variables `a`
and `b`. Product eta is not a syntactic rewrite that lets the theorem
matcher expose those coordinates automatically. The proof now destructures
both pairs before applying the branch-entry formula. The two existing error
lines remain the only checked diagnostics. This is still a proof-only
change; build remains **unverified**.


### One-error density-affine effect repair (2026-12-25)

The reported failure was a rewrite-target mismatch: the local equation
`hQ : Q = ...` referred to a let-bound readout, but the elaborated goal
had unfolded that alias inside `finiteAffineReadoutEffect`. The proof now
states the equality directly for the public readout constructor, lifts
it through `finiteAffineReadoutEffect` with `congrArg`, and rewrites the
actual effect subexpression. The theorem statement, definitions,
assumptions, and paper-facing conclusion are unchanged. The one compiler
error line is marked `[x]`; no other `error/` file was changed. Build
status is **UNVERIFIED** pending the user's full local build. No GitHub
Actions were run. The source correspondence was checked against §8.4,
Theorem 8.17 and Corollary 8.18, PDF p.17; this remains a finite-dimensional
formalization, not the paper's infinite-dimensional or continuity claim.


### §16 Theorem 16.1 finite tensor-composition update (2026-12-25)

FiniteTensorCompositionUniversalProperty.lean adds a finite-dimensional surjectivity theorem: if the outputs of the bilinear product-amplitude composition span the codomain, then the unique linear extension to pair-indexed tensor coordinates is surjective. The proof uses its already formalized agreement on pure tensors. This is the algebraic finite-dimensional counterpart of the dense-span premise in Theorem 16.1, not an infinite-dimensional completion or a unitary-extension theorem. Inner-product preservation remains a separate step. The premise is explicit and is not inferred from CRP. The update is UNVERIFIED until the user's next local Lean 4.19.0 / Mathlib 4.19.0 build. No build or GitHub Actions were run.


### §16 Pauli algebra continuation (2026-12-25)

`FiniteQubitPauliCommutation.lean` adds same-site anticommutation for the three distinct Pauli-axis pairs: XY = -YX, XZ = -ZX, and YZ = -ZY. Together with the existing X²=Y²=Z²=I and distinct-site commutation results, this advances the finite-coordinate Pauli algebra relevant to Proposition 16.4. It is not by itself the full unique Pauli-direction classification and does not claim a continuum or arbitrary-Hilbert-space theorem. The new code is **UNVERIFIED** until the user's next local Lean 4.19.0 / Mathlib 4.19.0 build. The preceding user-reported build passed before this addition; no build or GitHub Actions were run.


## §16 finite additions — unverified

- `FiniteOrthogonalVectorPythagoras.lean` proves the finite-family
  Pythagorean squared-norm identity for pairwise orthogonal complex
  coordinate vectors, corresponding to the vector-norm clause of
  Proposition 16.3, equation (169), PDF p.38. The equivalence between
  zero products of self-adjoint projectors and orthogonality of their
  ranges is still open.
- `SingletCorrelation.lean` proves the one-qubit Pauli product formula
  \(\sigma(a)\sigma(b)=(a\cdot b)I+i\sigma(a\times b)\), the
  algebraic identity used in Proposition 16.4, PDF p.39. The converse
  unique representation of every traceless Hermitian 2×2 matrix
  remains open.

The user-reported build passed at the base revision before these
additions. These changes are **UNVERIFIED** pending the next local
Lean 4.19.0 / Mathlib 4.19.0 build. No build or GitHub Actions were run.


### Seven-error repair — finite Pythagoras and Pauli product (2026-12-25)

The user's rebuild reported five errors in `FiniteOrthogonalVectorPythagoras.lean` and two in `SingletCorrelation.lean`. The finite-coordinate inner product and squared-norm definitions are now explicitly noncomputable because they depend on the complex normed structure. The conjugate-symmetry proof now rewrites the finite sum map in the reverse direction; the two-vector expansion is normalized with `ring_nf`; and the family-induction cross term unfolds the inner product before distributing and exchanging the finite sums. The Pauli-product component goals are normalized with `ring_nf` after the explicit coordinate expansion. All seven reported compiler-error lines are checked in `error/error.md`. This is a proof-only repair: definitions and theorem statements are unchanged. The repair is **UNVERIFIED** pending the user's next full Lean 4.19.0 / Mathlib 4.19.0 build. No build or GitHub Actions were run.


### One-error follow-up — finite Pythagoras induction cross term (2026-12-26)

Muse confirmed that `SingletCorrelation` now builds successfully (only linter warnings remain), and that the three earlier finite-Pythagoras diagnostics at 50:16, 58:31, and 99:19 are gone. The remaining error at 98:10 was caused by attempting a definitional `change` from the abstract `finiteComplexCoordinateInner` application directly to its expanded nested-sum form. That conversion is not definitional in the elaborated target. The proof now explicitly unfolds `finiteComplexCoordinateInner` before distributing the inner finite sum and exchanging summation order. No theorem statement, definition, or hypothesis changed. `error/error.md` retains `[x]` only for the two SingletCorrelation diagnostics; the Pythagoras diagnostics are not marked complete until Muse confirms the entire module passes. This repair is **UNVERIFIED** pending the next Muse build. No local build or GitHub Actions were run.


### Pointwise-sum expansion repair — finite Pythagoras (2026-12-26)

Muse's rebuild of `4e0e74f` confirmed `SingletCorrelation` still passes; the finite Pythagoras proof remained blocked at the cross-term sum. The target after unfolding was an outer coordinate sum whose summand contains the evaluation of a finite sum of functions, `(∑ i ∈ s, v i) k`. The previous `Finset.mul_sum` rewrite could not match that expression because the inner sum was still a function-valued sum. The proof now first applies `Finset.sum_apply` to expose the pointwise scalar sum, and only then distributes multiplication with `Finset.mul_sum` and exchanges the finite sums. This addresses the elaborated target shape rather than changing tactics blindly. No definition, theorem statement, or hypothesis was changed. The repair is **UNVERIFIED** pending Muse's next build; no local build or GitHub Actions were run.

### Binder-aware finite-sum distribution — finite Pythagoras (2026-12-26)

Muse's rebuild of `4e86ed0` isolated one remaining error at the distribution step. After `Finset.sum_apply`, the scalar inner sum occurs beneath the outer coordinate-sum binder, with coefficient `star (v a x)` depending on that bound coordinate. A single `rw` does not descend beneath the binder; the proof now uses `simp_rw [Finset.mul_sum]` to distribute the product at each coordinate before exchanging the finite sums. This is a proof-only change: the finite-family theorem, its explicit pairwise-orthogonality hypothesis, and all definitions remain unchanged. The Pythagoras module remains **UNVERIFIED** pending Muse's next build; `SingletCorrelation` was reported successful. No local build or GitHub Actions were run. The result remains the finite-coordinate vector-norm identity corresponding to equation (169), not the projector equivalence (168) or a continuous/general theorem.


## Muse module verification — finite Pythagoras and singlet correlation (2026-12-26)

Muse reports that both `FiniteOrthogonalVectorPythagoras` and `SingletCorrelation` build successfully at commit `7455bab` (exit 0). The three previously outstanding Pythagoras diagnostics (50:16, 58:31, and 99:14) are now marked `[x]` in `error/error.md`; the two SingletCorrelation diagnostics remain marked based on its earlier successful module build. Muse reports no recurrence of the five known errors; only existing linter warnings remain. The full `lake build` across all 158 files is still running on Muse's side. Accordingly, these two module results are **VERIFIED**, while the repository-wide build is **PENDING**. ChatGPT did not run a local build or GitHub Actions.


## Full repository build verified (Muse, 2026-12-26)

Muse reports that the full Lean 4.19.0 / Mathlib 4.19.0 `lake build` completed successfully at Lean-code commit `7455bab`: all 158 files completed (`6809/6810 Built CRPCRD`), exit code 0, with zero errors. Warnings remain but are non-fatal. The later commit `8886bde` and this status update change documentation/error tracking only, not Lean source. Both `FiniteOrthogonalVectorPythagoras` and `SingletCorrelation` were also confirmed successful individually. This is a Muse-reported full-build verification; ChatGPT did not run a local build or GitHub Actions.
