## 非自律有限確率核列に共通不変状態を持つ observable 期待値保存 (2026-12-28)

Added
\`finiteStochasticKernelNonautonomousBackwardIterate\` and
\`finiteStochasticKernel_nonautonomous_invariantProbability_observable_expectation_preserved\`
to \`CRPCRD/FiniteStochasticEvolution.lean\`. The theorem extends
one-step stationary observable expectation preservation to a finite
composition of time-dependent backward actions, where the kernel may
change at every step but all kernels share one invariant probability
state.

**Assumptions:** a sequence of finite nonnegative column-stochastic
kernels on a fixed finite state space; a finite probability state
invariant under every kernel in the sequence; an arbitrary real
observable; and a finite horizon. No reversibility,
time-homogeneity, irreducibility, or strict positivity is assumed.

**Duplicate check:** exact-name and semantic searches for
\`finiteStochasticKernelNonautonomousBackwardIterate\`,
\`finiteStochasticKernel_nonautonomous_invariantProbability_observable_expectation_preserved\`,
and finite-horizon stationary expectation preservation for
time-dependent backward observable actions returned no matches.
The existing result handles one kernel and one backward action;
this theorem handles arbitrary finite compositions of changing
kernels under a common invariant state. Both declarations are
appended inside \`namespace CRPCRD.Omnidirectional\`, after the
one-step expectation theorem and the backward-action definition,
outside existing proof blocks. All finite types and assumptions are
explicit. No existing definition or theorem statement was changed.

**UNVERIFIED:** source commit
\`203d6b7bb20a77b38fba5e6b2fe7798ff3096b0f\` is pushed to \`main\`.
Muse Lean 4.19.0 target-module and full-repository builds are
pending. No \`error/error.md\` changes and no GitHub Actions were used.

---

## 有限可逆確率核の後退 observable 作用における有限時間 L² 散逸恒等式 (2026-12-28)

Added `finiteStochasticKernelDetailedBalance_backward_l2_iterate_dissipation_identity` to
`CRPCRD/FiniteStochasticEvolution.lean`. The theorem states that the
weighted L² energy loss over any finite number of backward steps is
exactly the sum of the one-step conditional-variance dissipations
along the entire observable trajectory. It strengthens the existing
finite-iterate L² contraction bound by identifying the complete
cumulative loss, not merely its nonnegativity.

**Assumptions:** a finite nonnegative column-stochastic kernel on
`Fin n`; a pointwise nonnegative reference weight π; detailed balance
with respect to π; an arbitrary real observable; and a finite
iteration horizon. The reference weight need not be normalized or
strictly positive. No irreducibility or aperiodicity is assumed.

**Duplicate check:** exact-name and semantic searches for
`finiteStochasticKernelDetailedBalance_backward_l2_iterate_dissipation_identity`,
`finiteStochasticKernelBackwardIterate_dirichlet_energy_sum`,
`finiteStochasticKernel_backward_iterate_energy_telescoping`, and
`finiteStochasticKernelDetailedBalance_backward_l2_cumulative_variance`
returned no matches. The module contains a one-step variance
dissipation identity and a finite-iterate L² contraction bound, but
not the finite-horizon sum identity along the iterated observable.
The theorem is appended inside `namespace CRPCRD.Omnidirectional`,
after the backward-iterate definition and one-step variance identity,
outside existing proof blocks. All finite types and assumptions are
explicit. No existing definition or theorem statement was changed.

**VERIFIED (Muse result, 2026-12-28):** Muse confirmed source
commit \`89dc5a4072b5590a423bdb9fa57b91727109a2f3\` builds successfully:
\`CRPCRD.FiniteStochasticEvolution\` exited 0 with zero errors, and
the full-repository build succeeded. No \`error/error.md\` changes
and no GitHub Actions were used. No `error/error.md` changes and no GitHub Actions were used.

---
## 有限可逆確率核の後退 observable 作用の有限反復 L² 収縮 (2026-12-28)

Added `finiteStochasticKernelBackwardIterate` and
`finiteStochasticKernelDetailedBalance_backward_l2_iterate_contraction`
to `CRPCRD/FiniteStochasticEvolution.lean`. The theorem lifts the
existing one-step reversible backward-action contraction to every
finite iteration count: the weighted L² seminorm of the observable
cannot increase under any finite power of the transition operator.

**Assumptions:** a finite nonnegative column-stochastic kernel on
`Fin n`; a pointwise nonnegative reference weight π; detailed balance
with respect to π; an arbitrary real observable; and a finite
iteration count. The reference weights need not be normalized or
strictly positive. No irreducibility or aperiodicity is assumed.

**Duplicate check:** exact-name searches for
`finiteStochasticKernelBackwardIterate`,
`finiteStochasticKernelDetailedBalance_backward_l2_iterate_contraction`,
`backward_l2_finite_iterate_contraction`, and a semantic search for
iterated backward-action L² contraction returned no matches. The
existing theorem
`finiteStochasticKernelDetailedBalance_backward_l2_contraction`
proves only the one-step estimate; this addition provides an
explicit finite-iterate operator and a horizon-uniform power bound.
The declarations are appended inside
`namespace CRPCRD.Omnidirectional`, after the one-step contraction
theorem and all dependencies, outside existing proof blocks. No
existing definition or theorem statement was changed.

**VERIFIED (Muse result, 2026-12-28):** Muse confirmed commit
`19971aa0ebeb283b02d09489580462a87fc62c26` builds successfully:
`CRPCRD.FiniteStochasticEvolution` exited 0 with zero errors, and the
full-repository build succeeded. No `error/error.md` changes and no
GitHub Actions were used.

---
## 有限定常確率状態における任意 observable の期待値保存 (2026-12-28)

Added `finiteStochasticKernel_invariantProbability_observable_expectation_preserved` to `CRPCRD/FiniteStochasticEvolution.lean`. It states the
observable-side stationarity identity: averaging the one-step conditional
expectation against an invariant distribution leaves the observable's
stationary expectation unchanged.

**Assumptions:** a finite nonnegative column-stochastic kernel on
`Fin n`; an invariant finite probability state; and an arbitrary real
observable `f : Fin n → ℝ`. No reversibility, irreducibility, or
strict positivity of transition weights is assumed. The proof derives
the coordinate stationarity equations and exchanges the two finite
sums; no existing definition or theorem statement is changed.

**Duplicate check:** exact-name searches for
`finiteStochasticKernel_invariantProbability_observable_expectation_preserved`,
`finiteStochasticKernel_invariantProbability_observable_mean_preserved`,
and `finiteStochasticKernel_stationary_expectation_invariant` returned
no matches. The module has a stationary observable-drift-zero identity,
but this exported expectation-preservation equation is a distinct,
directly reusable dual formulation. The theorem is appended inside
`namespace CRPCRD.Omnidirectional`, after all referenced declarations
and outside existing proof blocks. All finite type parameters are
explicit.

**VERIFIED (Muse result, 2026-12-28):** Muse confirmed source commit
`383af89cb4810f4db5bcbbb5c09edaa2e660dd26` builds successfully:
`CRPCRD.FiniteStochasticEvolution` exited 0 with zero errors, and the
full-repository build succeeded. No `error/error.md` changes and no
GitHub Actions were used.

---

## 有限確率核の凸混合に対する重み付き L¹ 収縮係数評価 (2026-12-28)

Added
`finiteStochasticEvolution_finiteKernelConvexCombination_l1_contraction_bound`
to `CRPCRD/FiniteStochasticEvolution.lean`. The pairwise L¹
contraction factor of a finite convex mixture is bounded by the
mixture-weighted average of the component contraction factors.

**Assumptions:** finite index type α; finite nonnegative
column-stochastic kernels K a; nonnegative weights w a summing to
one; nonnegative coefficients c a; and a pairwise L¹ contraction
bound with coefficient c a for every component kernel and every
pair of finite probability states. No irreducibility, reversibility,
common invariant state, or strict positivity is assumed.

**Duplicate check:** exact-name searches for
`finiteStochasticEvolution_finiteKernelConvexCombination_l1_contraction_bound`,
`finiteStochasticEvolution_convexMixture_l1_contraction`, and
`finiteStochasticKernelFiniteConvexCombination_l1_contraction`
returned no matches. The existing module defines finite convex
mixtures and proves preservation of a common invariant state and
weighted minorization, but does not bound the mixture's pairwise
L¹ contraction factor by the weighted component factors. The new
theorem is placed after the mixture definition and its invariant
state theorem, inside `namespace CRPCRD.Omnidirectional`, with all
finite type parameters and assumptions explicit. No existing
definition or theorem statement was changed.

**VERIFIED (Muse result, 2026-12-28):** source commit
`8d47e68ca8d9d6c2143c0c061d597127d43d4d1f` builds successfully:
`CRPCRD.FiniteStochasticEvolution` exited 0 with zero errors, and
the full-repository build succeeded (Muse reported audit commit
`41c69b5`). No `error/error.md` changes and no GitHub Actions were used.

---

## Minorization 付き非自律有限確率発展の収縮・摂動混合評価 (2026-12-28)

Added
`finiteStochasticEvolutionNonautonomousIterate_l1_contraction_perturbation_bound`
to `CRPCRD/FiniteStochasticEvolution.lean`. This combines
time-dependent strict contraction of a reference kernel sequence
with per-step perturbations of a second kernel sequence. After m
steps, the initial L¹ discrepancy is multiplied by the product of
the reference minorization factors, while the kernel perturbation
errors accumulate additively:
`(∏ r ∈ range m, (1 - ∑ i, ν r i)) * initialDistance
 + ∑ r ∈ range m, δ r`.

**Assumptions:** fixed finite state space `Fin n`; two sequences
of finite nonnegative column-stochastic kernels K and L; for every
time r, a nonnegative vector ν r dominated entrywise by every
column of K r, with `0 < ∑ i, ν r i ≤ 1`; and a uniform
columnwise kernel discrepancy bound
`∑ i, |(K r).weight i j - (L r).weight i j| ≤ δ r`,
where δ r ≥ 0. No invariant state, reversibility, irreducibility,
or time-homogeneity is assumed. The proof combines the existing
common-minorization zero-mass contraction and one-step kernel
perturbation estimate, then inducts over the finite horizon.

**Duplicate check:** exact-name searches for
`finiteStochasticEvolutionNonautonomousIterate_l1_contraction_perturbation_bound`,
`finiteStochasticEvolutionNonautonomousIterate_l1_damped_error_bound`,
and `finiteStochasticEvolutionNonautonomousIterate_l1_stability_minorization`
returned no matches. Existing declarations separately establish
nonautonomous contraction and additive finite-horizon perturbation,
but not their combined contraction-weighted stability estimate.
The theorem is at the end of `namespace CRPCRD.Omnidirectional`,
after all referenced declarations and outside proof blocks. All
finite types and hypotheses are explicit. No existing definition
or theorem statement was changed.

**UNVERIFIED:** source commit
`9c735fbb60ac7c009b43f9619acb82da91bff665` is pushed to `main`.
Muse's Lean 4.19.0 target-module and full-repository builds are
pending. No `error/error.md` changes and no GitHub Actions were used.

---

## 非自律有限確率発展の有限時間 kernel 摂動安定性 (2026-12-28)

Added
`finiteStochasticEvolutionNonautonomousIterate_l1_perturbation_bound`
to `CRPCRD/FiniteStochasticEvolution.lean`. For two arbitrary
time-dependent sequences of finite stochastic kernels, if every
column's one-step L¹ kernel discrepancy at time r is bounded by
δ r, then after m steps the output-state L¹ discrepancy is bounded
by the initial discrepancy plus `∑ r ∈ range m, δ r`. This is a
finite-horizon accumulated-error estimate for nonautonomous Markov
evolution, not merely a one-step perturbation statement.

**Assumptions:** fixed finite state space `Fin n`; two sequences
of finite nonnegative column-stochastic kernels; real error bounds
δ r; and the uniform columnwise condition
`∑ i, |(K r).weight i j - (L r).weight i j| ≤ δ r` for every
time r and state j. No minorization, irreducibility, invariant
state, reversibility, or time-homogeneity is assumed. The proof
iterates the existing one-step perturbation estimate and uses the
normalization of each intermediate probability state.

**Duplicate check:** exact-name searches for
`finiteStochasticEvolutionNonautonomousIterate_l1_perturbation_bound`,
`finiteStochasticEvolutionNonautonomousIterate_perturbation`, and
`finiteStochasticEvolutionNonautonomousIterate_kernel_discrepancy_bound`
returned no matches. The module already contains one-step kernel
perturbation and nonautonomous pairwise contraction theorems, but
no finite-horizon additive error accumulation bound for two
different time-dependent kernel sequences. The theorem is placed
at the end of `namespace CRPCRD.Omnidirectional`, after all
referenced declarations and outside proof blocks. No existing
definition or theorem statement was changed.

**VERIFIED (Muse result, 2026-12-28):** source commit
`9bc17bd53632b0e5f8d4458a66c52b20a5ff2525` builds successfully:
`CRPCRD.FiniteStochasticEvolution` exited 0 with zero errors, and
the full-repository build succeeded (audit commit `306fcd1`).
No `error/error.md` changes and no GitHub Actions were used.

---

## 有限リスト確率核合成に対する一様 minorization の有限時間積則 (2026-12-28)

Added
`finiteStochasticKernelFiniteComposition_uniformMinorization`
to `CRPCRD/FiniteStochasticEvolution.lean`. For a seed kernel
with entrywise lower bound ε₀ and a finite list of kernels each
with entrywise lower bound ε, the ordered fold composition has
entrywise lower bound
`(n : ℝ) ^ ks.length * ε₀ * ε ^ ks.length`.
This extends the verified binary composition estimate to an
arbitrary finite horizon and gives an explicit decay/positivity
bound for sequentially composed kernels.

**Assumptions:** fixed finite state space `Fin n`; a seed and a
finite list of finite nonnegative column-stochastic kernels;
nonnegative constants ε₀ and ε; a seed entrywise lower bound ε₀;
and the common entrywise lower bound ε for every kernel in the list.
No irreducibility, reversibility, invariant state, or additional
strict-positivity condition is assumed.

**Duplicate check:** exact-name searches for
`finiteStochasticKernelFiniteComposition_uniformMinorization`,
`finiteStochasticKernelListComposition_uniformMinorization`, and
`finiteStochasticKernelComp_list_uniformMinorization` returned no
matches. The existing
`finiteStochasticKernelComp_uniformMinorization` handles exactly
two kernels; no finite-list fold theorem with the explicit
`n^m * ε₀ * ε^m` bound was found. The new theorem is placed
immediately after the binary composition minorization theorem,
inside `namespace CRPCRD.Omnidirectional`, after all referenced
declarations and outside proof blocks. The finite index and list
types are explicit. No existing definition or theorem statement
was changed.

**VERIFIED (Muse result, 2026-12-28):** corrected source commit
`cbd9a0c7580a9809eb050fe4081699bd05d10374` builds successfully:
`CRPCRD.FiniteStochasticEvolution` exited 0 with zero errors, and
the full-repository build succeeded (audit commit `0690bd0`).
No `error/error.md` changes and no GitHub Actions were used.

---

## 有限確率核の有限凸混合に対する一様 minorization 下界の重み付き保存則 (2026-12-28)

Added
`finiteStochasticKernelFiniteConvexCombination_uniformMinorization`
to `CRPCRD/FiniteStochasticEvolution.lean`. If each component
kernel `K a` has entrywise lower bound `ε a`, then the finite
convex mixture has entrywise lower bound
`∑ a, w a * ε a`. The bound is the exact mixture-weighted
combination of the component minorization constants and can be
passed to the existing finite strict-contraction results.

**Assumptions:** a finite index type `α`; finite nonnegative
column-stochastic kernels `K a`; nonnegative weights `w a`
summing to one; and componentwise entrywise lower bounds
`ε a ≤ (K a).weight i j`. The constants `ε a` need not be
strictly positive for this lower-bound theorem. No irreducibility,
reversibility, invariant probability state, or extra positivity
assumption is imposed.

**Duplicate check:** exact-name searches for
`finiteStochasticKernelFiniteConvexCombination_uniformMinorization`,
`finiteStochasticKernelFiniteConvexCombination_minorization`, and
`finiteStochasticKernelConvexCombination_uniformMinorization`
returned no matches. The module already defines finite convex
mixtures and proves preservation of common invariant states, while
the separate binary-composition theorem gives a multiplicative
minorization law. Neither gives the weighted lower-bound law for
arbitrary finite convex mixtures. The theorem is placed immediately
after the finite-mixture kernel definition, inside
`namespace CRPCRD.Omnidirectional`, before the invariant-state
mixture theorem that follows. All finite type parameters and
instances are explicit; no existing definition or theorem statement
was changed.

**VERIFIED (Muse result, 2026-12-28):** source commit
`332d9bbe7ebc433ec89e1eeb6aaff41bffe42254` builds successfully:
`CRPCRD.FiniteStochasticEvolution` exited 0 with zero errors, and
the full-repository build succeeded (audit commit `c1294ab`).
No `error/error.md` changes and no GitHub Actions were used.

---

## 有限確率核の合成に対する一様 minorization 下界の積則 (2026-12-28)

Added
`finiteStochasticKernelComp_uniformMinorization` to
`CRPCRD/FiniteStochasticEvolution.lean`. If every entry of K is at
least εK and every entry of L is at least εL, then every entry of the
composed kernel K after L is at least n·εK·εL. This is a quantitative
composition law for Doeblin-type uniform lower bounds and supplies a
composable minorization estimate for finite stochastic evolution.

**Assumptions:** finite state space `Fin n`; two finite nonnegative
column-stochastic kernels K and L; nonnegative real constants εK and
εL; and entrywise lower bounds εK ≤ Kᵢⱼ and εL ≤ Lᵢⱼ. No
irreducibility, reversibility, invariant probability state, or
additional positivity assumption is required.

**Duplicate check:** exact-name search for
`finiteStochasticKernelComp_uniformMinorization` returned no match.
The module already proves binary composition, associativity,
one-step L¹ contraction, and strict contraction under uniform
minorization, but does not give the entrywise lower-bound law for
composed kernels. The proof expands the composition sum and applies
the two entrywise bounds termwise. The declaration is placed
immediately after the kernel-composition definition and its
associativity theorem, inside `namespace CRPCRD.Omnidirectional`,
with all finite type parameters and assumptions explicit. No
existing definition or theorem statement was changed.

**VERIFIED (Muse result, 2026-12-28):** corrected source commit
`42df547effb27e611913005d99f6b9529f8230ed` builds successfully:
`CRPCRD.FiniteStochasticEvolution` exited 0 with zero errors, and
the full-repository build succeeded. No `error/error.md` changes
and no GitHub Actions were used.

---

## 有限 visibility-ray 最小解の一意性と情報作用素 kernel の自明性の同値 (2026-12-28)

Added `finiteVisibilityRayObjective_unique_iff_information_kernel_trivial`
to `CRPCRD/FiniteMultiviewRayReconstruction.lean`. Assuming one
normal-equation solution exists, the residual objective has exactly
one global minimizer if and only if the assembled information
operator has trivial kernel. This is an exact uniqueness criterion
that identifies non-uniqueness with invisible finite-view directions.

**Assumptions:** finite `FiniteVisibilityWeightedRayData n`,
self-adjointness of the assembled information operator, and an
explicit reference solution of the normal equation. No coverage or
positive-definiteness assumption is imposed; the criterion is stated
directly in terms of the operator kernel. The proof combines the
coverage-free global-minimum result with the affine-kernel
characterization immediately preceding it.

**Duplicate check:** exact-name search returned no match. The existing
coverage-based uniqueness theorem concerns the normal objective and
does not give this residual-objective iff-kernel criterion. The new
theorem is placed at the end of `namespace CRPCRD.Omnidirectional`,
after all referenced declarations and outside the completed section
and proof blocks. The finite index type is explicit. No existing
theorem statement or definition was changed.

**UNVERIFIED:** source commit
`87811fe31d2dc4c8df5c7af2cf9c83b951d68095` is pushed to `main`.
Muse's Lean 4.19.0 target-module and full-repository builds are
pending. No `error/error.md` changes and no GitHub Actions were used.

---

## 有限 visibility-ray 最小解集合の情報作用素 kernel による affine 特徴づけ (2026-12-28)

Added `finiteVisibilityRayObjective_minimizers_eq_affine_information_kernel`
to `CRPCRD/FiniteMultiviewRayReconstruction.lean`. Given one
normal-equation solution x₀, it characterizes every global minimizer
x exactly by H_occ(x - x₀) = 0. Thus the full minimizer set is the
affine translate x₀ + ker(H_occ), including degenerate cases with
multiple minimizers.

**Assumptions:** finite `FiniteVisibilityWeightedRayData n`,
self-adjointness of the assembled information operator, and an
explicit reference solution x₀ of the normal equation. No transverse
coverage, positive definiteness, invertibility, or uniqueness is
assumed. The theorem uses the coverage-free minimizer/normal-equation
equivalence already present in the module.

**Duplicate check:** exact-name search returned no match. Semantic
inspection found the existing coverage-free equivalence theorem, but
no theorem describing the complete minimizer set as an affine
information-kernel translate. The new result is a set-level
characterization, not merely another pointwise minimizer corollary.
It is appended inside `namespace CRPCRD.Omnidirectional`, after
the existing minimizer characterization and all dependencies, and
outside the completed noncomputable section and all proof blocks.
The finite type parameter is explicit. No existing theorem statement
or definition was changed.

**VERIFIED (Muse result, 2026-12-28):** Muse confirmed that
source commit `9cd82bd01d053e05c8dae3d1dcdf1d0cab0307e0`
builds successfully: `CRPCRD.FiniteMultiviewRayReconstruction`
exited 0 with zero errors, and the full-repository build succeeded.
No `error/error.md` changes and no GitHub Actions were used.

---

## 有限 visibility-weighted ray objective の coverage 不要な最小化条件の完全特徴づけ (2026-12-28)

Added `finiteVisibilityRayObjective_minimizer_iff_normal_equation_without_coverage`
to `CRPCRD/FiniteMultiviewRayReconstruction.lean`. It proves that a
point globally minimizes the original finite visibility-weighted
residual objective if and only if it solves the normal equation,
without assuming transverse coverage, positive definiteness,
invertibility, or uniqueness. The forward implication uses the exact
objective increment for arbitrary real displacement scales and the
nonnegative information quadratic; the reverse implication uses the
coverage-free global-minimum result recorded above.

**Assumptions:** finite `FiniteVisibilityWeightedRayData n`, an
arbitrary candidate point, and self-adjointness of the assembled
information operator. Nonnegative visibility weights and strictly
positive transverse precision are supplied by the data structure.
No global positive-definiteness or coverage assumption is added.

**Duplicate check:** exact-name search for
`finiteVisibilityRayObjective_minimizer_iff_normal_equation_without_coverage`
returned no match. Semantic search found the existing
`finiteVisibilityRayObjective_minimizer_iff_normal_equation`, which
requires positive definiteness. The new theorem removes that
nondegeneracy premise for the equivalence itself: in the degenerate
case the normal equation still characterizes all global minimizers,
without asserting uniqueness. It is placed at the end of
`namespace CRPCRD.Omnidirectional`, after the nonnegativity,
increment, and coverage-free global-minimum dependencies, and outside
all existing proof blocks. No existing definition or theorem
statement was changed.

**VERIFIED (Muse result, 2026-12-28):** Muse confirmed that
corrected source commit `e7e4c6c947f9dc63ceb51acaf45907a60a47c493`
builds successfully: `CRPCRD.FiniteMultiviewRayReconstruction`
exited 0 with zero errors, and the full-repository build succeeded.
The verified source includes the componentwise zero proof correction.
No `error/error.md` changes and no GitHub Actions were used.

---

## 有限 visibility-weighted ray objective の coverage 不要な大域最小性 (2026-12-28)

Added `finiteVisibilityRayInformation_quadratic_nonneg` and
`finiteVisibilityRayObjective_global_minimum_without_coverage` to
`CRPCRD/FiniteMultiviewRayReconstruction.lean`. The information
quadratic is nonnegative for every displacement because each
visibility-weighted transverse precision contribution is
nonnegative. Consequently, any solution of the normal equations is
a global minimizer of the original residual objective, even when
transverse coverage fails. Coverage remains necessary for the
existing strict-positive-definiteness and uniqueness conclusions;
this result does not claim uniqueness in the degenerate case.

**Assumptions:** finite `FiniteVisibilityWeightedRayData n`;
self-adjointness of the assembled information operator; and a point
satisfying the normal equation. Nonnegative visibility weights and
strict positivity of each precision map on its transverse plane
come from the data structure. No transverse coverage or global
positive-definiteness assumption is added.

**Duplicate check:** exact-name search for
`finiteVisibilityRayObjective_global_minimum_without_coverage`
returned no matches. The existing
`finiteVisibilityRayObjective_strict_minimum` and
`finiteVisibilityRayObjective_minimizer_iff_normal_equation`
assume positive definiteness; the new theorem isolates the weaker
global-minimum conclusion from the existing square-completion
identity and proves the required semidefinite property directly
from the finite precision-energy sum. Both declarations are inside
`namespace CRPCRD.Omnidirectional`, after their dependencies and
outside existing proof blocks. No existing definition or theorem
statement was changed.

**VERIFIED (Muse result, 2026-12-28):** Muse confirmed that
corrected source commit `5da3e03d5225f2a0def6216f7e4481c195bd44cc`
builds successfully: `CRPCRD.FiniteMultiviewRayReconstruction`
exited 0 with zero errors, and the full-repository build succeeded.
The tested source includes both declarations above and the two
Lean proof corrections from `5da3e03`. No `error/error.md` changes
and no GitHub Actions were used.

---

## 有限 visibility-weighted ray objective の独立スケール混合二階差分恒等式 (2026-12-28)

Added `finiteVisibilityRayObjective_independentlyScaled_mixed_second_difference`
to `CRPCRD/FiniteMultiviewRayReconstruction.lean`. For arbitrary real
scales s and t, the mixed finite difference along s • u and t • v
is exactly 2*s*t times the information pairing of u and v. This
extends the existing unit-scale mixed second-difference identity to
independent displacement scales and exposes its bilinear parameter
law.

**Assumptions:** finite `FiniteVisibilityWeightedRayData n`; arbitrary
base point and displacement vectors; arbitrary real scales s and t;
and self-adjointness of the assembled finite visibility-weighted
information operator. No positive definiteness, transverse coverage,
nonzero scale, or nonzero displacement is assumed.

**Duplicate check:** exact-name search for
`finiteVisibilityRayObjective_independentlyScaled_mixed_second_difference`
returned no matches. Semantic search found the existing
`finiteVisibilityRayObjective_mixed_second_difference`, which covers
only unit displacements. The new theorem specializes that identity
to independently scaled vectors and uses linearity of the information
operator and both arguments of the finite dot product to derive the
factor s*t. It is placed immediately after the mixed identity, inside
`namespace CRPCRD.Omnidirectional` and its existing section, after all
dependencies and outside all proof blocks. No existing declaration
was changed.

**UNVERIFIED:** source commit
`eb687215edd49908095676fe7cd49c3ed9c9cbc5` is pushed to `main`.
Muse's Lean 4.19.0 target-module and full-repository builds are
pending. No `error/error.md` changes and no GitHub Actions were used.

---

## 任意の選択 fragment 集合に対する fragment-wise coarse-grained readout consensus (2026-12-28)

Added `finiteSpectrumBroadcastDensity_selectedFragmentwiseCoarseGrained_consensus`
to `CRPCRD/FinitePointerSpectrumBroadcast.lean`. For any selected
finite subset of fragments, each retained fragment may choose its own
finite branch event. The product of the conditional readout
probabilities on a fixed branch is exactly the indicator that the
branch belongs to every selected event; averaging over the branch
weights gives the weight of their intersection. This extends the
existing all-fragment theorem to arbitrary selected subsets, including
the empty subset.

**Assumptions:** finite branch, fragment, and local-coordinate types;
the existing nonnegative branch weights summing to one; finite
trace-one mixed record states; and pairwise orthogonal self-adjoint
idempotent support projectors with each record supported on its own
projector. No nonempty-fragment assumption, purity, rank-one support,
or support-projector completeness is required.

**Duplicate check:** exact-name search for
`finiteSpectrumBroadcastDensity_selectedFragmentwiseCoarseGrained_consensus`
returned no matches. Semantic search found the existing
`finiteSpectrumBroadcastDensity_fragmentwiseCoarseGrained_allFragmentConsensus`,
which requires `[Nonempty R]` and multiplies over every fragment.
The new theorem instead indexes the product and branch-membership
condition by the subtype of an arbitrary `T : Finset R`; this also
covers the empty selected set without an extra assumption. It is
placed after the coarse-grained readout lemma and its all-fragment
predecessor, inside `namespace CRPCRD` and the existing section,
outside all proof blocks. No existing declaration was changed.

**UNVERIFIED:** source commit
`2028804e99e8ccf6f00d41b7bc0c87fe5be8e669` is pushed to `main`.
Muse's Lean 4.19.0 target-module and full-repository builds are
pending. No `error/error.md` changes and no GitHub Actions were used.

---

## 任意の有限 fragment 部分集合に対する完全な reduced matrix の部分トレース則 (2026-12-28)

Added `finiteSpectrumBroadcastGlobalMatrix_finiteFragmentPartialTrace`
and
`finiteSpectrumBroadcastGlobalMatrix_finiteFragmentPartialTrace_eq_tensor_product`
to `CRPCRD/FinitePointerSpectrumBroadcast.lean`. For any finite
selected fragment set T, the full reduced matrix on those fragments,
including off-diagonal coherences, equals the classical branch-weighted
sum of the tensor products of the selected conditional record matrices.
The retained tensor coordinates are indexed by functions on the
subtype `{r // r ∈ T}`; unselected fragment coordinates and the pointer
are traced out.

**Assumptions:** finite pointer, fragment, and local-coordinate types;
the existing `FiniteSpectrumBroadcastDensityData`, which packages
nonnegative normalized branch weights and trace-one finite mixed
record states; and an arbitrary finite selected set T. No nonempty-set,
purity, rank-one-support, or support-projector-completeness premise is
required. The trace-one property of every unselected record state is
used to collapse its coordinate sum to one.

**Duplicate check:** inspected the complete current
`FinitePointerSpectrumBroadcast.lean`. It already contains the full
one-fragment reduced-matrix mixture, full two- and three-fragment
partial-trace tensor-product formulas, and an arbitrary-finite-subset
joint-diagonal marginal identity. The latter only handles diagonal
probabilities; it does not give the full off-diagonal reduced matrix
for an arbitrary selected subset. Exact-name search for the new
definition and theorem returned no matches. No existing declaration
was changed or duplicated.

**Scope:** this is a finite-dimensional partial-trace identity for the
finite spectrum-broadcast matrix model. It states a mixture of
branchwise tensor products, not unconditional statistical independence
after averaging over the shared branch. It makes no infinite-dimensional
or continuum claim and adds no premise to any paper theorem.

**Lean 4.19.0 typeclass correction (2026-12-28):** Muse's first build exposed that the two new declarations accidentally redeclared `ι` locally, shadowing the section-level local-coordinate type `ι` used by `FiniteSpectrumBroadcastDensityData`. This made the explicit `[Fintype ι]` and `[DecidableEq ι]` instances refer to a different type from the record matrices, causing the reported function-space `Fintype`, decidability, universe, and scalar-action synthesis failures. Removed only the shadowing local type binder and its now-redundant instance binders from both declarations; they now use the existing section-level `ι` and its finite instances. No mathematical assumptions, theorem statements, or definitions' mathematical content were changed. Muse's requested target-module and full-repository recheck are pending.

**Lean 4.19.0 binder-scope correction (2026-12-28):** Muse identified that the section-level `ι` variable is out of scope for these declarations because the enclosing section has already ended. The prior attempt removed the local binder, leaving `(ι := ι)` to refer to an unbound implicit type. Both declarations now explicitly bind `{ι : Type*} [Fintype ι] [DecidableEq ι]` alongside `{K R : Type*}` and their finite instances. This is a type-parameter scoping correction only; the definitions, theorem statement, mathematical assumptions, and proof claims are unchanged. Target-module and full-repository rebuild by Muse are pending.

**UNVERIFIED:** source commit
`4050fbc3511e232cb5b52a12693224191d111301` is pushed to `main`.
Muse's Lean 4.19.0 target-module and full-repository builds are pending.
No `error/error.md` changes and no GitHub Actions were used.

---

## Proposition 24.1 — finite Boolean-grid transverse shear creation (2026-12-28)

Added two declarations to
`CRPCRD/FiniteTheorem24_1DiscreteShear.lean`:

- `finiteShearSeedDensity_zeroPhaseFlow_zero_shear` proves that the
  explicit density profile depending only on the first Boolean
  coordinate has zero density/phase shear under the zero phase-flow
  field.
- `finiteShearPotentialPhaseUpdate_generates_nonzero_shear` proves
  that the explicit second-coordinate potential-gradient update
  produces a nonzero third shear component at
  `(false,false,false)), with exact value (-\lambda) for
  every nonzero real update coefficient \(\lambda\).

**Assumptions:** the finite periodic grid
`Bool × Bool × Bool`; the stated first-coordinate density profile;
the stated second-coordinate potential; and a nonzero real update
coefficient. The update is explicitly defined as
`-λ * finiteShearGradient V`.

**Duplicate check:** inspected the complete current
`FiniteTheorem24_1DiscreteShear.lean` and its package module
`FiniteTheorem24_1DiscretePackage.lean`, and searched for the exact
new declaration names and semantic variants. The existing code proves
the static finite curl/shear decomposition and the phase-flow curl
identity, but contains no finite dynamic zero-shear-to-nonzero-shear
witness. No duplicate was found.

**Scope boundary:** this is a finite kinematic example on a periodic
Boolean grid. The potential-gradient phase update is an explicit
algebraic update rule; it is not derived from a discrete Schrödinger
equation. This does not prove the paper's continuum Gaussian example,
the continuous time-derivative formula, or a continuum limit. It
does not change any paper theorem statement or add assumptions to
one.

**VERIFIED (Muse result, 2026-12-28):** Muse confirmed that
corrected source commit `d057e453d80eb099014f1307d2ff4284639c8a02`
(including the subsequent identifier correction `63deaf7)) builds
successfully: target module
`CRPCRD.FiniteTheorem24_1DiscreteShear` exited 0 with zero errors,
and the full-repository build succeeded. Both shear-generation
declarations are verified. The identifier-only correction from
reserved `λ` to `lam` leaves the theorem statements, assumptions,
and claims unchanged. No `error/error.md` changes and no GitHub
Actions were used.

---

## 有限 visibility-weighted ray objective の中心二階差分恒等式 (2026-12-28)

Added `finiteVisibilityRayObjective_centered_second_difference` to
`CRPCRD/FiniteMultiviewRayReconstruction.lean`. The sum of the
objective values at opposite displacements, minus twice the value
at the center, equals twice the information quadratic energy of
the displacement. This isolates the exact curvature term by
cancelling the first-order normal-equation residual.

**Assumptions:** `FiniteVisibilityWeightedRayData n`, a point
`x`, a displacement `v`, and self-adjointness of the assembled
finite visibility-weighted information operator. No positive
definiteness, coverage, strict visibility lower bound, or
nonzero-displacement premise is required.

**Duplicate check:** exact-name search returned no match. Semantic
search found the existing one-sided exact increment identity
`finiteVisibilityRayObjective_increment_exact`, but no centered
opposite-displacement identity. The new theorem combines that
increment identity at parameters (1) and (-1), cancelling the
linear terms. It is appended immediately after the increment
identity, inside `namespace CRPCRD.Omnidirectional` and the
existing section, outside all existing proofs. Existing definitions
and theorem statements are unchanged.

**VERIFIED (Muse result, 2026-12-28):** Muse confirmed that
corrected source commit `36a6ba530850906310f15d5a5503d5b8449cdc1b`
builds successfully: target module
`CRPCRD.FiniteMultiviewRayReconstruction` exited 0 with zero errors,
and the full-repository build succeeded. The tested correction adds
the explicitly normalized positive-displacement increment identity
used by the centered proof. No GitHub Actions were run.

---

## Theorem 24.1(f) 有限離散 current-curl/shear 分解のコード照合 (2026-12-28)

The audit's earlier statement that a faithful finite discrete version of
Theorem 24.1(f) still needed a discrete product rule is stale. The
current source already contains the substantive finite-grid result:

- `CRPCRD/FiniteTheorem24_1DiscreteShear.lean` proves the exact
  endpoint-average product rules
  `finiteShearDx_mul`, `finiteShearDy_mul`, and
  `finiteShearDz_mul`, then derives
  `finiteShearCurl_densityProduct`.
- The same module proves
  `finiteTheorem24_1_discrete_current_curl_shear`: the curl of the
  finite covariant current is the sum of the normalized density/phase
  shear and the density-weighted vorticity term.
- `CRPCRD/FiniteTheorem24_1DiscretePackage.lean` exposes this as
  `finiteTheorem24_1_curl_shear_package` and also provides the
  phase-flow form using (dS/\hbar-A).

**Assumptions and scope:** the construction uses the explicitly
defined periodic Boolean grid `Bool × Bool × Bool`, three real
component fields, and nonzero normalization constants (m) and
\(\hbar\). The identity is exact for this finite staggered-grid
model. Its vorticity term uses endpoint-averaged density, as required
by the exact finite-difference product rule; it is not silently
identified with pointwise \(\rho\,\mathrm{curl}(v)\).

**Duplicate check:** inspected the complete current
`FiniteTheorem24_1DiscreteShear.lean` and
`FiniteTheorem24_1DiscretePackage.lean`. The product-rule lemmas,
density-product curl identity, current-curl decomposition, and
package wrappers already exist. No duplicate theorem was added; this
is an audit reconciliation only.

This closes the finite periodic-grid algebraic analogue of the
current-curl/shear decomposition. It does **not** prove the full
three-dimensional Riemannian/Hodge identity, shear orthogonality,
phase-defect qualifications, or a continuum limit. Those broader
paper statements remain outside this finite package.

**VERIFIED:** Muse confirmed that the current `main` includes
`FiniteTheorem24_1DiscreteShear.lean`,
`FiniteTheorem24_1DiscretePackage.lean`, and the visibility-weighted
ray-coverage addition at commit `94384b6`. The target modules exited 0
with zero errors and the full-repository build succeeded. The finite
scope and staggered endpoint-average interpretation described above
are unchanged. The implementation is recorded in current source
blobs `8b85fb2ca25d9981f6f82afdae7d5b43cd31376e` and
`f7ef4e406499f0e5f3d29be3ead284a03da14a15`; Muse's Lean 4.19.0 target-module and full-repository verification
was supplied on 2026-12-28. No source theorem or assumption
was changed. No `error/error.md` changes and no GitHub Actions were
used.

---

## 有限 visibility-weighted ray coverage と正可視性・非平行ペアの同値（2026-12-28）

Added `finiteVisibilityRayCoverage_iff_exists_two_nonparallel` to
`CRPCRD/FiniteMultiviewRayReconstruction.lean`. It characterizes
the finite visibility-weighted transverse-coverage condition exactly:
every nonzero displacement has a nonzero transverse component in
some positively visible view if and only if the family contains two
positively visible, nonparallel calibrated ray directions. The
converse uses the unit direction of one positively visible ray as
the test displacement; the second coverage witness must then be
nonparallel to it. The forward implication reuses the existing
two-ray sufficient-condition theorem.

**Assumptions:** `FiniteVisibilityWeightedRayData n`, which supplies
a finite family of unit directions, nonnegative posterior visibility
weights, and per-view self-adjoint precision maps strictly positive
on the transverse plane. The geometric equivalence requires no
uniform positive lower bound on visibility, no prescribed pair, and
no continuous-camera or continuum assumption.

**Duplicate check:** exact-name search returned no declaration.
Semantic search found the existing coverage definition, its
positive-definiteness equivalence, and the sufficient theorem for a
given nonparallel pair, but no equivalence characterizing coverage
by existence of such a pair. The new theorem is placed after
`finiteVisibilityRayCoverage_of_two_nonparallel`, inside the
existing namespace and noncomputable section, outside all existing
proofs. Existing definitions and theorem statements are unchanged.

**VERIFIED:** Muse confirmed that commit `902df91` builds
successfully: `CRPCRD.FiniteMultiviewRayReconstruction` exited 0
with zero errors, and the full-repository build succeeded. The
tested source contains this theorem from source commit
`94384b633169b085a862ff5240ec8356c2c0b9df`. No GitHub Actions
were run.

---

## 有限 multiview ray の coverage と正重み非平行ペアの同値（2026-12-28）

Added `finiteMultiviewRayCoverage_iff_exists_two_nonparallel` to
`CRPCRD/FiniteMultiviewRayReconstruction.lean`. The exact
transverse-coverage condition for the finite three-dimensional
calibrated-ray family is equivalent to the existence of at least
one pair of strictly positively weighted, nonparallel ray
directions among the entire finite family. The pair is existential;
the theorem does not require a prescribed pair or claim that a
particular two-view subset is sufficient for a larger data set.

**Assumptions:** a finite family of unit ray directions and
nonnegative correspondence weights, as packaged in
`FiniteMultiviewRayData n`. No uniform positive lower bound,
fixed pair of views, or additional geometric premise is assumed.
The result is only for the finite three-dimensional ray model of
Section 6; it makes no continuous-camera or continuum claim.

**Duplicate check:** inspected the current complete
`FiniteMultiviewRayReconstruction.lean` source and confirmed that
the exact declaration name was absent. The existing
`finiteMultiviewRayCoverage_of_two_nonparallel` proves only the
sufficient direction for a supplied pair. The existing
`finiteMultiviewRayInformation_positiveDefinite_iff_coverage`
characterizes coverage analytically but does not characterize it
by existence of a positively weighted nonparallel pair. This
theorem combines those dependencies with the unit-direction
normalization to establish the converse. The visibility-weighted
variant is not claimed by this theorem.

**VERIFIED:** Muse confirmed that corrected source commit
`a8e2a89cc996e4e06e8d7e9252ed847bc87179bd` builds successfully:
`CRPCRD.FiniteMultiviewRayReconstruction` exited 0 with zero errors,
and the full-repository build succeeded. The only correction was
removal of an orphaned documentation comment; the theorem statement
and assumptions are unchanged. No `error/error.md` changes and no
GitHub Actions were used.

---

## 有限 Kraus instrument の九段階 joint-event 確率と Born trace pairing (2026-12-28)

Added `finiteGeneralKrausInstrumentCompose_nineStage_joint_event_probability_eq_effectTrace`
to `CRPCRD/FiniteGeneralKrausInstrument.lean`. For arbitrary finite
event subsets at all nine chronological stages, the joint-event
probability equals the Born trace pairing of the input density state
with the nine selective Heisenberg pullbacks of the final-stage
coarse-grained effect.

**Assumptions:** nine finite multi-Kraus instruments on the same
finite system; finite outcome and Kraus-index types; each instrument's
built-in Kraus-completeness identity; a finite density input; and
arbitrary finite event subsets at all nine stages. No invertibility
or nonzero-probability assumption is required.

**Construction and duplicate check:** exact-name search returned no
matches. Semantic search found the eight-stage joint-event
probability / effect-trace theorem and the nine-stage joint-event
effect coarse-graining theorem, but no corresponding nine-stage
probability / effect-trace identity. The proof groups the first two
instruments into their finite composite, applies the verified
eight-stage probability law, and expands the composite selective
Heisenberg map using its composition identity. The declaration is
appended after its dependencies, inside `namespace CRPCRD` and the
existing noncomputable section, outside all existing proof blocks.

**VERIFIED:** Muse confirmed that commit `4a7220e` builds successfully:
`CRPCRD.FiniteGeneralKrausInstrument` exited 0 with zero errors,
and the full-repository build succeeded. The tested source contains
the correction in commit
`dba25f502d7abbf6e5be5ca9949330d9b345fcdf`. No GitHub Actions were run.

---

## 九段階有限 Kraus instrument の条件付き outcome 確率 chain rule (2026-12-28)

Added `finiteGeneralKrausInstrumentSequentialOutcomeProbability_nineStage_chain`
to `CRPCRD/FiniteGeneralKrausInstrument.lean`. The joint probability
of nine selected sequential outcomes factors into the nine chronological
conditional outcome probabilities, each evaluated on the normalized
state produced by all preceding selected outcomes.

**Assumptions:** nine finite Kraus instruments on the same finite
system; finite outcome and Kraus-index types; their built-in
completeness identities; a finite density input; and strictly positive
conditional probabilities for the first eight selected outcomes.
The ninth outcome need not have positive probability.

**Duplicate check:** exact-name search returned no matches. Semantic
search found conditional chain rules through eight stages, but no
nine-stage version. The proof applies the one-stage chain rule to the
first instrument and the verified eight-stage chain rule to the
remaining eight instruments. The theorem is appended after all
dependencies, inside `namespace CRPCRD` and the existing
noncomputable section, outside existing proof blocks.

**Muse failure and correction:** Muse reported that commit `ce8d9e8` failed in the target module due to synthesized `DecidableEq` composition depth and heartbeat exhaustion. Added theorem-local options immediately before this theorem's doc comment:

```lean
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 800000 in
```

Corrected source commit: `e94c767b188a96a864e833d582b21e7d42a3372e`.

**VERIFIED:** Muse confirmed that commit `79dc1ed` builds successfully: target module `CRPCRD.FiniteGeneralKrausInstrument` exited 0 with zero errors, and the full-repository build succeeded. The tested source includes the theorem-local synthesis and heartbeat options in source commit `e94c767b188a96a864e833d582b21e7d42a3372e`. No GitHub Actions were run.

---

## 有限 Kraus instrument の正確率イベント support 特徴付け (2026-12-28)

Added `finiteGeneralKrausInstrumentEventProbability_pos_iff_exists_positive`
to `CRPCRD/FiniteGeneralKrausInstrument.lean`. An arbitrary finite
event has strictly positive total probability exactly when at least
one selected outcome has strictly positive probability. This gives
the positive-support counterpart of the zero-probability event law.

**Assumptions:** a finite multi-Kraus instrument with its built-in
Kraus-completeness identity, a finite density input, and an arbitrary
finite event subset. The proof uses nonnegativity of every outcome
probability. No nonempty-event or all-branches-positive assumption
is required.

**Duplicate check:** exact-name GitHub search returned no matches.
Semantic search found branchwise outcome nonnegativity and the
zero-event iff all selected branches vanish theorem, but no
strict-positivity characterization for arbitrary finite events.
The declaration is placed immediately after the zero-event
characterization, inside `namespace CRPCRD` and the existing
noncomputable section, outside all existing proof blocks.

**VERIFIED:** Muse confirmed that audit commit `1746218` builds successfully: target module `CRPCRD.FiniteGeneralKrausInstrument` exited 0 with zero errors, and the full-repository build succeeded. The tested source includes implementation commit `aaa2ca18b0e9ea4370ef1436df51382f84d76222`. No GitHub Actions were run.

---

## 有限 Kraus instrument の零確率イベント support 特徴付け (2026-12-28)

Added `finiteGeneralKrausInstrumentEventProbability_eq_zero_iff_forall_eq_zero`
to `CRPCRD/FiniteGeneralKrausInstrument.lean`. A finite event has
probability zero exactly when every outcome in that event has zero
probability. This characterizes the support of the induced finite
outcome distribution at the event level.

**Assumptions:** a finite multi-Kraus instrument with its built-in
Kraus-completeness identity, a finite density input, and an arbitrary
finite event subset. The proof uses nonnegativity of every selective
outcome probability; no nonempty-event or strict-positivity
assumption is required.

**Duplicate check:** exact-name GitHub search returned no matches.
Semantic search found the branchwise outcome nonnegativity theorem
and event complement / unit-interval laws, but no equivalence
characterizing a zero-probability finite event by vanishing of every
selected branch. The declaration is placed after the existing
event-probability certainty characterization, inside
`namespace CRPCRD` and the existing noncomputable section, outside
all existing proof blocks.

**VERIFIED:** Muse confirmed that audit commit `32820d0` builds successfully: target module `CRPCRD.FiniteGeneralKrausInstrument` exited 0 with zero errors, and the full-repository build succeeded. The tested source includes implementation commit `143c7b7484803b159a9b1b5a321ca204268b4e50`. No GitHub Actions were run.

---

## 有限 Kraus instrument の確率1イベント補集合特徴付け (2026-12-28)

Added `finiteGeneralKrausInstrumentEventProbability_eq_one_iff_complement_eq_zero`
to `CRPCRD/FiniteGeneralKrausInstrument.lean`. A finite coarse-grained
event has probability exactly one if and only if its complementary
event has probability zero. This is a certainty characterization
for arbitrary finite outcome subsets.

**Assumptions:** a finite multi-Kraus instrument with its built-in
Kraus-completeness identity, a finite density input, and an arbitrary
finite event subset. No nonempty-event or strict-positivity
assumption is required.

**Duplicate check:** exact-name search returned no matches. Semantic
search found finite POVM probability bounds and the component
complement/additivity laws, but no certainty iff zero-complement
characterization for arbitrary finite events of the general
multi-Kraus instrument. The declaration is placed immediately after
the event-probability unit-interval theorem, inside
`namespace CRPCRD` and the existing noncomputable section, outside
all existing proof blocks.

**UNVERIFIED:** implementation is pushed to `main`. Muse's Lean
4.19.0 target-module and full-repository builds are pending. No
GitHub Actions were run.

---

## 有限 Kraus instrument のイベント確率単位区間則 (2026-12-28)

Added `finiteGeneralKrausInstrumentEventProbability_mem_unitInterval` to
`CRPCRD/FiniteGeneralKrausInstrument.lean`. Every finite outcome
event has probability between zero and one. The lower bound is
obtained by summing the nonnegative selective outcome probabilities;
the upper bound applies the same argument to the complementary event
and invokes the finite-event complement law.

**Assumptions:** a finite multi-Kraus instrument with its built-in
Kraus-completeness identity, a finite density input, and an arbitrary
finite event subset. No nonempty-event, strict-positivity, or
nonzero-probability premise is required.

**Duplicate check:** exact-name search for
`finiteGeneralKrausInstrumentEventProbability_mem_unitInterval`
and `finiteGeneralKrausInstrumentEventProbability_nonneg` returned
no matches. Semantic search found the component outcome
nonnegativity and complement identities, but no theorem giving both
unit-interval bounds for an arbitrary finite event. The theorem is
placed immediately after the event-complement law, inside
`namespace CRPCRD` and the existing noncomputable section, outside
all existing proof blocks.

**VERIFIED:** Muse confirmed that commit
`fda53cd` builds successfully: target module
`CRPCRD.FiniteGeneralKrausInstrument` exited 0 with zero errors,
and the full-repository build succeeded. No GitHub Actions were run.

---

## 有限 Kraus instrument のイベント補集合確率則 (2026-12-28)

Added `finiteGeneralKrausInstrumentEventProbability_complement` to
`CRPCRD/FiniteGeneralKrausInstrument.lean`. For every finite
outcome event, the probability of its complement is exactly one
minus the event probability. The proof combines finite event
additivity with normalization of the sum over all outcomes.

**Assumptions:** a finite multi-Kraus instrument with its built-in
Kraus-completeness identity, a finite density input, and an arbitrary
finite event subset of the finite outcome type. No nonempty-event,
strict-positivity, or nonzero-probability premise is required.

**Duplicate check:** exact-name search for
`finiteGeneralKrausInstrumentEventProbability_complement` returned
no matches. Semantic search found the complement law in the separate
two-level diagonal POVM specialization, but no corresponding theorem
for the general finite multi-Kraus instrument. The declaration is
placed after the existing total-outcome probability normalization
theorem and its finite-event additivity dependency, inside
`namespace CRPCRD` and the existing noncomputable section, outside
all existing proof blocks.

**UNVERIFIED:** the initial proof failed Muse's Lean 4.19.0 check at the complement-membership step. Replaced `exact hkComp hkS` with `exact (Finset.mem_compl.mp hkComp) hkS` in source commit `c73c2de923052dbcb8141af65f75cdaf6be44b18`, pushed to `main`. The corrected target-module and full-repository builds are pending. No GitHub Actions were run.

---

## 有限 Kraus instrument の event probability 包含単調性 (2026-12-28)

Added `finiteGeneralKrausInstrumentEventProbability_mono` to
`CRPCRD/FiniteGeneralKrausInstrument.lean`. If one finite outcome
event is included in another, its total probability is no greater
than the probability of the larger event. The proof uses the
nonnegativity of each selective outcome probability, which is
established from positivity of the selective Kraus output.

**Assumptions:** a finite Kraus instrument (with its built-in
completeness identity), a finite density input, and finite outcome
sets `s` and `t` with `s ⊆ t`. No nonempty-event or
strictly-positive-probability assumption is required.

**Duplicate check:** exact-name search for
`finiteGeneralKrausInstrumentEventProbability_mono` returned no
matches. Semantic search found the general finite-sum
subset-monotonicity lemma used by an existing POVM normalization
proof, but no event-probability monotonicity theorem for the general
multi-Kraus instrument. The theorem is placed immediately after the
disjoint-event finite-additivity theorem, inside `namespace CRPCRD`
and the existing noncomputable section, outside existing proofs.

**UNVERIFIED:** implementation commit
`cb87ead3c7283d555a67a7614c5ec1a20e91cbdd` is pushed to `main`.
Muse's Lean 4.19.0 target-module and full-repository builds are
pending. No local build or GitHub Actions were run.

---

## 有限 Kraus instrument の disjoint event 確率有限加法則 (2026-12-28)

Added `finiteGeneralKrausInstrumentEventProbability_union` to
`CRPCRD/FiniteGeneralKrausInstrument.lean`. For two disjoint finite
outcome events, the probability of their union is exactly the sum of
their event probabilities. This is the finite additivity law for the
instrument's induced discrete probability measure.

**Assumptions:** a finite Kraus instrument with its built-in
completeness identity; a finite density input; and two disjoint
finite subsets of the outcome type. No positivity or nonzero
probability premise for either event is required.

**Duplicate check:** exact-name GitHub search returned no matches.
The theorem uses the existing outcome-probability definition and
finite-sum union law. It is inserted immediately after the finite
event Born-rule theorem, inside `namespace CRPCRD` and the existing
noncomputable section, outside existing proof blocks.

**VERIFIED:** Muse confirmed that tested commit
`35ba263` builds successfully: target module
`CRPCRD.FiniteGeneralKrausInstrument` exited 0 with zero errors,
and the full-repository build succeeded. This includes the corrected
`Finset.sum_union` proof at source commit
`16f9ada5c00a52fbbff9bc02bb1440d74d73695e`. No GitHub Actions were run.

---

## 有限 Kraus instrument の有限イベント coarse-graining Born 則 (2026-12-28)

Added `finiteGeneralKrausInstrumentEventProbability_eq_effectTrace`
to `CRPCRD/FiniteGeneralKrausInstrument.lean`. For any finite
outcome event subset, the sum of its outcome probabilities equals
the Born trace pairing of the input density matrix with the sum of
the selected outcome effects. This establishes the event-level
Born rule without selecting individual outcomes or requiring the
event to be nonempty.

**Assumptions:** a finite Kraus instrument with its built-in
completeness identity; a finite density input; and an arbitrary
finite event subset of the finite outcome type. No positivity
assumption on the event cardinality or nonzero event probability is
required.

**Duplicate check:** exact-name GitHub search returned no matches.
The existing single-outcome probability/effect-trace identity was
the direct dependency; no finite-event probability/effect-trace
identity was found. The theorem is inserted immediately after that
single-outcome identity, inside `namespace CRPCRD` and the existing
noncomputable section, outside all existing proof blocks.

**VERIFIED:** Muse confirmed that commit
`4f855a1390f76048f08127e7b3a1beac113d0bca` builds successfully:
`CRPCRD.FiniteGeneralKrausInstrument` exited 0 with zero errors,
and the full repository build also succeeded. No GitHub Actions were run.

---

## 八段階有限 Kraus instrument の条件付き outcome 確率 chain rule (2026-12-28)

Added `finiteGeneralKrausInstrumentSequentialOutcomeProbability_eightStage_chain`
to `CRPCRD/FiniteGeneralKrausInstrument.lean`. The joint probability
of eight selected sequential outcomes factors into the eight
chronological conditional probabilities, each evaluated on the
normalized state after the preceding selected outcomes.

**Assumptions:** eight finite Kraus instruments on the same finite
system; finite outcome and Kraus-index types; each instrument's
built-in Kraus-completeness identity; and a finite density input.
The first seven selected outcomes must have strictly positive
conditional probabilities so that the seven intermediate conditional
density states are defined. The eighth outcome need not have positive
probability.

**Duplicate check:** exact-name search returned no matches. Semantic
search found the existing seven-stage conditional chain rule but no
eight-stage factorization. The new theorem is appended immediately
after the seven-stage dependency, inside `namespace CRPCRD` and the
existing noncomputable section, outside existing proof blocks.

**VERIFIED:** Muse confirmed that the repaired source at commit
`a3f2cb239d124dbe0bcca925cd7f7bfb0f41ff14` builds successfully:
`CRPCRD.FiniteGeneralKrausInstrument` exited 0 with zero errors,
and the full repository build also succeeded. No GitHub Actions were run.

---

## 四段階 trace-preserving discarded-Kraus 操作と保持系 Kraus 操作の部分トレース両立則 (2026-12-28)

Added `finiteGeneralPartialTraceRight_tracePreserving_fourStage_discardedKraus_commutes_with_retainedKraus` to
`CRPCRD/FiniteGeneralPartialTrace.lean`. Four chronological
discarded-subsystem Kraus stages V, W, U, X, each satisfying its own
Kraus completeness identity, can be composed before partial trace
without changing the reduced result of an arbitrary independent
retained-subsystem Kraus operation K. The input joint matrix remains
arbitrary and the conclusion is an equality of full reduced matrices.

**Assumptions:** finite retained/discarded coordinate types; finite
Kraus-index types E, F, G, H, J; arbitrary complex families V, W, U,
X and K; arbitrary complex joint input M; and four separate
trace-preserving identities `∑ V†V = 1`, `∑ W†W = 1`,
`∑ U†U = 1`, and `∑ X†X = 1`. No positivity, Hermiticity, or
trace normalization of M is assumed.

**Duplicate check:** exact-name search returned no matches. Semantic
search found the general four-stage weighted effect-composition law
and the one-stage discarded-channel/retained-channel compatibility
law, but no theorem combining four independently trace-preserving
discarded stages with the retained Kraus operation at the full
reduced-matrix level. The theorem is appended after both dependencies,
inside `namespace CRPCRD` and the existing noncomputable section,
outside existing proof blocks.

**VERIFIED:** Muse confirmed that commit
`4c7675ff4c0ee0fb23520b58274ec2ce850a6aec` builds successfully:
`CRPCRD.FiniteGeneralPartialTrace` exited 0 with zero errors, and
the full repository build also succeeded. The source repair includes
the theorem implementation and the final parenthesization/`hflat`
proof correction. No GitHub Actions were run.

---

## 九段階有限 Kraus instrument の joint-event 効果 coarse-graining (2026-12-28)

Added `finiteGeneralKrausInstrumentCompose_nineStage_effect_joint_coarse_graining`
to `CRPCRD/FiniteGeneralKrausInstrument.lean`. For arbitrary finite
event subsets at all nine chronological stages, the joint effect of
the left-associated composite equals the sum of the nine selective
Heisenberg pullbacks of the ninth-stage coarse-grained effect. All
nine event restrictions remain explicit; no intermediate outcome
is marginalized.

**Assumptions:** nine finite Kraus instruments on the same finite
system; finite outcome and Kraus-index types; the Kraus-completeness
identities packaged in each instrument; and arbitrary finite event
subsets at all nine stages. No input state, invertibility, or
nonzero-probability assumption is required.

**Duplicate check:** exact-name search returned no matches. Semantic
search found existing general joint-event coarse-graining and
nine-stage final-outcome marginalization results, but no nine-stage
joint-event effect identity retaining arbitrary event subsets at
every stage. The theorem is appended after its eight-stage
joint-event coarse-graining and nine-stage marginal dependencies,
inside `namespace CRPCRD` and the existing noncomputable section,
outside existing proof blocks.

**UNVERIFIED:** implementation commit
`86be5781fcbd8e8fcce485a00fbed8a127b4b986` is pushed to `main`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 target-module and full-repository
builds are pending. No GitHub Actions were run.

---

## 八段階有限 Kraus instrument の joint-event 確率と Born trace pairing (2026-12-28)

Added `finiteGeneralKrausInstrumentCompose_eightStage_joint_event_probability_eq_effectTrace`
to `CRPCRD/FiniteGeneralKrausInstrument.lean`. For arbitrary finite
event subsets at all eight stages, the total joint-event probability
equals the Born trace pairing of the input density state with the
eight chronological selective Heisenberg pullbacks of the eighth-stage
coarse-grained effect.

**Assumptions:** eight finite Kraus instruments on the same finite
system; finite outcome and Kraus-index types; their built-in Kraus
completeness identities; a finite density input; and arbitrary finite
event subsets at all eight stages. No invertibility,
nonzero-probability, or additional normalization assumption is
required.

**Duplicate check:** exact-name and semantic searches found no
eight-stage joint-event probability / effect-trace theorem. The
existing seven-stage state-level pairing and eight-stage
operator-level joint-event coarse-graining laws were present. The
new theorem applies the one-outcome Born trace identity termwise,
uses finite linearity of trace, and then invokes the eight-stage
operator-level coarse-graining theorem. It is placed after all
dependencies, inside the existing namespace and noncomputable
section, outside existing proof blocks.

**VERIFIED:** Muse confirmed that the corrected source at
commit `9cf2c3927e69ddca30f4edc26e907d9c8e241b9f` builds successfully:
`CRPCRD.FiniteGeneralKrausInstrument` exited 0 with zero errors,
and the full repository build also succeeded. The initial theorem
implementation was added in commit
`8efe48c72dcdd152df02d9c5c6c50f6af507d3d3`; the syntax repair was
made in `9cf2c3927e69ddca30f4edc26e907d9c8e241b9f`.
No GitHub Actions were run.

---

## 四段階有限 discarded-Kraus 操作の部分トレース逐次合成則 (2026-12-28)

Added `finiteGeneralPartialTraceRight_discardedKraus_four_stage_sequential_compose` to
`CRPCRD/FiniteGeneralPartialTrace.lean`. It groups four chronological
discarded-subsystem Kraus stages into two composite stages and proves
that partial tracing the resulting joint output is equivalent to
applying one flattened product Kraus family before the partial trace.
Unlike an effect-only identity, the theorem retains the full reduced
output matrix.

**Assumptions:** finite retained and discarded coordinate types;
finite Kraus-index types E, F, G, and H; arbitrary complex Kraus
families V, W, U, X; and an arbitrary complex joint input matrix M.
No Kraus completeness, positivity, Hermiticity, or trace-normalization
assumption is imposed.

**Duplicate check:** exact-name search returned no matches. Semantic
search found the existing two-stage full partial-trace composition and
four-stage weighted effect-composition laws, but no four-stage
full-output partial-trace composition theorem. The theorem is appended
after its two-stage dependency, inside `namespace CRPCRD` and the
existing noncomputable section, outside all existing proof blocks.

**UNVERIFIED:** source commit
`01acea8fd893a3f7aa6354a2c00e46917aaba408` is pushed to `main`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 target-module and full-repository
builds are pending. No GitHub Actions were run.

---


---

## 六段階 joint-event coarse-graining の不足インスタンス修正 (2026-12-28)

Muse reported a missing `Fintype η` instance in
`finiteGeneralKrausInstrumentCompose_sixStage_effect_joint_coarse_graining`.
Added the corresponding `[Fintype η] [DecidableEq η]` assumptions
to the theorem's instance list, as requested. No theorem statement
or proof body was otherwise changed.

**UNVERIFIED:** repair commit
`d2e9373ce7a9b8dd3cd10a8115b68b888ecc9087` is pushed to `main`.
Muse's target-module and full-repository builds are pending.
No GitHub Actions were run.

---

## 六段階有限 Kraus instrument の joint-event 効果 coarse-graining (2026-12-28)

Added `finiteGeneralKrausInstrumentCompose_sixStage_effect_joint_coarse_graining`
to `CRPCRD/FiniteGeneralKrausInstrument.lean`. For arbitrary finite
event subsets at all six stages, the joint effect of the left-associated
six-instrument composite is the sum of the six chronological selective
Heisenberg pullbacks of the final-stage coarse-grained effect. All six
outcome restrictions remain explicit; no intermediate stage is
marginalized.

**Assumptions:** six finite Kraus instruments on the same finite
system, finite outcome and Kraus-index types, their built-in
completeness identities, and arbitrary finite event subsets at all
six stages. No input state, invertibility, or nonzero-probability
assumption is required.

**Duplicate check:** exact-name and semantic GitHub searches returned
no six-stage match. The theorem extends the existing five-stage
arbitrary-event coarse-graining law by composing it with the existing
one-stage joint-effect coarse-graining identity. It is appended after
all dependencies, inside `namespace CRPCRD` and the noncomputable
section, outside existing proof blocks.

**UNVERIFIED:** source commit
`d3f4ac8129c5844a1e502ce74b0d417ad5335abf` is pushed to `main`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 target-module and full-repository
builds are pending. No local build or GitHub Actions were run.
## 五段階有限 Kraus instrument の joint-event 効果 coarse-graining (2026-12-28)

Added `finiteGeneralKrausInstrumentCompose_fiveStage_effect_joint_coarse_graining` to
`CRPCRD/FiniteGeneralKrausInstrument.lean`. For arbitrary finite
event subsets at all five stages, the joint effect of the composite
instrument equals the sum of the five chronological selective
Heisenberg pullbacks of the final-stage coarse-grained effect. All
five outcome restrictions remain explicit; the identity does not
force a stage to a singleton or marginalize an intermediate stage.

**Assumptions:** five finite Kraus instruments on the same finite
system, finite outcome and Kraus-index types, their built-in
completeness identities, and arbitrary finite event subsets at all
five stages. No input state, invertibility, or nonzero-probability
assumption is required.

**Duplicate check:** exact-name and semantic GitHub searches returned
no five-stage match. Existing two-stage and four-stage arbitrary-event
coarse-graining laws were found. The declaration is appended after
the existing four-stage theorem and selective-Heisenberg composition
dependency, inside `namespace CRPCRD` and the noncomputable section,
outside existing proofs.

**UNVERIFIED:** source commit `2547f309440e8498edce3d561c8a142d7021ad9a`
is pushed to `main`. Muse's Lean 4.19.0 / Mathlib 4.19.0 target
module and full-repository builds are pending. No local build or
GitHub Actions were run.

---

## 五段階有限 Kraus instrument の条件付き outcome 確率 chain rule (2026-12-28)

Added `finiteGeneralKrausInstrumentSequentialOutcomeProbability_fiveStage_chain`
to `CRPCRD/FiniteGeneralKrausInstrument.lean`. The probability of
five selected sequential outcomes factors into the five chronological
conditional probabilities, with each stage evaluated on the normalized
state produced by all previous selected outcomes. This extends the
existing four-stage conditional chain rule.

**Assumptions:** five finite Kraus instruments on the same finite
system, finite outcome and Kraus-index types, their built-in
completeness identities, and a finite density input. The first four
selected outcomes must have strictly positive conditional
probabilities to define the four intermediate conditional states;
the fifth outcome need not have positive probability.

**Duplicate check:** exact-name search returned no matches. Semantic
search found the existing two-stage and four-stage conditional chain
rules, but no five-stage factorization. The theorem is placed after
the existing four-stage chain rule and its two-stage dependency,
inside `namespace CRPCRD` and the existing noncomputable section,
outside existing proof blocks.

**VERIFIED:** Muse confirmed that `main` at commit
`232e1ef8696421b986cb4cc95ac45c21c5579f99` builds successfully;
the target module `CRPCRD.FiniteGeneralKrausInstrument` exited 0
with zero errors, and the full repository build also succeeded.
The theorem code is from commit
`eb8de4990e21efd8774c7f7b179f422fcc42813b`. No GitHub Actions
were run.
---

## 五段階有限 Kraus instrument の outcome-selective state-update 合成則 (2026-12-28)

Added `finiteGeneralKrausInstrumentSelectiveApply_fiveStage` to
`CRPCRD/FiniteGeneralKrausInstrument.lean`. The outcome of a
left-associated five-instrument composite acts as the five
chronological selective Schrödinger updates, retaining the complete
output matrix rather than only its trace or probability.

**Assumptions:** five finite Kraus instruments on the same finite
system, finite outcome and Kraus-index types, and the completeness
identities built into their structures. The input is an arbitrary
complex matrix; positivity, Hermiticity, and trace normalization are
not assumed.

**Duplicate check:** exact-name GitHub search returned no matches.
The existing four-stage selective-update theorem handles four
instruments; no five-stage outcome-resolved state-update identity
was present. The theorem is appended after the four-stage result it
uses, inside the existing `namespace CRPCRD` and noncomputable
section, outside all existing proofs.

**VERIFIED:** Muse confirmed that `main` at commit
`b69b4901910b11e7b7aafe260b2e0c233be77e10` builds successfully;
the target module `CRPCRD.FiniteGeneralKrausInstrument` exited 0
with zero errors, and the full repository build also succeeded.
The theorem code is from commit
`89d6c05594987b0ce67ad46936c5c8c493efc38f`. No GitHub Actions
were run.

---

## 四段階有限 Kraus instrument の joint-event 確率と Born trace pairing (2026-12-28)

Added
`finiteGeneralKrausInstrumentCompose_fourStage_joint_event_probability_eq_effectTrace`
to `CRPCRD/FiniteGeneralKrausInstrument.lean`. For arbitrary finite
event subsets at all four stages, the total probability of the
selected four-outcome event equals the Born trace pairing of the
input density matrix with the chronological selective Heisenberg
pullbacks of the fourth-stage coarse-grained effect. This is the
state-level probability counterpart of the existing four-stage
operator-level joint-event coarse-graining law.

**Assumptions:** four finite Kraus instruments on the same finite
system, finite outcome and Kraus-index types, and the completeness
identities built into their structures; a finite density input; and
arbitrary finite event subsets at all four stages. No invertibility,
nonzero-probability, or additional normalization assumption is
required.

**Duplicate check:** exact-name search returned no matches before
implementation. Semantic searches found the existing two-stage
joint-event probability/trace identity and the four-stage
operator-level joint-event coarse-graining theorem, but no
four-stage probability identity combining arbitrary event sets at
all four stages. The theorem is appended after the four-stage
operator theorem and all other referenced declarations, inside
`namespace CRPCRD` and the existing noncomputable section, outside
all existing proof blocks.

**VERIFIED:** Muse confirmed the corrected code at commit
`3dad700ef67532d1ff850a74cf498f2aaf8c3fac` builds successfully:
target module `CRPCRD.FiniteGeneralKrausInstrument` exited 0 with
zero errors, and the full repository build also succeeded. No
GitHub Actions were run.

---

## 四段階有限 Kraus instrument の条件付き outcome 確率 chain rule (2026-12-28)

Added `finiteGeneralKrausInstrumentSequentialOutcomeProbability_fourStage_chain`
to `CRPCRD/FiniteGeneralKrausInstrument.lean`. The joint probability
of four sequential selected outcomes factors into the first outcome
probability and the next three conditional probabilities, each
evaluated on the normalized conditional state from the preceding
stage. This extends the existing three-stage conditional chain rule.

**Assumptions:** four finite Kraus instruments on the same finite
system, finite outcome and Kraus-index types, and their built-in
completeness identities; a finite density input; and strictly
positive probabilities for the first three selected outcomes on
their respective preceding conditional states. No positivity
condition is imposed on the fourth outcome.

**Duplicate check:** exact-name search returned no matches. Semantic
search found the three-stage chain rule but no four-stage conditional
factorization. The theorem is appended after the existing chain-rule
dependencies, inside `namespace CRPCRD` and the existing
noncomputable section, outside all existing proofs.

**VERIFIED:** Muse confirmed code commit
`5afc29d0a385b5612cadb8ae755d51b9aff96ac6` builds successfully:
target module `CRPCRD.FiniteGeneralKrausInstrument` exited 0 with
zero errors, and the full repository build also succeeded. No
GitHub Actions were run.

---

## 四段階有限 Kraus instrument の joint-event 効果 coarse-graining (2026-12-28)

Added `finiteGeneralKrausInstrumentCompose_fourStage_effect_joint_coarse_graining`
to `CRPCRD/FiniteGeneralKrausInstrument.lean`. For arbitrary finite
event subsets at all four stages, the joint effect of the
left-associated product instrument is the sum of the four
chronological selective Heisenberg pullbacks of the final
coarse-grained effect. Every stage remains outcome-resolved; the
identity neither fixes a selected outcome nor marginalizes an
intermediate stage.

**Assumptions:** four finite Kraus instruments on the same finite
system, with finite outcome and Kraus-index types and their built-in
completeness identities; arbitrary finite event subsets at all four
stages. No input state, invertibility, or nonzero-probability
assumption is required.

**Duplicate check:** exact-name search returned no matches. Semantic
search found the existing two-stage arbitrary-event coarse-graining
and three-stage arbitrary-event identity, but no four-stage
four-event-set identity. The declaration is appended after its
three-stage and selective-Heisenberg composition dependencies,
inside `namespace CRPCRD` and the existing noncomputable section,
outside all existing proofs.

**VERIFIED:** Muse confirmed that code commit
`3c22d1fcd76e0d3512cf0d733088dd42e1fb886e` builds successfully:
target module `CRPCRD.FiniteGeneralKrausInstrument` exited 0 with
zero errors, and the full repository build also succeeded. No
GitHub Actions were run.

---

## 四段階有限 Kraus instrument の outcome-selective state-update 合成則 (2026-12-28)

Added `finiteGeneralKrausInstrumentSelectiveApply_fourStage` to
`CRPCRD/FiniteGeneralKrausInstrument.lean`. For four sequential
finite instruments, the outcome of the left-associated product-indexed
composite acts exactly as the four chronological selective
Schrödinger maps nested in order. The identity retains the full output
matrix, not merely the outcome probability or trace.

**Assumptions:** four finite Kraus instruments on one finite system,
with finite outcome and Kraus-index types and each instrument's
completeness identity. The input is an arbitrary complex matrix; no
positivity, Hermiticity, or trace-normalization assumption is needed.

**Duplicate check:** exact-name search returned no matches. Semantic
search found the existing two-stage selective composition and the
three-stage selective state-update identity, but no four-stage
outcome-resolved state-update law. The declaration is appended after
the three-stage theorem it invokes, inside `namespace CRPCRD` and
the existing noncomputable section, outside all existing proofs.

**REPAIR APPLIED (2026-12-28):** Muse reported a failure at line 4550; removed the redundant `rw [← Finset.mul_sum]` exactly as requested. The corrected source is pushed in commit `2e66d41ff7dd0b9b5eff9f377d4b5c6c6322f62a`. **UNVERIFIED pending Muse retest.**

**UNVERIFIED:** code commit
`8a037aa4a2541d875e726474e21ecbb7e2ae98e5` is pushed to `main`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 target-module and full-repository
builds are pending. No GitHub Actions were run.

---

## 任意の有限 fragment 集合に対する spectrum-broadcast joint diagonal marginal law (2026-12-28)

Added `finiteSpectrumBroadcastGlobalMatrix_finiteFragmentJointDiagonal`
to `CRPCRD/FinitePointerSpectrumBroadcast.lean`. For an arbitrary
finite selected subset of fragments and an arbitrary outcome assignment,
summing the global diagonal over all unobserved fragment coordinates
factors branchwise into the product of the selected local diagonal
probabilities, then averages that product over the classical branch
weights. This extends the existing two- and three-fragment formulas
to an arbitrary finite subset, including the empty subset.

**Assumptions:** finite branch, fragment, and local-coordinate types;
nonnegative normalized branch weights and trace-one mixed local record
states packaged in `FiniteSpectrumBroadcastDensityData`; an arbitrary
finite selected fragment subset and outcome assignment. No nonempty
subset, purity, rank-one support, or support-projector completeness
assumption is required. The identity is branchwise; averaging over the
shared branch does not assert unconditional independence.

**Duplicate check:** exact-name search returned no matches. Semantic
search found the existing two- and three-fragment formulas, but no
arbitrary finite-subset diagonal marginal identity. The theorem is
appended at file scope inside `namespace CRPCRD` and the existing
noncomputable section, after all referenced definitions and results.

**UNVERIFIED:** code commit
`47fc07dfac892e30e74f8478b0d587b5ecea2ab3` is pushed to `main`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 target-module and full-repository
builds are pending. No GitHub Actions were run.

---

## 有限 weighted-graph Schrödinger resolvent の shift・potential 同時摂動 pairing 恒等式 (2026-12-28)

Added `finiteWeightedGraphP123Schrodinger_resolvent_two_potential_shift_pairing` to
`CRPCRD/FiniteGraphSchrodingerPropagation.lean`. It combines the
existing two-shift pairing identity and two-potential pairing
identity: for two candidate resolvent solutions with the same edge
couplings but independently changed scalar shifts and on-site
potentials, the cross-pairing defect is exactly the sum of the two
perturbation terms weighted by the product of the solutions.

**Assumptions:** a finite vertex type; identical edge coefficients
for the two weighted graphs; arbitrary real shifts and potentials;
and two arbitrary candidate solutions satisfying their coordinatewise
resolvent equations. No positivity, connectedness, coercivity,
invertibility, or existence premise is imposed beyond those displayed
solutions.

**Duplicate check:** exact-name GitHub search returned no matches.
Semantic inspection found separate existing results for shift-only
and potential-only cross-pairings, but no joint identity. The new
theorem is placed inside `namespace CRPCRD`, after the resolvent
reciprocity theorem it invokes and at file scope, outside existing
proof blocks.

**UNVERIFIED:** code commit `934ef59683ac05c7b18811d03880255a50ff1973` is pushed to
`main`. Muse's Lean 4.19.0 / Mathlib 4.19.0 target-module and
full-repository builds are pending. No GitHub Actions were run.

---

## Finite diagonal Schrödinger additive-time composition law (2026-12-27)

Added `finiteDiagonalSchrodingerEvolution_add` to
`CRPCRD/FiniteSpectralSectors.lean`. Applying the diagonal
Schrödinger evolution first at complex time (w) and then at
complex time (z) equals one evolution at time (z+w). This is
the explicit composition/group-parameter law for the finite
diagonal evolution, complementing the existing coordinatewise
generator equation.

**Assumptions:** a finite coordinate type, arbitrary real spectral
values, arbitrary complex initial amplitudes, and arbitrary complex
times (z,w). No positivity, nonzero-mode, or normalization
assumption is required.

**Duplicate check:** exact-name and semantic GitHub searches found
no declaration of this additive-time composition identity. The
existing module has the evolution definition and its derivative
equation, but no composition law for two time parameters. The new
theorem is appended after the derivative theorem, inside
`namespace CRPCRD.Omnidirectional`, outside existing proofs.

**UNVERIFIED:** code commit
`953bff46e84fce76a00f9460212ef088ee8ec94a` and this audit update
are pushed to `main`. Muse's Lean 4.19.0 / Mathlib 4.19.0 target
module and full-repository builds are pending. No GitHub Actions
were run.

---

## Three-stage finite Kraus instrument selective state-update law (2026-12-27)

Added `finiteGeneralKrausInstrumentSelectiveApply_threeStage` to
`CRPCRD/FiniteGeneralKrausInstrument.lean`. Selecting one outcome
at each of three sequential stages is exactly the nested
Schrödinger-picture selective update, in chronological order. This
is the state-update counterpart to the existing three-stage
outcome-effect pullback law; unlike a probability identity, it
retains the full output matrix.

**Assumptions:** three finite Kraus instruments on the same finite
system, with finite outcome and Kraus-index types and the
completeness identities packaged in their structures. The input is
an arbitrary complex matrix; positivity, Hermiticity, and trace
normalization are not required.

**Duplicate check:** exact-name search returned no matches.
Semantic searches found the existing two-stage selective update
composition and three-stage Heisenberg/effect results, but no
three-stage outcome-selective Schrödinger update identity. The
declaration is appended after its two-stage dependency, inside the
existing namespace and noncomputable section, outside all existing
proofs.

**UNVERIFIED:** code commit
`054bf7ccbb5f65bc29fa123270b519da2291ae1e` and this audit update
are pushed to `main`. Muse's Lean 4.19.0 / Mathlib 4.19.0 target
module and full-repository builds are pending. No GitHub Actions
were run.

---

## Finite Lüders composition with distinct outcome types (2026-12-27)

Added `finiteProjectiveLudersChannel_compose_eq_product_family_distinct_indices`
to `CRPCRD/FiniteGeneralMixedInstrument.lean`. It generalizes the
existing finite sequential Lüders/Kraus composition identity from a
shared outcome type to two unrelated finite outcome types. The
composite is indexed by the Cartesian product, with operator order
preserving the order of application.

**Assumptions:** finite outcome types κ and λ and a finite coordinate
type ι; arbitrary complex operator families P and Q and arbitrary
input matrix A. No self-adjointness, idempotence, orthogonality,
completeness, positivity, or trace-normalization assumption is needed.

**Duplicate check:** exact-name and semantic GitHub searches returned
no matching declaration. The existing general composition theorem
uses one common outcome type for both families; this result removes
that restriction and proves the product-indexed formula for κ × λ.
The declaration is after the existing Lüders composition results,
inside `namespace CRPCRD`, and outside the preceding section and
all existing proof blocks. Its type parameters and Fintype instances
are explicit.

**UNVERIFIED:** code commit
`dabc3eedf6b193e8b86c726ee657c93eed2f4820` and this audit update are
pushed to `main`. Muse's Lean 4.19.0 / Mathlib 4.19.0 target-module
and full-repository builds are pending. No GitHub Actions were run.

---


## Three-stage finite Kraus instrument conditional probability chain rule (2026-12-27)

Added `finiteGeneralKrausInstrumentSequentialOutcomeProbability_threeStage_chain` to
`CRPCRD/FiniteGeneralKrausInstrument.lean`. The joint probability
of three sequential selected outcomes factors into the first
outcome probability, the second outcome probability conditioned
on the normalized first branch, and the third outcome probability
conditioned on the normalized second branch. The proof composes
the existing two-stage conditional chain rule twice, using the
right-associated instrument composition.

**Assumptions:** three finite Kraus instruments on the same finite
system with their built-in completeness identities, and a finite
density input. The first selected outcome must have positive
probability, and the second selected outcome must have positive
probability on the first conditional state. No positivity premise
is needed for the final outcome.

**Duplicate check:** exact-name search returned no matches. The
existing theorem gives the two-stage conditional chain rule; the
new result states its three-stage conditional factorization with
the nested conditional density states. It is appended after its
dependencies, inside `namespace CRPCRD` and the existing
noncomputable section, outside all existing proofs.

**UNVERIFIED:** code commit `f0b132020b5040d6646659e327781e75f9f9dfc1` and this
audit update are pushed to `main`. Muse's Lean 4.19.0 / Mathlib 4.19.0
target-module and full-repository builds are pending. No GitHub
Actions were run.

---


## Three-stage finite Kraus instrument joint-event effect coarse-graining (2026-12-27)

Added `finiteGeneralKrausInstrumentCompose_threeStage_effect_joint_coarse_graining`
to `CRPCRD/FiniteGeneralKrausInstrument.lean`. For arbitrary finite
event subsets at all three stages, the joint-event effect of the
three-step composite is the first-stage selective Heisenberg
pullback of the second-stage pullback of the third-stage event
effect. Unlike a single-outcome three-stage identity, this retains
arbitrary coarse-grained events at every stage.

**Assumptions:** three finite Kraus instruments on the same finite
system, with their completeness identities; finite event subsets
of all three outcome types. No input state or nonzero-probability
assumption is required.

**Duplicate check:** exact-name search returned no matches. The
existing two-stage joint-event coarse-graining theorem and
three-stage single-outcome effect theorem do not state this
three-stage event-subset identity. The declaration is inside
`namespace CRPCRD`, after the two-stage coarse-graining and
selective Heisenberg composition results it uses, and outside
existing proof blocks.

**UNVERIFIED:** code commit `18f4a67331b881e7c728095a2031487b89a5a30f` and this
audit update are pushed to `main`. Muse's Lean 4.19.0 / Mathlib 4.19.0
target-module and full-repository builds are pending. No GitHub
Actions were run.

---

## Three-stage finite Kraus instrument outcome effect composition (2026-12-27)

Added `finiteGeneralKrausInstrumentCompose_threeStage_effect` to
`CRPCRD/FiniteGeneralKrausInstrument.lean`. For selected outcomes
of three sequential instruments, the composite outcome effect is
the first instrument's selective Heisenberg pullback of the middle
instrument's selective pullback of the final effect. This extends
the outcome-resolved POVM composition law from two stages to three.

**Assumptions:** finite outcome and Kraus-index types for all three
instruments, with the completeness identities packaged in their
instrument structures. No input state or extra positivity,
normalization, or invertibility assumption is required.

**Duplicate check:** exact-name GitHub search returned no matches.
The existing two-stage effect identity and Heisenberg composition
identity do not state the nested three-stage outcome effect. The
new theorem is appended after both dependencies, inside the existing
namespace/section and outside all existing proofs.

**UNVERIFIED:** code commit `647756d4b7493136242e476c4ca187dda0fd2847` and this
audit update are pushed to `main`. Muse's target-module and full
repository builds are pending. No GitHub Actions were run.

---

## 有限 retained-subsystem Kraus 逐次操作の observable pairing 双対則 (2026-12-27)

Added `finiteGeneralPartialTraceRight_retainedKraus_sequential_observable_pairing`
to `CRPCRD/FiniteGeneralPartialTrace.lean`. The trace pairing of the
reduced output after two successive retained-side Kraus operations
equals the pairing of the original reduced input with the observable
pulled back through the second stage and then the first stage. This
states the explicit Schrödinger-Heisenberg duality for the sequential
operation, rather than only its output-matrix composition law.

**Assumptions:** finite retained and discarded coordinate types and
finite Kraus-index types E and F; arbitrary complex retained Kraus
matrices V and W, an arbitrary complex retained observable O, and an
arbitrary complex joint input matrix M. No completeness, positivity,
Hermiticity, or trace-normalization assumption is imposed.

**Duplicate check:** exact-name GitHub search returned no matches.
The existing retained-Kraus intertwining and sequential-composition
theorems identify the reduced output, while the local-expectation
theorem handles a single observable pairing; none states this
two-stage reverse-order observable pullback identity. The theorem
is inside `namespace CRPCRD`, after the retained-Kraus composition
and local-expectation declarations it uses, and outside existing
proof blocks.

**UNVERIFIED:** code commit
`553bf46b32610d001455274dbbb5e46ef6bf70cd` and this audit update are pushed to
`main`. Muse's Lean 4.19.0 / Mathlib 4.19.0 target-module and
full-repository builds are pending. No GitHub Actions were run.

---

## 有限 discarded-subsystem Kraus 操作の observable-resolved trace-defect 公式 (2026-12-27)

Added `finiteGeneralPartialTraceRight_discardedKraus_observable_trace_defect`
to `CRPCRD/FiniteGeneralPartialTrace.lean`. For every retained-system
matrix observable O, the change in its trace pairing with the reduced
matrix under an arbitrary finite discarded-factor Kraus operation is
exactly the full-system pairing of the lifted observable, the input M,
and the complement of the Kraus effect. The previous scalar
trace-defect identity is recovered by choosing O to be the identity;
the new theorem retains all observable-resolved information.

**Assumptions:** finite retained and discarded coordinate types, a
finite Kraus-index type, an arbitrary complex retained observable,
arbitrary complex Kraus matrices, and an arbitrary complex joint
input matrix. No completeness, positivity, Hermiticity, or
normalization assumption is imposed.

**Duplicate check:** exact-name GitHub search returned no matches.
Inspected the complete current `FiniteGeneralPartialTrace.lean`
and its declarations: the existing scalar trace-defect theorem and
local-expectation identity provide the ingredients, but no theorem
combines them into this observable-resolved defect formula. The new
declaration is inside `namespace CRPCRD`, after the scalar
trace-defect, local-expectation, and discarded-Kraus effect
declarations it uses, outside existing proof blocks.

**UNVERIFIED:** code commit
`368b661c84054c07d5363b0a9338d85fa24af705` and this audit update
are pushed to `main`. Muse's Lean 4.19.0 / Mathlib 4.19.0
target-module and full-repository builds are pending. No GitHub
Actions were run.

---

## 有限 discarded-subsystem Kraus 操作の厳密な trace-defect 公式 (2026-12-27)

Added `finiteGeneralPartialTraceRight_discardedKraus_trace_defect`
to `CRPCRD/FiniteGeneralPartialTrace.lean`. The trace difference
between the original reduced operator and the reduced operator after
a Kraus operation on the discarded factor is exactly
`Tr(M * (1 - lift(∑ e, V_eᴴ * V_e)))`. Thus the defect is paired
with the complement of the Kraus effect; the identity covers
trace-preserving, trace-decreasing, and trace-increasing families.

**Assumptions:** finite retained and discarded coordinate types, a
finite Kraus-index type, arbitrary complex Kraus matrices, and an
arbitrary complex joint input matrix M. No completeness,
positivity, Hermiticity, or normalization assumption is imposed.
The proof combines the existing arbitrary-effect partial-trace
formula with trace preservation by finite partial trace and matrix
trace linearity.

**Duplicate check:** exact-name search returned no matches.
Semantic repository search found no finite discarded-Kraus
partial-trace trace-defect identity. Existing declarations give
the effect formula and the trace-preserving special case, but do not
state this exact defect formula. The new theorem is inside
`namespace CRPCRD`, after the existing effect and sequential
composition results it uses, outside all existing proof blocks.

**UNVERIFIED:** code commit
`206b46e31a6783330d88227e101fa3e95344d714` and this audit update
are pushed to `main`. Muse's Lean 4.19.0 / Mathlib 4.19.0
target-module and full-repository builds are pending. No GitHub
Actions were run.

---

## 有限 discarded-subsystem Kraus 効果の三段階重み付き合成則 (2026-12-27)

Added `finiteGeneralPartialTraceRight_discardedKraus_three_stage_weighted_compose`
to `CRPCRD/FiniteGeneralPartialTrace.lean`. For three successive
finite discarded-factor Kraus families, the effect identity now
holds with an arbitrary matrix observable T inserted between each
composite adjoint and composite operator:
`∑_{i} V_iᴴ (∑_{j} W_jᴴ (∑_{k} U_kᴴ T U_k) W_j) V_i`.
This is the three-stage weighted pullback law, not restricted to
the identity effect; the proof composes the existing weighted
two-stage identity twice.

**Assumptions:** finite discarded coordinate type and finite index
types E, F, G; arbitrary complex Kraus matrices V, W, U and arbitrary
complex matrix T. No completeness, positivity, Hermiticity,
invertibility, or normalization assumption is imposed.

**Duplicate check:** exact-name and semantic searches found no
three-stage weighted discarded-Kraus pullback theorem. The existing
three-stage result handles only T = identity, while the weighted
two-stage theorem handles only two families. The new declaration
is inside `namespace CRPCRD`, after the weighted two-stage and
three-stage unweighted theorems, outside existing proof blocks.

**UNVERIFIED:** code commit
`57f82561a379bf9d35eae1750818a820509750b1` and this audit entry
are pushed to `main`. Muse's Lean 4.19.0 / Mathlib 4.19.0
target-module and full-repository builds are pending. No GitHub
Actions were run.

---

## 有限 discarded-subsystem Kraus 効果の三段階合成則 (2026-12-27)

Added `finiteGeneralPartialTraceRight_discardedKraus_three_stage_effect_compose`
to `CRPCRD/FiniteGeneralPartialTrace.lean`. Three successive finite
discarded-factor Kraus families V, W, U flatten to the triple-product
family `U k * (W j * V i)`; equivalently, their total effect is the
nested sandwich sum
`∑ i, V iᴴ * (∑ j, W jᴴ * (∑ k, U kᴴ * U k) * W j) * V i`.
The proof reduces the three-index sum to the weighted two-stage
composition theorem already present in the module.

**Assumptions:** finite discarded coordinate type and finite index
types E, F, G; arbitrary complex Kraus matrices V, W, U. No
completeness, positivity, Hermiticity, invertibility, or normalization
assumption is imposed.

**Duplicate check:** exact-name and semantic searches found no existing
three-stage discarded-factor effect flattening theorem. Existing
two-stage and weighted two-stage results do not state this three-family
identity. The declaration is appended inside `namespace CRPCRD`,
after the weighted sequential-composition theorem, outside existing
proof blocks.

**UNVERIFIED:** code commit `365e097a66d2742f0de7e4611876f527e84058df`
and this audit entry are pushed to `main`. Muse's Lean 4.19.0 /
Mathlib 4.19.0 target-module and full-repository builds are pending.
No GitHub Actions were run.

---

## 有限 discarded-subsystem Kraus 効果の重み付き逐次合成則 (2026-12-27)

Added `finiteGeneralPartialTraceRight_discardedKraus_weighted_sequential_compose`
to `CRPCRD/FiniteGeneralPartialTrace.lean`. For arbitrary finite Kraus
families V and W and an arbitrary intermediate matrix T, the effect of
the pairwise-product family `W j * V i`, with T inserted between each
adjoint and operator, equals the iterated sandwich sum
`∑ i, V iᴴ * (∑ j, W jᴴ * T * W j) * V i`. Taking T to be identity
recovers the unweighted sequential-effect identity; nontrivial T
supports composition with an intervening observable/effect.

**Assumptions:** finite discarded coordinate type and finite index types
E and F; arbitrary complex matrices V, W, and T. No completeness,
positivity, Hermiticity, invertibility, or normalization assumption
is imposed.

**Duplicate check:** exact-name and semantic GitHub searches found no
matching weighted sequential Kraus identity. The existing
`finiteGeneralPartialTraceRight_discardedKraus_effect_sequential_compose`
is the special case T = identity. The new declaration is appended
inside `namespace CRPCRD`, after the existing sequential composition
results, and outside all existing proof blocks.

**UNVERIFIED:** pushed to `main`; Muse's Lean 4.19.0 / Mathlib 4.19.0
target-module and full-repository builds are pending. No GitHub Actions
were run.

---

## 破棄部分系に対する有限 Kraus 操作の部分トレース逐次合成則 (2026-12-27)

Added `finiteGeneralPartialTraceRight_discardedKraus_sequential_compose`
to `CRPCRD/FiniteGeneralPartialTrace.lean`. Applying a finite
discarded-subsystem Kraus family V and then a second family W, and
only then taking the retained partial trace, is exactly equivalent
to applying the single pairwise-product family
`(j,i) ↦ W j * V i` before taking the partial trace. This is an
operation-level composition theorem, not only an equality of
Kraus effect operators.

**Assumptions:** finite retained and discarded coordinate types;
finite index types E and F; arbitrary complex Kraus matrices V and W;
and an arbitrary complex joint input matrix. Neither operation is
assumed trace preserving or complete. No positivity, Hermiticity,
or trace-normalization premise is imposed.

**Duplicate check:** inspected the complete current
`FiniteGeneralPartialTrace.lean` and grepped its declarations.
The existing `finiteGeneralPartialTraceRight_bipartiteKraus_compose`
combines retained- and discarded-factor operations, while
`finiteGeneralPartialTraceRight_discardedKraus_effect_sequential_compose`
only combines the associated effect operators. Neither states the
discarded-only sequential operation identity. Exact-name and semantic
GitHub searches returned no matching declaration. The new theorem
is inside `namespace CRPCRD`, after the effect-composition theorem
and all partial-trace/Kraus-effect results it uses, outside existing
proof blocks.

**UNVERIFIED:** pushed to `main`; Muse's Lean 4.19.0 / Mathlib 4.19.0
target-module and full-repository builds are pending. No GitHub
Actions were run.

---


## 破棄部分系に対する有限 Kraus 効果の逐次合成則 (2026-12-27)

Added `finiteGeneralPartialTraceRight_discardedKraus_effect_sequential_compose`
to `CRPCRD/FiniteGeneralPartialTrace.lean`. It proves that two
successive discarded-factor Kraus operations have the same effect
operator as the single pairwise-product family `W j * V i`, with
the order reflecting that V is applied first. This is the operator
normalization law underlying sequential trace-decreasing operations.

**Assumptions:** finite discarded and Kraus-index types and arbitrary
complex Kraus matrices for both stages. No completeness,
positivity, Hermiticity, or normalization premise is imposed.

**Duplicate check:** exact-name and semantic repository searches
found no matching sequential discarded-factor Kraus-effect
composition theorem. The declaration is inside `namespace CRPCRD`,
after the existing finite partial-trace Kraus-effect theorem and
outside all existing proof blocks.

**UNVERIFIED:** pushed to main; Muse's Lean 4.19.0 / Mathlib 4.19.0
target-module and full-repository builds are pending. No GitHub
Actions were run.

---


## 破棄部分系に対する有限 Kraus 操作の逐次合成則 (2026-12-27)

Added `finiteGeneralPartialTraceRight_discardedKraus_sequential_compose`
to `CRPCRD/FiniteGeneralPartialTrace.lean`. Two successive Kraus
operations on the discarded factor reduce to one finite Kraus family
whose operators are the pairwise products `W j * V i`, preserving
the order of application. The identity remains valid for
trace-decreasing operations and arbitrary joint matrices.

**Assumptions:** finite retained/discarded coordinate types and
finite Kraus-index types; arbitrary complex Kraus matrices for both
stages and an arbitrary complex joint matrix. No completeness,
positivity, Hermiticity, or normalization premise is assumed.

**Duplicate check:** exact-name and semantic repository searches
found no matching sequential discarded-factor Kraus/partial-trace
composition theorem. The proof uses the established
`finiteGeneralPartialTraceRight_discardedKraus_effect` formula
for each stage and for the combined family. The declaration is
inside `namespace CRPCRD`, after all referenced declarations,
and outside existing proof blocks.

**UNVERIFIED:** pushed to main; Muse's Lean 4.19.0 / Mathlib 4.19.0
target-module and full-repository builds are pending. No GitHub
Actions were run.

---


## Retained/discarded 両部分系に作用する有限 Kraus 操作の合成則 (2026-12-27)

Added `finiteGeneralPartialTraceRight_bipartiteKraus_compose` to
`CRPCRD/FiniteGeneralPartialTrace.lean`. It combines an arbitrary
finite Kraus operation on the discarded factor with an arbitrary
finite Kraus operation on the retained factor. After discarding the
second subsystem, the result is the retained Kraus operation applied
to the partial trace of the original joint matrix multiplied by the
lifted discarded Kraus effect. This covers sequential local
operations on both sides, including trace-decreasing operations.

**Assumptions:** finite retained, discarded, and both Kraus-index
types; arbitrary complex Kraus matrices on each factor; and an
arbitrary complex joint matrix. Neither Kraus family is assumed
complete. No positivity, Hermiticity, or normalization premise is
required.

**Duplicate check:** exact-name and semantic repository searches
found no matching bipartite retained/discarded Kraus composition
identity. The proof composes the existing
`finiteGeneralPartialTraceRight_retainedKraus_intertwines` and
`finiteGeneralPartialTraceRight_discardedKraus_effect` results.
The theorem is placed inside `namespace CRPCRD`, after both
referenced declarations and outside all existing proof blocks.

**UNVERIFIED:** pushed to main; Muse's Lean 4.19.0 / Mathlib 4.19.0
target-module and full-repository builds are pending. No GitHub
Actions were run.

---

## 有限 discarded-subsystem Kraus 操作の効果作用素による部分トレース公式 (2026-12-27)

Added `finiteGeneralPartialTraceRight_discardedKraus_effect` to
`CRPCRD/FiniteGeneralPartialTrace.lean`. For an arbitrary finite
Kraus family acting only on the discarded subsystem, the reduced
output is the original partial trace with the lifted Kraus effect
sum_e (V e)ᴴ * V e multiplied on the right. This removes the
trace-preserving completeness restriction from the existing
discarded-Kraus invariance theorem; that theorem follows by setting
the effect to identity.

**Assumptions:** finite retained, discarded, and Kraus-index types;
arbitrary complex discarded-system Kraus matrices; and an arbitrary
complex joint matrix. No Kraus completeness, positivity,
Hermiticity, or normalization assumption is imposed.

**Duplicate check:** repository search for the exact declaration
and semantic searches for discarded-Kraus partial-trace effect
formulas found no matching theorem. The result uses the existing
discarded-factor cyclicity identity and finite partial-trace
linearity. It is placed inside namespace CRPCRD, after the
cyclicity and lift definitions it references, outside all existing
proof blocks.

**UNVERIFIED:** implementation is pushed to main; Muse's Lean
4.19.0 / Mathlib 4.19.0 target-module and full-repository builds
are pending. No GitHub Actions were run.

---

## Sequential finite Kraus instrument joint-event probability as a Born effect pairing (2026-12-27)

Added
`finiteGeneralKrausInstrumentCompose_joint_event_probability_eq_effectTrace`
to `CRPCRD/FiniteGeneralKrausInstrument.lean`. For arbitrary finite
event subsets at both stages, the sum of sequential joint-outcome
probabilities equals the Born trace pairing with the first-stage
selective Heisenberg pullbacks of the second-stage event effect.
This connects the operator-level two-sided coarse-graining law to
the actual probability of a coarse-grained sequential event.

**Assumptions:** two finite Kraus instruments satisfying their
existing completeness identities, a finite density state on the
common system, and arbitrary finite subsets of both outcome spaces.
No invertibility or nonzero-probability assumption is required.

**Duplicate check:** exact-name search and semantic search for a
sequential joint-event probability/effect-trace theorem returned
no matches. The proof uses the existing single-outcome
Born-effect trace identity and the verified
`finiteGeneralKrausInstrumentCompose_effect_joint_coarse_graining`.
The declaration is appended inside `namespace CRPCRD`, after all
referenced declarations and outside existing proof blocks.

**UNVERIFIED:** implementation commit pending Muse's Lean 4.19.0 /
Mathlib 4.19.0 target-module and full-repository builds. No GitHub
Actions were run.

---

## Sequential finite Kraus instrument joint-event effect coarse-graining (2026-12-27)

Added
`finiteGeneralKrausInstrumentCompose_effect_joint_coarse_graining`
to `CRPCRD/FiniteGeneralKrausInstrument.lean`. For arbitrary
finite event sets in both outcome spaces, the effect of the joint
event in the sequential composite equals the sum, over first-stage
event outcomes, of the first-stage selective Heisenberg pullback
of the second-stage event effect. This is a two-sided
coarse-graining law and retains both event restrictions; it is
stronger than either full-outcome marginal identity.

**Assumptions:** two finite Kraus instruments with finite system,
outcome, and Kraus-index types and their existing completeness
identities; arbitrary finite subsets of both outcome types. No
input state, positivity, or nonzero-probability assumption is
required.

**Duplicate check:** repository exact-name search and semantic
search for sequential Kraus joint-event effect coarse-graining
returned no matches. The proof combines
`finiteGeneralKrausInstrumentCompose_effect` with finite
linearity of the selective Heisenberg map. It is placed inside
`namespace CRPCRD`, after all referenced declarations and outside
existing proof blocks.

**VERIFIED:** Muse confirmed commit `6411e44`: the target
module `CRPCRD.FiniteGeneralKrausInstrument` exited 0 with zero
errors, and the full repository build succeeded. No GitHub Actions
were run.

---

## Sequential finite Kraus instrument effects obey first-outcome marginalization (2026-12-27)

Added `finiteGeneralKrausInstrumentCompose_effect_first_marginal`
to `CRPCRD/FiniteGeneralKrausInstrument.lean`. Summing the
paired-outcome effects over every first-stage outcome yields the
nonselective Heisenberg image under the first instrument of the
selected second-stage effect. This is the operator-level POVM
marginal law for retaining the second outcome while forgetting the
first; it identifies the effective second-stage measurement after
the first instrument has acted without conditioning on its result.

**Assumptions:** two finite Kraus instruments with finite system,
outcome, and Kraus-index types and their existing completeness
identities. No input state, positivity, or nonzero-probability
assumption is required.

**Duplicate check:** repository exact-name search returned no match.
The existing
`finiteGeneralKrausInstrumentSequentialFirstOutcomeProbability_marginal`
establishes only the state-evaluated trace/probability marginal;
`finiteGeneralKrausInstrumentCompose_effect` gives the paired
effect but not its first-outcome marginal. The new declaration is
inside `namespace CRPCRD`, after the composition-effect theorem
and the nonselective Heisenberg-map definition it uses. It is
outside all existing proof blocks.

**VERIFIED:** Muse confirmed audit commit `329b740`: the target
module `CRPCRD.FiniteGeneralKrausInstrument` exited 0 with zero
errors, and the full repository build succeeded. No GitHub Actions
were run.

---

## Sequential finite Kraus instrument effects obey second-outcome marginalization (2026-12-27)

Added `finiteGeneralKrausInstrumentCompose_effect_second_marginal`
to `CRPCRD/FiniteGeneralKrausInstrument.lean`. Summing the
paired-outcome effects of the sequential composite over every
second-stage outcome recovers exactly the selected first-stage
effect. This is the operator-level POVM marginal law, not merely
the corresponding equality after evaluating a particular input
state.

**Assumptions:** two finite Kraus instruments with finite system,
outcome, and Kraus-index types and their instrument completeness
identities. No input state or positivity premise is required.

**Duplicate check:** repository search for the exact theorem name
and related sequential-effect marginal names returned no matches.
The existing outcome-probability marginal theorem proves only the
state-evaluated trace identity; the new result establishes the
stronger operator equality. It is placed after
`finiteGeneralKrausInstrumentCompose_effect` and uses that theorem
and the existing effect-completeness identity.

**VERIFIED:** Muse confirmed audit commit `d0d7868`: the target
module `CRPCRD.FiniteGeneralKrausInstrument` exited 0 with zero
errors, and the full repository build succeeded. No GitHub Actions
were run.

---

## Sequential finite Kraus instrument effects compose contravariantly (2026-12-27)

Added `finiteGeneralKrausInstrumentCompose_effect` to
`CRPCRD/FiniteGeneralKrausInstrument.lean`. The effect associated
with a paired outcome `(k,j)` of the sequential composite is exactly
the first instrument's outcome-selective Heisenberg image of the
second instrument's effect. This gives an operator-level
characterization of the effective POVM for sequential measurement,
complementing the existing state-update and probability chain rules.

**Assumptions:** finite system, outcome, and Kraus-index types for
both instruments, with the completeness identities required by the
finite instrument structures. No input state, positivity,
Hermiticity, or probability-normalization premise is used in the
effect identity.

**Duplicate check:** searched the repository for the exact proposed
name and related sequential-effect composition names; no matches
were returned. Existing results establish Schrödinger and
Heisenberg map composition and sequential probability chain/marginal
rules, but do not explicitly identify the composite paired-outcome
effect as the pulled-back second-stage effect. The declaration is
placed after the selective Heisenberg composition theorem it uses,
at the end of the same `namespace CRPCRD` file.

**Verification:** Muse confirmed commit `ca0f1a1`: the target module
`CRPCRD.FiniteGeneralKrausInstrument` completed with exit code 0 and
zero errors, and the full repository build succeeded. No GitHub
Actions were run.

---

## Selective Heisenberg amplification maps identity to the selected effect (2026-12-27)

Added `finiteGeneralKrausInstrumentSelectiveHeisenbergAmplification_one`
to `CRPCRD/FiniteGeneralKrausInstrument.lean`. For an arbitrary
selected outcome and finite ancilla, the amplified selective
Heisenberg map sends the identity observable to the corresponding
Kraus effect tensored with the ancilla identity.

**Assumptions:** finite system, outcome, Kraus-index, and ancilla
types. No completeness or outcome-normalization assumption is needed;
the selected effect can be subunital.

**Duplicate check:** the exact theorem name was searched in the
repository and returned no matches. The existing nonselective
amplification unitality theorem uses the global completeness identity
and does not establish this outcome-selective identity/effect formula.

**Placement:** inside `namespace CRPCRD`, immediately after
`finiteGeneralKrausInstrumentSelectiveHeisenbergAmplification_posSemidef`;
all referenced definitions precede the declaration.

**Verification:** code not yet built; pending Muse verification.

---

## 有限 qubit ladder 演算子のサイト置換 equivariance (2026-12-27)

Added `finiteQubitLadderF_siteRelabel` and
`finiteQubitLadderOperators_siteRelabel_equivariant` to
`CRPCRD/FiniteQubitLadderOperators.lean`. The missing lowering
operator covariance is now proved: arbitrary permutations of the
finite qubit sites commute with F, complementing the existing E and
H covariance lemmas. The combined theorem records simultaneous
equivariance of all three E/F/H operators, so site relabelling
preserves their common kernel. This supplies the finite permutation
symmetry needed when transporting explicit singlet constructions
between different site orderings.

**Assumptions:** a finite site type `Fin n`; an arbitrary site
equivalence `e : Fin n ≃ Fin n`; and an arbitrary complex-valued
amplitude function on finite bit strings. No normalization,
pairing, noncrossing, or SU(2) matrix assumption is required.

**Duplicate check:** inspected and grepped the complete current
`FiniteQubitLadderOperators.lean`; no declaration named
`finiteQubitLadderF_siteRelabel` existed. GitHub exact-name and
semantic searches for lowering-operator/site-relabel equivariance
returned no matches. Existing `finiteQubitLadderE_siteRelabel`
and `finiteQubitLadderH_siteRelabel` established only two of the
three covariance identities; the new result supplies the missing
F identity and packages all three. The declarations are inside
`namespace CRPCRD`, after the update/relabel and E/H covariance
lemmas they use, and outside all existing proof blocks.

**UNVERIFIED:** implementation commit
`9470b9a35d77706a8b811fd03c54b993179078e6` is pushed to
`main`. Muse's Lean 4.19.0 / Mathlib 4.19.0 target-module and
full-repository builds are pending. No local build or GitHub
Actions were run.

---

## 有限スペクトル cutoff と skew coupling の retained/tail energy 交換則 (2026-12-27)

Added
`finiteModeCoupling_implicitMidpoint_cutoff_energy_exchange` to
`CRPCRD/FiniteSpectralSectors.lean`. For an arbitrary finite mode
selection, a skew-symmetric coupling that does not mix unequal
spectral weights transfers retained weighted energy only through
the boundary between selected and discarded modes. The exact
transfer is the cross-cutoff coupling flux evaluated at the
implicit-midpoint state; the discarded-tail energy changes by the
negative of the same amount. This connects the existing exact
finite tail decomposition with the block-diagonal coupling
conservation law, rather than merely restating either result.

**Assumptions:** finite coordinate type `Fin n`; arbitrary real
spectral weights, initial and updated vectors, coupling matrix,
and step size; skew-symmetry; zero coupling entries between
unequal spectral weights; an arbitrary decidable cutoff predicate;
and the coordinatewise implicit-midpoint update equation. No
nonnegativity of spectral weights, cutoff closure, or step-size
restriction is assumed.

**Duplicate check:** fetched and inspected the complete current
`FiniteSpectralSectors.lean`; grep for the exact proposed
declaration name found no prior declaration. GitHub exact-name
search and semantic search for a finite implicit-midpoint
cutoff-energy boundary-flux identity returned no matches. Existing
`finiteModeDirichletEnergy_eq_retained_add_tail` only decomposes
the static energy, while
`finiteModeCoupling_implicitMidpoint_spectralEnergy_eq` proves
conservation of the total energy under block-diagonal coupling;
neither identifies the retained/tail transfer across an arbitrary
cutoff. The new theorem is inside
`namespace CRPCRD.Omnidirectional`, after the spectral-energy
conservation theorem it uses and outside all existing proof blocks.

**UNVERIFIED:** implementation and proof-structure commits
`00ff2c026969761ca107006c3d1b540fa3b2bf67`,
`92160ee386df3564a88d9cdf108bdc877a2bb71d`, and
`ce39d827d4022ff38f752296b6b9d5a5b71a0c73` are pushed to
`main`. Muse's Lean 4.19.0 / Mathlib 4.19.0 target-module and
full-repository builds are pending. No local build or GitHub
Actions were run.

---

## 有限部分トレースと保持系 Kraus 操作の intertwining (2026-12-27)

Added
`finiteGeneralPartialTraceRight_retainedKraus_intertwines` to
`CRPCRD/FiniteGeneralPartialTrace.lean`. Applying an arbitrary
finite Kraus family to the retained subsystem before discarding the
other subsystem gives exactly the same reduced matrix as first
taking the partial trace and then applying that Kraus family.
This extends the existing retained-factor bimodule identity from a
single left/right operator sandwich to a general finite completely
positive Kraus sum.

**Assumptions:** finite retained, discarded, and Kraus-index types;
an arbitrary family of complex retained-system Kraus matrices; and
an arbitrary complex joint matrix. Kraus completeness, positivity,
Hermiticity, and trace normalization are not assumed.

**Duplicate check:** inspected and grepped the complete current
`FiniteGeneralPartialTrace.lean`; the exact proposed theorem name
was absent. GitHub exact-name and semantic searches for retained
Kraus/partial-trace intertwining returned no matches. The existing
`finiteGeneralPartialTraceRight_bimodule` handles one operator
on each side, but does not state the finite Kraus-sum intertwining
law. The new theorem is inside `namespace CRPCRD`, immediately
after the retained-factor lift and bimodule theorem it uses.

**UNVERIFIED:** implementation commit
`81eed05a90c203922fb53696c82f5e9a226a8681` is pushed to
`main`. Muse's Lean 4.19.0 / Mathlib 4.19.0 target-module and
full-repository builds are pending. No local build or GitHub
Actions were run.

---

## 有限 Kraus instrument の結果選択的 Heisenberg 逐次合成則 (2026-12-27)

Added
`finiteGeneralKrausInstrumentSelectiveHeisenbergApply_compose`
to `CRPCRD/FiniteGeneralKrausInstrument.lean`. For a composite
instrument that applies M first and N second, the Heisenberg map
conditioned on the paired outcome (k,j) is exactly the selective
Heisenberg map of M at k applied to the selective Heisenberg image
of N at j. This supplies the outcome-resolved counterpart of the
existing nonselective contravariant composition law and completes
the selective Schrödinger/Heisenberg composition pairing.

**Assumptions:** finite outcome and Kraus-index types for both
instruments, arbitrary complex observable, and the existing finite
instrument structures. No positivity, Hermiticity, or normalization
assumption on the observable is imposed. The algebraic identity
does not use the Kraus-completeness equations.

**Duplicate check:** inspected and grepped the complete current
`FiniteGeneralKrausInstrument.lean`; the exact proposed theorem
name was absent. GitHub exact-name search returned no results.
The existing
`finiteGeneralKrausInstrumentHeisenbergApply_compose` sums over
all outcomes, while
`finiteGeneralKrausInstrumentSelectiveApply_compose` is the
Schrödinger-picture selective law. Neither gives the fixed-outcome
Heisenberg identity proved here. The declaration is inside
`namespace CRPCRD`, after the selective Heisenberg map, the
instrument composition definition, and the nonselective Heisenberg
composition theorem it uses.

**UNVERIFIED:** code commit
`3974f156e2d6a829170968dc581ec083e6ec1f28` is pushed to
`main`. Muse's Lean 4.19.0 / Mathlib 4.19.0 target-module and
full-repository builds are pending. No local build or GitHub
Actions were run.

---

## 有限 multi-Kraus instrument の選択的 Heisenberg 写像に対する完全正値性 (2026-12-27)

Added
`finiteGeneralKrausInstrumentSelectiveHeisenbergAmplification` and
`finiteGeneralKrausInstrumentSelectiveHeisenbergAmplification_posSemidef`
to `CRPCRD/FiniteGeneralKrausInstrument.lean`. For a fixed outcome,
the adjoint Kraus operation remains positive after tensor amplification
by the identity on every finite ancilla. This establishes complete
positivity outcome by outcome, rather than only for the nonselective
sum over all outcomes.

**Assumptions:** finite system, outcome, Kraus-index, and ancilla
types; an arbitrary selected outcome; and a positive-semidefinite
input observable. No Kraus-completeness, outcome normalization, or
trace normalization is needed for this positivity theorem.

**Duplicate check:** inspected the complete current
`FiniteGeneralKrausInstrument.lean` and grepped for the proposed
selective-Heisenberg amplification names; neither existed.
GitHub exact-name search returned no matches. The existing
`finiteGeneralKrausInstrumentHeisenbergAmplification_posSemidef`
proves complete positivity only after summing over every outcome;
the new result isolates each individual outcome map. Both
declarations are inside `namespace CRPCRD`, after the general
Heisenberg amplification definition and before its unitality result.

**UNVERIFIED:** code commit
`769df60cba97c9380d4aa7e48e259d5044a717de` is pushed to
`main`. Muse's Lean 4.19.0 / Mathlib 4.19.0 target-module and
full-repository builds are pending. No local build or GitHub Actions
were run.

---

## 有限 multi-Kraus instrument の Heisenberg 写像に対する完全正値性 (2026-12-27)

Added `finiteGeneralKrausInstrumentHeisenbergAmplification` and
`finiteGeneralKrausInstrumentHeisenbergAmplification_posSemidef`
to `CRPCRD/FiniteGeneralKrausInstrument.lean`. The result proves
positive-semidefinite preservation for the Heisenberg-picture map
after tensoring it with the identity map on an arbitrary finite
ancilla. Thus it establishes complete positivity of the adjoint
Kraus map, not only positivity on the system space.

**Assumptions:** finite system, outcome, Kraus-index, and ancilla
types; an arbitrary finite Kraus instrument; and a positive
semidefinite input matrix on the system–ancilla product space.
Kraus completeness is part of the instrument structure but is not
used by this positivity proof. No trace normalization is required.

**Duplicate check:** inspected the complete current
`FiniteGeneralKrausInstrument.lean` and grepped for the proposed
declaration and amplification names; neither existed before insertion.
GitHub exact-name search returned no results. Semantic search found
the existing Schrödinger-picture selective amplification theorem
`finiteGeneralKrausInstrumentAmplification_posSemidef`, but no
Heisenberg-picture ancilla-amplification result. The new declaration
is inside `namespace CRPCRD`, after the Heisenberg map and its
unitality theorem, and before the trace-preservation results.

**UNVERIFIED:** code commit
`dfc8e319d58516936ab44fe7475743657337cdb0` is pushed to `main`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 target-module and full-repository
builds are pending. No local build or GitHub Actions were run.

---

## 任意有限 Kraus 族の逐次チャネル合成則 (2026-12-27)

Added `finiteProjectiveLudersChannel_compose_eq_product_family_general` to
`CRPCRD/FiniteGeneralMixedInstrument.lean`. The composition of two
finite Kraus channels is represented exactly by the ordered product
family `(k,l) ↦ P k * Q l`, retaining the adjoint on each composed
Kraus operator. This extends the preceding self-adjoint-family
composition theorem to arbitrary complex Kraus matrices.

**Assumptions:** finite outcome and coordinate types; arbitrary
complex matrices in both Kraus families; and an arbitrary input
matrix. No self-adjointness, positivity, trace normalization,
completeness, orthogonality, or commutation assumption is imposed.

**Duplicate check:** inspected the complete current
`FiniteGeneralMixedInstrument.lean` and grepped for the exact new
declaration name; it was absent. GitHub exact-name search returned
no results. The existing
`finiteProjectiveLudersChannel_compose_eq_product_family`
requires both Kraus families to be self-adjoint and therefore does
not cover arbitrary Kraus operators. The new theorem is inside
`namespace CRPCRD`, immediately after that self-adjoint
composition theorem and before the finite block-expansion results.

**UNVERIFIED:** implementation commit
`4080d44639ecbaf547181d5d405072ba2fda015a` is pushed to `main`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 target-module and full-repository
builds are pending. No local build or GitHub Actions were run.

---

## 有限 skew 結合 implicit-midpoint resolvent の二入力内積欠損恒等式 (2026-12-27)

Added
`finiteModeCoupling_implicitMidpoint_resolvent_inner_product_eq`
to `CRPCRD/FiniteSpectralSectors.lean`. For two arbitrary forcing
vectors and their corresponding implicit-midpoint resolvent states,
the forcing inner product equals the state inner product plus
`τ²/4` times the inner product of their coupling responses. This
is the bilinear defect identity underlying the existing squared-norm
resolvent identity; setting the two states equal recovers that
quadratic estimate.

**Assumptions:** finite coordinate type `Fin n`; an arbitrary real
skew-symmetric coupling matrix; two real solution vectors and their
forcing vectors satisfying the resolvent equations; and an arbitrary
real step size. No spectral block condition, positivity, invertibility
premise, or step-size restriction is assumed. The theorem is finite
and discrete.

**Duplicate check:** inspected the complete current
`FiniteSpectralSectors.lean` and grepped for the exact proposed
declaration name; it was absent. GitHub exact-name search returned
no results. A semantic repository search found the scalar energy
identity
`finiteModeCoupling_implicitMidpoint_resolvent_energy_eq` and the
forcing-difference defect identity, but no two-input inner-product
identity. The new theorem is inside
`namespace CRPCRD.Omnidirectional`, after the skew-energy identity
and resolvent energy identity it uses.

**UNVERIFIED:** code commit
`f4abc906b2ecaf88ce6620e335bfb460b56e6366` is pushed to `main`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 target-module and full-repository
builds are pending. No local build or GitHub Actions were run.

---

## 有限モード結合と任意座標 cut-off の可換性の必要十分条件 (2026-12-27)

Added
`finiteModeCoupling_commutes_cutoff_iff_no_cross_terms` to
`CRPCRD/FiniteSpectralSectors.lean`. A real finite mode-coupling
operator commutes with a selected/discarded coordinate cutoff for
every input vector exactly when every matrix entry crossing that
partition is zero. The converse is obtained by testing coordinate
basis vectors, so the criterion detects all cross-block entries.

**Assumptions:** finite coordinate type `Fin n`; an arbitrary
mode-selection predicate; and an arbitrary real coupling matrix.
No symmetry, positivity, spectral nondegeneracy, or invertibility
assumption is imposed. This is a finite algebraic cutoff-invariance
criterion, not a continuum spectral theorem.

**Duplicate check:** inspected the complete current
`FiniteSpectralSectors.lean` source and grepped for the exact
declaration name before insertion; it was absent. GitHub exact-name
search returned no match. The existing
`finiteModeHeatEvolution_commutes_cutoff` covers only the diagonal
heat evolution, while
`finiteModeCoupling_preserves_spectral_sector` is a one-way
criterion for equal-eigenvalue sectors. Neither characterizes
commutation of an arbitrary coupling with an arbitrary selected-mode
cutoff. The declaration is inside
`namespace CRPCRD.Omnidirectional`, immediately after the cutoff
definition it uses.

**VERIFIED:** Muse confirmed the corrected code commit
`370d0ec`: target module `CRPCRD.FiniteSpectralSectors` exited 0
with zero errors, and the full repository build succeeded. The
original implementation commit was `74bb4f1`; the proof correction
was supplied by Muse and pushed in `370d0ec`. No GitHub Actions
were run.

---

## 有限スペクトル部門保存と結合行列のブロック対角性の同値 (2026-12-27)

Added
`finiteModeCoupling_preserves_spectral_sector_iff_block_diagonal`
to `CRPCRD/FiniteSpectralSectors.lean`. It characterizes exactly
when an arbitrary finite coupling preserves every eigenspace of a
diagonal mode operator: this holds if and only if all coupling
entries between distinct spectral values vanish. The converse is
proved by testing preservation on each coordinate basis vector.

**Assumptions:** finite coordinate type `Fin n`; arbitrary real
diagonal spectral values and an arbitrary real coupling matrix. No
symmetry, skew-symmetry, positivity, or nondegeneracy of the
spectral values is assumed. Repeated eigenvalues are grouped into
the same spectral sector.

**Duplicate check:** inspected and grepped the complete current
`FiniteSpectralSectors.lean` before insertion; the exact theorem
name was absent. GitHub exact-name and semantic searches returned
no equivalent result. The existing
`finiteModeCoupling_preserves_spectral_sector` proves only the
block-diagonal-to-preservation direction, whereas the new theorem
also recovers every off-sector zero entry from preservation of all
eigenspaces. The theorem is inside
`namespace CRPCRD.Omnidirectional`, immediately after the
one-way preservation theorem it strengthens.

**VERIFIED:** Muse confirmed audit commit `4faf25e`; target
module `CRPCRD.FiniteSpectralSectors` exited 0 with zero errors,
and the full repository build succeeded. No GitHub Actions were run.

---

## 非自律有限 nonlinear memory の時変誤差伝播核による明示評価 (2026-12-27)

Added
`finiteNonlinearUnresolved_varying_coefficients_error_bound_explicit`
to `CRPCRD/FiniteNonlinearMemory.lean`, together with
`finiteNonlinearUnresolvedPropagator` and the exact identity
`finiteNonlinearUnresolvedErrorEnvelope_eq_propagator_sum`.
The recursive nonautonomous error envelope is now expressed as a
finite variation-of-constants sum: the initial discrepancy is
transported through every later coefficient, while each input
perturbation is weighted only by the suffix propagator after its
injection time. This makes the time-local influence of each
perturbation explicit, rather than leaving it inside a recursive
envelope.

**Assumptions:** finite natural-number horizon; real time-varying
linear coefficients; nonnegative stepwise Lipschitz constants and
input-error bounds; an initial discrepancy bound; and the existing
separate Lipschitz estimate for the nonlinear term. No uniform
contraction or stationarity assumption is required.

**Duplicate check:** inspected the complete current
`FiniteNonlinearMemory.lean` source; the exact proposed theorem
name and propagator representation were absent. GitHub exact-name
search for
`finiteNonlinearUnresolvedErrorEnvelope_eq_propagator_sum`
returned no matches. The existing
`finiteNonlinearUnresolved_varying_coefficients_error_bound`
only bounds the discrepancy by the recursively defined envelope;
it does not expand that envelope into the explicit suffix-product
sum. The new declarations are inside
`namespace CRPCRD.Omnidirectional`, after the varying-coefficient
error-envelope definition and theorem they use.

**UNVERIFIED:** corrected code commit
`2476bc412c17201e26e2ea036fc2463e31746600` (superseding
`3c36240af3b76958bde60ed558daef6842c57a2f`) is pushed to
`main`. Muse's Lean 4.19.0 / Mathlib 4.19.0 target-module and
full-repository builds are pending. No local build or GitHub
Actions were run.

---

## 有限 multiview 情報作用素の非退化性と transverse coverage の同値 (2026-12-27)

Added `finiteMultiviewRayInformation_positiveDefinite_iff_coverage`
to `CRPCRD/FiniteMultiviewRayReconstruction.lean`. The finite
information quadratic is strictly positive on every nonzero
displacement exactly when every such displacement has a nonzero
transverse component in at least one view with positive correspondence
weight. This upgrades the earlier one-way coverage implication to an
exact necessary-and-sufficient geometric criterion; the two-nonparallel
view condition remains only a convenient sufficient test.

**Assumptions:** finite view index type `Fin n`; unit calibrated ray
directions; nonnegative finite correspondence weights. No uniform
positive lower bound on weights and no distinguished pair of
nonparallel rays are assumed.

**Duplicate check:** grepped the complete current
`FiniteMultiviewRayReconstruction.lean` source before insertion;
the exact theorem name was absent. GitHub exact-name search returned
no matches. Semantic searches found the existing one-way theorem
`finiteMultiviewRayInformation_positiveDefinite` and the analogous
visibility-weighted iff theorem, but no iff theorem for the ordinary
weighted multiview information operator. The new result is placed
inside `namespace CRPCRD`, after the quadratic-form identity and
the one-way positivity theorem it uses.

**VERIFIED:** Muse confirmed the corrected code commit
`df2ef24` builds `CRPCRD.FiniteMultiviewRayReconstruction` with
exit 0 and zero errors, and the full repository build succeeds.
No GitHub Actions workflow was run.

---

## 有限 partial trace の二段階縮約に対する結合則 (2026-12-27)

Added `finiteGeneralPartialTraceRight_associative` to
`CRPCRD/FiniteGeneralPartialTrace.lean`. Tracing out the finite
factor E and then D gives exactly the same retained matrix as
tracing out the combined factor D × E in one operation. This makes
the order-independent grouping law for successive finite subsystem
discarding explicit, with the coordinate association written out.

**Assumptions:** finite retained, discarded, and second-discarded
coordinate types; an arbitrary complex matrix on A × (D × E).
No positivity, Hermiticity, normalization, or nonemptiness assumption
is required.

**Duplicate check:** inspected and grepped the complete current
`FiniteGeneralPartialTrace.lean` source; the exact declaration name
was absent. GitHub exact-name search returned no matches. Semantic
searches for successive finite partial-trace associativity found no
equivalent result. Existing linearity, trace, Kraus, product, and
Hilbert–Schmidt-adjoint theorems do not state this two-stage
contraction identity. The theorem is inside `namespace CRPCRD`,
after the partial-trace definitions and the existing structural
identities it uses.

**UNVERIFIED:** code commit
`ed023dd65478dd4200ad5a22eff34e94d7c4bd58` is pushed to
`main`. Muse's Lean 4.19.0 / Mathlib 4.19.0 module and full
repository builds are pending. No local build or GitHub Actions
were run.

---

## 不完全な有限 projective Lüders channel の trace 公式 (2026-12-27)

Added
`finiteProjectiveLudersChannel_trace_eq_total_projector_pairing`
to `CRPCRD/FiniteGeneralMixedInstrument.lean`. It gives the exact
trace of the channel output for an arbitrary input and an
incomplete projector family:
`trace(Λ(A)) = trace((∑ k, P k) * A)`.
Consequently, the trace defect is determined by the failure of the
projector sum to equal the identity. This is stronger than the
existing trace-preservation theorem in that it identifies the
trace for incomplete families, rather than assuming completeness
and concluding trace preservation.

**Assumptions:** finite outcome and coordinate types; each
projector is self-adjoint and idempotent. Pairwise orthogonality
and completeness are not assumed. The input matrix is arbitrary;
no positivity, Hermiticity, or trace normalization is assumed.

**Duplicate check:** inspected the complete current
`FiniteGeneralMixedInstrument.lean` and confirmed the exact
proposed declaration name was absent. GitHub exact-name search
returned no match. Semantic searches for the trace formula of an
incomplete finite Lüders channel found no theorem stating this
identity. The existing
`finiteProjectiveLudersChannel_trace_preserving` assumes
completeness and proves only trace preservation; the new formula
works without completeness or pairwise orthogonality. It is placed
inside `namespace CRPCRD`, after the channel definition and before
the completeness-based trace-preservation result.

**UNVERIFIED:** code commit `60b17d5` is pushed to `main`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 module and full repository
builds are pending. No local build or GitHub Actions were run.

---

## 不完全な有限 projective Lüders channel の像の可換性 (2026-12-27)

Added
`finiteProjectiveLudersChannel_output_commutes_with_projectors`
to `CRPCRD/FiniteGeneralMixedInstrument.lean`. It proves that
the output of the nonselective projective Lüders channel commutes
with every projector in the family even when the family is
incomplete. The existing fixed-point iff theorem requires
completeness to characterize arbitrary fixed matrices; this new
direction establishes that every channel output lies in the
projector commutant without that premise.

**Assumptions:** finite outcome and coordinate types; each projector
is self-adjoint and idempotent; and distinct projectors satisfy
ordered-product orthogonality. The input matrix is arbitrary. No
completeness, positivity, Hermiticity, or trace normalization is
assumed.

**Duplicate check:** inspected the complete current
`FiniteGeneralMixedInstrument.lean` and grepped for the exact
declaration name. GitHub exact-name and semantic searches for
incomplete-family Lüders-output commutation returned no matches.
The existing
`finiteProjectiveLudersChannel_fixed_iff_commutes` assumes
completeness and characterizes fixed inputs; the new theorem proves
the image-to-commutant direction under strictly weaker assumptions.
The declaration is inside `namespace CRPCRD`, after the channel
definition and the algebraic projector results it uses.

**UNVERIFIED:** implementation commits `5beb0f1`,
`dfb07e2`, and final placement correction `5452606` are pushed
to `main`. Muse's Lean 4.19.0 /
Mathlib 4.19.0 module and full repository builds are pending.
No local build or GitHub Actions were run.

---

## 有限 density mixture の最終重み tail 状態の一意性 (2026-12-27)

Added
`finiteDensityWeightedMixture_lastWeight_tail_unique` to
`CRPCRD/FiniteDensityAffineExtension.lean`. It proves that the
normalized residual density state in a last-weight binary
decomposition is uniquely determined by the original weighted
mixture and the selected component. The proof cancels the strictly
positive residual coefficient at the matrix-entry level. This
complements the preceding construction theorem: existence and
uniqueness of the finite tail state are now both formalized.

**Assumptions:** finite outcome and coordinate types; arbitrary
finite density states; nonnegative weights summing to one; a selected
component with weight strictly below one; and two supplied exact
matrix-level decomposition identities. No commutativity, purity,
full-rank, or spectral assumption is imposed.

**Duplicate check:** inspected the complete current
`FiniteDensityAffineExtension.lean` and grepped for the exact
declaration name; it was absent. GitHub exact-name search returned
no matches. The preceding
`finiteDensityWeightedMixture_lastWeight_decomposition` proves
existence of a tail state, not uniqueness between two candidate
tails. The declaration is inside `namespace CRPCRD`, after the
finite weighted-mixture decomposition theorem it uses.

**UNVERIFIED:** code commit `57dd406` is pushed to `main`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 module and full repository
builds are pending. No local build or GitHub Actions were run.

---

## 有限 density mixture の最終重み分解 (2026-12-27)

Added
`finiteDensityWeightedMixture_lastWeight_decomposition` to
`CRPCRD/FiniteDensityAffineExtension.lean`. For any selected
component whose normalized weight is strictly below one, the
remaining finite family is renormalized to a density state, and
the original weighted density matrix is represented exactly as a
binary convex mixture of that tail state and the selected component.
This supplies the matrix-level tail construction needed by the
finite last-weight induction for affine density readouts.

**Assumptions:** finite outcome and coordinate types; arbitrary
finite density states; nonnegative real weights with total one; and
a selected index (k) with (w_k < 1). No full-rank,
commutativity, purity, or spectral assumption is imposed. The
conclusion is an exact matrix identity and does not assert a
continuum or infinite-dimensional result.

**Duplicate check:** inspected the complete
`FiniteDensityAffineExtension.lean` source and searched the
repository for the exact proposed declaration and equivalent
last-weight tail-state construction; no existing match was found.
The existing weighted-mixture closure theorem only proves that the
full weighted sum is a density state. The existing binary-tree
readout theorem covers recursively specified trees, while the
previous last-weight readout step assumes the tail state and
matrix decomposition as premises; none constructs that tail state
from an arbitrary finite weight family. The new theorem is inside
`namespace CRPCRD`, after the density-mixture and binary-mixture
definitions it uses.

**UNVERIFIED:** code commit `2108ab0` is pushed to `main`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 module and full repository
builds are pending. No local build or GitHub Actions were run.

---

## 有限 pointer commutant の片側逆行列への保存 (2026-12-27)

Added `finitePointerMatrix_commutes_with_right_inverse` to
`CRPCRD/FinitePointerCommutant.lean`. In finite square complex
matrix dimension, a single identity `H * R = 1` implies
`R * H = 1`; consequently, any matrix commuting with H also
commutes with this one-sidedly supplied inverse R. This removes a
redundant inverse premise from the previous two-sided result.

**Assumptions:** a finite coordinate type; arbitrary complex square
matrices P, H, and R; P * H = H * P; and only H * R = 1. No
separate R * H = 1 premise, normality, self-adjointness, positivity,
or spectral nondegeneracy is assumed.

**Duplicate check:** grepped the complete current
`FinitePointerCommutant.lean` source for the proposed declaration
name; it was absent. GitHub exact-name search returned no matches.
The existing `finitePointerMatrix_commutes_with_two_sided_inverse`
requires both inverse identities and therefore does not state this
weaker-premise result. The theorem is inside `namespace CRPCRD`,
after the two-sided inverse theorem it invokes.

**VERIFIED:** Muse confirmed corrected code commit `bc23c25`:
`CRPCRD.FinitePointerCommutant` passed with exit 0 and zero errors,
and the full repository build succeeded. The correction only uses
the Mathlib lemma `Matrix.mul_eq_one_comm`; the theorem statement
and assumptions are unchanged.

---

## 有限 pointer commutant の二側逆行列への保存 (2026-12-27)

Added `finitePointerMatrix_commutes_with_two_sided_inverse` to
`CRPCRD/FinitePointerCommutant.lean`. It proves that a matrix
commuting with the interaction matrix also commutes with any
two-sided inverse of that matrix. Thus, when the finite discrete
interaction operator is invertible, its inverse preserves the same
pointer-sector commutant.

**Assumptions:** a finite coordinate type; arbitrary complex square
matrices P, H, and R; P * H = H * P; and both H * R = 1 and
R * H = 1. No normality, self-adjointness, positivity, or spectral
nondegeneracy is assumed.

**Duplicate check:** inspected and grepped the complete current
`FinitePointerCommutant.lean` source for the exact declaration name;
it was absent. GitHub exact-name search returned no matches.
Semantic searches found no finite pointer-matrix theorem asserting
commutation with a supplied two-sided inverse. The preceding
all-discrete-iterates theorem concerns natural powers and does not
state this inverse-preservation result. The declaration is inside
`namespace CRPCRD`, after the commutant criterion and its
discrete-iterate extension.

**UNVERIFIED:** code commit `ee8fbdd` is pushed to `main`. Muse reported a proof error at line 334; the indicated explicit associativity calculation was applied in code commit `44ebc89`. The corrected proof is awaiting rebuild.
Muse's Lean 4.19.0 / Mathlib 4.19.0 module and full repository
builds are pending. No local build or GitHub Actions were run.

---

## 有限 pointer commutant の全離散時間反復に対する特徴づけ (2026-12-27)

Added
`finitePointerMatrix_commutes_iff_all_discrete_iterates` to
`CRPCRD/FinitePointerCommutant.lean`. It proves that a finite
complex matrix commutes with a one-step interaction matrix if and
only if it commutes with every natural-number power of that matrix.
Thus the sector commutant condition is stable at every discrete
horizon, not merely at one step. This is a finite algebraic
discrete-time extension of the §8.22 commutant work; it does not
assert the continuous-time unitary-group equivalence.

**Assumptions:** a finite coordinate type and arbitrary complex
square matrices P and H. Idempotence, self-adjointness, positivity,
invertibility, and spectral assumptions are not required.

**Duplicate check:** inspected the complete current
`FinitePointerCommutant.lean` and grepped its declarations; the
exact name and an equivalent all-natural-powers commutation theorem
were absent. GitHub exact-name search returned no matches, and
semantic search found no matching finite pointer-commutant result.
The existing §8.22 theorem characterizes commutation by invariance
of the range and kernel for the one-step generator; it does not
state the all-discrete-iterates equivalence. The new theorem is
inside `namespace CRPCRD`, after the file imports and before the
existing generator-invariance lemmas; it uses only matrix
associativity and natural powers.

**UNVERIFIED:** final code commit `f51df9b` is pushed to `main`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 module and full repository
builds are pending. No local build or GitHub Actions were run.

---

## 非自律有限 resolved memory の有限時刻因果性 — Muse確認 (2026-12-27)

Muse confirmed audit commit `40700d2`: module
`CRPCRD.FiniteBlockMemory` passed with exit 0 and zero errors,
and the full repository build succeeded. The included code commit
`f860ff7` containing
`finiteNonautonomousVectorResolvedMemory_prefix_ext` is therefore
**VERIFIED**.

---

## 非自律有限 resolved memory の有限時刻因果性 (2026-12-27)

Added
`finiteNonautonomousVectorResolvedMemory_prefix_ext` to
`CRPCRD/FiniteBlockMemory.lean`. It proves that the resolved memory
at horizon N is unchanged when the resolved-update matrices, coupling
matrices, and unresolved input histories are replaced by alternatives
that agree at every index k < N. Thus data at time N or later cannot
retroactively affect the state already produced at horizon N.

**Assumptions:** finite coordinate dimensions r and s; arbitrary
time-indexed real matrices A, A' : r×r and B, B' : r×s; arbitrary
input histories y and y'; and pointwise agreement of A, B, and y
for all k < N. No symmetry, positivity, invertibility,
stationarity, or regularity assumption is imposed.

**Duplicate check:** inspected the complete current
`FiniteBlockMemory.lean` source and confirmed the exact theorem name
was absent before insertion. GitHub exact-name and semantic searches
for finite-horizon causal/prefix dependence of nonautonomous resolved
memory returned no matches. The existing finite convolution formula
describes the weighted input sum, while the propagator cocycle theorem
describes time composition; neither states invariance under arbitrary
changes to all coefficient and input data outside the causal prefix.
The theorem is inside `namespace CRPCRD.Omnidirectional`, after the
resolved-memory definition and convolution theorem it uses.

**UNVERIFIED:** code commit `f860ff7` is pushed to `main`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 module and full repository
builds are pending. No local build or GitHub Actions were run.

---

## 非自律有限 resolved propagator の二時間 cocycle 則 — Muse確認 (2026-12-27)

Muse confirmed code commit `e7e84b2`: module
`CRPCRD.FiniteBlockMemory` passed with exit 0 and zero errors,
and the full repository build succeeded. The corrected
`finiteNonautonomousResolvedPropagator_compose_horizons` proof
is **VERIFIED**.

---

## 非自律有限 block memory 畳み込み表示 — Muse確認 (2026-12-27)

Muse confirmed audit commit `8d505be`: module
`CRPCRD.FiniteBlockMemory` passed with exit 0 and zero errors,
and the full repository build succeeded. This verifies the memory
convolution theorem in code commit `072ae5a`; its statement and
assumptions are unchanged.

---

## 非自律有限 resolved propagator の二時間 cocycle 則 (2026-12-27)

Added
`finiteNonautonomousResolvedPropagator_compose_horizons`
to `CRPCRD/FiniteBlockMemory.lean`. It proves that propagation
over m steps followed by n further steps equals the later
time-ordered propagator multiplied on the left of the earlier one.
The order is significant and no commutativity of the time-dependent
matrices is assumed.

**Assumptions:** finite coordinate dimension r; an arbitrary
sequence of real square matrices Aₙ; and natural-number starting
offset and two horizons. No commutativity, invertibility, symmetry,
positivity, or stationarity assumption is imposed.

**Duplicate check:** inspected the complete current
`FiniteBlockMemory.lean` source and confirmed the exact proposed
declaration was absent. GitHub exact-name and semantic searches
for the nonautonomous resolved-propagator cocycle law returned no
matches. The existing full block-state horizon composition theorem
concerns the coupled resolved/unresolved state evolution; it does
not state the ordered cocycle identity for the separately defined
resolved-space propagator. The declaration is inside
`namespace CRPCRD.Omnidirectional`, immediately after the
propagator and its finite convolution theorem.

**UNVERIFIED:** code commit `a787f5b` is pushed to `main`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 module and full repository
builds are pending. No local build or GitHub Actions were run.

---

## 非自律有限 block memory の有限畳み込み表示 (2026-12-27)

Added `finiteNonautonomousVectorResolvedMemory_eq_finite_convolution`
to `CRPCRD/FiniteBlockMemory.lean`, together with a time-ordered
resolved propagator and a causal memory recurrence. It expresses
the memory at a finite horizon as the sum of every unresolved input
`B k · y k`, transported through all later time-dependent resolved
updates. The newest update acts on the left, preserving the order of
the nonautonomous dynamics.

**Assumptions:** finite coordinate dimensions r and s; arbitrary
time-indexed real matrices Aₙ : r×r and Bₙ : r×s; an arbitrary
unresolved vector history; and a finite natural-number horizon.
No symmetry, positivity, invertibility, stationarity, or contraction
assumption is imposed.

**Duplicate check:** inspected the complete current
`FiniteBlockMemory.lean` source and confirmed that neither the
proposed theorem name nor the new propagator/memory definitions
were present. GitHub exact-name and semantic searches for a
nonautonomous finite resolved-memory convolution returned no
matches. The existing convolution and split-horizon theorems use a
single time-independent resolved matrix A; they do not cover
chronologically ordered, time-varying resolved updates. The new
declarations are inside `namespace CRPCRD.Omnidirectional`, after
the nonautonomous block evolution declarations.

**UNVERIFIED:** code commit `072ae5a` is pushed to `main`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 module and full repository
builds are pending. No local build or GitHub Actions were run.

---

## 非自律有限 block 発展の初期状態に関する有限時刻 injectivity (2026-12-27)

Added `finiteNonautonomousVectorBlockEvolution_injective_initial_state`
to `CRPCRD/FiniteBlockMemory.lean`. It proves that if each
time-dependent one-step block update is injective, then the complete
finite-horizon evolution map is injective in the initial resolved
and unresolved state. Consequently, two trajectories agreeing at
any finite observation time must have started from the same state.

**Assumptions:** finite coordinate dimensions r and s; arbitrary
time-indexed real matrices Aₙ : r×r, Bₙ : r×s, Cₙ : s×r,
Dₙ : s×s; and injectivity of each one-step state update at every
time n. No symmetry, positivity, stationarity, or explicit inverse
matrix is assumed. The one-step injectivity condition is stated
directly and is sufficient.

**Duplicate check:** inspected the complete current
`FiniteBlockMemory.lean` source and confirmed the exact proposed
name was absent before insertion. GitHub exact-name and semantic
searches for injectivity of the finite nonautonomous block evolution
returned no matches. The existing two-time composition and
time-dependent observable-conservation theorems do not establish
injectivity with respect to the initial state. The declaration is
inside `namespace CRPCRD.Omnidirectional`, after the evolution
definition and step operator it uses.

**UNVERIFIED:** code commit `f4b9e02` is pushed to `main`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 module and full repository
builds are pending. No local build or GitHub Actions were run.

---

## 非自律有限 block 発展の二時間合成則 — Muse確認 (2026-12-27)

Muse confirmed audit commit `6f55a3f`:
`CRPCRD.FiniteBlockMemory` passed with exit 0 and zero errors,
and the full repository build succeeded. This verifies code commit
`6072150`; the new two-time composition theorem is **VERIFIED**.

---

## 非自律有限 block 発展の二時間合成則 (2026-12-27)

Added `finiteNonautonomousVectorBlockEvolution_compose_horizons`
to `CRPCRD/FiniteBlockMemory.lean`. It proves the two-time
composition law for a time-dependent block recurrence: evolving
from time 0 for m steps and then for n further steps using the
coefficient sequences shifted by m agrees exactly with one
evolution over m+n steps. This is the finite discrete cocycle law
for the nonautonomous state transition.

**Assumptions:** finite coordinate dimensions r and s; arbitrary
time-indexed real block matrices Aₙ, Bₙ, Cₙ, Dₙ of the declared
rectangular shapes; an arbitrary initial resolved/unresolved state;
and natural-number horizons m and n. No symmetry, positivity,
invertibility, stationarity, or rank assumption is imposed.

**Duplicate check:** inspected and grepped the complete current
`FiniteBlockMemory.lean` source for the exact proposed name; it
had zero occurrences before insertion. GitHub exact-name search
returned no matches. The existing
`finiteVectorBlockEvolution_compose_horizons` concerns the
autonomous recurrence with fixed blocks and does not express the
time-shifted cocycle law for nonautonomous coefficients. The
declaration is inside `namespace CRPCRD.Omnidirectional`, after
the nonautonomous evolution definition it uses.

**UNVERIFIED:** code commit `6072150` is pushed to `main`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 module and full repository
builds are pending. No local build or GitHub Actions were run.

---

## 時間依存有限 block 発展における時間依存線形観測量の保存 — Muse確認 (2026-12-27)

Muse confirmed corrected code commit `be2a886`:
`CRPCRD.FiniteBlockMemory` passed with exit 0 and zero errors,
and the full repository build succeeded. The redundant `abel`
after the first matrix-vector expansion was removed; the theorem
statement and assumptions are unchanged. Status: **VERIFIED**.

---

## 有限 pointer 対角 block 分解からの各射影との可換性 (2026-12-27)

Added
`finitePointerProjector_diagonal_decomposition_implies_commutation`
to `CRPCRD/FinitePointerCommutant.lean`. It proves the converse
structural direction: if an interaction matrix is exactly its sum
of diagonal sector blocks for a pairwise orthogonal idempotent
family, then it commutes with every member of that family. Unlike
the forward reconstruction theorem, this result starts from the
decomposition identity and recovers sector invariance.

**Assumptions:** finite outcome and matrix-coordinate types; arbitrary
complex matrices `P k` and `H`; pairwise ordered-product
orthogonality `P i * P j = 0` for distinct indices; idempotence
`P k * P k = P k`; and the exact decomposition
`H = ∑ k, P k * H * P k`. No separate completeness premise is
needed because the decomposition is assumed directly. No
self-adjointness, positivity, or state normalization is required.

**Duplicate check:** inspected and grepped the complete current
`FinitePointerCommutant.lean` source for the exact proposed
declaration name; it had zero occurrences before insertion.
GitHub exact-name search returned no matches. Semantic searches
found the existing forward commuting-family reconstruction and
cross-sector block-elimination results, but no converse theorem
recovering commutation from the supplied diagonal decomposition.
The declaration is inside `namespace CRPCRD`, after the existing
decomposition and cross-sector results it uses conceptually.

**VERIFIED:** Muse confirmed corrected code commit `f3437a1`:
`CRPCRD.FinitePointerCommutant` passed with exit 0 and zero
errors, and the full repository build succeeded.

---

## 有限 pointer projector の対角 sector 分解からの異 sector block 消失 (2026-12-27)

Added
`finitePointerProjector_block_decomposition_eliminates_cross_sector_blocks`
to `CRPCRD/FinitePointerCommutant.lean`. It proves that an exact
diagonal sector-block reconstruction forces every block between
distinct sectors to vanish. This is the converse structural
consequence to the commutation-based reconstruction theorem: the
decomposition itself is sufficient to establish the selection rule.

**Assumptions:** finite outcome and matrix-coordinate types; arbitrary
complex matrices `P k` and `H`; pairwise ordered-product
orthogonality `P i * P j = 0` for distinct indices; and the exact
decomposition `H = ∑ k, P k * H * P k`. No positivity,
self-adjointness, idempotence, or state normalization is required.

**Duplicate check:** inspected and grepped the complete current
`FinitePointerCommutant.lean` for the exact declaration name and
existing cross-sector/decomposition declarations; the exact name had
zero occurrences. GitHub exact-name search returned no results.
Semantic search found only the existing Lüders-channel block
elimination and the commuting-family reconstruction; neither derives
off-diagonal block vanishing from a supplied diagonal reconstruction.
The theorem is placed inside `namespace CRPCRD`, after the
commuting-family decomposition it complements.

**VERIFIED:** Muse confirmed code commit `39a571b`:
`CRPCRD.FinitePointerCommutant` passed with exit 0 and zero
errors, and the full repository build succeeded.

---

## 完全な有限 pointer projector 族による相互作用行列の sector 分解 (2026-12-27)

Added `finitePointerProjector_complete_commuting_family_block_decomposition`
to `CRPCRD/FinitePointerCommutant.lean`. A complete finite family
of idempotent projectors, each commuting with the interaction matrix,
gives an exact decomposition of that matrix as the sum of its
diagonal sector blocks. This packages simultaneous sector invariance
as a global block-decomposition identity.

**Assumptions:** finite outcome and matrix-coordinate types; complex
matrices `P k` and `H`; completeness `∑ k, P k = 1`; idempotence
`P k * P k = P k` for each outcome; and commutation
`P k * H = H * P k` for each outcome. Pairwise orthogonality,
self-adjointness, positivity, and state normalization are not
required.

**Duplicate check:** inspected and grepped the complete current
`FinitePointerCommutant.lean` for the exact declaration name and
the full-family diagonal-block identity; no match existed.
GitHub exact-name and semantic searches found no equivalent theorem.
The existing cross-sector zero-block result is a two-projector
statement and does not give the complete-family reconstruction of
`H`. The theorem is inside `namespace CRPCRD`, after the
single-projector commutation and cross-sector results it extends.

**UNVERIFIED:** code commit `9f3a756` is pushed to `main`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 module and full repository
builds are pending. No local build or GitHub Actions were run.

---


## 有限自己共役ポインター射影の range 不変性からの可換性 (2026-12-27)

Added `finiteSelfAdjointPointerProjector_rangeInvariant_commutes` to
`CRPCRD/FinitePointerCommutant.lean`. For an orthogonal finite
pointer projector and a Hermitian interaction generator, invariance
of the projector range alone implies that the projector commutes
with the generator. Self-adjointness makes kernel invariance follow
from range invariance by taking adjoints, strengthening the existing
general idempotent criterion that requires both invariance premises.

**Assumptions:** finite coordinate type; complex matrices P and H;
P is self-adjoint and idempotent; H is self-adjoint; and range
invariance (P H P = H P). No spectral-gap or nondegeneracy
assumption is required.

**Duplicate check:** inspected and grepped the complete
`FinitePointerCommutant.lean` source for the exact name and the
range-only implication. The existing general criterion requires
both range and kernel invariance and does not derive the latter from
self-adjointness. GitHub exact-name search returned no match; semantic
search found no equivalent range-only theorem. The declaration is
inside `namespace CRPCRD`, after the general commutant criterion.

**VERIFIED:** Muse confirmed code commit `7f90d36`:
`CRPCRD.FinitePointerCommutant` passed with exit 0 and zero
errors, and the full repository build succeeded.

---

## 有限ポインター射影の可換性による sector 間ブロック消失 (2026-12-27)

Added `finitePointerProjector_commutation_eliminates_cross_sector_blocks`
to `CRPCRD/FinitePointerCommutant.lean`. If the interaction
generator commutes with the projector of the destination sector, and
the two sector projectors have zero ordered product, then the
corresponding cross-sector matrix block vanishes. This is a finite
algebraic selection rule for pointer-sector stability.

**Assumptions:** finite coordinate type; arbitrary complex matrices
`P i`, `P j`, and `H`; the commutation identity
`P j * H = H * P j`; and the ordered orthogonality identity
`P i * P j = 0`. The projectors need not be self-adjoint,
idempotent, or complete. No positivity or normalization is assumed.

**Duplicate check:** inspected the complete current
`FinitePointerCommutant.lean` source and grepped for the exact
declaration name and the cross-sector implication. No match existed.
GitHub exact-name and semantic searches found no equivalent result.
The existing `finiteProjectiveLudersChannel_offDiagonal_block_zero`
concerns the output of a Lüders channel, not the block of an arbitrary
generator commuting with a selected sector projector. The theorem is
inside `namespace CRPCRD`, after the existing pointer commutant
criteria.

**VERIFIED:** Muse confirmed audit commit `435e298`:
`CRPCRD.FinitePointerCommutant` passed with exit 0 and zero
errors, and the full repository build succeeded. This verifies
code commit `7479a63`.

---


## 有限部分トレース Kraus 演算子族の完全性関係 (2026-12-27)

Added `finiteGeneralPartialTraceRight_kraus_completeness` to
`CRPCRD/FiniteGeneralPartialTrace.lean`. It proves the operator
identity `∑ z, K_zᴴ * K_z = 1` for the finite slice Kraus family.
Together with the explicit Kraus-sum representation, this supplies
the normalization condition of the partial-trace Kraus channel and
makes its trace-preserving structure explicit at the operator level.

**Assumptions:** finite retained and discarded coordinate types.
No positivity, Hermiticity, trace normalization, or nonemptiness
assumption on a state or input matrix is required.

**Duplicate check:** inspected the complete current
`FiniteGeneralPartialTrace.lean` and grepped for the proposed
declaration and the Kraus completeness identity; neither was present.
GitHub exact-name and semantic searches returned no equivalent
declaration. The theorem is inside `namespace CRPCRD`, after the
Kraus-operator definition it uses.

**UNVERIFIED:** code commit `95039fa` is pushed to `main`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 module and full repository
builds are pending. No local build or GitHub Actions were run.

---

## 有限部分トレースの明示的な Kraus 和表示 (2026-12-27)

Added `finiteGeneralPartialTraceRight_krausOperator` and
`finiteGeneralPartialTraceRight_kraus_sum` to
`CRPCRD/FiniteGeneralPartialTrace.lean`. The theorem represents
tracing out the finite factor D as a sum of congruence maps
`K_z * M * K_zᴴ`, where each rectangular `K_z` selects one
 discarded-coordinate slice. This gives an explicit Kraus family
for the partial-trace channel, rather than only its positivity
preservation property.

**Assumptions:** finite retained and discarded coordinate types and
an arbitrary complex joint matrix M. No positivity, Hermiticity,
normalization, or nonemptiness assumption is required.

**Duplicate check:** inspected and grepped the complete current
`FiniteGeneralPartialTrace.lean`; the exact proposed declaration
name had zero occurrences. GitHub exact-name search returned no
matches. Semantic search found the general Kraus discussion in the
paper but no explicit finite slice-operator Kraus-sum theorem for
this partial-trace map. The declarations are inside
`namespace CRPCRD`, immediately after the partial-trace definition
on which the formula is based.

**UNVERIFIED:** code commit `ec3dbb0` is pushed to
`main`. Muse's Lean 4.19.0 / Mathlib 4.19.0 module and full
repository builds are pending. No local build or GitHub Actions were
run.

---

## 有限 partial trace の破棄部分系演算子に関する巡回性 (2026-12-27)

Added `finiteGeneralPartialTraceRight_discarded_cyclic` to
`CRPCRD/FiniteGeneralPartialTrace.lean`. It proves that multiplying
an arbitrary joint matrix on the left or right by an operator acting
only on the discarded subsystem gives the same retained partial
trace. Equivalently, the partial trace of the commutator with any
discarded-factor operator vanishes. This extends the previously
formalized unitary-conjugation invariance to arbitrary, not
necessarily unitary or self-adjoint, operators.

**Assumptions:** finite retained and discarded coordinate types;
an arbitrary complex matrix U on the discarded factor; and an
arbitrary joint complex matrix M. No self-adjointness, unitarity,
positivity, or normalization assumption is required.

**Duplicate check:** inspected and grepped the complete current
`FiniteGeneralPartialTrace.lean`; the exact proposed declaration
name had zero occurrences. GitHub exact-name search returned no
matches. Semantic search found the paper's scalar trace-cyclicity
discussion but no matrix-valued identity asserting equality of the
two reduced matrices after left versus right multiplication by an
arbitrary discarded-factor operator. The theorem is inside
`namespace CRPCRD`, immediately after the discarded-factor lift
definition it uses.

**UNVERIFIED:** code commit `5cdab28` is pushed to `main`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 module and full repository
builds are pending. No local build or GitHub Actions were run.

---

## 有限 partial trace の破棄部分系ユニタリ不変性 (2026-12-27)

Added `finiteGeneralPartialTraceRight_discardedUnitary_invariant`
to `CRPCRD/FiniteGeneralPartialTrace.lean`. It proves that
conjugating an arbitrary joint matrix by a unitary acting only on
the discarded tensor factor leaves the retained partial trace
unchanged. Unlike coordinate reindexing, this permits arbitrary
finite unitary mixing of discarded coordinates.

**Assumptions:** finite retained and discarded coordinate types;
an arbitrary complex joint matrix M; and a discarded-factor
matrix U satisfying `Uᴴ * U = 1`. No positivity, Hermiticity,
trace-one, or nonemptiness assumption is imposed.

**Duplicate check:** inspected and grepped the complete current
`FiniteGeneralPartialTrace.lean` before insertion. The exact
declaration name was absent; the module had no theorem for
invariance under arbitrary discarded-factor unitary conjugation.
GitHub exact-name and semantic searches returned no equivalent
declaration. The theorem is inside `namespace CRPCRD` and is
placed after the partial-trace coordinate-reindexing result.

**UNVERIFIED:** code commit `e52fb55` is pushed to `main`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 module and full repository
builds are pending. No local build or GitHub Actions were run.

---

## 有限 partial trace の破棄座標再ラベル不変性 (2026-12-27)

Added `finiteGeneralPartialTraceRight_reindex` to
`CRPCRD/FiniteGeneralPartialTrace.lean`. It proves that applying
a bijective relabeling to both discarded-factor indices of an
arbitrary joint matrix does not change its reduced operator. This
makes the finite partial trace independent of the names chosen for
the discarded coordinate basis.

**Assumptions:** finite retained and discarded coordinate types,
a finite coordinate type E, an equivalence `e : D ≃ E`, and an
arbitrary complex matrix on A × D. No positivity, Hermiticity,
trace-one, or nonemptiness assumption is required.

**Duplicate check:** inspected and grepped the complete current
`FiniteGeneralPartialTrace.lean`; the exact declaration name was
absent. GitHub exact-name and semantic searches for invariance of
finite partial trace under relabeling of the discarded coordinate
returned no equivalent theorem. The declaration is inside
`namespace CRPCRD` and follows the two-factor partial-trace
composition theorem it complements.

**VERIFIED:** Muse confirmed audit commit `251ab78`:
`CRPCRD.FiniteGeneralPartialTrace` passed with exit 0 and zero
errors, and the full repository build succeeded. This verifies
code commit `7c420cb`; the theorem statement and assumptions are
unchanged.

---

## 有限 partial trace の Hilbert–Schmidt 随伴作用素 (2026-12-27)

Added `finiteGeneralPartialTraceRight_hilbertSchmidt_adjoint` to
`CRPCRD/FiniteGeneralPartialTrace.lean`. It identifies the
Hilbert–Schmidt adjoint of tracing out a finite subsystem: the
adjoint operation lifts a retained-system observable to the joint
system by acting as the identity on the discarded factor. This is
the finite matrix duality between reduced-state evolution and
observable pullback.

**Assumptions:** finite retained and discarded coordinate types;
an arbitrary complex observable and arbitrary joint matrix. No
positivity, Hermiticity, trace-one, or nonemptiness assumption is
required.

**Duplicate check:** grepped the complete current
`FiniteGeneralPartialTrace.lean`; the exact declaration name had
zero occurrences before insertion. GitHub exact-name and semantic
searches for the Hilbert–Schmidt adjoint of finite partial trace
returned no equivalent declaration. The theorem is inside
`namespace CRPCRD`, after the partial-trace lift and local
expectation identity on which its proof depends.

**VERIFIED:** Muse confirmed audit commit `0ab1548`:
`CRPCRD.FiniteGeneralPartialTrace` passed with exit 0 and zero
errors, and the full repository build succeeded. This verifies
corrected code commit `0998d85`; the theorem statement and
assumptions are unchanged.

---

## 有限 weighted-graph Schrödinger resolvent の正辺連結成分上の定量的経路下界 (2026-12-27)

Added
`finiteWeightedGraphP123Schrodinger_resolvent_path_lower_bound_on_positive_component`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. It gives an
explicit lower bound at every target in the positive-edge component
of a chosen positive-source vertex:
`(ε / M)^m * (f j / M) ≤ x i` for some finite path length m.
Unlike the existing global path lower-bound theorem, it does not
require the graph to be connected outside the component containing j.

**Assumptions:** finite vertex type `Fin n`; symmetric nonnegative
edge weights and the existing real potential; pointwise
`0 < c + G.potential i`; uniform `0 < ε` lower bound on every
positive edge; `0 < M` and
`c + G.potential i + ∑ j, G.kappa i j ≤ M` at every vertex;
nonnegative source with `0 < f j`; a supplied candidate solution
of the coordinatewise resolvent equation; and a positive-edge path
from each target to j. No global connectedness is assumed.

**Duplicate check:** grepped the complete current
`FiniteGraphSchrodingerPropagation.lean`; the exact proposed name
had zero occurrences. GitHub exact-name search returned no matches.
Semantic search found the existing path lower-bound theorem, but it
requires global positive-edge connectivity and does not state this
component-local result.

**UNVERIFIED:** corrected code commit `4d230e6` is pushed to
`main`. Muse's Lean 4.19.0 / Mathlib 4.19.0 module and full
repository builds are pending. No local build or GitHub Actions were
run.

---

## 有限 weighted-graph Schrödinger resolvent の正辺連結成分上の狭義ソース比較 (2026-12-27)

Added
`finiteWeightedGraphP123Schrodinger_resolvent_strict_monotone_on_positive_component` to
`CRPCRD/FiniteGraphSchrodingerPropagation.lean`. If two sources
are ordered pointwise and strictly ordered at a vertex in the same
positive-edge component as a target, their resolvent solutions are
strictly ordered at that target. Unlike the existing global strict
comparison theorem, this does not require the entire graph to be
connected.

**Assumptions:** finite vertex type `Fin n`; the existing
symmetric, nonnegative edge weights and real on-site potential;
pointwise `0 < c + G.potential i`; pointwise source order
`f i ≤ g i`; candidate fields satisfying the two coordinatewise
resolvent equations; and, for each target in the conclusion, a
positive-edge path to a vertex where `f j < g j`. No global
connectedness or uniform positive lower bound on edge weights is
required. The result is conditional on the supplied solutions.

**Duplicate check:** inspected and grepped the complete current
`FiniteGraphSchrodingerPropagation.lean`; the exact proposed
declaration name had zero occurrences. GitHub exact-name search
returned no matches. Semantic search found only the global
connected strict-comparison result; it does not give this
component-local conclusion.

**VERIFIED:** Muse confirmed audit commit `7c2c2a0`:
`CRPCRD.FiniteGraphSchrodingerPropagation` passed with exit 0
and zero errors, and the full repository build succeeded. This
includes code commit `cc57954`; theorem statement and assumptions
are unchanged.

---

## 有限 Lüders チャネルによる異なる射影 sector 間 coherence の消去 (2026-12-27)

Added `finiteProjectiveLudersChannel_offDiagonal_block_zero` to
`CRPCRD/FiniteGeneralMixedInstrument.lean`. The output of the
nonselective Lüders channel has zero matrix block between any two
distinct projector sectors. This proves explicit off-diagonal
coherence removal even when the projector family is incomplete.

**Assumptions:** finite outcome and coordinate types; every
projector is self-adjoint and idempotent; and distinct projectors
are orthogonal in the ordered-product sense. The input matrix is
arbitrary. Completeness (`∑ k, P k = 1`), positivity, and trace
normalization are not assumed.

**Duplicate check:** grepped the complete current
`FiniteGeneralMixedInstrument.lean` before implementation; the
exact declaration name had zero matches. GitHub exact-name and
semantic searches for off-diagonal block elimination by an
incomplete finite Lüders channel returned no equivalent theorem.
The existing channel idempotence and complete-family fixed-point
characterization do not state this cross-sector block identity
without completeness. The theorem is inside `namespace CRPCRD`,
after the channel definition and its idempotence result.

**UNVERIFIED:** code commit `5776c23` is pushed to `main`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 module build and full
repository build are pending. No local build or GitHub Actions
were run.

---

## 完全な有限射影族による行列の sector-to-sector block 展開 (2026-12-27)

Added `finiteProjectiveLudersChannel_complete_block_expansion` to
`CRPCRD/FiniteGeneralMixedInstrument.lean`. Every matrix is exactly
the finite double sum of all ordered blocks `P k * A * P l`. This
makes explicit the decomposition into diagonal sector terms and
off-diagonal coherence terms that underlies projective dephasing.

**Assumptions:** finite outcome and coordinate types; and a complete
family satisfying `∑ k, P k = 1`. No self-adjointness,
idempotence, pairwise orthogonality, positivity, or normalization
of the input matrix is needed for this algebraic resolution identity.

**Duplicate check:** grepped the complete current
`FiniteGeneralMixedInstrument.lean` before implementation; the
exact declaration name had zero matches. GitHub exact-name search
also returned no matches. Existing Lüders-channel idempotence,
Hilbert–Schmidt projection, and trace-preservation results do not
state this ordered sector-block expansion. The theorem is inside
`namespace CRPCRD`, immediately after the channel definition and
before the related channel identities.

**VERIFIED:** Muse confirmed corrected code commit `4a337af`:
`CRPCRD.FiniteGeneralMixedInstrument` passed with exit 0 and zero
errors, and the full repository build succeeded. The correction
removes redundant sum-congruence steps after `Matrix.mul_sum`;
the theorem statement and assumptions are unchanged.

---

## 有限非交差ペアリングの相手端点を最初の釣り合い点で特徴づける定理 (2026-12-27)

Added
`finiteQubitPerfectPairingNoncrossing_partner_first_balance_point`
to `CRPCRD/FiniteQubitLadderOperators.lean`. For a chosen left
endpoint (i), its partner (j) is characterized as the unique
position (t) in ([i,j]) where the closed interval ([i,t])
contains equally many left and right endpoints. Every earlier
position has a strict excess of left endpoints. This makes the
stack/first-return interpretation of a finite noncrossing matching
explicit.

**Assumptions:** finite perfect pairing on `Fin (2*k)`; the
noncrossing condition; a selected left endpoint; and a candidate
position between that endpoint and its partner. No Catalan-family
enumeration, auxiliary pair-label uniqueness, or continuum claim
is made.

**Duplicate check:** grepped the complete
`FiniteQubitLadderOperators.lean`; the exact declaration name
had zero matches. GitHub exact-name and semantic searches found
no equivalent first-balance-point theorem. The source already
contained interval endpoint balance at the partner and strict
prefix imbalance before it, but did not package them as the
first-return characterization. The new theorem is inside
`namespace CRPCRD` and placed immediately after both dependency
lemmas.

**VERIFIED:** Muse confirmed corrected code commit `e65718c`:
`CRPCRD.FiniteQubitLadderOperators` passed with exit 0 and zero
errors, and the full repository build succeeded. The correction
only reverses the endpoint-balance equality in the proof; the
theorem statement and assumptions are unchanged.

---

## 有限 conditional record ray の rank-one projective distinguishability (2026-12-27)

Added `finiteEnvironmentRecordRayProjector`,
`finiteEnvironmentRecordRayProjector_mulVec`, and
`finiteEnvironmentRecords_rankOneProjector_perfectly_distinguishes`
to `CRPCRD/FinitePointerSpectrumBroadcast.lean`. The rank-one
operator generated by a normalized finite conditional record vector
fixes that vector and annihilates every orthogonal record vector.
This supplies the finite projective-readout step for conditional-ray
distinguishability, beyond merely recording the overlap-zero
condition.

**Assumptions:** finite environment coordinate type; a selected
record vector with `dotProduct (star e) e = 1`; and zero overlap
`dotProduct (star e) f = 0` with the other record. The other
vector need not be normalized for the annihilation conclusion.
No completeness of a family of record projectors, tensor-product
completion, or infinite-dimensional measurement theorem is claimed.

**Duplicate check:** grepped the complete
`FinitePointerSpectrumBroadcast.lean` source for rank-one
record-projector actions and conditional-ray discrimination.
The existing `finiteEnvironmentRecordsOrthogonal` only records
zero overlap, and its associated theorem merely returns that
hypothesis; the mixed-state `finiteSpectrumBroadcastDensity_readout`
assumes support projectors are already supplied. No vector-level
rank-one projector construction/action or theorem fixing one
normalized ray while annihilating an orthogonal ray was present.
GitHub exact-name and semantic searches returned no equivalent
declaration. The new declarations are inside `namespace CRPCRD`
and follow the existing record-overlap definition they use.

**VERIFIED:** Muse confirmed corrected code commit `808775d`:
`CRPCRD.FinitePointerSpectrumBroadcast` passed with exit 0 and
zero errors, and the full repository build succeeded. The proof
correction adds function extensionality in the orthogonal branch;
the theorem statements and assumptions are unchanged.

---

## 有限 controlled pointer interaction の状態ベクトル記録生成公式 (2026-12-27)

Added `finiteControlledPointerMatrix_productState_action` to
`CRPCRD/FinitePointerSpectrumBroadcast.lean`. It proves the exact
state-vector action of the controlled propagator on an arbitrary
product input: each pointer amplitude is preserved and the
environment factor is replaced by the corresponding conditional
record state. This supplies the finite state-vector record-generation
formula identified as a remaining part of Proposition 8.23.

**Assumptions:** finite pointer and environment coordinate types and
the existing finite controlled-evolution data. The input amplitudes
and environment vector are arbitrary; normalization and pairwise
orthogonality of records are not required.

**Duplicate check:** grepped the complete current
`FinitePointerSpectrumBroadcast.lean` before implementation.
There were no occurrences of `mulVec` or any existing
controlled-product-state action formula, and the exact proposed name
had zero matches. GitHub exact-name and semantic searches returned
no equivalent theorem. The declaration is placed inside
`namespace CRPCRD`, immediately after the branch-amplitude
definition on which it depends.

**Proof correction (2026-12-27):** Muse reported an unsolved goal
at line 239 for code commit `f35ca37`. Replaced the broad `simp`
with the verified finite-sum expansion sequence supplied in the
build report. The theorem statement and assumptions are unchanged.
The correction is in code commit `95465a6`.

**VERIFIED:** Muse confirmed audit commit `5d0f615`:
`CRPCRD.FinitePointerSpectrumBroadcast` passed with exit 0 and
zero errors, and the full repository build succeeded. This verifies
the corrected code commit `95465a6`; the theorem statement and
assumptions are unchanged.

---

## 有限 weighted-graph Schrödinger Green 核の正定値二次形式 (2026-12-27)

Added `finiteWeightedGraphP123Schrodinger_greenKernel_quadratic_form_pos`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. For every
nonzero real source, the quadratic form of a supplied finite Green
kernel is strictly positive. This establishes positive definiteness
of the inverse resolvent, rather than only entrywise positivity.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric,
nonnegative weighted graph and real potential; pointwise
`0 < c + G.potential i`; a family of Green columns satisfying the
unit point-source resolvent equations; and a nonzero real source.
No connectedness or uniform positive lower bound on edge weights
is required. The Green-column family is supplied conditionally.

**Duplicate check:** grepped the complete current
`FiniteGraphSchrodingerPropagation.lean` before implementation;
the exact declaration name had zero matches. GitHub exact-name
search returned no matches. Semantic search found Green-column
positivity, reciprocity, and arbitrary-source representation, but
no strict positive-definiteness theorem for the Green quadratic
form. The proof combines the existing finite Green representation
with the strict source-solution pairing theorem, and is placed after
both dependencies inside `namespace CRPCRD`.

**VERIFIED:** Muse confirmed audit commit `b4774d6`:
`CRPCRD.FiniteGraphSchrodingerPropagation` passed with exit 0 and
zero errors, and the full repository build succeeded. This verifies
the code commit `a0ed726` containing this theorem.

---

## 有限 projective Lüders channel の正半定値性保存 (2026-12-27)

Added `finiteProjectiveLudersChannel_posSemidef` to
`CRPCRD/FiniteGeneralMixedInstrument.lean`. The channel maps every
positive-semidefinite input matrix to a positive-semidefinite output:
each summand is a matrix congruence, and finite sums preserve
positive semidefiniteness.

**Assumptions:** finite outcome and coordinate types; an arbitrary
family of complex matrices; and a positive-semidefinite input matrix.
No idempotence, mutual orthogonality, completeness, or trace
normalization is assumed.

**Duplicate check:** grepped the complete current
`FiniteGeneralMixedInstrument.lean`; the exact declaration name
had zero matches. GitHub exact-name search returned no matches.
The existing positivity theorem concerns the general POVM
nonselective map with density-state inputs; this theorem establishes
positivity for the finite projective Lüders channel on arbitrary
positive-semidefinite matrices and arbitrary matrix families.

**VERIFIED:** Muse confirmed audit commit `a64ea90`:
`CRPCRD.FiniteGeneralMixedInstrument` passed with exit 0 and zero
errors, and the full repository build succeeded. This verifies the
code commit `02f15cb` containing this theorem.

---

## 有限 projective Lüders channel のトレース保存則 (2026-12-27)

Added `finiteProjectiveLudersChannel_trace_preserving` to
`CRPCRD/FiniteGeneralMixedInstrument.lean`. It proves that the
nonselective channel associated with a complete finite projective
family preserves the matrix trace, for arbitrary input matrices.

**Assumptions:** finite outcome and coordinate types; each
projector is self-adjoint and idempotent; and the finite projectors
sum to the identity. Pairwise orthogonality is not required as a
separate premise. No positivity, Hermiticity, or trace normalization
of the input matrix is assumed. This is a finite-dimensional matrix
identity only.

**Duplicate check:** grepped the complete current
`FiniteGeneralMixedInstrument.lean`; the proposed declaration name
had zero matches. GitHub exact-name search returned no results.
The existing `finiteProjectiveLudersChannel_hilbertSchmidt_selfAdjoint`
proves self-adjointness for the Hilbert--Schmidt pairing, not trace
preservation. The new theorem is placed after the channel definition
and its related finite projective-channel results, inside
`namespace CRPCRD`.

**VERIFIED:** Muse confirmed audit commit `f41777b`:
`CRPCRD.FiniteGeneralMixedInstrument` passed with exit 0 and zero
errors, and the full repository build succeeded. This verifies the
code commit `7aaa5f2` containing this theorem.

---

## 有限不変確率 support 内の到達可能性の対称性 (2026-12-27)

Added
`finiteStochasticKernel_invariantProbability_positive_support_reachability_symmetric`
to `CRPCRD/FiniteStochasticEvolution.lean`. If a state with
positive invariant mass can reach another state through a finite
path of positive transitions, then that other state can reach the
original state as well. Thus no transient vertex is reachable from
the stationary support.

**Assumptions:** finite state space `Fin n`; a nonnegative
column-stochastic kernel; an invariant finite probability state;
a source with strictly positive invariant mass; and a finite path
of strictly positive transition weights from that source. No
irreducibility, reversibility, aperiodicity, or global positivity
is assumed.

**Duplicate check:** grepped the complete current
`FiniteStochasticEvolution.lean`; the exact proposed declaration
name had zero matches. The existing
`finiteStochasticKernel_invariantProbability_support_closed`
proves one-step forward support closure, while
`finiteStochasticKernel_invariantProbability_positive_edge_return_path`
proves a return path for one specified positive edge. Neither
states symmetry of reachability along an arbitrary finite positive
path. GitHub exact-name search returned no match.

**VERIFIED:** Muse confirmed audit commit `65557dc`:
`CRPCRD.FiniteStochasticEvolution` passed with exit 0 and zero
errors, and the full repository build succeeded. This verifies the
code commit `9c1efb7` containing this theorem.

---

## 有限不変確率に対する非可逆 Dirichlet 形式恒等式 (2026-12-27)

Added `finiteStochasticKernel_invariantProbability_dirichletForm_identity`
to `CRPCRD/FiniteStochasticEvolution.lean`. The stationary mean
squared one-step increment of an arbitrary real observable equals
twice its stationary pairing with the defect of the backward Markov
action. This is the finite Dirichlet-form identity without a
reversibility assumption.

**Assumptions:** finite state space `Fin n`; a nonnegative
column-stochastic kernel; an invariant finite probability state;
and an arbitrary real observable. Detailed balance, reversibility,
irreducibility, and positivity of individual transition weights
are not assumed. Finite and discrete time only.

**Duplicate check:** grepped the complete current
`FiniteStochasticEvolution.lean` before implementation; the exact
declaration name had zero matches. GitHub exact-name search returned
no matches. Semantic search found the existing Dirichlet identity
under detailed balance, but no corresponding identity derived only
from an invariant probability state. The new theorem is placed
inside the existing namespace after its required stochastic
definitions and the invariant-observable balance result.

**VERIFIED:** Muse confirmed audit commit `996842c`:
`CRPCRD.FiniteStochasticEvolution` passed with exit 0 and zero
errors, and the full repository build succeeded. This verifies the
code commit `f05402d` containing this theorem.

---

## 有限 weighted-graph Schrödinger resolvent の source・potential 同時摂動 L² 安定性 (2026-12-27)

Added `finiteWeightedGraphP123Schrodinger_resolvent_joint_l2_stability` to
`CRPCRD/FiniteGraphSchrodingerPropagation.lean`. With unchanged
edge couplings, the squared L² distance between two candidate
solutions is controlled by the squared L² norm of the combined
source and potential residual, with coercivity margin μ².

**Assumptions:** finite vertex type `Fin n`; two symmetric,
nonnegative weighted graphs with identical edge-coupling arrays;
a common real shift c; μ > 0 and
`μ ≤ c + G.potential i` for the reference graph; and candidate
fields satisfying their respective coordinatewise resolvent
equations. No connectedness or positive lower bound on individual
edge weights is required. Candidate solutions are supplied
conditionally; no existence claim is made. Finite and discrete only.

**Duplicate check:** grepped the complete current
`FiniteGraphSchrodingerPropagation.lean` before implementation;
the exact declaration name had zero matches. GitHub exact-name
search returned zero matches. Semantic search found the existing
source-only L² difference bound and same-source two-potential L²
stability theorem, but no joint source/potential L² estimate.

**VERIFIED:** Muse confirmed code commit `65b272f`:
`CRPCRD.FiniteGraphSchrodingerPropagation` passed with exit 0
and zero errors, and the full repository build succeeded. The
theorem statement and assumptions are unchanged.

---

## 有限 weighted-graph Schrödinger resolvent の source・potential 同時摂動 L∞ 安定性 (2026-12-27)

Added `finiteWeightedGraphP123Schrodinger_resolvent_joint_linf_stability` to
`CRPCRD/FiniteGraphSchrodingerPropagation.lean`. With unchanged
edge couplings, it bounds the pointwise solution difference by
the uniform bound on the combined source/potential residual,
divided by the coercivity margin. This is the supremum-norm
counterpart to the existing simultaneous L¹ stability estimate.

**Assumptions:** finite vertex type `Fin n`; two symmetric,
nonnegative weighted graphs with identical edge-coupling arrays;
a common real shift c; μ > 0 and
`μ ≤ c + G.potential i` for the reference graph; two candidate
fields satisfying their respective coordinatewise resolvent
equations; and a uniform residual bound M. No connectedness or
positive lower bound on individual edge weights is required.
Candidate solutions are supplied conditionally; no existence claim
is made. The theorem is finite and discrete only.

**Duplicate check:** grepped the complete current
`FiniteGraphSchrodingerPropagation.lean` before implementation:
the exact declaration name had zero matches. GitHub exact-name
search returned zero matches. Semantic search found the existing
source-only L∞ estimate and joint source/potential L¹ estimate,
but no corresponding joint L∞ estimate.

**VERIFIED:** Muse confirmed code commit `90f5de8`
and this audit entry are pushed to `main`. `CRPCRD.FiniteGraphSchrodingerPropagation` passed with exit 0 and zero errors; the full repository build also succeeded.
The theorem statement and assumptions are unchanged.

---



## 有限直交射影族の Hilbert–Schmidt Pythagoras 恒等式 (2026-12-27)

Added `finiteOrthogonalProjectorFamily_hilbertSchmidt_pythagorean` to
`CRPCRD/FiniteGeneralMixedInstrument.lean`. For a finite family
of mutually orthogonal self-adjoint idempotent matrices, the
Hilbert–Schmidt energy of the sum-projection applied to an arbitrary
matrix is exactly the sum of the branch energies. The proof uses
the finite sum projection's self-adjointness and idempotence, then
expands the trace pairing.

**Assumptions:** finite outcome type `κ` and finite coordinate
type `ι`; `P k` is self-adjoint and idempotent for every outcome;
and `P k * P l = 0` for distinct outcomes. Completeness
`∑ k, P k = 1` is not required. The input matrix is arbitrary:
no positivity, Hermiticity, or trace normalization is assumed.
This is a finite-dimensional matrix theorem only.

**Duplicate check:** grepped the complete current
`FiniteGeneralMixedInstrument.lean` for the exact proposed
declaration name (zero matches before implementation). GitHub
exact-name search returned no matches. Semantic search found the
projective Lüders-channel Pythagorean identity, but no corresponding
identity for the sum of an arbitrary finite mutually orthogonal
projector family acting on a matrix.

**UNVERIFIED:** code commit `bf212eb` and this audit entry are
pushed to `main`. Muse's Lean 4.19.0 / Mathlib 4.19.0 module build
and full repository build are pending. No local build or GitHub
Actions were run.

---

## 有限 weighted-graph Schrödinger resolvent の coercivity 等号条件 (2026-12-27)

Added
`finiteWeightedGraphP123Schrodinger_resolvent_coercive_energy_equality_iff_vanishing_defects`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. Under the
pointwise coercivity bound, equality in the source-pairing lower
bound holds exactly when every diagonal-coercivity contribution and
every weighted edge-difference contribution vanishes. This gives
the equality case, not merely another estimate.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric,
nonnegative weighted graph; real shift c and μ; pointwise
`μ ≤ c + G.potential i`; and real fields x,f satisfying the
coordinatewise resolvent equation. No connectedness or positive
lower bound on edge weights is required.

**Duplicate check:** grepped the complete current
`FiniteGraphSchrodingerPropagation.lean` source for the exact
declaration name; no match existed. GitHub exact-name search returned
no result, and semantic search found no equality characterization
splitting the diagonal defect from edge Dirichlet contributions.
The proof is placed after the existing exact coercivity-defect
identity on which it depends.

**VERIFIED:** Muse confirmed commit `7c66ce2`: `CRPCRD.FiniteGraphSchrodingerPropagation` passed with exit 0 and zero errors, and the full repository build succeeded. The theorem statement and assumptions are unchanged.
Muse's Lean 4.19.0 / Mathlib 4.19.0 module build and full repository
build are pending. No local build or GitHub Actions were run.

---

## 有限 weighted-graph Schrödinger resolvent の coercivity defect 完全分解 (2026-12-27)

Added
`finiteWeightedGraphP123Schrodinger_resolvent_coercivity_defect_identity`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. It gives the
exact equality
`⟨f,x⟩ - μ‖x‖² = Σᵢ(c+Vᵢ-μ)xᵢ² + ½Σᵢⱼκᵢⱼ(xᵢ-xⱼ)²`.
This identifies both nonnegative sources of slack in the quantitative
coercivity inequality: pointwise diagonal excess and graph
Dirichlet energy. It is stronger than the lower bound alone because
it gives the exact defect decomposition, including cases where μ
or the shifted diagonal is not positive.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric,
nonnegative weighted graph; arbitrary real shift c and μ; and real
fields x,f satisfying the coordinatewise resolvent equation. No
positivity assumption on μ or the shifted diagonal, no connectedness,
and no positive lower bound on edge weights are required. The result
is conditional on the supplied solution.

**Duplicate check:** grepped the complete current
`FiniteGraphSchrodingerPropagation.lean` source for the exact
declaration name; no match existed. GitHub exact-name search returned
no results. The existing energy identity decomposes the pairing into
the full shifted potential energy and graph Dirichlet energy, while
the existing coercive lower bound gives only an inequality; neither
states the exact μ-shifted defect decomposition.

**VERIFIED:** Muse confirmed commit `dab3f7d`:
`CRPCRD.FiniteGraphSchrodingerPropagation` passed with exit 0 and
zero errors, and the full repository build succeeded. The theorem
is included in that tested revision; its statement and assumptions
are unchanged.

---

## 有限 weighted-graph Schrödinger resolvent の定量的エネルギー coercivity (2026-12-27)

Added
`finiteWeightedGraphP123Schrodinger_resolvent_coercive_energy_lower_bound`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. It proves
`μ * Σᵢ xᵢ² ≤ Σᵢ fᵢ xᵢ`: the source-solution pairing controls the
squared Euclidean norm with the pointwise coercivity margin μ.
Unlike strict positivity alone, this gives a quantitative lower
bound and retains the nonnegative graph Dirichlet contribution
through the exact resolvent energy identity.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric,
nonnegative weighted graph; real shift c and μ with μ > 0;
`μ ≤ c + G.potential i` at every vertex; and real fields x,f
satisfying the coordinatewise resolvent equation. No connectedness,
source sign, or positive lower bound on individual edge weights is
required. The theorem is conditional on the supplied solution.

**Duplicate check:** grepped the complete current
`FiniteGraphSchrodingerPropagation.lean` source for the exact
declaration name; no match existed. GitHub exact-name search returned
no results. Semantic searches for finite graph resolvent energy
coercivity and a μ-weighted squared-norm lower bound found the exact
energy identity and related pointwise estimates, but no theorem
stating this source-pairing coercivity inequality. The proof is
placed after its dependency
`finiteWeightedGraphP123Schrodinger_resolvent_energy_identity`.

**VERIFIED:** Muse confirmed commit `3ebafef`:
`CRPCRD.FiniteGraphSchrodingerPropagation` passed with exit 0 and
zero errors, and the full repository build succeeded. The theorem
is included in that tested revision; its statement and assumptions
are unchanged.

---

## 有限 weighted-graph Schrödinger resolvent の非零ソースに対する狭義正値性 (2026-12-27)

Added
`finiteWeightedGraphP123Schrodinger_resolvent_strict_positive_pairing_of_nonzero_source`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. For every
nonzero source f and any candidate resolvent solution x, the pairing
`Σᵢ fᵢ xᵢ` is strictly positive. The energy identity decomposes
this pairing into the strictly positive shifted on-site quadratic
term and the nonnegative weighted edge-difference energy. This
establishes strict positive-definiteness of the finite resolvent
inverse in its source pairing.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric,
nonnegative weighted graph; pointwise `0 < c + G.potential i`;
a nonzero real source f; and a candidate field x satisfying the
coordinatewise resolvent equation. No connectedness or positive
lower bound on individual edge weights is required. No existence
claim beyond the supplied candidate solution is made.

**Duplicate check:** inspected the complete current
`FiniteGraphSchrodingerPropagation.lean` declaration list and
grepped the exact proposed name; no declaration existed. GitHub
exact-name search returned no matches. Semantic search for finite
weighted-graph Schrödinger resolvent strict positivity / positive
definiteness found the energy identity and nonnegative Laplacian
energy, but no strict positive source-solution pairing theorem.

**VERIFIED:** Muse confirmed audit commit `815ab96`:
`CRPCRD.FiniteGraphSchrodingerPropagation` passed with exit 0 and
zero errors, and the full repository build succeeded. The corrected
code commit `97fbbda` and this theorem are included in the tested
revision; the theorem statement and assumptions are unchanged.

---

## 有限 weighted-graph Schrödinger resolvent の source に関する L¹ 安定性 (2026-12-27)

Added
`finiteWeightedGraphP123Schrodinger_resolvent_source_l1_stability`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. For two
candidate solutions at the same finite weighted-graph Schrödinger
operator, the L¹ distance between the solutions, multiplied by the
coercivity constant μ, is bounded by the L¹ distance between their
sources. The proof constructs the unique auxiliary solution for the
absolute source difference and applies the established L¹ resolvent
estimate to the difference equation.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric,
nonnegative weighted graph and real potential; `0 < μ`; pointwise
`μ ≤ c + G.potential i`; and two candidate fields satisfying the
displayed equations for sources f and g. No connectedness or positive
lower bound on individual edge weights is required. This is a finite
dimensional resolvent estimate.

**Duplicate check:** inspected the complete current
`FiniteGraphSchrodingerPropagation.lean` declaration list and grepped
the exact proposed name; no match was found. Semantic search for
finite Schrödinger resolvent L¹ source perturbation/stability found
the existing absolute-source L¹ bound and L∞ source stability, but no
L¹ estimate for the difference of two arbitrary source solutions.
The result is an operator stability estimate, not a restatement of
the existing absolute-source estimate.

**VERIFIED:** Muse confirmed audit commit `f74c875`:
`CRPCRD.FiniteGraphSchrodingerPropagation` passed with exit 0 and zero
errors, and the full repository build succeeded. The unchanged theorem
block was moved after its `finiteWeightedGraphP123Schrodinger_resolvent_existsUnique`
dependency in code commit `4ce6772`; its statement and assumptions are unchanged.

---

## 有限定常確率系の任意 cut における流量保存則 (2026-12-27)

Added
`finiteStochasticKernel_invariantProbability_cut_flow_balance`
to `CRPCRD/FiniteStochasticEvolution.lean`. For every subset S
of a finite state space, the total stationary probability flow
from S to its complement equals the total flow from the complement
into S. This is a boundary-flux conservation identity; transitions
internal to S cancel.

**Assumptions:** finite state space `Fin n`; a nonnegative
column-stochastic kernel; an invariant finite probability state;
and an arbitrary subset S. No reversibility, irreducibility,
connectedness, or strictly positive transition entries are required.
The result is finite and discrete-time only.

**Duplicate check:** inspected the complete current
`FiniteStochasticEvolution.lean` declaration list and searched
the exact proposed name and semantic variants for stationary cut,
boundary, incoming, and outgoing flow identities. No equivalent
declaration was found. The existing subset-mass balance theorem
gives total incoming mass into S from all sources, but does not
separate cross-boundary inflow and outflow or assert their equality.

**Muse correction (2026-12-27):** Muse reported proof errors at
lines 2558 and 2575. Replaced the second `hout` calc step with
the explicit reverse sum-distribution rewrite and pointwise
`Finset.sum_congr` proof, then removed the trailing `dsimp [T]`.
The theorem statement and assumptions are unchanged.
Correction code commit: `ebe4ec5`.

**VERIFIED:** Muse confirmed audit commit `0791e97`:
`CRPCRD.FiniteStochasticEvolution` passed with exit 0 and zero
errors, and the full repository build succeeded. The corrected
code commit `ebe4ec5` and this theorem are included in the tested
revision; the theorem statement and assumptions are unchanged.

---

## 有限不変確率状態の support における正遷移 predecessor の存在 (2026-12-27)

Added
`finiteStochasticKernel_invariantProbability_positive_has_positive_predecessor`
to `CRPCRD/FiniteStochasticEvolution.lean`. It proves that every
coordinate carrying strictly positive stationary mass receives
positive transition mass from at least one coordinate that itself
has strictly positive stationary mass. Thus the directed graph
induced by the positive support has no vertex with zero in-degree.

**Assumptions:** finite state space `Fin n`; a nonnegative
column-stochastic kernel; an invariant probability state; and one
target coordinate with positive mass. No irreducibility,
reversibility, aperiodicity, or global positivity assumption is
needed. The conclusion concerns only the finite positive support.

**Duplicate check:** inspected all declarations in the complete
current `FiniteStochasticEvolution.lean` source and checked exact
and related declaration names for invariant-support predecessors
and incoming-support existence. Existing results give propagation
along a specified positive path and a quantitative lower bound for
each specified edge, but do not assert existence of a positive
predecessor for every positive-mass target.

**VERIFIED:** Muse confirmed audit commit `66acd84`:
`CRPCRD.FiniteStochasticEvolution` passed with exit 0 and zero
errors, and the full repository build succeeded. The theorem in
code commit `b67cd72` is included in the tested revision.

---

## 有限 weighted-graph Schrödinger resolvent のシフト恒等式 (2026-12-27)

Added
`finiteWeightedGraphP123Schrodinger_resolvent_shift_identity`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. For two
solutions with the same source but different scalar shifts, the
difference is exactly the shift difference multiplied by the
solution of the reference-shift resolvent with source equal to the
second solution. This is the exact finite resolvent identity, not
only a monotonicity or norm-stability estimate.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric,
nonnegative weighted graph and fixed real potential; pointwise
`0 < c + G.potential i` for the reference shift c; and candidate
fields x, y, z satisfying the three coordinatewise equations at
shifts c, d, and c, respectively. No connectedness or positive
lower bound on edge weights is needed. The d-shift solution is
supplied conditionally; existence and uniqueness of the reference
c-resolvent follow from the existing theorem.

**Duplicate check:** inspected the complete current
`FiniteGraphSchrodingerPropagation.lean` declaration list and
searched the exact proposed name; no match was found. Semantic
inspection found existing shift monotonicity, shift stability bounds,
and two-shift pairing identities, but no exact solution-level
resolvent identity expressing the difference as
`(d - c) R_c y`.

**VERIFIED:** Muse confirmed audit commit `545bcd6`:
`CRPCRD.FiniteGraphSchrodingerPropagation` passed with exit 0
and zero errors, and the full repository build succeeded. The
included code commit `bcb190b` and theorem statement are unchanged.

---

## 有限 block evolution の二時間区間合成則 (2026-12-27)

Added
`finiteVectorBlockEvolution_compose_horizons` to
`CRPCRD/FiniteBlockMemory.lean`. It states that evolving the
autonomous finite resolved–unresolved block system for N + L steps
is exactly the same as evolving for N steps and restarting the same
update from the intermediate state for L further steps. This is a
trajectory-level composition law, distinct from the already stated
split-horizon formula for the accumulated resolved-memory term.

**Assumptions:** finite coordinate dimensions r and s; arbitrary real
square blocks A and D; arbitrary rectangular coupling blocks B and C;
and an arbitrary initial pair of vectors. No symmetry, positivity,
contraction, or invertibility assumptions are imposed. The result is
finite and discrete-time only.

**Duplicate check:** inspected the complete current
`FiniteBlockMemory.lean` and grepped all declarations for block
evolution, trajectory composition, semigroup, and split-horizon
identities. Exact-name search for
`finiteVectorBlockEvolution_compose_horizons` returned no matches.
Semantic searches found the memory-only split-horizon theorem and
variation-of-constants formula, but no composition law for the full
block trajectory restarted from its intermediate state.

**VERIFIED:** Muse confirmed audit commit `4c0ffd8`:
`CRPCRD.FiniteBlockMemory` passed with exit 0 and zero errors,
and the full repository build succeeded. The included code commit
`41c651d` and theorem statement are unchanged.

---

## 有限 projective Lüders channel の Hilbert–Schmidt 最良近似恒等式 (2026-12-27)

Added
`finiteProjectiveLudersChannel_hilbertSchmidt_best_approximation`
to `CRPCRD/FiniteGeneralMixedInstrument.lean`. For any matrix C
fixed by the projective Lüders channel, the squared Hilbert–Schmidt
distance from A to C splits exactly into the squared distance from
the dephased matrix Φ(A) to C and the squared coherence residual.
Thus Φ(A) is the unique Hilbert–Schmidt best approximation to A
within the fixed-point subspace.

**Assumptions:** finite outcome and coordinate types; each outcome
projector is self-adjoint and idempotent; distinct projectors have
zero ordered product; and C is fixed by the channel. Completeness is
not required. A and C are otherwise arbitrary complex matrices.
This is a finite-dimensional matrix identity only.

**Duplicate check:** inspected the complete current
`FiniteGeneralMixedInstrument.lean` source and grepped all
declarations related to the finite projective Lüders channel,
Hilbert–Schmidt pairings, residual orthogonality, and Pythagorean
decomposition. Exact-name search returned no match; semantic searches
for a best-approximation / distance decomposition to an arbitrary
fixed point also returned no equivalent declaration. The existing
`finiteProjectiveLudersChannel_hilbertSchmidt_pythagorean`
covers only the special case C = 0 and does not state the
fixed-point best-approximation identity.

**VERIFIED:** Muse confirmed audit commit `1dd6592`:
`CRPCRD.FiniteGeneralMixedInstrument` passed with exit 0 and zero
errors, and the full repository build succeeded. The theorem is
included in that tested revision; its statement and assumptions
are unchanged.

---

## 有限 projective Lüders channel の Hilbert–Schmidt Pythagoras 恒等式 (2026-12-27)

Added
`finiteProjectiveLudersChannel_hilbertSchmidt_pythagorean`
to `CRPCRD/FiniteGeneralMixedInstrument.lean`. It decomposes
the Hilbert–Schmidt square of an arbitrary matrix into the sum of
the square of its Lüders-dephased part and the square of the
coherence residual. The cross terms vanish by the already stated
residual-orthogonality theorem. This is an exact finite-dimensional
Pythagorean identity, not merely idempotence or fixed-point
characterization.

**Assumptions:** finite outcome and coordinate types; each outcome
operator is self-adjoint and idempotent; and distinct outcome
projectors have zero ordered product. Completeness is not required.
The input matrix is arbitrary: no positivity, Hermiticity, or trace
normalization is assumed. No infinite-dimensional extension is
claimed.

**Duplicate check:** inspected the complete current
`FiniteGeneralMixedInstrument.lean` source and grepped its
declarations for Lüders-channel Hilbert–Schmidt norm or Pythagorean
identities. Exact-name search for
`finiteProjectiveLudersChannel_hilbertSchmidt_pythagorean`
and semantic searches for a trace-square decomposition returned
no equivalent declaration. The existing
`finiteProjectiveLudersChannel_hilbertSchmidt_residual_orthogonal`
proves only vanishing of the cross pairing; it does not state the
resulting norm-square decomposition.

**VERIFIED:** Muse confirmed corrected code commit `c1c901b`:
`CRPCRD.FiniteGeneralMixedInstrument` passed with exit 0 and zero
errors, and the full repository build succeeded. The theorem
statement and assumptions are unchanged.

---

## 有限不変確率状態の遷移辺に沿った質量下界 (2026-12-27)

Added
`finiteStochasticKernel_invariantProbability_edge_mass_lower_bound`
to `CRPCRD/FiniteStochasticEvolution.lean`. For any source a and
target b, the invariant mass at b is bounded below by the transition
weight from a to b multiplied by the invariant mass at a. This is a
quantitative one-edge estimate, not merely a positivity statement.

**Assumptions:** a finite nonnegative column-stochastic kernel on
Fin n; an invariant probability state; and arbitrary coordinates
a and b. No reversibility, irreducibility, connectedness, or strict
positivity of either coordinate is assumed. This is finite and
discrete-time only.

**Duplicate check:** inspected the full current
`FiniteStochasticEvolution.lean`, searched the exact proposed
declaration name (no match), and searched semantic variants for
a coordinatewise lower bound on invariant mass from an incoming
transition edge. Existing results establish positivity propagation
along positive paths, but do not state this quantitative weighted
one-edge inequality.

**VERIFIED:** Muse confirmed audit commit `c8d21cf`:
`CRPCRD.FiniteStochasticEvolution` passed with exit 0 and zero
errors, and the full repository build succeeded. The theorem
statement and assumptions are unchanged.

---

## 有限不変確率状態の到達可能 support 閉性 (2026-12-27)

Added
`finiteStochasticKernel_invariantProbability_positive_of_reachable`
to `CRPCRD/FiniteStochasticEvolution.lean`. It proves that strict
positivity at one coordinate of an invariant probability propagates
to every vertex reachable along positive directed transition edges.
This isolates the support-propagation principle without assuming
global strong connectivity.

**Assumptions:** a finite nonnegative column-stochastic kernel on
Fin n; an invariant probability state; a seed coordinate with
strictly positive mass; and a finite directed path, where
a → b means K.weight b a > 0. No reversibility, irreducibility,
aperiodicity, or positivity outside the reachable set is assumed.
This is finite and discrete-time only.

**Duplicate check:** inspected the full current
`FiniteStochasticEvolution.lean`, searched the exact proposed
declaration name (no match), and searched semantic variants for
positivity propagation along directed positive-transition paths.
The existing
`finiteStochasticKernel_invariantProbability_positive_of_stronglyConnected`
proves global positivity only under strong connectivity; its internal
one-step argument is not exposed as this reachable-set theorem.
No equivalent standalone path-propagation declaration was found.

**VERIFIED:** Muse confirmed audit commit `c8d21cf`:
`CRPCRD.FiniteStochasticEvolution` passed with exit 0 and zero
errors, and the full repository build succeeded. The theorem
statement and assumptions are unchanged.

---

## 有限確率発展の Cesàro 平均に対する厳密な境界項恒等式 (2026-12-27)

Added
`finiteStochasticEvolutionIterate_cesaro_boundary_identity` to
`CRPCRD/FiniteStochasticEvolution.lean`. For the Cesàro average of
the first m iterates of a finite column-stochastic kernel, applying
the kernel and subtracting the average gives exactly
`(iterate(m) - initial) / m`, coordinatewise. This is the exact
finite-horizon endpoint identity underlying approximate stationarity;
it does not assume convergence of the Cesàro averages.

**Assumptions:** finite state space; a nonnegative column-stochastic
kernel; an arbitrary finite probability initial state; and a positive
integer horizon m. No irreducibility, reversibility, aperiodicity,
or invariant probability state is assumed. The result is finite and
discrete-time only.

**Duplicate check:** inspected the full
`FiniteStochasticEvolution.lean` source and searched the exact
proposed declaration name plus semantic variants for a coordinatewise
exact Cesàro boundary identity. The existing
`finiteStochasticEvolutionIterate_cesaro_l1_drift` proves only the
L¹ bound `2/m` by telescoping; no theorem states the exact
one-step kernel defect as the endpoint difference divided by m.

**VERIFIED:** Muse confirmed code commit `994b973`:
`CRPCRD.FiniteStochasticEvolution` passed with exit 0 and zero
errors, and the full repository build succeeded. The four proof
corrections are included; the theorem statement and assumptions
are unchanged.

---

## 有限対角 Schrödinger 発展の生成子方程式 (2026-12-27)

Added
`finiteDiagonalSchrodingerEvolution` and
`finiteDiagonalSchrodingerEvolution_hasDerivAt` to
`CRPCRD/FiniteSpectralSectors.lean`. The evolution is defined
coordinatewise by the complex exponential of a real diagonal
spectral generator, and each coordinate is proved to satisfy its
exact infinitesimal generator equation.

**Assumptions:** a finite coordinate type; arbitrary real spectral
values; arbitrary complex initial amplitudes; and the explicitly
diagonal self-adjoint generator. No positivity, spectral gap,
nonzero eigenvalue, or state normalization is assumed. The time
parameter is complex for the holomorphic derivative statement;
the physical real-time orbit is its restriction to real parameters.
This is a finite-dimensional diagonal specialization of the
generator-to-Schrödinger-evolution direction in Theorem 8.6, not an
unbounded-operator or infinite-dimensional result.

**Duplicate check:** grep searched the exact declaration name and
semantic variants for a finite diagonal Schrödinger evolution
satisfying a coordinatewise derivative/generator equation. No
equivalent declaration was found. Existing finite results include
unitarity of general Hermitian matrix propagators and a coordinatewise
generator equation for real diagonal heat evolution, but not this
complex Schrödinger coordinate evolution.

**VERIFIED:** Muse confirmed audit commit `d7fa6fd`:
`CRPCRD.FiniteSpectralSectors` passed with exit 0 and zero
errors, and the full repository build succeeded. The corrected
code commit `a76a925` is included; theorem statement and assumptions
are unchanged.

---

## 時間依存・非一様 minorization による有限確率発展の積型 L¹ 混合 (2026-12-27)

Added
`finiteStochasticEvolutionNonautonomousIterate_l1_pairwise_geometric_contraction_of_time_dependent_common_minorization`
to `CRPCRD/FiniteStochasticEvolution.lean`. For a sequence of
finite stochastic kernels whose columns at each time dominate a
shared, potentially nonuniform vector νₘ, the L¹ distance between
any two initial probability states is bounded by the product
`∏ₘ (1 - ∑ᵢ νₘᵢ)` over the finite time horizon. This extends the
existing time-dependent scalar Doeblin bound to time-varying
nonuniform minorizing measures.

**Assumptions:** fixed finite state space; each Kₘ is a
nonnegative column-stochastic kernel; for every m, νₘᵢ ≥ 0 and
νₘᵢ ≤ Kₘᵢⱼ for all i,j, with 0 < ∑ᵢ νₘᵢ ≤ 1; two arbitrary finite
probability initial states; and a finite horizon. No invariant
state, irreducibility, reversibility, or time-independent
minorization is assumed.

**Duplicate check:** grep/search checked the exact proposed
declaration and semantic variants for nonautonomous pairwise
L¹ / total-variation contraction under time-dependent nonuniform
minorization. No equivalent result was found. The existing
`finiteStochasticEvolutionNonautonomousIterate_l1_time_dependent_geometric_contraction`
allows εₘ to vary with time but requires the same scalar lower
bound at every matrix entry at that step; the new result permits
a nonuniform vector νₘ.

**VERIFIED:** Muse confirmed audit commit `1260ebe`:
`CRPCRD.FiniteStochasticEvolution` passed with exit 0 and zero
errors, and the full repository build succeeded. The theorem
statement and assumptions are unchanged.

---

## 共通 minorization による有限確率発展の pairwise 幾何的 L¹ 混合 (2026-12-27)

Added
`finiteStochasticEvolutionIterate_l1_pairwise_geometric_contraction_of_common_minorization`
to `CRPCRD/FiniteStochasticEvolution.lean`. Under a common,
possibly nonuniform minorizing subprobability vector ν, the L¹
distance between any two probability states after m repeated
applications of one finite stochastic kernel is bounded by
`(1 - ∑ i, ν i)^m` times their initial L¹ distance. This yields
a quantitative finite-horizon mixing estimate without selecting
an invariant state.

**Assumptions:** finite state space; nonnegative column-stochastic
kernel; νᵢ ≥ 0 and νᵢ ≤ Kᵢⱼ for every i,j; 0 < ∑ᵢ νᵢ ≤ 1;
two arbitrary finite probability states; and m : ℕ. No invariant
state, irreducibility, reversibility, or uniform entrywise lower
bound is assumed.

**Duplicate check:** grep/search of the exact declaration name and
semantic variants for pairwise geometric L¹ / total-variation
mixing under common nonuniform Doeblin minorization found no
equivalent result. The existing
`finiteStochasticEvolutionIterate_l1_pairwise_geometric_contraction`
requires a scalar lower bound ε at every matrix entry; the new
theorem permits a nonuniform vector ν. The existing
`finiteStochasticEvolutionNonautonomousIterate_l1_exponential_contraction`
also uses time-dependent scalar entrywise lower bounds, not a
common nonuniform minorizing vector.

**VERIFIED:** Muse confirmed audit commit `ddd53e5`:
`CRPCRD.FiniteStochasticEvolution` passed with exit 0 and zero
errors, and the full repository build succeeded. The theorem
statement and assumptions are unchanged.

---

## 有限確率核の共通 minorization による L¹ 厳密縮小 (2026-12-27)

Added
`finiteStochasticKernel_l1_zeroMass_strict_contraction_of_common_minorization`
to `CRPCRD/FiniteStochasticEvolution.lean`. If every column of a
finite column-stochastic kernel dominates a common nonnegative
subprobability vector ν with positive total mass, then the kernel
contracts every zero-mass signed vector in L¹ by
`1 - ∑ i, ν i`. This extends the constant entrywise lower-bound
case to nonuniform common minorizing measures.

**Assumptions:** finite state space; nonnegative column-stochastic
kernel; νᵢ ≥ 0 and νᵢ ≤ Kᵢⱼ for every row/column pair;
0 < ∑ᵢ νᵢ ≤ 1; and zero total mass of the signed input. No
irreducibility, reversibility, or strictly positive individual
transition entries are assumed.

**Duplicate check:** searched the exact declaration name and
semantic variants for common-measure / Doeblin minorization
contraction of finite column-stochastic kernels on zero-mass signed
vectors. No equivalent result was found. The existing
`finiteStochasticKernel_l1_zeroMass_strict_contraction` assumes
the same scalar ε lower bound at every matrix entry; this result
allows a nonuniform vector ν and recovers that estimate as a
special case when ν is constant.

**VERIFIED:** Muse confirmed audit commit `439bc34`:
`CRPCRD.FiniteStochasticEvolution` passed with exit 0 and zero
errors, and the full repository build succeeded. The theorem
statement and assumptions are unchanged.

---


## 有限グラフ Schrödinger resolvent の連結条件下での厳密な総量欠損 (2026-12-27)

Added
`finiteWeightedGraphP123Schrodinger_resolvent_strict_mass_defect_of_connected`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. For a
nonnegative, nonzero source on a positive-edge connected finite
graph, if the diagonal coefficient is bounded below by μ everywhere
and strictly exceeds μ at one vertex, then
`μ * (∑ i, x i) < ∑ i, f i`. The proof combines strict positivity
of the solution at every vertex with the exact total-mass balance;
the strict diagonal excess therefore creates a strictly positive
summed defect.

**Assumptions:** finite vertex type; symmetric nonnegative edge
weights; μ > 0; μ ≤ c + G.potential i at every vertex and strict
inequality at some vertex; nonnegative source with at least one
strictly positive coordinate; positive-edge connectivity; and a
candidate solution satisfying the coordinatewise resolvent equation.
No uniform positive lower bound on edge weights is required. The
result is conditional on the displayed solution.

**Duplicate check:** searched the exact proposed declaration name
and semantic variants for a strict total-mass deficit in the finite
Schrödinger resolvent under connected support and a nonzero
nonnegative source. No equivalent theorem was found. Existing
`finiteWeightedGraphP123Schrodinger_resolvent_total_mass` is an
exact balance identity, while
`finiteWeightedGraphP123Schrodinger_resolvent_pos_of_connected`
provides strict positivity; neither states the strict quantitative
mass deficit under a diagonal lower bound with one strict site.

**VERIFIED:** Muse confirmed audit commit `abd17df`:
`CRPCRD.FiniteGraphSchrodingerPropagation` passed with exit 0 and
zero errors, and the full repository build succeeded. The theorem
statement and assumptions are unchanged.

---

## 有限 weighted-graph Schrödinger resolvent のソース摂動 L∞ 安定性 (2026-12-27)

Added
`finiteWeightedGraphP123Schrodinger_resolvent_source_linf_stability`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. For two
candidate solutions of the same finite Schrödinger operator, a
uniform pointwise source difference bound `|f i - g i| ≤ M`
implies the sharp coordinatewise estimate
`|x i - y i| ≤ M / μ`.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric,
nonnegative weighted graph and fixed real on-site potential;
`μ > 0` and `μ ≤ c + G.potential i` at every vertex; two candidate
solutions satisfying the coordinatewise resolvent equations for
sources `f` and `g`; and the uniform source-difference bound.
No connectedness or positive lower bound on edge weights is needed.
The theorem is conditional on the candidate solutions and does not
assert existence or invertibility.

**Duplicate check:** inspected the current full
`FiniteGraphSchrodingerPropagation.lean` source and searched the
exact proposed declaration name plus semantic variants for a
same-operator, two-source pointwise L-infinity resolvent stability
estimate. No equivalent theorem was found. Existing
`finiteWeightedGraphP123Schrodinger_resolvent_order_monotone`
proves only order preservation, while
`finiteWeightedGraphP123Schrodinger_resolvent_abs_bound`
bounds one solution from one source. The existing two-potential
L-infinity theorem varies the operator potential, not the source.

**VERIFIED:** Muse confirmed audit commit `554f60b`:
`CRPCRD.FiniteGraphSchrodingerPropagation` passed with exit 0 and
zero errors, and the full repository build succeeded. The theorem
statement and assumptions are unchanged.

---

## 有限グラフ Schrödinger resolvent のポテンシャル摂動に対する L∞ 安定性 (2026-12-27)

Added
`finiteWeightedGraphP123Schrodinger_resolvent_two_potential_linf_stability`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. If the two
resolvent problems have the same source, shift, and edge couplings,
and the potential difference is uniformly bounded by δ while the
second solution is uniformly bounded by B, then the solution
difference is pointwise bounded by δB/μ. This is a quantitative
sup-norm perturbation estimate, complementing the preceding L²
estimate.

**Assumptions:** finite vertex type; identical edge-coupling
coefficients; the first graph's symmetric nonnegative weights;
μ > 0 and μ ≤ c + G.potential i at every vertex; δ,B ≥ 0;
the uniform bounds |W.potential i - G.potential i| ≤ δ and
|y i| ≤ B; and both coordinatewise resolvent equations with common
source and shift. No connectedness, positive lower edge-weight
bound, or positivity condition on the second potential is required.
The theorem is conditional on the displayed solutions.

**Duplicate check:** inspected the full current
`FiniteGraphSchrodingerPropagation.lean`, searched the exact
proposed name (no match), and searched semantic variants for
finite weighted-graph Schrödinger resolvent L∞ potential
perturbation estimates. The existing pointwise absolute bound is
for one solution with a bounded source; the prior two-potential
result is an L² estimate. No theorem combines the two-potential
perturbation with uniform potential/solution bounds to give this
pointwise sup-norm estimate.

**VERIFIED:** Muse confirmed code commit `7aaa057`:
`CRPCRD.FiniteGraphSchrodingerPropagation` passed with exit 0
and zero errors, and the full repository build succeeded. The
proof correction changed the final `mul_le_mul` argument from
`hB` to `hδ`; the theorem statement and assumptions are unchanged.

---

## 有限グラフ Schrödinger resolvent のポテンシャル摂動に対する L² 安定性 (2026-12-27)

Added
`finiteWeightedGraphP123Schrodinger_resolvent_two_potential_l2_stability`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. For two
solutions with the same source, shift, and edge couplings but
different on-site potentials, the squared L² difference of the
solutions is bounded by the squared L² norm of the potential
difference multiplied pointwise by the second solution. This is a
quantitative finite-dimensional resolvent perturbation estimate.

**Assumptions:** finite vertex type; identical edge-coupling
coefficients; the first graph's existing symmetric nonnegative
weights; a coercivity margin `μ > 0` with
`μ ≤ c + G.potential i` at every vertex; and both coordinatewise
resolvent equations with the same source and shift. No connectedness,
uniform edge-weight lower bound, or positivity condition on the
second potential is required. The estimate is conditional on the
displayed solutions and does not assert their existence.

**Duplicate check:** inspected
`FiniteGraphSchrodingerPropagation.lean` and searched the exact
proposed declaration name and semantic variants for a two-potential
resolvent L² perturbation estimate. Existing results cover source
perturbations at a fixed potential, shift perturbations, and the
two-potential cross-pairing identity, but none gives this norm bound
for a common source and changing potential.

**VERIFIED:** Muse confirmed audit commit `f7440d9`:
`CRPCRD.FiniteGraphSchrodingerPropagation` passed with exit 0
and zero errors, and the full repository build succeeded. The
theorem statement and assumptions are unchanged.

---

## 有限グラフ Schrödinger resolvent の異なるポテンシャル間の交差ペアリング恒等式 (2026-12-27)

Added
`finiteWeightedGraphP123Schrodinger_resolvent_two_potential_pairing`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. For two
candidate solutions with the same edge couplings and shift but
different on-site potentials, the difference between the
source-solution pairings is exactly the finite sum of the potential
difference weighted by the product of the two solutions. This is a
two-potential resolvent identity, extending the existing same-potential
reciprocity and two-shift pairing identities.

**Assumptions:** finite vertex type; pointwise identical edge-coupling
coefficients (so the graph Laplacians agree); arbitrary real
potentials and shift; and candidate solutions satisfying the two
coordinatewise resolvent equations. No positivity, connectedness,
invertibility, or separate existence assumption is imposed.

**Duplicate check:** grep of
`FiniteGraphSchrodingerPropagation.lean` and GitHub code search
for the exact declaration name and semantic variants found the
existing same-potential reciprocity and two-shift pairing results,
but no identity comparing the pairings under two different
potentials with common edge couplings.

**VERIFIED:** Muse confirmed audit/code commit `d261d6b`:
`CRPCRD.FiniteGraphSchrodingerPropagation` passed with exit 0 and
zero errors, and the full repository build succeeded. The theorem
statement and assumptions are unchanged.

---

## 有限 Schrödinger resolvent のポテンシャル増加に対する狭義比較 (2026-12-27)

Added
`finiteWeightedGraphP123Schrodinger_resolvent_strict_potential_monotone_of_connected`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. For the same
nonnegative source and graph, a pointwise increase of the on-site
potential that is strict at one vertex makes the solution strictly
smaller at every vertex when the positive-edge graph is connected.
The proof applies the connected strict-positivity principle twice:
first to establish positivity of the larger-potential solution, then
to the difference equation.

**Assumptions:** finite vertex type; identical symmetric,
nonnegative edge weights; pointwise ordered potentials with strict
inequality at some vertex; positive total diagonal coefficients for
the smaller-potential operator (which implies the same for the
larger one); a common nonnegative source strictly positive at some
vertex; positive-edge connectedness; and candidate solutions of
both coordinatewise resolvent equations. No uniform positive lower
bound on edge weights is required. The result is conditional on the
solutions and does not separately prove existence.

**Duplicate check:** grep of
`FiniteGraphSchrodingerPropagation.lean` and GitHub code search
found the existing weak potential comparison
`finiteWeightedGraphP123Schrodinger_resolvent_potential_monotone`
and joint source/potential comparison, but no strict potential
comparison under connectedness. The new result strengthens the
strictness conclusion and is not a restatement of source comparison.

**VERIFIED:** Muse confirmed correction commit `1477845`:
`CRPCRD.FiniteGraphSchrodingerPropagation` passed with exit 0 and
zero errors, and the full repository build succeeded. The connectedness
transfer correction is included; the theorem statement and assumptions
are unchanged.

---

## 有限 visibility-weighted ray 目的関数の厳密な二次増分公式 (2026-12-27)

Added `finiteVisibilityRayObjective_increment_exact` to
`CRPCRD/FiniteMultiviewRayReconstruction.lean`. For every base
point, displacement direction, and real step, the exact objective
increment is the sum of a linear term given by the normal-equation
residual and a quadratic term given by the information energy.
This gives an exact finite directional expansion of equation (47),
without assuming the base point is already a minimizer.

**Assumptions:** a finite ray index type; the existing unit ray
directions, visibility weights in `[0,1]`, and self-adjoint
transverse precision maps encoded by
`FiniteVisibilityWeightedRayData`; and self-adjointness of the
assembled information operator. No positive definiteness, geometric
coverage, or uniform positive visibility lower bound is required.
This is an exact finite-dimensional identity, not a probabilistic
or continuum-camera result.

**Duplicate check:** grep of
`FiniteMultiviewRayReconstruction.lean` for derivative, gradient,
stationary-point, and objective-increment declarations found the
existing global-minimizer/normal-equation equivalence, but no
arbitrary-base-point second-order increment identity. GitHub code
search for the exact proposed declaration and semantic variants
also found no equivalent theorem. The existing objective expansion
and square-completion theorems are related but do not state this
general increment formula.

**VERIFIED:** Muse confirmed audit/code commit `933c2ff`:
`CRPCRD.FiniteMultiviewRayReconstruction` passed with exit 0 and
zero errors, and the full repository build succeeded.

---



## 有限対角 heat 発展の無限小生成子方程式 (2026-12-27)

Added `finiteModeHeatEvolution_hasDerivAt` to
`CRPCRD/FiniteSpectralSectors.lean`. It proves the coordinatewise
differential equation for the finite diagonal heat evolution: the
instantaneous derivative is the negative damping coefficient times
the spectral value and current coordinate amplitude.

**Assumptions:** a finite coordinate type; arbitrary real damping
coefficient and time; arbitrary real spectral values and initial
coordinates. No positivity, spectral-gap, or time-sign restriction
is imposed. This is a finite-coordinate differentiability result,
not a continuum heat-semigroup theorem.

**Duplicate check:** searched the exact proposed declaration name
and semantic variants for the time derivative / infinitesimal
generator equation of `finiteModeHeatEvolution`. Existing results
establish its semigroup law, cutoff commutation, and energy decay,
but no coordinatewise generator equation was found.

**VERIFIED:** Muse confirmed code correction commit `694e781`:
`CRPCRD.FiniteSpectralSectors` passed with exit 0 and zero errors,
and the full repository build succeeded. The theorem statement and
assumptions are unchanged.

## 有限ベクトル値 block memory の split-horizon 合成則 (2026-12-27)

Added `finiteVectorResolvedMemory_split_at_horizon` to
`CRPCRD/FiniteBlockMemory.lean`. The causal memory at horizon
`N + L` is decomposed into the first-horizon memory propagated
through `L` resolved steps, plus the finite convolution of inputs
arriving during the second interval. This gives an exact composition
law for splitting a discrete memory calculation into two time windows.

**Assumptions:** finite coordinate dimensions r and s; arbitrary real
square resolved matrix A and rectangular coupling matrix B; an
arbitrary unresolved vector history; and natural horizons N and L.
No symmetry, positivity, contraction, or invertibility assumption
is imposed. This is a finite discrete-time identity only.

**Duplicate check:** searched the exact declaration name
`finiteVectorResolvedMemory_split_at_horizon` and semantic variants
for a split-time composition/cocycle law for vector-valued block
memory. The existing `finiteVectorResolvedMemory_eq_finite_convolution`
gives a single-horizon closed sum, and
`finiteVectorBlock_resolved_exact_memory` gives variation of
constants along the full trajectory; neither states the two-window
composition law. No equivalent declaration was found.

**VERIFIED:** Muse confirmed full repository build at audit commit
`1dd6592` (Lean 4.19.0 / Mathlib 4.19.0, exit 0, zero errors).
This theorem is included in that tested revision; its statement
and assumptions are unchanged.



---

## 連結な有限可逆確率核の不変確率状態の一意性 (2026-12-27)

Added `finiteStochasticKernelDetailedBalance_invariantProbability_unique_of_connected`
to `CRPCRD/FiniteStochasticEvolution.lean`. It proves uniqueness of
the invariant probability law from detailed balance and connected
positive-transition support, without requiring a uniform positive
lower bound on every matrix entry or a positive self-loop. The proof
uses the reversible Dirichlet-energy identity on the density ratio
between two invariant laws.

**Assumptions:** a finite nonnegative column-stochastic kernel on
`Fin n`; a strictly positive normalized reference probability `π`
satisfying detailed balance; connectedness of the undirected
positive-transition support; and an arbitrary invariant probability
state. No aperiodicity or uniform minorization is assumed. This is a
finite discrete-time result.

**Duplicate check:** searched the exact proposed declaration name
and semantic variants for uniqueness of invariant probability states
under reversible connected support. The existing
`finiteStochasticKernel_invariant_probability_unique` requires a
uniform positive lower bound on every transition entry; the new
statement replaces that stronger condition with reversibility and
connected support. No equivalent declaration was found.

**UNVERIFIED:** initial code commit `898569c`, proof-structure corrections `a52bbdd` and `74e447f`, and this audit entry are
pushed to `main`. Muse's Lean 4.19.0 / Mathlib 4.19.0 build is
pending. No local build or GitHub Actions were run.
## 有限可逆確率核の L² 等号条件と定数関数性 (2026-12-27)

Added `finiteStochasticKernelDetailedBalance_backward_l2_equality_iff_constant_of_connected_selfLoop` to
`CRPCRD/FiniteStochasticEvolution.lean`. Under connected positive
transition support and one positive self-loop, equality in the
backward weighted L² contraction holds exactly for constant
observables. The self-loop excludes the alternating-class equality
modes possible for reversible bipartite chains.

**Assumptions:** a finite nonnegative column-stochastic kernel on
`Fin n`; a strictly positive reference weight `π`; detailed
balance; a specified root with a positive self-loop; and every state
reachable from that root by a finite chain of positive transition
weights. Detailed balance and strict positivity of `π` make the
support relation symmetric. No normalization of `π`, uniform
transition lower bound, or separate aperiodicity premise is assumed.
This is a finite discrete-time result.

**Duplicate check:** searched the exact declaration name and
semantic variants for the equivalence between zero backward L²
dissipation and constancy under reversible connected support with a
positive self-loop. No equivalent declaration was found. The
existing `finiteStochasticKernelDetailedBalance_backward_l2_equality_iff`
characterizes equality by local constancy on each incoming support
column, but does not propagate that condition globally or identify
the constant-observable equality class.

**VERIFIED:** Muse confirmed commit `b38aa5c`:
`CRPCRD.FiniteStochasticEvolution` passed with exit 0 and zero
errors, and the full repository build succeeded. The initial code
commit `7725a18` was corrected for transition-index orientation in
`b38aa5c`; the theorem statement and assumptions are unchanged.

---

## 有限可逆確率核の後退 L² 縮小における等号条件 (2026-12-27)

Added `finiteStochasticKernelDetailedBalance_backward_l2_equality_iff`
to `CRPCRD/FiniteStochasticEvolution.lean`. It characterizes the
zero-dissipation case exactly: for each target state, the observable
must be constant on the support of the incoming transition column.
This identifies when the backward Markov step loses no weighted
L² mass, rather than merely restating the contraction inequality.

**Assumptions:** a finite nonnegative column-stochastic kernel on
`Fin n`; a strictly positive reference weight `π`; and detailed
balance. No normalization of `π`, irreducibility, or aperiodicity
is assumed. The result is finite and discrete-time only.

**Duplicate check:** searched the exact proposed declaration name
and semantic variants for the equality case of reversible finite
Markov-kernel backward L² contraction / vanishing conditional
variance. No equivalent declaration was found. The existing
`finiteStochasticKernelDetailedBalance_backward_l2_contraction`
gives an inequality, while
`finiteStochasticKernelDetailedBalance_backward_variance_identity`
gives the exact dissipation amount; neither characterizes when it
vanishes.

**UNVERIFIED:** code commit `6822239` and this audit entry are
pushed to `main`. A proof-only correction after the initial code
commit `36cb9e0` made the contradiction branch explicit with
`False.elim`; the theorem statement and assumptions are unchanged.
Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending. No local build
or GitHub Actions were run.

---

## 有限直交射影族による非選択 Lüders チャネルの冪等性 — Muse確認 (2026-12-27)

Muse confirmed commit `0bf2d08`: `CRPCRD.FiniteGeneralMixedInstrument`
passed with exit 0 and zero errors, and the full repository build
succeeded. The proof correction and the theorem
`finiteProjectiveLudersChannel_idempotent` are therefore **VERIFIED**.

---

## 有限可逆確率核の後退作用素に対する厳密な分散散逸恒等式 — Muse確認 (2026-12-27)

Muse confirmed commit `0da1a5f`: `CRPCRD.FiniteStochasticEvolution`
passed with exit 0 and zero errors, and the full repository build
succeeded. This verifies
`finiteStochasticKernelDetailedBalance_backward_variance_identity`;
the earlier `ed4a0bf` UNVERIFIED note is superseded.

---

## 有限直交射影族による非選択 Lüders チャネルの冪等性 (2026-12-27)

Added `finiteProjectiveLudersChannel` and
`finiteProjectiveLudersChannel_idempotent` to
`CRPCRD/FiniteGeneralMixedInstrument.lean`. The channel
`A ↦ Σₖ Pₖ A Pₖ^*` is idempotent: after one nonselective
projective measurement has removed cross-sector terms, repeating
the same measurement leaves the matrix unchanged.

**Assumptions:** finite outcome and coordinate types; every
projector is self-adjoint and idempotent; and distinct projectors
have zero ordered product. Completeness of the projector family,
positivity or trace normalization of the input, and any rank
restriction are not assumed. The theorem is a finite matrix identity.

**Duplicate check:** searched the exact proposed declaration name
and semantic variants for idempotence of the finite nonselective
Lüders/dephasing channel built from pairwise orthogonal projectors.
No equivalent declaration was found. Existing selective-update
repeatability concerns one selected outcome and does not establish
idempotence of the full nonselective channel.

**UNVERIFIED:** code commit `1d71131` and this audit entry are
pushed to `main`; Muse's Lean 4.19.0 / Mathlib 4.19.0 build is
pending. No local build or GitHub Actions were run.

---

## 有限混合測定における射影選択更新の反復性 (2026-12-27)

Added `finiteGeneralSelectiveMatrix_projector_repeatability` to
`CRPCRD/FiniteGeneralMixedInstrument.lean`. When the selected
Kraus operator is a self-adjoint idempotent, applying the same
selective operation to its unnormalized output leaves that output
unchanged. This is the finite matrix repeatability identity for a
projective selective outcome.

**Assumptions:** the existing finite POVM and density matrix; for the
selected outcome Kraus operator (K_k), the explicit algebraic
conditions (K_k^2=K_k) and (K_k^*=K_k). No rank-one condition,
purity assumption, or additional state restriction is imposed.
The conclusion concerns the unnormalized selective output and is
finite-dimensional only.

**Duplicate check:** searched the exact proposed declaration name
and semantic variants for idempotence/repeatability of a finite
mixed-state selective Lüders/Kraus update under a self-adjoint
idempotent Kraus operator. No equivalent declaration was found in
the source search. Existing results prove positivity, trace
identification, and conditional-state normalization, but do not
state that a projective selective update is idempotent.

**VERIFIED:** Muse confirmed commit `c685f76` passed `CRPCRD.FiniteGeneralMixedInstrument` (exit 0, zero errors) and the full repository build. code and this audit entry are pushed to `main`;
Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending. No local build
or GitHub Actions were run.

---

## 有限 Boolean 格子上の位相流 curl と接続曲率の同一視 (2026-12-27)

Added `finiteShearGradient`, `finiteShearCurl_gradient_eq_zero`, and
`finiteTheorem24_1DiscretePhaseFlow_curl_eq_neg_connection` to
`CRPCRD/FiniteTheorem24_1DiscreteShear.lean`. The scalar phase-gradient
part has zero discrete curl, so the curl of the finite gauge-invariant
phase flow `dS/hbar - A` is exactly `-curl(A)`. This identifies the
vorticity of the finite phase flow with the curvature of the link
connection, independently of the scalar phase representative.

**Assumptions:** the existing periodic Boolean grid
`Bool × Bool × Bool`; arbitrary real scalar phase `S`, arbitrary
real three-component link field `A`, and arbitrary real `hbar`.
No nonzero-`hbar`, regularity, field equation, or continuum assumption
is required. The result is a finite algebraic identity only.

**Duplicate check:** searched the exact proposed declaration names
and semantic variants for zero curl of the finite scalar gradient and
for the identity between phase-flow curl and negative connection curl.
The existing `finiteShearCurl_densityProduct` and
`finiteTheorem24_1_discrete_current_curl_shear` establish the
density-current product decomposition, but no theorem identified
phase-flow curl directly with connection curvature. No equivalent
declaration was found.

**VERIFIED:** Muse confirmed audit/code commit `f900461`
passed `CRPCRD.FiniteTheorem24_1DiscreteShear` and the full
repository build (exit 0, zero errors).

---

## 有限可逆確率核の後退作用素に対する重み付き L² 縮小性 (2026-12-27)

Muse confirmed commit `8092e60`: `CRPCRD.FiniteStochasticEvolution` passed
(exit 0, zero errors), and the full repository build succeeded.

**VERIFIED.**

---

## coarse-grained fragment readout proof correction (2026-12-27)

Muse reported two errors in the final case split of
`finiteSpectrumBroadcastDensity_coarseGrained_readout`.
Applied the supplied verified proof structure: split on membership,
rewrite the conditional with `if_pos` / `if_neg`, then reduce the
finite sum in the corresponding branch.

**UNVERIFIED:** code correction commit `b6d2179`; awaiting Muse
rebuild. No local build or GitHub Actions were run.

---

## 有限混合 spectrum-broadcast 記録の任意 coarse-grained fragment readout (2026-12-27)

Added `finiteSpectrumBroadcastDensityCoarseProjector` and
`finiteSpectrumBroadcastDensity_coarseGrained_readout` to
`CRPCRD/FinitePointerSpectrumBroadcast.lean`. For any selected
finite set of pointer labels, the sum of the corresponding orthogonal
fragment-support projectors has conditional readout probability
exactly one on branches in that set and zero on branches outside it.
The support projectors need not be complete; the result therefore
also covers coarse-grained events with a nontrivial residual outcome.

**Assumptions:** finite branch and fragment index types; the existing
finite-dimensional trace-one mixed record density matrices; pairwise
orthogonal self-adjoint idempotent support projectors; and the
existing left/right support conditions for each branch record. No
purity, rank-one support, or completeness assumption is added. This
is a finite matrix statement only.

**Duplicate check:** searched the exact new declaration names and
semantic variants for coarse-grained readout probabilities of
arbitrary mixed spectrum-broadcast fragment records. Existing
`finiteSpectrumBroadcastDensity_readout` treats one branch label
at a time, while
`finiteSpectrumBroadcastDensity_allFragmentConsensus` treats
joint readout of all fragments for one label at a time. The existing
finite projector coarse-graining results establish projector closure
and Born-weight bounds for vector inputs, not this branch-conditioned
mixed-record event formula. No equivalent declaration was found.

**UNVERIFIED:** code commit `c8c9aa2` and this audit entry are
pushed to `main`; Muse's Lean 4.19.0 / Mathlib 4.19.0 build is
pending. No local build or GitHub Actions were run.

---

## 非退化有限ポインタ可換環における任意 rank の冪等射影分類 (2026-12-27)

Added `finiteProductPointer_idempotent_commutant_coordinate_classification`
to `CRPCRD/FiniteProductPointerCoupling.lean`. The existing
product-coupling commutant criterion forces an idempotent pointer
matrix to be diagonal. The idempotence equation then forces each
diagonal entry to be either zero or one. Thus every such pointer
sector is a coordinate projection of arbitrary rank, extending the
existing normalized rank-one spectral-projector classification.

**Assumptions:** finite pointer and environment coordinate types;
a real diagonal observable with injective eigenvalue map; a nonzero
finite environment matrix entry; nonzero real product-coupling
constant; the explicit product-coupling commutator equation; and
matrix idempotence (P^2=P). Self-adjointness is not assumed, so
the conclusion is an algebraic coordinate projection; it is an
orthogonal projector only when self-adjointness is separately given.
This is finite matrix algebra only.

**Duplicate check:** searched the exact proposed declaration name and
semantic variants for arbitrary-rank idempotent classification under
the finite nondegenerate product-coupling commutant. Existing
`finiteProductPointer_rankOne_eq_spectralProjector` treats only
normalized rank-one matrices; `finiteProductPointer_commutator_iff_diagonal`
proves diagonality but does not use idempotence to classify the
diagonal entries. No equivalent arbitrary-rank coordinate-projection
classification was found.

**UNVERIFIED:** initial code commit `6a8f369`; proof correction commit
`10a3f39`; this audit entry is pushed to `main`. Muse's Lean 4.19.0 /
Mathlib 4.19.0 build is pending.
No local build or GitHub Actions were run.

---

## 共通 retained record を仮定しない有限混合 branching の部分トレース (2026-12-27)

Added `FiniteUnrestrictedMixedBranchingData` and the declarations
`finiteUnrestrictedMixedBranching_partialTrace_eq_mixture`,
`finiteUnrestrictedMixedBranchingReducedMatrix_entry`,
`finiteUnrestrictedMixedBranchingReducedMatrix_positive`,
`finiteUnrestrictedMixedBranchingReducedMatrix_trace_one`, and
`finiteUnrestrictedMixedBranchingDensity` to
`CRPCRD/FinitePureBranchingBroadcast.lean`. The finite classical
mixture may now use a different normalized retained record in every
mixture component. Its reduced matrix has no coherence between
distinct pointer sectors; within each sector, the retained-record
outer products are averaged with the component branch weights.
Positivity and trace one are derived, yielding a density state.

**Assumptions:** finite pointer, retained, discarded, and mixture
index types; nonnegative normalized classical mixture weights; each
component satisfies the existing pure finite branching hypotheses,
including normalized branch amplitudes, normalized retained records,
and orthogonal discarded records. No common retained-record
condition across mixture components is assumed. This is a finite
coordinate/classical-mixture result only.

**Duplicate check:** searched the exact new structure/theorem names and
semantic variants for arbitrary finite mixtures with component-dependent
retained records. The existing
`FiniteMixedBranchingExtension` and
`finiteMixedBranching_partialTrace_eq_spectrumBroadcast` require a
shared retained record; the existing explicit spectrum-broadcast
entry formula also relies on that shared-record field. No equivalent
unrestricted finite-mixture result was found.

**UNVERIFIED:** implementation commits `8b38590`, `f63c976`, and
`e3a9511`,
and this audit entry, are pushed to `main`; Muse's Lean 4.19.0 /
Mathlib 4.19.0 build is pending. No local build or GitHub Actions
were run.

---

## 有限制御相互作用における非Hermitianブロック作用素の保存 (2026-12-27)

Added `finiteControlledInteraction_conservedBlockOperator` to
`CRPCRD/FiniteControlledInteractionExponential.lean`. It proves
the Heisenberg conservation identity for an arbitrary complex
block-diagonal operator, removing the Hermiticity restriction on
each block from the existing block-observable theorem.

**Assumptions:** the existing finite controlled-interaction data
(including its nonzero real `hbar`); an arbitrary family of finite
complex square matrices `O i`; and sectorwise commutation
`D.environment * O i = O i * D.environment`. No Hermiticity,
normality, or positivity of the blocks is assumed. The Hamiltonian
remains the existing finite Hermitian controlled-interaction
Hamiltonian, and the result is finite-dimensional only.

**Duplicate check:** before implementation, searched the exact
proposed declaration name and semantic variants for conservation of
arbitrary, potentially non-Hermitian block-diagonal operators under
the finite controlled-interaction propagator. No equivalent
declaration was found. The existing
`finiteControlledInteraction_conservedBlockObservable` assumes
Hermitian blocks; the generic
`finiteHermitianHamiltonian_conservedObservable` also states a
Hermiticity premise for its observable.

**UNVERIFIED:** code commits `13432cf` and `5e47382`, and this
audit entry, are pushed to `main`. Muse's Lean 4.19.0 /
Mathlib 4.19.0 build is pending. No local build or GitHub Actions
were run.

---

## 有限時間幅にわたる強制 explicit-Euler 曲率エネルギー散逸の累積評価 (2026-12-27)

Added `finiteCurvatureEnergy_explicitEuler_forced_iterated_dissipation` to
`CRPCRD/FiniteCurvatureEnergy.lean`. It lifts the verified one-step
forced spectral-gap estimate to an arbitrary finite number of
explicit-Euler steps: terminal curvature energy plus the sum of
stepwise dissipation is bounded by initial curvature energy plus
the sum of source-input costs.

**Assumptions:** the existing real curvature/codifferential
adjunction; positive damping `η`, gap `μ`, and dissipation margin
`ν`; nonnegative fixed step `τ`; curvature and source sequences
satisfying the explicit-Euler recurrence; and, at every step, the
spectral-gap inequality and the quadratic Euler-correction bound
used by `finiteCurvatureEnergy_explicitEuler_forced_quantitative_dissipation`.
The result concerns a finite horizon only; it asserts no
infinite-time convergence or continuum evolution.

**Duplicate check:** searched the exact proposed declaration name
and semantic variants for finite-horizon accumulated curvature
dissipation with nonzero source input. No equivalent declaration
was found. Existing curvature-energy declarations establish
one-step estimates only; the repository's finite holonomy and
curvature modules do not state this accumulated energy inequality.

**VERIFIED:** Muse confirmed that audit commit `9553d6c`
passed `CRPCRD.FiniteCurvatureEnergy` and the full repository build
with exit 0 and zero errors.

---

## 非零ソース付き有限 explicit-Euler 曲率エネルギーの定量的散逸 (2026-12-27)

Added `finiteCurvatureEnergy_explicitEuler_forced_quantitative_dissipation`
to `CRPCRD/FiniteCurvatureEnergy.lean`. This extends the existing
spectral-gap dissipation estimate from zero source to arbitrary source:
the next-step curvature norm plus a positive dissipation margin is
bounded by the current curvature norm plus an explicit quadratic
source-input term.

**Assumptions:** the existing real inner-product-space curvature /
codifferential adjunction; positive damping eta; nonnegative step tau;
positive spectral-gap constant mu and dissipation margin nu; the
pointwise gap inequality
`mu * ‖curvature‖ ≤ ‖codifferential curvature‖`; arbitrary source;
and the explicit quadratic-step bound
`tau^2 * ‖d(velocity)‖^2 ≤
tau * (eta * mu^2 - nu) * ‖curvature‖^2`.
The conclusion is a finite/algebraic one-step estimate, not a
continuum evolution or PDE theorem.

**Duplicate check:** searched the exact proposed declaration name
and semantic variants for a source-driven explicit-Euler curvature
energy estimate with a spectral gap and positive dissipation margin.
No equivalent declaration was found. The existing
`finiteCurvatureEnergy_explicitEuler_quantitative_dissipation`
assumes zero source; the general-source
`finiteCurvatureEnergy_explicitEuler_le` retains the codifferential
term and quadratic-step correction but does not derive a positive
gap-based dissipation margin with an explicit source norm term.

**UNVERIFIED:** code commit `3fe7381` and this audit entry are pushed
to `main`. Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending.
No local build or GitHub Actions were run.

---

## 有限交代双線形関係の対角条件からの外積因子化 (2026-12-27)

Added `alternatingPairFactorN_existsUnique_of_diagonal_zero` to
`CRPCRD/FiniteAlternatingPairFactorizationGeneral.lean`. It derives
skew-symmetry from the diagonal-zero condition by polarization, then
proves existence and uniqueness of the factor map through the finite
skew-matrix model of the second exterior power. This removes the
separate skew-symmetry premise required by the existing
`alternatingPairFactorN_existsUnique`.

**Assumptions:** finite coordinate dimension `Fin n`; an arbitrary
real vector-space codomain `W`; a bilinear map represented by the
existing nested linear-map type; and only
`R u u = 0` for every input vector. The scalar field is `ℝ`, so
the polarization step uses characteristic different from two.
No topology, inner product, or additional skew-symmetry premise is
assumed.

**Duplicate check:** searched the exact proposed name and semantic
variants for deriving skew-symmetry from diagonal alternation and
for a finite exterior-square universal property under the diagonal
condition alone. The existing
`alternatingPairFactorN_existsUnique` requires both diagonal
vanishing and skew-symmetry; no declaration with only the diagonal
hypothesis was found.

**VERIFIED:** Muse confirmed that commit `25ab979` passed the
full repository build with Lean 4.19.0 / Mathlib 4.19.0 (exit 0,
zero errors).

---

## 任意有限閉路の非可換 holonomy に対する基点変更則 (2026-12-27)

Added `pathTransport_closed_cyclic_conjugate` to
`CRPCRD/GaugeTransport.lean`. If a closed finite path is split
into an initial segment and a remaining segment, cyclically moving
the initial segment to the end changes the based holonomy by
conjugation with the transport along that segment. Hence the
conjugacy class is independent of the chosen base vertex along the
closed path.

**Assumptions:** an arbitrary group-valued edge transport, a finite
vertex path represented by two lists, and the explicit closedness
condition that the concatenated path returns to its starting vertex.
No commutativity, inverse-edge law, graph finiteness, topology, or
continuum connection is assumed.

**Duplicate check:** GitHub code search checked the exact proposed
name and semantic variants for cyclic basepoint change of arbitrary
finite closed-path holonomy. Existing
`groupTriangleHolonomy_cyclic_at_j` and
`groupTriangleHolonomy_cyclic_at_k` cover only a three-edge
triangle; `pathTransport_closed_conjugate` concerns gauge changes,
not cyclic relocation of the basepoint. No equivalent arbitrary
finite-path declaration was found.

**VERIFIED:** Muse confirmed code commit `e96131e` passed
`CRPCRD.GaugeTransport` with exit 0 and zero errors, and the full
repository build also succeeded.

---

## Proposition 22.22: 有限 explicit-Euler 曲率エネルギーの定量的散逸 (2026-12-27)

Added `finiteCurvatureEnergy_explicitEuler_quantitative_dissipation`
to `CRPCRD/FiniteCurvatureEnergy.lean`. Under a spectral-gap lower
bound for the codifferential and an explicit step-size bound on the
quadratic Euler correction, the zero-source update satisfies
`‖F_next‖² + τ ν ‖F‖² ≤ ‖F‖²`. This strengthens the existing
one-step nonincrease result by retaining an explicit positive
dissipation margin.

**Assumptions:** the existing real inner-product-space adjunction
between the curvature map and codifferential; positive damping
`η`, nonnegative step `τ`, positive gap `μ` and margin `ν`;
`μ * ‖F‖ ≤ ‖codifferential F‖`; zero source; and
`τ² * ‖d(velocity)‖² ≤ τ * (η μ² - ν) * ‖F‖²`.
This is a finite/algebraic explicit-step estimate, not a continuum
PDE or time-evolution theorem.

**Duplicate check:** GitHub code search checked the exact proposed
name and semantic variants for a spectral-gap quantitative
explicit-Euler curvature-energy estimate. No equivalent declaration
was found. Existing
`finiteCurvatureEnergy_explicitEuler_nonincreasing` and
`finiteCurvatureEnergy_explicitEuler_nonincreasing_of_velocity_bound`
prove nonincrease under a direct damping-margin condition, but do
not conclude the gap-parameterized positive dissipation inequality.

**VERIFIED:** Muse confirmed that commit `25ab979` passed the
full repository build with Lean 4.19.0 / Mathlib 4.19.0 (exit 0,
zero errors).

---

## 有限 Hermitian Hamiltonian と可換な観測量の保存則 (2026-12-27)

Added `finiteHermitianHamiltonian_conservedObservable` to
`CRPCRD/FiniteControlledInteractionExponential.lean`. For the finite
Schrödinger propagator (U(t)=\exp(-itH)), it proves the exact
Heisenberg-picture conservation identity (U(t)^* O U(t)=O) at
every real time.

**Assumptions:** finite complex coordinate space indexed by
`ε × ι`; Hermitian Hamiltonian `Hᴴ = H`; Hermitian observable
`Oᴴ = O`; and the explicit commutation relation `H * O = O * H`.
The time parameter is any real number and the normalization is
`ℏ = 1`. No spectral nondegeneracy or initial-state restriction
is needed. This is a finite-matrix statement only.

**Duplicate check:** grep/search checked the exact declaration name
and semantic variants for conservation of a Hermitian observable
commuting with a finite Hamiltonian under its matrix-exponential
Schrödinger evolution. No equivalent theorem was found. The existing
`finiteControlledExp_skewHermitian_unitary` proves generic
unitarity, and `finiteHermitianHamiltonian_schrodinger_propagator_unitary`
proves unitarity for a Hermitian Hamiltonian; neither states
conservation of a commuting observable.

**VERIFIED:** Muse reported that code commit `6b5aab0`
passed the target module and the full repository build with exit 0
and zero errors. No local build or GitHub Actions were run.

---

## 有限 Hermitian Hamiltonian による Schrödinger propagator のユニタリ性 (2026-12-27)

Added `finiteHermitianHamiltonian_schrodinger_propagator_unitary`
to `CRPCRD/FiniteControlledInteractionExponential.lean`. For every
real time parameter, the exponential propagator generated by
(-i t H) satisfies both left and right unitary identities. This is
an exact finite-coordinate evolution result, not merely an
infinitesimal conservation statement.

**Assumptions:** a finite complex coordinate space indexed by
`ε × ι`; a complex Hamiltonian matrix satisfying `Hᴴ = H`; and
an arbitrary real time `t`. The normalization is `ℏ = 1`; a
non-unit value can be absorbed into the time parameter. No spectral
nondegeneracy, positivity, graph connectivity, or initial-state
assumption is required. The result does not assert an unbounded-
operator or infinite-dimensional Schrödinger theorem.

**Duplicate check:** searched the exact proposed declaration name
and semantic variants for a general finite Hermitian-Hamiltonian
Schrödinger exponential at arbitrary real time. No equivalent
declaration was found. The existing
`finiteControlledExp_skewHermitian_unitary` is a generic lemma
assuming a skew-Hermitian generator, and
`finiteControlledInteraction_propagator_unitary` handles one
specific controlled-interaction construction; neither states the
general Hermitian-Hamiltonian specialization with the `-itH`
generator.

**VERIFIED:** Muse confirmed that the target module
`CRPCRD.FiniteControlledInteractionExponential` passed with exit 0
and no errors for commit `a942118`.

---

## 有限 qubit E/F/H 共通核の対角 SU(2) 不変性 (2026-12-27)

Added `finiteQubitMiddleWeightInfinitesimalInvariantSubspace_diagonalSU2_fixed`
to `CRPCRD/FiniteQubitLadderOperators.lean`. The concrete Dyck-plan
singlet family is already proved to span the finite middle-weight
E/F/H common kernel, and each perfect-pairing singlet is invariant
under every componentwise diagonal finite SU(2) matrix. The new theorem
combines these results to show that every vector in that common kernel
is group-fixed. This closes the finite-coordinate implication from
the three infinitesimal ladder constraints to the explicit finite
group action.

**Assumptions:** (k>0); the existing finite (2k)-qubit bit-string
representation; the established concrete Catalan/Dyck-plan singlet
basis theorem; and an arbitrary element of the existing
`FiniteQubitSU2` model. No infinite tensor product, Hilbert-space
completion, or continuum representation is asserted. The converse
(group-fixed implies E/F/H-kernel) is not claimed.

**Duplicate check:** searched the exact proposed declaration name and
semantic variants for invariance of the full E/F/H common kernel under
the diagonal finite SU(2) action. Existing declarations prove
invariance of each perfect-pairing singlet and that the Dyck-plan
singlets span the common kernel, but no theorem combining them into
the whole-subspace invariance statement was found.

**UNVERIFIED:** code commit `5dca41e` and
this audit entry are pushed to `main`. Muse's Lean 4.19.0 /
Mathlib 4.19.0 build is pending. No local build or GitHub Actions
were run.

---

## 有限結合 implicit-Euler 更新の強圧性による定量的エネルギー減衰 (2026-12-27)

Added `finiteCoupledImplicitEuler_energy_quantitative_contraction_of_coercive`
to `CRPCRD/FiniteVectorConnectionFeedback.lean`. If the stiffness
quadratic form is bounded below by `μ * ‖y‖²`, then one implicit-Euler
step `x = y + τ A y` satisfies
`(1 + 2τμ) * ‖y‖² ≤ ‖x‖²`. This gives an explicit quantitative
one-step decay factor, strengthening the existing nonincrease result.

**Assumptions:** finite real coordinate space `Fin m`; `τ ≥ 0`;
`μ > 0`; the uniform coercivity inequality
`μ * Σᵢ yᵢ² ≤ Σᵢ yᵢ (Ay)ᵢ` for every vector y; and the displayed
implicit-step relation. Matrix symmetry is not separately assumed:
coercivity of the quadratic form is the precise property used.
This is a finite discrete one-step estimate, not a continuous-time
semigroup theorem.

**Duplicate check:** searched the exact proposed declaration name,
the existing `finiteCoupledImplicitEuler_energy_nonincreasing_of_posDef`,
and semantic variants for a coercive quantitative energy ratio for
finite coupled implicit-Euler updates. No equivalent quantitative
bound was found. The existing theorem proves only nonincrease under
strict positive definiteness and does not provide a uniform coercivity
constant or explicit decay factor.

**UNVERIFIED:** code commit `75b66f5` and this audit entry are pushed
to `main`. Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending.
No local build or GitHub Actions were run.

---

## 有限 Schrödinger resolvent の経路別定量的正値伝播下界 (2026-12-27)

Added `finiteWeightedGraphP123Schrodinger_resolvent_path_lower_bound`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. For a
nonnegative source that is strictly positive at a specified vertex,
the theorem gives every vertex a quantitative lower bound along some
positive-edge path: there exists a finite path length m such that
`(ε / M)^m * (f j / M) ≤ x i`. This strengthens qualitative strict
positivity by retaining explicit dependence on the edge lower bound,
the diagonal-plus-degree upper bound, and a path length.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric,
nonnegative edge weights and fixed real on-site potential;
`0 < c + Vᵢ` at every vertex; `0 < ε` and `0 < M`;
every positive edge has weight at least ε; the total coefficient
`c + Vᵢ + Σⱼ κᵢⱼ` is at most M at every vertex; a pointwise
nonnegative source with `f j > 0` at the selected source vertex;
positive-edge connectivity; and a candidate solution of the
coordinatewise Schrödinger equation. The statement is finite and
discrete and makes no continuum or uniform-geometry claim.

**Duplicate check:** searched the exact declaration name and semantic
variants for quantitative lower bounds propagated along positive-edge
paths for finite Schrödinger resolvents. No equivalent declaration
was found. Existing `finiteWeightedGraphP123Schrodinger_resolvent_pos_of_connected`
proves only strict positivity, without an explicit path-dependent
lower bound.

**UNVERIFIED:** code and this audit entry are pushed to `main`;
Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending. No local build
or GitHub Actions were run.

---

## 有限 Schrödinger resolvent の狭義ソース比較原理 (2026-12-27)

Added `finiteWeightedGraphP123Schrodinger_resolvent_strict_monotone_of_connected`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. If two sources
are pointwise ordered and differ strictly at one vertex, then their
corresponding solutions for the same finite Schrödinger operator are
strictly ordered at every vertex. This strengthens non-strict
order preservation to a global strict comparison principle.

**Assumptions:** finite vertex type `Fin n`; symmetric nonnegative
edge weights and a fixed real on-site potential; strictly positive
total diagonal coefficient `0 < c + G.potential i` at every vertex;
pointwise source order `f i ≤ g i` with strict inequality somewhere;
positive-edge connectivity between every pair; and two candidate
solutions satisfying the displayed coordinatewise equations. No
uniform positive lower bound on positive edge weights is required.
The statement is conditional on the candidate solutions.

**Duplicate check:** searched the exact proposed declaration name and
semantic variants for strict source comparison / strict monotonicity
of the finite graph Schrödinger resolvent. No equivalent declaration
was found. The existing
`finiteWeightedGraphP123Schrodinger_resolvent_order_monotone`
gives only non-strict order; the existing
`finiteWeightedGraphP123Schrodinger_resolvent_pos_of_connected`
proves strict positivity for one nonnegative source, not strict
comparison of two solutions.

**UNVERIFIED:** code and this audit entry are pushed to `main`;
Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending. No local build
or GitHub Actions were run.

---

## 有限混合 spectrum-broadcast 状態の全 fragment 同時 readout consensus (2026-12-27)

Added `finiteSpectrumBroadcastDensity_allFragmentConsensus` to
`CRPCRD/FinitePointerSpectrumBroadcast.lean`. For every nonempty
finite family of fragments, the product of all fragments' conditional
readout probabilities is one on the matching branch and zero on every
other branch. Averaging this joint readout over the normalized mixed
branch ensemble recovers exactly the pointer weight for the selected
outcome. This supplies a finite mixed-state, all-fragment consensus
law, beyond the earlier branchwise local readout identity.

**Assumptions:** finite branch and fragment types, with at least one
fragment; nonnegative normalized branch weights; arbitrary finite
trace-one mixed record density matrices; pairwise orthogonal
self-adjoint idempotent support projectors; and left/right support
of each record by its own projector. Purity, rank-one support, and
completeness of the support projectors are not assumed.

**Duplicate check:** searched the exact name
`finiteSpectrumBroadcastDensity_allFragmentConsensus` and semantic
variants for a product of conditional mixed-record readout probabilities
across all fragments. No equivalent mixed-state declaration was found.
The existing `finiteSpectrumBroadcastDensity_readout` is conditional
on one branch and one fragment; `finiteSpectrumBroadcastDensity_nondisturbing`
proves local nonselective invariance. The older pure shared-label result
in `FiniteBroadcastRecords.lean` does not prove this product law for
arbitrary mixed density records with support projectors.

**Scope:** finite tensor-coordinate mixed spectrum-broadcast model only.
This is not a derivation from a branching unitary and does not claim an
infinite-dimensional partial-trace or continuous-time result.

**UNVERIFIED:** code and this audit entry are pushed to `main`;
Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending. No local build
or GitHub Actions were run.

---

## 有限 Schrödinger resolvent のソース順序保存 (2026-12-27)

Added `finiteWeightedGraphP123Schrodinger_resolvent_order_monotone`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. For a fixed
finite weighted graph and possibly nonconstant on-site potential, the
theorem proves that pointwise ordering of two real source fields
implies the same pointwise ordering of any two corresponding
coordinatewise solutions. The proof applies the existing positivity
principle to the difference of the two solutions.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric,
nonnegative edge weights and fixed real potential; strictly positive
total diagonal coefficient `c + G.potential i) at every vertex;
two real candidate solutions satisfying the same explicit
coordinatewise Schrödinger operator equation; and pointwise source
ordering `f i ≤ g i). No graph connectedness or uniform positive
lower bound on edge weights is required. The theorem is conditional
on the candidate solutions and does not assert their existence.

**Duplicate check:** before implementation, searched the exact proposed
name `finiteWeightedGraphP123Schrodinger_resolvent_order_monotone`
and semantic variants for order preservation / comparison of
finite Schrödinger resolvents. No equivalent declaration was found.
The existing positivity theorem handles one nonnegative source;
shift-monotonicity compares two shifts for one common source. Neither
states comparison for two ordered sources under the same operator.

**Scope:** finite, discrete, real-valued Schrödinger operator only.
No continuum or infinite-dimensional operator theorem is claimed.

**UNVERIFIED:** code commit `ad1db27` and this audit entry are pushed
to `main`. Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending.
No local build or GitHub Actions were run.

---

## Proposition 16.5: 有限二量子ビット SU(2) 不変 singlet の位相を除く一意性 (2026-12-27)

有限二量子ビット空間で、正規化条件
`∑ x, Complex.normSq (ψ x) = 1` と、すべての
`U : FiniteQubitSU2` に対する対角作用不変性を仮定すると、
`ψ` は正規化 singlet の位相倍であることを示す
`finiteTwoQubitSU2_invariant_normalized_unique` が
`CRPCRD/FiniteQubitSingletUniqueness.lean` に存在する。
位相の絶対値（二乗ノルム）は 1。証明は、二つの具体的な
SU(2) 元で |00⟩・|11⟩ 成分を消し、|01⟩・|10⟩ 成分の
反対称性を導き、最後に正規化で係数の大きさを固定する。

**Assumptions:** 有限二量子ビット座標空間、全座標の二乗ノルム和が
1、すべての有限 SU(2) 対角作用に対する不変性。無限次元や
一般のテンソル積 Hilbert 空間への主張は含まない。

**Duplicate check:** exact name
`finiteTwoQubitSU2_invariant_normalized_unique` と同内容を grep/search
し、同一定理が既に `FiniteQubitSingletUniqueness.lean` にあることを確認。
重複宣言は追加せず、SOURCE_AUDIT の旧来の「一意性は未形式化」
という記述をこの有限二量子ビット結果について更新する。

**UNVERIFIED:** 既存コードとこの監査追記は Lean 4.19.0 /
Mathlib 4.19.0 で未検証。Muse のビルド確認待ち。ローカルビルドと
GitHub Actions は実行していない。

---

## 任意有限添字型に対する密度状態 affine readout の有限重み保存 (2026-12-27)

Added `finiteDensityDomainAffineReadout_finiteWeightedMixture` to
`CRPCRD/FiniteDensityAffineReadoutFiniteSum.lean`. It extends the
existing induction theorem for `Fin n`-indexed mixtures to every
finite index type by transporting the weights and density states
along a finite equivalence with `Fin (Fintype.card κ)`.

**Assumptions:** a finite index type `κ`; a density state at each
index; nonnegative real weights with total sum one; and the existing
binary affine readout law. The result is finite-dimensional and makes
no claim about infinite mixtures, continuity, or an affine extension
outside the density-state domain.

**Duplicate check:** searched the exact proposed name
`finiteDensityDomainAffineReadout_finiteWeightedMixture` and
semantic variants for arbitrary finite-index weighted-mixture
preservation. The existing
`finiteDensityDomainAffineReadout_finiteWeightedSum` handles
`Fin n` indices only; no theorem for an arbitrary finite index type
was found. The new proof reuses that cardinality-induction theorem
through a finite equivalence rather than duplicating its induction.

**UNVERIFIED:** code commit `03aa7a8` and
this audit entry are pushed to `main`. Muse's Lean 4.19.0 /
Mathlib 4.19.0 build is pending. No local build or GitHub Actions
were run.

---

## 有限直交射影の branch weight 収縮性 (2026-12-27)

Added `finiteCoordinateProjector_branch_weight_le_input` to
`CRPCRD/FiniteProjectorRangeOrthogonality.lean`. The squared-amplitude
weight of the projected branch is no greater than that of the input:
`weight(P ψ) ≤ weight(ψ)`. The proof uses the exact two-branch
complement decomposition and nonnegativity of the complementary
branch weight.

**Assumptions:** a finite complex coordinate type and one existing
complex-linear self-adjoint idempotent projector. The input vector is
arbitrary; no normalization, complete measurement family, or
positivity premise on the input is required. This is a finite
coordinate result and makes no infinite-dimensional claim.

**Duplicate check:** searched the exact name
`finiteCoordinateProjector_branch_weight_le_input`, variants
`finiteCoordinateProjector_branch_weight_le` and
`finiteProjectiveBranchWeight_le`, and semantic queries for
finite-projector branch-weight / squared-norm contraction. No
equivalent declaration was found. Existing
`finiteCoordinateProjector_complement_weight_add` gives equality
of the two complementary branch weights with the input weight;
`finiteProjectiveBranchWeight_nonneg` gives nonnegativity, but
neither states this one-branch upper bound.

**UNVERIFIED:** code commit `5d24332` and this audit entry are
pushed to `main`. Muse's Lean 4.19.0 / Mathlib 4.19.0 build is
pending. No local build or GitHub Actions were run.

---

## 有限直交射影族の有限部分族 coarse-graining 閉性 (2026-12-27)

Added `finiteCoordinateProjector_finite_coarse_graining` to
`CRPCRD/FiniteProjectorRangeOrthogonality.lean`. For any finite
selected subset of a pairwise orthogonal family of finite-coordinate
projectors, the sum of the selected maps is again a self-adjoint
idempotent projector. This extends the existing two-projector merge
construction to arbitrary finite subfamilies; it also makes explicit
that the selected outcomes need not form a complete measurement.

**Assumptions:** finite outcome type and finite complex coordinate
type; each family member is a complex-linear self-adjoint idempotent;
and for distinct indices the ordered product
`(P i).map.comp (P j).map = 0`. No completeness or normalized input
state is assumed. The result is limited to finite complex coordinate
spaces and does not claim an infinite-dimensional or continuous-
spectrum extension.

**Duplicate check:** searched the exact declaration name and variants
for a finite-family / Finset sum of orthogonal projectors. The source
already had `finiteCoordinateProjector_merge` for two projectors and
`finiteCoordinateProjector_coarse_graining_weight` for additivity of
branch weights, but neither constructs the sum as a projector.
`finiteProjectiveMeasurement_probability_sum_eq_one` assumes a
complete family and proves probability normalization, not closure of
an arbitrary selected subfamily under summation. No equivalent
finite-family projector construction was found.

**VERIFIED:** Muse confirmed code commit `9bd3cd0`; module
`CRPCRD.FiniteProjectorRangeOrthogonality` and the full repository
build succeeded (Lean 4.19.0 / Mathlib 4.19.0, exit 0, zero errors).

---

## 有限 Schrödinger Green 列の狭義正値性 (2026-12-27)

Added `finiteWeightedGraphP123Schrodinger_green_column_pos` to
`CRPCRD/FiniteGraphSchrodingerPropagation.lean`. For each vertex j,
the unique solution with point source `f(i) = if i = j then 1 else 0`
is strictly positive at every vertex. This gives strict positivity
of every Green-function column in the finite weighted-graph model.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric,
nonnegative edge weights and real on-site potential; pointwise
`0 < c + G.potential i`; positive-edge connectivity between every
pair of vertices; and the finite coordinatewise Schrödinger operator.
Existence and uniqueness are derived from the existing finite
resolvent theorem. No uniform positive lower bound on edge weights,
continuum Green function, or infinite-dimensional claim is added.

**Duplicate check:** searched the exact proposed name
`finiteWeightedGraphP123Schrodinger_green_column_pos` and semantic
variants for finite Schrödinger Green kernels, Green-matrix entry
positivity, and point-source response positivity. No equivalent
declaration was found. The existing
`finiteWeightedGraphP123Schrodinger_resolvent_pos_of_connected`
proves positivity for an arbitrary nonnegative source that is
positive somewhere, while the existing existence/uniqueness theorem
does not specialize that result to the canonical point-source
columns. The new theorem packages both facts as a Green-column result.

**UNVERIFIED:** code and this audit entry are pushed to `main`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending. No local build
or GitHub Actions were run.

**Audit reconciliation:** the older §16 note saying that the concrete
Dyck-plan singlet basis was not assembled is stale. The current source
contains `finiteQubitDyckPlanPairingSet_singlet_basis`, which combines
the concrete noncrossing family, profile injectivity, and Catalan
cardinality. Muse's full repository build report at commit `54207cd` includes
the current ladder-operator source and therefore verifies this finite
basis theorem as well. This is a basis of the finite middle-weight
E/F/H infinitesimal-invariant subspace; it does not identify that
subspace with the full group-fixed space.

---

## 有限 visibility-weighted ray 目的関数の強凸ギャップ評価 (2026-12-27)

Added `finiteVisibilityRayObjective_strong_convexity_gap` to
`CRPCRD/FiniteMultiviewRayReconstruction.lean`. At a solution of the
normal equation, the objective excess over that solution is bounded
below by the smallest eigenvalue of the finite information operator
times the squared reconstruction error. The theorem also proves that
this smallest eigenvalue is strictly positive under positive
definiteness, giving a quantitative quadratic-growth certificate.

**Assumptions:** finite ray family; the existing unit ray directions,
nonnegative visibility weights, and self-adjoint transverse precision
maps; strict positive definiteness of the visibility-weighted
information operator on every nonzero displacement; and a candidate
solution of the normal equation. No Gaussian likelihood, probability
tail estimate, or continuum-camera assumption is added.

**Duplicate check:** searched the exact proposed name and semantic
variants for strong convexity / quadratic growth of the visibility-
weighted ray objective using its smallest information eigenvalue.
No equivalent declaration was found. Existing
`finiteVisibilityRayObjective_difference` gives the exact quadratic
gap but not its strictly positive eigenvalue lower bound; existing
`finiteVisibilityRay_error_bound_norm` bounds reconstruction error
from equation residuals, not objective excess from the minimizer.

**UNVERIFIED:** code and this audit entry are pushed to `main`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending. No local build
or GitHub Actions were run.

---

## 有限 Schrödinger resolvent の Green 相反性 (2026-12-27)

Added `finiteWeightedGraphP123Schrodinger_resolvent_reciprocity` to
`CRPCRD/FiniteGraphSchrodingerPropagation.lean`. If two real fields
solve the same finite weighted-graph Schrödinger operator equation
with respective sources f and g, then the cross pairings agree:
`Σᵢ yᵢ fᵢ = Σᵢ xᵢ gᵢ`. The proof combines the existing symmetric
bilinear Dirichlet-form identity with commutativity of the on-site
potential terms. This is a source/solution reciprocity law, not
merely the quadratic energy identity for one solution.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric
weighted-graph structure and its fixed real on-site potential; a
common real shift c; real fields x,y and sources f,g; and the two
explicit coordinatewise Schrödinger equations. No positivity of the
total diagonal coefficient, nonnegativity of the sources, graph
connectedness, or invertibility premise is needed. The statement is
conditional on the two candidate solutions.

**Duplicate check:** searched the exact declaration name and semantic
variants for finite Schrödinger resolvent Green reciprocity and
source-solution pairing symmetry. No equivalent declaration was
found. The existing bilinear Dirichlet identity proves self-adjointness
of the graph Laplacian, while the existing resolvent energy identity
is the one-solution specialization; neither states this two-source
cross-pairing law.

**VERIFIED:** Muse confirmed commit `36287f2`; the target module
and full repository build succeeded (Lean 4.19.0 / Mathlib 4.19.0,
exit 0, zero errors).

---

## 有限 Fisher 情報の消失条件 (2026-12-27)

Added `finiteAmplitudeFisherInformation_eq_zero_iff` to
`CRPCRD/FiniteFisherInformation.lean`. For strictly positive finite
density weights, the amplitude Fisher information
`Σᵢ (ρ'ᵢ)²/ρᵢ` is zero if and only if every coordinate derivative
`ρ'ᵢ` is zero. The result characterizes exactly when the finite
amplitude contribution to the momentum-variance decomposition
vanishes; it excludes cancellation because each summand is
nonnegative.

**Assumptions:** finite index type `Fin n`; real-valued density
weights and derivative; and strict pointwise positivity
`0 < ρ i`. No normalization of the weights is required.

**Duplicate check:** searched the exact declaration name and
semantic variants for vanishing/zero Fisher information on finite
positive weights. The module previously contained only nonnegativity,
the variance decomposition, and covariance bounds; no equivalent
zero-characterization theorem was found.

**VERIFIED:** Muse confirmed code commit `5223851`; the target
module and full repository build succeeded (Lean 4.19.0 / Mathlib 4.19.0,
exit 0, zero errors).

---

## 有限 Schrödinger resolvent の厳密エネルギー収支 (2026-12-27)

Added `finiteWeightedGraphP123Schrodinger_resolvent_energy_identity`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. For a candidate
solution of the finite weighted-graph Schrödinger equation, the source
pairing `∑ i, f i * x i` equals the full on-site-plus-shift quadratic
energy plus one half of the weighted edge-difference energy. This
specializes the already established quadratic-form decomposition to
the actual resolvent equation and records the exact source-to-energy
balance.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric
weighted-graph structure; real shift `c); real fields `x,f`; and
the explicit coordinatewise equation
`c*x i + (G.potential i*x i + Lx i) = f i`. No sign condition on
the potential, shift, source, or solution, no connectedness, and no
positive lower bound on edge weights is required. The statement is
conditional on a candidate solution and makes no existence claim.

**Duplicate check:** searched the exact proposed declaration name
and semantic variants for finite Schrödinger resolvent energy balance
and source-solution pairing identities. The existing
`finiteWeightedGraphP123Schrodinger_quadratic_eq_potential_add_edge_energy`
is an operator quadratic-form identity for arbitrary fields; it does
not substitute the resolvent equation or express the result as a
source pairing. No equivalent resolvent energy-balance declaration
was found.

**VERIFIED:** Muse confirmed code commit `9ee9158`; the target
module and full repository build succeeded (Lean 4.19.0 / Mathlib 4.19.0,
exit 0, zero errors).

---

## 有限 Schrödinger resolvent の入力・ポテンシャル同時比較原理 (2026-12-27)

Added `finiteWeightedGraphP123Schrodinger_resolvent_joint_monotone`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. For two finite
weighted-graph Schrödinger equations with the same shift and
pointwise-identical edge weights, if both the on-site potential and
the source for the larger potential are ordered upward, then the
corresponding solution for the larger operator/source is pointwise
no larger. The proof writes the difference equation with the
nonnegative source
`(f-g) + (W.potential-G.potential)*y` and applies the existing
positivity-preservation theorem.

**Assumptions:** finite vertex type `Fin n`; two existing graph
structures with pointwise identical symmetric nonnegative edge
weights; fixed real shift `c`; pointwise
`G.potential i ≤ W.potential i`; `0 < c + G.potential i`
at every vertex; pointwise ordered sources `g i ≤ f i` with
`g i ≥ 0`; and candidate solutions of both coordinatewise
Schrödinger equations. No connectedness or uniform positive
edge-weight lower bound is required. This is conditional on the
two candidate solutions and asserts no existence result.

**Duplicate check:** searched the exact proposed declaration name,
source-monotonicity and joint-comparison name variants, and semantic
queries for finite graph Schrödinger comparison under ordered
potentials and forcing. Existing Laplacian source monotonicity and
Schrödinger potential monotonicity each vary only one input; no
equivalent joint comparison theorem was found.

**VERIFIED:** Muse confirmed the target module and the full repository build
at commit `c592ed1` (Lean 4.19.0 / Mathlib 4.19.0), exit 0 with no errors.

---

## 有限重み付きグラフ Schrödinger resolvent のポテンシャル比較原理 (2026-12-27)

Added `finiteWeightedGraphP123Schrodinger_resolvent_potential_monotone` to
`CRPCRD/FiniteGraphSchrodingerPropagation.lean`. For two finite
weighted-graph Schrödinger operators with the same graph Laplacian,
shift, and nonnegative source, increasing the on-site potential
pointwise decreases any corresponding solution pointwise. The proof
uses positivity preservation for the higher-potential solution, then
applies the minimum principle to the difference equation with source
`(W.potential - G.potential) * y`.

**Assumptions:** finite vertex type `Fin n`; two existing graph
structures with pointwise identical symmetric nonnegative edge
weights and respective real potentials; fixed real shift `c`; pointwise
`G.potential i ≤ W.potential i`; `0 < c + G.potential i` at
every vertex (which implies strict positivity for `W)); a common
pointwise nonnegative source; and candidate solutions of both
coordinatewise equations. No connectedness or uniform positive
edge-weight lower bound is required. The theorem is conditional on
both solutions and makes no new existence claim.

**Duplicate check:** searched the exact proposed declaration name,
potential-monotonicity variants, and finite graph Schrödinger
resolvent comparisons with ordered potentials and a common
nonnegative source. Existing shift-monotonicity compares different
scalar shifts for one fixed potential; existing source monotonicity
compares different sources for one fixed operator. Neither compares
two ordered on-site potentials. No equivalent theorem was found.

**VERIFIED:** Muse confirmed `CRPCRD.FiniteGraphSchrodingerPropagation`
at commit `def64dd` (Lean 4.19.0 / Mathlib 4.19.0), exit 0 with no errors.

---

## 非定数ポテンシャルを持つ有限 Schrödinger resolvent の存在・一意性 (2026-12-27)

Added `finiteWeightedGraphP123Schrodinger_resolvent_existsUnique`
and the linear operator representation
`finiteWeightedGraphP123SchrodingerOperatorLinearMap` to
`CRPCRD/FiniteGraphSchrodingerPropagation.lean`. For every real
source on a finite weighted graph, there is exactly one real field
solving the coordinatewise equation
`(c I + V + L)x = f`, provided the total diagonal coefficient
`c + Vᵢ` is strictly positive at every vertex. The proof turns the
coordinate operator into a linear endomorphism, obtains injectivity
from the existing positivity-based uniqueness theorem, and uses
finite-dimensional injective-implies-surjective to establish
existence.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric,
nonnegative weighted-graph structure and its fixed real on-site
potential; a real shift `c` with `0 < c + G.potential i` at every
vertex; and an arbitrary real source `f`. No connectedness or
uniform positive lower bound on edge weights is required. This is
finite-dimensional existence and uniqueness only; no continuum or
infinite-dimensional claim is made.

**Duplicate check:** searched the exact proposed declaration name
and semantic variants for surjectivity, bijectivity, or existence of
solutions to the finite Schrödinger resolvent with nonconstant
potential. The existing
`finiteWeightedGraphP123Schrodinger_resolvent_unique` proves only
uniqueness conditional on candidate solutions; it does not establish
existence for arbitrary sources. No equivalent existence theorem or
operator-bijectivity result was found.

**UNVERIFIED:** code commit `bb1af3e` and this audit entry are
pushed to `main`. Muse's Lean 4.19.0 / Mathlib 4.19.0 build is
pending. No local build or GitHub Actions were run.

---

## 非定数ポテンシャルを持つ有限 Schrödinger resolvent の Dirichlet エネルギー評価 (2026-12-27)

Added `finiteWeightedGraphP123Schrodinger_resolvent_dirichlet_energy_bound`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. If
`c + G.potential i ≥ μ > 0` at every vertex and
`(c I + V + L)x = f`, then
`μ * (1/2) Σᵢⱼ κ(i,j)(xᵢ-xⱼ)² ≤ Σᵢ fᵢ²`.
This controls the graph-gradient energy of the solution in the
presence of a possibly nonconstant on-site potential.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric,
nonnegative weighted-graph structure and fixed real on-site
potential; `μ > 0` and the pointwise coercivity condition
`μ ≤ c + G.potential i`; real fields `x,f`; and the explicit
coordinatewise Schrödinger equation. No connectedness or positive
lower bound on edge weights is required. The result is conditional
on a candidate solution and asserts no existence or invertibility.

**Duplicate check:** searched the exact proposed declaration name
and semantic variants for a finite Schrödinger resolvent Dirichlet
energy estimate with a pointwise lower bound on the total diagonal
coefficient. Existing results include the quadratic-form identity,
the quadratic-form lower bound, the L² resolvent estimate, and the
zero-potential Laplacian Dirichlet-energy bound; none states this
potential-dependent source-to-edge-energy estimate.

**UNVERIFIED:** code commits `0cddec4` and `77324a8`, and this
audit entry, are pushed to `main`. Muse's Lean 4.19.0 /
Mathlib 4.19.0 build is pending. No local build or GitHub Actions
were run.

---

## 非定数ポテンシャルを持つ有限 Schrödinger resolvent の重み付き総量収支 (2026-12-27)

Added `finiteWeightedGraphP123Schrodinger_resolvent_total_mass`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. Summing the
coordinate equations and cancelling the symmetric graph Laplacian
gives the exact balance
`Σᵢ (c + G.potential i) xᵢ = Σᵢ fᵢ`. Unlike the existing
constant-shift Laplacian identity, the total solution mass is
weighted by the vertex-dependent diagonal coefficient.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric
weighted-graph structure; the fixed real on-site potential; arbitrary
real `c` and real fields `x,f`; and the explicit coordinatewise
Schrödinger equation. No sign condition on `c`, the potential, or
the source, no connectedness, and no positive edge-weight lower
bound are required. The statement is conditional on a candidate
solution and makes no existence or invertibility claim.

**Duplicate check:** searched the exact proposed declaration name
and semantic variants for the weighted total-mass balance of a
finite Schrödinger resolvent with nonconstant on-site potential.
The existing `finiteWeightedGraphP123Laplacian_resolvent_total_mass`
only gives the unweighted identity for `c I + L`; the existing
Schrödinger quadratic-form identity is an energy identity, not this
summed coordinate balance. No equivalent declaration was found.

**VERIFIED:** Muse confirmed commit `05f200c`; module
`CRPCRD.FiniteGraphSchrodingerPropagation` succeeded (exit 0,
zero errors).

---

## 有限重み付きグラフ Schrödinger resolvent の coercive L² 評価 (2026-12-27)

Added `finiteWeightedGraphP123Schrodinger_resolvent_l2_bound`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. For a real
on-site potential and a candidate solution of
`(c I + V + L)x = f`, it proves
`μ² Σᵢ xᵢ² ≤ Σᵢ fᵢ²` whenever `μ > 0` and
`μ ≤ c + Vᵢ` at every vertex. This is an L² stability estimate
for the finite discrete Schrödinger resolvent with nonconstant
potential; it extends the zero-potential shifted-Laplacian estimate.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric,
nonnegative weighted-graph structure; real `c` and `μ` with
`μ > 0`; the pointwise coercivity condition
`μ ≤ c + G.potential i`; real fields `x,f`; and the explicit
coordinatewise equation
`c*x i + (G.potential i*x i + Lx i) = f i`.
No connectedness or positive lower edge-weight bound is required.
The theorem is conditional on the displayed solution and asserts
no existence result.

**Duplicate check:** searched the exact proposed theorem name and
semantic variants for a finite weighted-graph Schrödinger resolvent
L² estimate with a pointwise lower bound on the total diagonal
potential. The existing quadratic-form lower bound is not a
resolvent estimate, and the existing Laplacian resolvent L² theorem
has no on-site potential. No equivalent declaration was found.

**UNVERIFIED:** code and this audit entry are pushed to `main`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending. No local build
or GitHub Actions were run.

---

## 有限重み付きグラフ resolvent のシフト係数に関する単調性 (2026-12-27)

Added `finiteWeightedGraphP123Laplacian_resolvent_shift_monotone`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. For a
coordinatewise nonnegative source, if candidate solutions satisfy
`(c I + L)x = f` and `(d I + L)y = f` with `0 < c ≤ d`,
then `y i ≤ x i` at every vertex. Thus increasing the positive
identity shift decreases the resolvent solution pointwise.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric,
nonnegative weighted-graph structure; `0 < c ≤ d`; a pointwise
nonnegative source; and both explicit coordinatewise resolvent
equations. No connectedness or uniform positive edge-weight lower
bound is required. The result is conditional on the two candidate
solutions and does not assert existence.

**Duplicate check:** searched the exact proposed declaration name,
the repository's resolvent declarations, and semantic variants for
comparison of solutions at different positive shifts. The existing
`finiteWeightedGraphP123Laplacian_resolvent_monotone` compares
different ordered sources at one fixed shift; it does not compare
different shifts for a common source. No equivalent shift-monotonicity
theorem was found.

**UNVERIFIED:** code and this audit entry are pushed to `main`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending. No local build
or GitHub Actions were run.

---

## 有限重み付きグラフ resolvent の L² 入力摂動安定性 (2026-12-27)

Added `finiteWeightedGraphP123Laplacian_resolvent_l2_difference_bound`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. For two
candidate solutions x and y of the same shifted graph resolvent with
sources f and g, respectively, the theorem proves
`c² Σᵢ (xᵢ-yᵢ)² ≤ Σᵢ (fᵢ-gᵢ)²`. Thus the solution map is
quantitatively 1/c-Lipschitz in the finite Euclidean norm, whenever
the two solutions are given.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric,
nonnegative weighted-graph structure; a common shift `c > 0`;
real-valued fields x, y, f, and g; and both explicit coordinatewise
resolvent equations. No connectedness, uniform positive edge-weight
lower bound, or separate existence premise is required. The result
is conditional on the two candidate solutions.

**Duplicate check:** searched the exact proposed declaration name
and semantic variants for L² stability of the difference of two
finite graph resolvent solutions under source perturbation. No
matching theorem was found. The existing single-solution L² bound
does not state this two-source perturbation estimate.

**UNVERIFIED:** code commit `ceb2642` and this audit entry are
pushed to `main`. Muse's Lean 4.19.0 / Mathlib 4.19.0 build is
pending. No local build or GitHub Actions were run.

---

## 任意の有限完全ペアリング singlet の厳密な support 条件 (2026-12-27)

Added `finiteQubitPerfectPairingSinglet_ne_zero_iff` to
`CRPCRD/FiniteQubitLadderOperators.lean`. It characterizes the
computational-basis support of an arbitrary oriented perfect-pairing
singlet: a coefficient is nonzero if and only if every paired pair
of endpoints carries opposite bits. This is an exact support
selection rule for arbitrary finite pairings, not only adjacent
standard pairs.

**Assumptions:** a finite site set of size `2*k`, an existing
`FiniteQubitPerfectPairing k`, and a computational-basis bit string.
The pairing's oriented endpoint equivalence is used explicitly. No
normalization, noncrossing condition, or continuum/infinite-dimensional
assumption is introduced.

**Duplicate check:** before implementation, searched the exact
proposed declaration name and semantically equivalent arbitrary
perfect-pairing support criteria; no matching declaration was found.
The existing `finiteQubitStandardPairingSinglet_ne_zero_iff` covers
only the standard adjacent pairing.

**VERIFIED:** Muse confirmed code commit `169a39f`; module
`CRPCRD.FiniteQubitLadderOperators` succeeded (exit 0, zero errors),
and the full repository build succeeded. The proof corrections are
included in `169a39f`.

---

## 任意の有限完全ペアリング singlet の成分ノルム二分法 (2026-12-27)

finiteQubitPerfectPairingSinglet_component_normSq_zero_or_one を
FiniteQubitLadderOperators.lean に追加した。任意の有限完全ペアリング
P と計算基底 bit-string x に対し、非正規化 singlet 成分の複素ノルム二乗が
0 または 1 であることを示す。既存の標準隣接ペアリング版の結果を、
finiteQubitPerfectPairingSinglet_eq_relabelled_standard が与える
有限サイト置換を通して一般のラベル付き・向き付きペアリングへ移した。

仮定は有限サイト数 2k、既存の FiniteQubitPerfectPairing k 構造、
およびその定義済み singlet 成分のみ。連続テンソル積や無限次元主張は含まない。
実装前に GitHub code search で定理名および「任意 perfect pairing singlet component norm」
相当の同内容を検索し、同一結果が存在しないことを確認した。標準隣接ペアリングの
既存定理とは対象範囲が異なる。

**UNVERIFIED:** code commit 8f41654 を main に push 済み。
Muse の Lean 4.19.0 / Mathlib 4.19.0 ビルド待ち。ローカルビルドと
GitHub Actions は実行していない。

---

## 有限重み付きグラフ resolvent の Dirichlet エネルギー評価 (2026-12-27)

Added `finiteWeightedGraphP123Laplacian_resolvent_dirichlet_energy_bound`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. For a solution
of `(c I + L)x = f` with `c > 0`, it proves
`c * (1/2) Σᵢⱼ κ(i,j)(xᵢ-xⱼ)² ≤ Σᵢ fᵢ²`.
This controls the graph-gradient energy of the resolvent solution
directly by the source's squared Euclidean norm.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric,
nonnegative weighted-graph structure; `c > 0`; real fields `x,f`;
and the explicit coordinatewise resolvent equation. No connectedness,
uniform positive lower edge-weight bound, or separate existence
premise is required. The statement is conditional on a candidate
solution.

**Scope:** a finite-dimensional discrete resolvent energy estimate.
It does not claim an infinite-dimensional regularity theorem or a
continuum limit.

**Duplicate check:** searched the repository for the exact proposed
name and for resolvent Dirichlet-energy / gradient-bound variants;
no matching theorem was found. The proof uses the existing L²
resolvent estimate and exact energy identity.

**UNVERIFIED:** code commit `5e44218` and this audit entry are pushed
to `main`; Muse's Lean 4.19.0 / Mathlib 4.19.0 module build is
pending. No local build or GitHub Actions were run.

---

## 有限重み付きグラフ resolvent の総量収支恒等式 (2026-12-27)

Added `finiteWeightedGraphP123Laplacian_resolvent_total_mass` to
`CRPCRD/FiniteGraphSchrodingerPropagation.lean`. Summing the
coordinate equations for `(c I + L)x = f` cancels the Laplacian
contribution by symmetry of the edge weights and yields the exact
balance `c * Σᵢ xᵢ = Σᵢ fᵢ`. This identifies how the shift term
controls the total solution mass, independently of graph topology.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric
weighted-graph structure; arbitrary real `c` and real fields `x,f`;
and the explicit coordinatewise resolvent equation. No positivity of
`c` or `f`, connectedness, strict edge-weight lower bound, or
separate existence premise is imposed. The result is conditional on
a candidate solution.

**Scope:** an exact finite discrete total-mass balance. It is not an
infinite-dimensional trace or continuum conservation theorem.

**VERIFIED:** Muse confirmed audit commit `45a2913`; module
`CRPCRD.FiniteGraphSchrodingerPropagation` succeeded (exit 0, zero
errors).

---

## 有限重み付きグラフ resolvent の最大値ノルム評価 (2026-12-27)

Added `finiteWeightedGraphP123Laplacian_resolvent_abs_bound` to
`CRPCRD/FiniteGraphSchrodingerPropagation.lean`. For a solution of
`(c I + L)x = f` with `c > 0`, a uniform source bound
`|f i| ≤ M` implies the coordinatewise estimate
`|x i| ≤ M / c`. The proof compares the solution with the two
constant barrier solutions using the already established resolvent
order-preservation theorem.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric,
nonnegative weighted-graph structure; `c > 0`; an arbitrary real
bound `M`; the pointwise source bound `|f i| ≤ M`; and the explicit
coordinatewise resolvent equation. No connectedness, positive lower
bound on edge weights, or separate existence assumption is used.
The statement is conditional on a candidate solution.

**Scope:** a finite discrete maximum-norm resolvent estimate. It is
not an infinite-dimensional or continuum operator theorem, and makes
no claim about sharpness beyond the displayed bound.

**VERIFIED:** Muse confirmed code commit `0ea8d17`; module
`CRPCRD.FiniteGraphSchrodingerPropagation` succeeded (exit 0, zero
errors), and the full repository build succeeded.

---

## 有限重み付きグラフ resolvent の厳密エネルギー収支 (2026-12-27)

Added `finiteWeightedGraphP123Laplacian_resolvent_energy_identity`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. Pairing a
solution of the coordinatewise equation
`(c I + L)x = f` with `x` gives the exact identity
`c Σᵢ xᵢ² + 1/2 Σᵢⱼ κ(i,j)(xᵢ-xⱼ)² = Σᵢ xᵢ fᵢ`.
This exposes the resolvent's mass-plus-Dirichlet-energy balance,
rather than only its order or uniqueness properties.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric
weighted-graph structure (including nonnegative couplings); arbitrary
real `c`, fields `x,f`; and the explicit coordinatewise resolvent
equation. No positivity of `c` or `f`, connectedness, invertibility,
or existence premise is added. The theorem is conditional on a
candidate solution.

**Scope:** an exact finite-dimensional algebraic energy identity.
For `c > 0` and `f ≥ 0`, the existing positivity results can be
combined with it, but this theorem alone does not claim a continuum
resolvent estimate or an operator-norm bound.

**VERIFIED:** Muse confirmed commit `7da6bb7`; module
`CRPCRD.FiniteGraphSchrodingerPropagation` succeeded (exit 0,
zero errors).

---

## 既存の有限完全重み付きグラフの平均ゼロ coercivity 定理の監査整理 (2026-12-27)

今回追加した重複宣言は削除した。対象は既存の
`finiteWeightedGraphP123Laplacian_meanZero_coercivity`
(`CRPCRD/FiniteGraphSchrodingerPropagation.lean`) であり、新規定理ではない。
既存定理は平均ゼロ条件を満たす有限実数値場について、完全グラフの
各異頂点結合に一様な正の下限を仮定し、ラプラシアン二次形式が
ユークリッド二乗ノルムを下から評価する。

**既存定理の仮定:** 有限頂点集合 `Fin n`、既存の対称・非負重み付き
グラフ構造、`κ₀ > 0`、全ての異なる頂点対について
`κ₀ ≤ G.kappa i j`、および `∑ i, x i = 0`。
定理文には任意のアンカー頂点 `a` も引数として現れるが、
結論の評価はアンカーに依存しない。定数 `κ₀ / 2` は鋭い定数とは主張しない。

**範囲:** 有限次元の完全・一様 coercive グラフに対する Poincaré 型評価。
一般の疎な連結グラフや連続系の Poincaré 不等式は含まない。

**状態:** 既存定理を参照する監査記録のみ更新。今回の重複コードは削除済み。
Muse は commit `c3aa196` で対象モジュールと全体ビルドの成功（exit 0、エラー0）を確認済み。
GitHub Actions は未使用。

---

## 有限非可換 path spur 同値による輸送不変性 (2026-12-27)

Added `FiniteGroupPathSpurEquiv`,
`discretePathEndpoint_eq_of_spur_equiv`, and
`groupPathTransport_eq_of_spur_equiv` to
`CRPCRD/GeneralGroupPathLaws.lean`. The relation is generated by
reflexivity, insertion or deletion of an immediately reversed edge
pair at any finite path position, and finite transitive composition.
The theorem proves that an arbitrary finite sequence of these local
reductions preserves both the path endpoint and the ordered
non-Abelian transport.

**Assumptions:** a group-valued edge transport on an arbitrary vertex
type, with the explicit reverse-edge law
`A y x = (A x y)⁻¹` for transport invariance. Paths are finite lists;
no commutativity, closed-path premise, graph connectivity, or gauge
choice is assumed. Endpoint invariance itself does not require the
group or edge-transport assumptions.

**Scope:** invariance under the equivalence generated by finite
internal spur insertions/deletions only. It does not identify paths
under arbitrary homotopy or prove continuum/non-Abelian Stokes results.

**UNVERIFIED:** code and this audit entry are pushed to `main`;
Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending. No local build
or GitHub Actions were run.

---

## 有限非可換 path transport の内部 spur 消去 (2026-12-27)

Added `groupPathTransport_cancel_internal_spur` to
`CRPCRD/GeneralTransportedRelationalComparison.lean`. For an
arbitrary group-valued edge transport, inserting an edge followed
immediately by its inverse at an internal path vertex leaves the
ordered finite-path transport unchanged. The proof preserves the
noncommutative multiplication order.

**Assumptions:** a group `G`, an arbitrary vertex type, a
group-valued edge transport `A`, and the explicit reverse-edge
condition `A y x = (A x y)⁻¹`; the prefix, suffix, and inserted
vertex are arbitrary. No commutativity, closed-path condition,
graph finiteness beyond the finite lists, or gauge choice is assumed.

**Scope:** elementary spur cancellation for finite non-Abelian
transport. It does not establish invariance under arbitrary path
homotopy, smooth deformation, or a continuum non-Abelian Stokes
theorem.

**VERIFIED:** Muse confirmed commit `47e61b6`; module
`CRPCRD.GeneralGroupPathLaws` and the full repository build
succeeded (exit 0, zero errors). No GitHub Actions were run.
---

## 有限 path holonomy の内部 spur 挿入不変性 (2026-12-27)

Added `discretePathHolonomy_cancel_internal_spur` to
`CRPCRD/FinitePullbackConnection.lean`. Inserting an immediately
reversed edge pair at any internal vertex leaves the U(1)-valued
holonomy of a finite path unchanged. This is a finite path-reduction
invariance result, not merely the zero transport of the spur itself.

**Assumptions:** an arbitrary vertex type, a real-valued discrete
edge connection satisfying antisymmetry `A y x = -A x y`, and
arbitrary finite prefix and suffix lists plus the inserted vertex.
No closed-path, graph finiteness, or field-equation assumption is
required.

**Scope:** invariance under this elementary spur insertion for
finite Abelian paths. It does not establish invariance under general
homotopy, non-Abelian path reduction, or continuum deformation.

**VERIFIED:** Muse confirmed commit `51fd41d`; module
`CRPCRD.FinitePullbackConnection` and the full repository build
succeeded (exit 0, zero errors).

---

## 有限 path holonomy の経路反転に対する逆元則 (2026-12-27)

Added `discretePathHolonomy_reverse_mul` to
`CRPCRD/FinitePullbackConnection.lean`. Reversing a finite path
changes its U(1)-valued holonomy to the multiplicative inverse of
the forward holonomy, stated as the product-equals-one identity.

**Assumptions:** an arbitrary vertex type, a real-valued discrete
edge connection satisfying antisymmetry
`A y x = -A x y`, and an arbitrary finite vertex list. No
closed-path condition, graph finiteness, or field equation is needed.

**Scope:** inverse law for exponentiated Abelian transport along
finite combinatorial paths. It does not establish non-Abelian
path-ordering or continuum parallel transport.

**UNVERIFIED:** code and this audit entry are pushed to `main`;
Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending. No local build
or GitHub Actions were run.

---

## 有限 path holonomy の concatenation composition law (2026-12-27)

Added `discretePathHolonomy_append` to
`CRPCRD/FinitePullbackConnection.lean`. The U(1)-valued holonomy
of a concatenated finite path is the product of the holonomies of
its two segments, with the second segment based at the endpoint of
the first. This is the multiplicative composition law for finite
Abelian parallel transport.

**Assumptions:** an arbitrary vertex type, a real-valued discrete
edge connection, and two finite vertex lists. No edge antisymmetry,
closed-path condition, gauge choice, graph finiteness, or field
equation is required.

**Scope:** exact composition for exponentiated additive transport
along finite combinatorial paths. It does not establish
non-Abelian path ordering, continuum parallel transport, or a
continuum limit.

**UNVERIFIED:** code and this audit entry are pushed to `main`;
Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending. No local build
or GitHub Actions were run.

---

## Theorem 22.21: 有限閉路 Wilson holonomy の gauge invariance (2026-12-27)

Added `discretePathHolonomy`, `discretePathHolonomy_gauge_covariant`,
and `discreteClosedPathHolonomy_gauge_invariant` to
`CRPCRD/FinitePullbackConnection.lean`. The open-path U(1) holonomy
transforms by the relative gauge phase at its endpoint and startpoint;
for every closed finite vertex path this factor is exactly one, so
the Wilson-loop holonomy is gauge invariant. This extends the
existing triangular-loop identity to arbitrary finite closed paths.

**Assumptions:** an arbitrary vertex type, a real-valued edge
connection, a real vertex gauge parameter, and (for the closed-loop
corollary) the explicit endpoint condition
`discretePathEndpoint start vertices = start`. No edge
antisymmetry, graph finiteness, or field equation is required.

**Scope:** finite combinatorial paths and exact vertex gauge changes.
This does not establish continuum holonomy, curvature integration,
or topological classification of gauge fields.

**UNVERIFIED:** pushed to main; pending Muse build with Lean 4.19.0 /
Mathlib 4.19.0. No local build or GitHub Actions were run.

---

## Theorem 24.1 / Proposition 22.17: 有限 fan 三角形分割の離散 Stokes 恒等式 (2026-12-27)

Added discreteFanCurvature_eq_boundary to
CRPCRD/FiniteSimplicialCurvature.lean. For any finite list of
boundary vertices, the sum of the oriented triangle curvatures in the
fan triangulation based at a chosen anchor equals the circulation
around the resulting closed polygonal path. This extends the existing
quadrilateral diagonal-splitting identities to arbitrary finite
fan-triangulated polygons.

**Assumptions:** an arbitrary vertex type, a real-valued discrete
edge connection, and the explicit antisymmetry condition
A y x = -A x y. The list may contain repeated vertices; no
geometric embedding, nondegeneracy, or positivity assumption is
needed.

**Scope:** a finite combinatorial Stokes identity for this specified
fan triangulation. It does not establish the continuum Stokes theorem,
curvature-flux convergence, or triangulation-independence for general
surfaces.

**UNVERIFIED:** code and this audit entry are pushed to main;
Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending. No local build
or GitHub Actions were run.

---

## §24.1: 有限重み付きグラフ Laplacian の離散 Leibniz 則 (2026-12-27)

Added `finiteWeightedGraphP123Laplacian_product_rule` to
`CRPCRD/FiniteGraphSchrodingerPropagation.lean`. The pointwise
Laplacian of a product is exactly the sum of the two factor-weighted
Laplacians minus the edge correction
`∑ j, κ(i,j) (f(i)-f(j)) (g(i)-g(j))`. This is the finite-graph
product rule needed as an algebraic ingredient for a discrete
density–phase current calculation.

**Assumptions:** finite vertex type `Fin n`; the existing real
edge-weight function; arbitrary real fields `f` and `g`. The
identity is pointwise and does not require connectedness, positivity,
or symmetry of the weights.

**Scope:** exact finite weighted-graph algebra only. This does not
establish the full transverse density–phase shear decomposition,
a discrete Hodge/cross-product identity, or the paper's continuum
current-curl theorem.

**UNVERIFIED:** code and this audit entry are pushed to `main`;
Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending. No local build
or GitHub Actions were run.

---

## §12: 有限重み付きグラフ resolvent の解の一意性 (2026-12-27)

Added `finiteWeightedGraphP123Laplacian_resolvent_unique` to
`CRPCRD/FiniteGraphSchrodingerPropagation.lean`. For a fixed source
and a strictly positive shift, any two real fields satisfying the
same finite weighted-graph resolvent equation are equal. The proof
applies the discrete positivity-preservation result to the difference
in both orders.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric,
nonnegative graph weights; `c > 0`; and two candidate fields
satisfying the same coordinatewise equation. No connectedness or
uniform positive lower edge-weight bound is needed. This is
conditional uniqueness only; no existence claim is made.

**Scope:** injectivity of the shifted finite weighted-graph
resolvent on real fields. No infinite-dimensional or continuum
operator result is claimed.

**UNVERIFIED:** code and this audit entry pushed to `main`;
Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending. No local build
or GitHub Actions were run.

---

## §12: 有限連結重み付きグラフ resolvent の厳密正値性 (2026-12-26)

Added `finiteWeightedGraphP123Laplacian_resolvent_pos_of_connected`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. For a solution
of `(c I + L)x = f), if the source is nonnegative and positive at
at least one vertex, then positive-edge connectivity forces the
solution to be strictly positive at every vertex. The proof propagates
a hypothetical zero along positive edges and contradicts the positive
source.

**Assumptions:** finite vertex type; the existing symmetric
nonnegative graph weights; `c > 0`; a coordinatewise nonnegative
source with at least one strictly positive coordinate; a solution of
the displayed resolvent equation; and positive-edge connectivity
between every pair of vertices. No uniform positive lower bound on
edge weights is assumed.

**Scope:** strict positivity for the shifted resolvent on a connected
finite weighted graph only. No continuum or infinite-dimensional
maximum principle is claimed.

**UNVERIFIED:** code pushed to `main` in commit `d96157b`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending. No local build
or GitHub Actions were run.

---

## §8.28–8.29: 有限 spectrum-broadcast 状態の pointer 周辺分布 (2026-12-26)

Added `finiteSpectrumBroadcastGlobalMatrix_pointerMarginal` to
`CRPCRD/FinitePointerSpectrumBroadcast.lean`. Summing the global
pointer × fragment-coordinate matrix over every joint fragment basis
coordinate gives the diagonal classical pointer weight; off-diagonal
pointer entries vanish. Thus tracing out all finite fragment
coordinates recovers exactly the prescribed pointer distribution.

**Assumptions:** finite pointer and fragment index types; the existing
`FiniteSpectrumBroadcastDensityData` structure, including
nonnegative normalized branch weights and trace-one positive local
mixed record states. The local records may be arbitrary mixed states
and their support projectors need not exhaust each fragment space.

**Scope:** the finite product-coordinate global state defined in this
module. This is the pointer marginal identity for that construction,
not an infinite-dimensional partial-trace theorem or a proof of the
full general spectrum-broadcast theorem.

**UNVERIFIED:** code pushed to `main` in commit `085cb08`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 module build is pending. No local
build or GitHub Actions were run.

---

## §8: 逐次有限 Kraus 測定の条件付き確率連鎖則 (2026-12-26)

Added `finiteGeneralKrausInstrumentSequentialOutcomeProbability_chain`
to `CRPCRD/FiniteGeneralKrausInstrument.lean`. The joint probability
of selecting outcome k in the first instrument and j in the second
equals the first outcome probability multiplied by the second
instrument's outcome probability on the normalized conditional state
after the first outcome.

**Assumptions:** two finite Kraus instruments with their existing
completeness identities; finite outcome and Kraus-index types with
decidable equality; a finite density input; and strictly positive
probability for the selected first-stage outcome. The strict
positivity assumption is needed to define the normalized conditional
state. No additional assumption is made on the second-stage outcome.

**Scope:** two sequential finite-dimensional discrete instruments.
Zero-probability first-stage branches are excluded from the conditional
formula; no continuous-outcome or infinite-dimensional result is
claimed.

**UNVERIFIED:** code pushed to `main` in commit `71697c6`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 module build is pending. No
local build or GitHub Actions were run.

---

## §9.4: 有限 implicit-midpoint 更新の重み付き内積保存 (2026-12-26)

Added `finiteModeCoupling_implicitMidpoint_spectralInner_eq` to
`CRPCRD/FiniteSpectralSectors.lean`. Two states advanced by the same
implicit-midpoint update preserve their weighted spectral inner
product. This strengthens the existing weighted-energy conservation
identity to pairings of distinct states.

**Assumptions:** finite real coordinate space `Fin n`; a real
skew-symmetric coupling matrix; the explicit spectral block condition
that couplings between unequal spectral weights vanish; a common
arbitrary real step size; and both coordinatewise update equations.
No solvability premise, positivity of spectral weights, or step-size
restriction is assumed.

**Scope:** finite discrete-mode weighted inner-product conservation
only. No continuum evolution or infinite-dimensional result is
claimed.

**UNVERIFIED:** code pushed to `main` in commit `bd97647`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 module build is pending. No
local build or GitHub Actions were run.

---

## §9.4: 有限 implicit-midpoint 更新の内積保存 (2026-12-26)

Added `finiteModeCoupling_implicitMidpoint_inner_eq` to
`CRPCRD/FiniteSpectralSectors.lean`. Two states evolved by the same
implicit-midpoint step for a skew-symmetric finite coupling preserve
their Euclidean inner product. Thus the update preserves pairwise
angles and orthogonality, not only each state's norm.

**Assumptions:** finite real coordinate space `Fin n`; a real
skew-symmetric coupling matrix; a common arbitrary real step size;
and the two explicit coordinatewise implicit-midpoint update
equations. No spectral block-diagonality, step-size restriction,
positivity, or existence premise is assumed; the result is conditional
on the two candidate updates satisfying their equations.

**Scope:** pairwise inner-product preservation for the finite
discrete-time update only. No infinite-dimensional or continuum
evolution theorem is claimed.

**UNVERIFIED:** code pushed to `main` in commit `15a516f`;
Muse's Lean 4.19.0 / Mathlib 4.19.0 module build is pending. No
local build or GitHub Actions were run.

---

## §12: 有限重み付きグラフ resolvent の順序保存 (2026-12-26)

Added `finiteWeightedGraphP123Laplacian_resolvent_monotone`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. If two
coordinatewise ordered source fields are used in the same shifted
finite graph resolvent equation, any corresponding solutions are
ordered coordinatewise as well. The proof applies the already
formalized positivity-preservation result to the difference of the
two solutions.

**Assumptions:** finite vertex set `Fin n`; the existing symmetric,
nonnegative graph weights; a real shift `c > 0`; two arbitrary real
solution fields satisfying their respective coordinatewise resolvent
equations; and the explicit pointwise source order `f i ≤ g i`.
No connectedness, strict edge-weight lower bound, existence theorem,
or uniqueness premise is assumed.

**Scope:** order preservation for the finite shifted graph Laplacian
resolvent only. No infinite-dimensional or continuum comparison
principle is claimed.

**UNVERIFIED:** code pushed to `main` in commit `5f51df7`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 module build is pending. No
local build or GitHub Actions were run.

---

## §16 Proposition 16.3: projector product and range orthogonality (2026-12-26)

Added `finiteCoordinateProjector_comp_eq_zero_iff_ranges_orthogonal`
to `CRPCRD/FiniteProjectorRangeOrthogonality.lean`. This upgrades
the equivalent condition stated using vectors of the form `P x` and
`Q y` to the intrinsic statement that the actual ranges of the two
linear maps are orthogonal if and only if their product is zero.

**Assumptions:** a finite coordinate type `κ`; two existing
`FiniteCoordinateProjector κ` structures, each containing a
complex-linear idempotent map satisfying the stated self-adjointness
law. No completeness of a projector family, state normalization,
positivity of a state, or infinite-dimensional Hilbert-space
assumption is added.

**Scope:** finite complex coordinate spaces and the projector
criterion in Proposition 16.3 only.

**UNVERIFIED:** code and this audit entry pushed to `main`;
Muse's Lean 4.19.0 / Mathlib 4.19.0 module build is pending. No
local build or GitHub Actions were run.

---

## §16 Proposition 16.4: unique Pauli-direction coordinates for traceless Hermitian 2×2 matrices (2026-12-26)

Added `tracelessHermitian_twoByTwo_eq_unique_pauliDirection` and
the coordinate matrix `pauliDirectionMatrix` to
`CRPCRD/SingletCorrelation.lean`. Every traceless Hermitian complex
matrix on a two-coordinate space is represented by exactly one real
three-vector in the explicit Pauli coordinate convention. This
supplies the finite matrix-classification converse to the previously
proved Pauli product identity.

**Assumptions:** the finite index type is exactly `Fin 2`; the first
diagonal entry is real; the lower off-diagonal entry is the complex
conjugate of the upper one; and the trace is zero. The second
diagonal entry is then automatically real. No positivity,
involution, or unit-length condition is assumed. In particular, this
theorem does not claim that the representing vector is unit unless
the additional involution condition is separately established.

**Scope:** exact algebraic classification of traceless Hermitian
2×2 matrices only. No arbitrary-dimensional, infinite-dimensional,
or continuum classification is claimed.

**UNVERIFIED:** code pushed to `main` in commit `a4f23c6`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 module build is pending. No local
build or GitHub Actions were run.

---

## §12: 有限重み付きグラフ resolvent の正値性保存 (2026-12-26)

Added `finiteWeightedGraphP123Laplacian_resolvent_nonneg`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. For the
coordinatewise equation `(c I + L)x = f`, strict positivity of
the shift `c` and nonnegativity of the source `f` imply
coordinatewise nonnegativity of the solution `x`. The proof is a
discrete minimum-principle argument, not a corollary of the existing
quadratic-form estimates.

**Assumptions:** finite vertex set `Fin n`; the existing graph
structure with symmetric nonnegative edge weights; a real shift
`c > 0`; an arbitrary real solution field; and a coordinatewise
nonnegative real source satisfying the displayed resolvent equation.
No connectedness, strict positivity of individual edge weights,
uniform edge-weight lower bound, or potential assumption is needed.

**UNVERIFIED:** code pushed to `main` in commit
`74f5e29`; Muse's Lean 4.19.0 / Mathlib 4.19.0 module build is
pending. No local build or GitHub Actions were run.

---

## §12: 有限重み付きグラフ Schrödinger 二次形式の厳密なエネルギー分解 (2026-12-26)

Added `finiteWeightedGraphP123Schrodinger_quadratic_eq_potential_add_edge_energy`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. The full
quadratic form is identified exactly with the on-site potential
contribution plus one half of the weighted edge-difference energy.
This is an identity, not merely an upper or lower estimate.

**Assumptions:** finite vertex set `Fin n`; the existing graph
structure, which supplies symmetric nonnegative real edge weights
and a real-valued on-site potential; and an arbitrary real field.
No connectedness, completeness, strictly positive edge weights,
potential sign condition, or continuum limit is assumed.

**UNVERIFIED:** code pushed to `main` in commit
`edf7f46`; Muse's Lean 4.19.0 / Mathlib 4.19.0 module build is
pending. No local build or GitHub Actions were run.

---

## §9.4: 有限 implicit-midpoint forcing 安定性の等号条件 (2026-12-26)

Added `finiteModeCoupling_implicitMidpoint_resolvent_forcing_stability_eq_iff`
to `CRPCRD/FiniteSpectralSectors.lean`. The nonexpansive forcing
estimate is an equality exactly when the step size is zero or the
coupling annihilates the difference between the two solution states.
This gives a sharpness criterion, not only an upper bound.

**Assumptions:** finite real coordinate space `Fin n`; a real
skew-symmetric coupling matrix; arbitrary real step size; and two
states satisfying their explicit implicit-midpoint equations for the
given forcing vectors. No nonzero-step, invertibility, spectral
decomposition, or continuum assumption is imposed.

**UNVERIFIED:** theorem pushed to `main` in code commit
`4a8478c`; Muse's Lean 4.19.0 / Mathlib 4.19.0 module build is
pending. No local build or GitHub Actions were run.

---

## §9.2: 有限熱発展のスペクトル帯域によるエネルギー両側評価 (2026-12-26)

Added `finiteModeDirichletEnergy_heat_spectral_band_bound` to
`CRPCRD/FiniteSpectralSectors.lean`. The theorem bounds the evolved
finite Dirichlet energy from below using a uniform upper spectral
bound, and from above using a uniform lower spectral bound:
`exp(-2κtΛ) E(0) ≤ E(t) ≤ exp(-2κtμ) E(0)`.

**Assumptions:** finite coordinate space `Fin n`; nonnegative
damping `0 ≤ κ`; nonnegative time `0 ≤ t`; nonnegative spectral
values; and explicit pointwise spectral bounds
`μ ≤ eigenvalue i ≤ Λ` for every coordinate. No spectral
decomposition beyond the given diagonal model, uniform gap inferred
from graph structure, or continuum limit is claimed.

**VERIFIED:** Muse confirmed `CRPCRD.FiniteSpectralSectors` at
commit `efcbdbd` (exit 0, zero errors). No local build or
GitHub Actions were run.

---

## §9.1: 有限熱エネルギー減衰の等号条件 (2026-12-26)

Added `finiteModeDirichletEnergy_heat_eq_iff_no_active_positive_mode`
to `CRPCRD/FiniteSpectralSectors.lean`. It characterizes equality
between two strictly ordered heat-evolution times: equality holds
exactly when every coordinate has either zero spectral value or zero
initial amplitude. Thus every initially active positive mode forces
strict energy loss, while zero modes and inactive modes contribute
nothing.

**Assumptions:** finite coordinate set `Fin n`; positive damping
`0 < κ`; strictly ordered times `t₁ < t₂`; and nonnegative
spectral values. No uniform spectral gap or continuum limit is claimed.

**UNVERIFIED:** code and this audit entry pushed to `main`;
Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending. No local build
or GitHub Actions were run.

---

## §9: 有限熱発展の厳密なスペクトルエネルギー減衰 (2026-12-26)

Added `finiteModeDirichletEnergy_heat_strict` to
`CRPCRD/FiniteSpectralSectors.lean`. It strengthens the existing
nonincreasing-energy estimate: if at least one mode has a strictly
positive spectral value and a nonzero initial coefficient, then
positive damping makes the total finite spectral Dirichlet energy
strictly smaller at every strictly later time.

**Assumptions:** finite coordinate set `Fin n`; positive damping
`0 < κ`; nonnegative spectral values; `t₁ < t₂`; and an explicit
active mode `i` with `0 < eigenvalue i` and `f i ≠ 0`.
No uniform spectral gap, eigenvalue multiplicity assumption, or
continuum limit is claimed.

**VERIFIED:** Muse confirmed
`CRPCRD.FiniteSpectralSectors` at commit `0061e56`
(exit 0, zero errors); Muse also reported that the full build succeeded.
No local build or GitHub Actions were run.

---

## §9.4: 有限 implicit-midpoint 更新の線形保存量 (2026-12-26)

Added `finiteModeCoupling_implicitMidpoint_linear_invariant`
to `CRPCRD/FiniteSpectralSectors.lean`. The update preserves
`∑ i, c i * x i` whenever the coefficient vector satisfies the
explicit left-kernel condition `∀ j, ∑ i, c i * V i j = 0`.
This is a conserved linear charge for the discrete update, and does
not require skew-symmetry of the coupling matrix.

**Assumptions:** finite coordinate space `Fin n`; real coupling
matrix and arbitrary real step size; a coefficient vector `c`
satisfying the stated left-kernel condition; and a candidate
`xNext` satisfying the implicit-midpoint update equation. No
existence claim, positivity, spectral block decomposition, or
step-size restriction is assumed.

**VERIFIED:** Muse confirmed
`CRPCRD.FiniteSpectralSectors` at commit `016cb55`
(exit 0, zero errors).

---

## §12: 有限疎重み付きグラフの平均ゼロ star-Poincaré 評価 (2026-12-26)

Added `finiteWeightedGraphP123Laplacian_star_meanZero_coercivity`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. A uniformly
positive anchor-star controls deviations from the anchor; the
mean-zero condition then yields a lower bound for the full squared
Euclidean norm by the graph Dirichlet energy.

**Assumptions:** finite vertex set `Fin n`; the existing symmetric,
nonnegative graph weights; a chosen anchor `a`; an explicit
`κ₀ > 0`; every non-anchor vertex has an anchor edge of weight at
least `κ₀`; and the field satisfies `∑ i, x i = 0`. No lower
bound on edges between non-anchor vertices, graph completeness,
connectedness beyond the anchor-star, or continuum limit is assumed.

**VERIFIED:** Muse confirmed the module
`CRPCRD.FiniteGraphSchrodingerPropagation` at commit `f868c4c`
(exit 0, zero errors). No local build or GitHub Actions were run.

---

## §12: 有限重み付きグラフ Schrödinger 伝播の距離依存振幅上界 (2026-12-26)

Added `finiteWeightedGraphP123SchrodingerPropagator_entry_bound`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. This connects
the graph's adjacency/coupling support directly to the quantitative
finite-matrix propagation estimate: an amplitude between vertices at
distance d is bounded by
`exp(|t| M / ℏ) * (|t| M / ℏ)^d / d!`.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric,
nonnegative weighted graph; a distance-like function with zero
diagonal and triangle inequality; every adjacent pair has distance at
most one; `ℏ > 0`; and the explicit L-infinity induced matrix-norm
bound `‖H‖ ≤ M` for the graph's scaled Hamiltonian generator. The
result does not assume connectedness or uniform positive edge weights.

**Scope:** quantitative finite/discrete propagation bound only. The
norm bound `M` is an explicit hypothesis, not an inferred degree or
potential estimate. No regular-lattice continuum limit is claimed.

**VERIFIED:** Muse confirmed commit `19e0366` for
`CRPCRD.FiniteGraphSchrodingerPropagation` (exit 0, zero errors),
and reported that the full build also succeeded. No local build or
GitHub Actions were run.

---

## §12: 有限重み付きグラフ Schrödinger 作用素の二次形式上界 (2026-12-26)

Added `finiteWeightedGraphP123Schrodinger_quadratic_upper_bound`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. The theorem
bounds the full finite Schrödinger quadratic form above by
`(v₁ + 2D) * ‖x‖²`, combining a pointwise upper bound on the
on-site potential with a weighted-degree upper bound on the graph
Laplacian. It applies to sparse graphs and nonuniform edge weights.

**Assumptions:** finite vertex type `Fin n`; the graph's existing
symmetric, nonnegative real couplings; a pointwise potential bound
`G.potential i ≤ v₁`; an explicit `D ≥ 0`; and the pointwise
weighted-degree bound `∑ j, G.kappa i j ≤ D`. The field is arbitrary.
No connectedness, completeness, or positive lower edge-weight bound
is assumed.

**Scope:** finite-dimensional real quadratic-form upper bound for the
discrete weighted-graph Schrödinger operator. No infinite-dimensional
spectral theorem or continuum estimate is claimed.

**UNVERIFIED:** code and this audit entry pushed to `main`;
Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending. No local build
or GitHub Actions were run.

---

## §12: 有限重み付きグラフ Schrödinger 作用素の二次形式下界 (2026-12-26)

Added `finiteWeightedGraphP123Schrodinger_quadratic_lower_bound`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. The theorem
shows that a pointwise lower bound (V_i \ge v₀) on the on-site
potential gives the same lower bound (v₀ \|x\|²) for the full
finite Schrödinger quadratic form, because the graph Laplacian
contributes a nonnegative Dirichlet energy.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric,
nonnegative graph couplings; an explicit real lower bound
`v₀ ≤ G.potential i` at every vertex; and an arbitrary real field.
No connectedness, completeness, positive lower edge-weight bound,
or spectral-gap assumption is needed.

**Scope:** finite-dimensional real quadratic-form lower bound for
the discrete weighted-graph Schrödinger operator. It does not assert
an infinite-dimensional spectral theorem or a continuum lower-bound
result.

**VERIFIED:** Muse confirmed commit `9a75244` for
`CRPCRD.FiniteGraphSchrodingerPropagation` (exit 0, zero errors).
No local build or GitHub Actions were run.

---

## §12: 有限重み付きグラフ Laplacian の双線形 Dirichlet 形式 (2026-12-26)

Added `finiteWeightedGraphP123Laplacian_bilinear_eq_half_edge_energy`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. For arbitrary
real fields x and y, the pairing of x with the weighted graph
Laplacian applied to y equals one half of the symmetric sum of edge
differences. This is the bilinear Dirichlet-form identity and yields
the finite self-adjointness relation by swapping x and y.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric
real coupling weights. Nonnegativity, strict positivity, connectedness,
and any degree bound are not needed for this identity. Both fields are
arbitrary real-valued functions.

**Scope:** finite weighted graphs and the discrete Laplacian only.
No infinite-dimensional operator or continuum statement is claimed.

**VERIFIED:** Muse confirmed commit `0d66799` for
`CRPCRD.FiniteGraphSchrodingerPropagation` (exit 0, zero errors).
No local build or GitHub Actions were run.

---

## §12: 有限重み付きグラフの劣調和関数に対する強最大値原理 (2026-12-26)

Added `finiteWeightedGraphP123Laplacian_superharmonic_strong_maximum_principle`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. If the
weighted graph Laplacian is nonpositive at every vertex, a global
maximum forces the field to be constant on the positive-weight
connected component of the maximizing vertex. This extends the
harmonic strong maximum principle from equality of the Laplacian to
the one-sided superharmonic inequality.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric,
nonnegative graph weights; the pointwise inequality
`finiteWeightedGraphP123LaplacianAction G x v ≤ 0` at every vertex;
and a global maximum at the selected vertex. The conclusion is only
on its positive-weight connected component. No completeness, global
connectedness, or uniform positive lower edge bound is assumed.

**Scope:** finite sparse weighted graphs and the discrete Laplacian
only. No infinite-graph or continuum maximum principle is claimed.

**VERIFIED:** Muse confirmed commit `bc90fa7` for
`CRPCRD.FiniteGraphSchrodingerPropagation` (exit 0, zero errors).
No local build or GitHub Actions were run.

---

## §12: 有限重み付きグラフの連結成分上の強最大値原理 (2026-12-26)

Added `finiteWeightedGraphP123Laplacian_strong_maximum_principle` to
`CRPCRD/FiniteGraphSchrodingerPropagation.lean`. A real-valued
function that is harmonic at every vertex and attains a global maximum
at one vertex is constant on the entire component generated by
strictly positive edge weights. This strengthens the existing
single-vertex maximum principle, which only concluded equality at
direct positive-weight neighbors.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric,
nonnegative graph weights; harmonicity of the field at every vertex;
and a global maximum at the selected vertex. The conclusion is only
on that vertex's positive-weight connected component. No graph
completeness, uniform positive lower edge bound, or connectedness of
the whole graph is assumed.

**Scope:** finite sparse weighted graphs and discrete Laplacians only.
No infinite-graph or continuum maximum principle is claimed.

**VERIFIED:** Muse confirmed commit `e311fa5` for
`CRPCRD.FiniteGraphSchrodingerPropagation` (exit 0, zero errors).
No local build or GitHub Actions were run.

---

## §12: 有限重み付きグラフの最大重み付き次数によるエネルギー上界 (2026-12-26)

Added `finiteWeightedGraphP123Laplacian_degree_upper_bound` to
`CRPCRD/FiniteGraphSchrodingerPropagation.lean`. The theorem bounds
the graph Dirichlet energy by twice a uniform upper bound on weighted
vertex degree times the squared Euclidean norm. It improves the
uniform-edge estimate by allowing sparse graphs and nonuniform edge
weights.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric,
nonnegative coupling weights; an explicit `D ≥ 0`; and the pointwise
weighted-degree bound `∑ j, κ(i,j) ≤ D` for every vertex. No
connectedness, completeness, positive lower edge bound, or
mean-zero condition is assumed. The estimate is finite-dimensional;
no infinite-graph or continuum claim is made.

**VERIFIED:** Muse confirmed commit `566f8be` for
`CRPCRD.FiniteGraphSchrodingerPropagation` (exit 0, zero errors).
No local build or GitHub Actions were run.

---

## §8: 有限 Kraus instrument の結果選択的な逐次合成則 (2026-12-26)

Added `finiteGeneralKrausInstrumentSelectiveApply` and
`finiteGeneralKrausInstrumentSelectiveApply_compose` to
`CRPCRD/FiniteGeneralKrausInstrument.lean`. The theorem identifies
the joint selected outcome `(k,j)) of the sequentially composed
instrument with applying outcome `k` of M and then outcome `j` of N.
Unlike a nonselective composition identity, it preserves the
outcome-resolved branch and its unnormalized output matrix.

**Assumptions:** finite state, outcome, and Kraus-index types with
decidable equality; both component instruments satisfy their existing
Kraus-completeness identities; and an arbitrary complex input matrix.
No positivity, Hermiticity, trace-one normalization, or nonzero
outcome-probability assumption is imposed.

**Scope:** finite-dimensional outcome-selective matrix maps and
sequential composition only. The result does not assert a
continuum/infinite-dimensional instrument theorem or a unitary
apparatus dilation.

**UNVERIFIED:** code and this audit entry pushed to `main`; Muse's
Lean 4.19.0 / Mathlib 4.19.0 build is pending. No local build or
GitHub Actions were run.

---

## §8: 有限 Kraus instrument の逐次合成と写像の合成則 (2026-12-26)

Added `finiteGeneralKrausInstrumentApply_compose` to
`CRPCRD/FiniteGeneralKrausInstrument.lean`. The nonselective map
associated with the composite instrument (first M, then N) is exactly
the composition of the two nonselective matrix maps. This verifies the
operational action of the composite Kraus family, beyond merely
showing that its Kraus operators satisfy completeness.

**Assumptions:** finite state, outcome, and Kraus-index types with
decidable equality; both component instruments satisfy their existing
Kraus-completeness identities; and an arbitrary complex input matrix.
The input need not be positive, Hermitian, or trace-normalized.

**Scope:** finite-dimensional matrix maps and sequential composition
only. No infinite-dimensional channel-composition or continuum result
is claimed.

**UNVERIFIED:** code and this audit entry pushed to `main`; Muse's
Lean 4.19.0 / Mathlib 4.19.0 build is pending. No local build or
GitHub Actions were run.

---


## §8: 有限 Kraus 写像の Schrödinger–Heisenberg 双対性 (2026-12-26)

Added `finiteGeneralKrausInstrumentHeisenbergApply`,
`finiteGeneralKrausInstrumentApply_trace_pairing`, and
`finiteGeneralKrausInstrumentHeisenbergApply_one` to
`CRPCRD/FiniteGeneralKrausInstrument.lean`. The trace pairing of the
nonselective Schrödinger-picture map with an arbitrary observable is
equal to the pairing of the input matrix with the adjoint Kraus map.
The Kraus-completeness identity also makes the Heisenberg map unital.

**Assumptions:** finite state, outcome, and Kraus-index types with
decidable equality, and the existing global Kraus-completeness identity.
The duality theorem accepts arbitrary complex matrices for both input
and observable; neither positivity, Hermiticity, nor trace
normalization is assumed. Unitality uses the same explicit
completeness identity.

**Scope:** finite-dimensional matrix channels only. This does not
assert an infinite-dimensional trace-class duality or a continuum
Heisenberg-picture theorem.

**UNVERIFIED:** code and this audit entry pushed to `main`; Muse's
Lean 4.19.0 / Mathlib 4.19.0 build is pending. No local build or
GitHub Actions were run.

---

## Proposition 4.3: strict positivity under finite positive kernel sampling (2026-12-26)

Added `finiteComplexKernelStrictlyPositive` and
`finiteWeightedSampleKernel_strictlyPositive_iff` to
`CRPCRD/FiniteComplexPositiveKernel.lean`. The theorem characterizes
exactly when diagonal square-root sampling preserves strict positive
definiteness: the sampled kernel is strictly positive definite if
and only if the original finite Hermitian positive kernel is, provided
every sampling weight is strictly positive. The key point is that
coefficient rescaling by the square roots is then invertible; allowing
zero weights could erase nonzero directions.

**Assumptions:** finite coordinate set; the existing Hermitian
positive-semidefinite complex kernel; and the explicit pointwise
condition `0 < w.value i` for every coordinate. No continuum limit
or convergence of sampled measures is claimed.

**UNVERIFIED:** code pushed to `main` in commit
`90f5e44`; Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending.
No local build or GitHub Actions were run.

---

## §12: 有限重み付きグラフの平均ゼロ Poincaré 型評価 (2026-12-26)

Added `finiteWeightedGraphP123Laplacian_meanZero_coercivity` to
`CRPCRD/FiniteGraphSchrodingerPropagation.lean`. For a real-valued
mean-zero field on a finite complete weighted graph, its graph
Dirichlet energy bounds its squared Euclidean norm from below.

**Assumptions:** finite vertex type `Fin n`; the graph's existing
symmetry and nonnegative-weight conditions; a uniform constant
`κ₀ > 0` with `κ₀ ≤ κ(i,j)` for every distinct pair; and the
explicit mean-zero condition `∑ i, x i = 0`. An anchor vertex is
also supplied (so the theorem is stated for nonempty `Fin n`).
No continuum limit or optimal spectral-gap constant is claimed.
The bound `κ₀ / 2` is sufficient, not asserted to be sharp.

**UNVERIFIED:** code pushed to `main` in commit
`066e743`; Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending.
No local build or GitHub Actions were run.

---

## §8: 任意複素行列に対する有限 Kraus 非選択写像のトレース保存 (2026-12-26)

Added `finiteGeneralKrausInstrumentApply` and
`finiteGeneralKrausInstrumentApply_trace` to
`CRPCRD/FiniteGeneralKrausInstrument.lean`. The nonselective
multi-Kraus map preserves the matrix trace for every complex input
matrix, extending the existing density-state result to the full
finite matrix space.

**Assumptions:** finite state, outcome, and Kraus-index types with
decidable equality; an instrument satisfying the explicit completeness
identity
`∑ k, ∑ a, Kₖₐᴴ Kₖₐ = 1`; and an arbitrary complex matrix X.
No positivity, Hermiticity, or trace-one assumption is imposed on X.

**Scope:** finite-dimensional Kraus maps only. This is trace
preservation of the linear nonselective map; it does not assert an
infinite-dimensional trace-class extension or a unitary dilation.

**UNVERIFIED:** code pushed to `main` in commit
`151d68c`; Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending.
No local build or GitHub Actions were run.

---


## §8: 有限部分トレースの全射性 (2026-12-26)

Added `finiteGeneralPartialTraceRight_surjective` to
`CRPCRD/FiniteGeneralPartialTrace.lean`. Every matrix on the retained
finite coordinate space is the partial trace of a matrix on the product
space. The construction tensors the retained matrix with a rank-one
diagonal matrix of trace one on the discarded factor.

**Assumptions:** finite coordinate types A and D with decidable equality,
and an explicit `Nonempty D` assumption. The retained matrix is
otherwise arbitrary: no positivity, Hermiticity, or trace normalization
is required. Nonemptiness is necessary for this construction because an
empty discarded coordinate space has only the zero partial trace.

**Scope:** this is surjectivity of the finite matrix partial-trace map.
It does not assert a positive or density-state-preserving section for
arbitrary inputs, nor an infinite-dimensional trace-class result.

**UNVERIFIED:** code pushed to `main`; Muse's Lean 4.19.0 /
Mathlib 4.19.0 build is pending. No local build or GitHub Actions
were run.

---

## §8: complete positivity of the finite partial trace (2026-12-26)

Added `finiteGeneralPartialTraceRight_completelyPositive` to
`CRPCRD/FiniteGeneralPartialTrace.lean`. It states the ancilla-stable
positivity property: for every finite untouched ancilla coordinate
type C, every positive-semidefinite matrix on ((C × A) × D) remains
positive semidefinite after tracing out D. This is the finite
amplification criterion for complete positivity of the partial-trace
map, with the ancilla grouped into the retained coordinate.

**Assumptions:** finite coordinate types C, A, and D with decidable
equality, and positive semidefiniteness of the input matrix. No
trace-one normalization, invertibility, rank, or product-state
assumption is imposed.

**Scope:** finite complex matrices and arbitrary finite ancillas only.
This does not establish an infinite-dimensional trace-class or
operator-algebraic result.

**VERIFIED:** Muse confirmed commit `4a997a2` for
`CRPCRD.FiniteGeneralPartialTrace` (exit 0, zero errors). No local
build or GitHub Actions were run.

---

## Proposition 16.3: finite complementary-outcome Born-weight normalization (2026-12-26)

Added `finiteCoordinateProjector_complement_weight_add` to
`CRPCRD/FiniteProjectorRangeOrthogonality.lean`. The weights of the
two branches `P ψ` and `(I-P) ψ` sum exactly to the input squared-
amplitude weight.

**Assumptions:** a finite complex coordinate space, one existing
self-adjoint idempotent projector, and an arbitrary input vector.
The input need not be normalized; no additional measurement-family
completeness or rank assumption is required.

**Scope:** exact two-outcome normalization for a finite projective
measurement and its complement. This does not assert an
infinite-dimensional or measure-theoretic result.

**UNVERIFIED:** code pushed to `main` in commit `1b69175`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending. No local build
or GitHub Actions were run.

---

## Proposition 16.3: finite complementary projective outcome (2026-12-26)

Added `finiteCoordinateProjector_complement` to
`CRPCRD/FiniteProjectorRangeOrthogonality.lean`. For a finite
self-adjoint idempotent complex-linear projector P, the complementary
map I - P is again a self-adjoint idempotent projector. This supplies
the algebraic complement needed for a finite two-outcome projective
measurement.

**Assumptions:** a finite complex coordinate space and one existing
projector satisfying the self-adjointness and idempotence fields of
`FiniteCoordinateProjector`. No input state, normalization,
completeness family, rank, or nontriviality assumption is required.

**Scope:** finite-dimensional algebraic projector complement only.
It does not assert an infinite-dimensional extension or a
measure-theoretic two-outcome measurement theorem.

**UNVERIFIED:** code pushed to `main` in commit `66f9721`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending. No local build
or GitHub Actions were run.

---

## Proposition 16.3: closure of two-outcome coarse-graining (2026-12-26)

Added `finiteCoordinateProjector_merge` to
`CRPCRD/FiniteProjectorRangeOrthogonality.lean`. The sum of two
finite-coordinate projectors with mutually zero ordered products is
again a self-adjoint idempotent projector. This formalizes closure of
finite projective outcomes under merging two orthogonal outcomes.

**Assumptions:** a finite complex coordinate space; two existing
complex-linear projectors, each self-adjoint and idempotent; and both
ordered products `P Q = 0` and `Q P = 0`. No state normalization,
rank restriction, or completeness of a larger measurement is assumed.
The two product assumptions are stated explicitly rather than hidden.

**Scope:** a finite-dimensional algebraic closure result for two
outcomes. It does not assert arbitrary-Hilbert-space, continuous
spectrum, or infinite-outcome coarse-graining.

**UNVERIFIED:** code pushed to `main` in commit `9754134`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending. No local build
or GitHub Actions were run.

---

## Proposition 16.3: finite projector-outcome coarse-graining (2026-12-26)

Added `finiteCoordinateProjector_coarse_graining_weight` to
`CRPCRD/FiniteProjectorRangeOrthogonality.lean`. For any selected
finite subset of a pairwise orthogonal family of finite-coordinate
projectors, the squared-amplitude weight of the sum of the selected
branches equals the sum of their individual Born weights. This is the
finite coarse-graining law for projective outcomes.

**Assumptions:** finite outcome and coordinate types; each member is
a self-adjoint idempotent complex-linear projector (as encoded by
`FiniteCoordinateProjector`); distinct projectors have zero product;
and an arbitrary input vector. The input need not be normalized, and
the full projector family need not be complete.

**Scope:** finite complex coordinate spaces and finite projective
outcomes only. This does not establish the corresponding statement
for arbitrary Hilbert spaces, continuous-spectrum observables, or
infinite outcome families.

**UNVERIFIED:** code pushed to `main` in commit `75b73da`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending. No local build
or GitHub Actions were run.

---

## §8: 有限 multi-Kraus 選択的操作の一般正半定値入力に対するトレース非増加性 (2026-12-26)

Added `finiteGeneralKrausInstrumentSelectiveTrace_le` to
`CRPCRD/FiniteGeneralKrausInstrument.lean`. For an arbitrary
positive-semidefinite finite input matrix (X), the theorem proves
that the real trace of the selected Kraus output
(sum_a K_{ka} X K_{ka}^{\dagger}) is at most the real trace of
(X). Unlike the density-state probability bound, the input need
not have trace one.

**Assumptions:** finite state, outcome, and Kraus index types; the
existing finite Kraus instrument, including global completeness;
and (X\succeq 0). No trace-one normalization, invertibility,
single-Kraus, or rank-one assumption is imposed.

**Scope:** this is the trace-nonincreasing property of each
finite-dimensional selective Kraus operation on positive inputs.
It does not establish an infinite-dimensional trace-class theorem
or a measure-theoretic instrument result.

**UNVERIFIED:** code pushed to `main` in commit `c4ac333`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending. No local build
or GitHub Actions were run.

---

## §8: 有限 multi-Kraus 測定における効果演算子形式の Born 則 (2026-12-26)

Added `finiteGeneralKrausInstrumentOutcomeProbability_eq_effectTrace`
to `CRPCRD/FiniteGeneralKrausInstrument.lean`. It identifies the
probability of outcome (k) with the real part of the input-state
trace pairing against the outcome effect:
`Re Tr(ρ Eₖ)`, where
`Eₖ = ∑ₐ Kₖₐᴴ Kₖₐ`. This connects the selective-state Kraus
description directly to the POVM-effect form of the Born rule.

**Assumptions:** finite state, outcome, and Kraus index types; the
existing Kraus instrument and its global completeness identity; and
an input positive-semidefinite density matrix with trace one. No
single-Kraus, rank-one, or orthogonality assumption is imposed.

**Scope:** finite-dimensional mixed-state instruments only. The
identity does not establish an infinite-dimensional trace-class
extension or a measure-theoretic instrument theorem.

**UNVERIFIED:** code pushed to `main` in commit `5bab208`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending. No local build
or GitHub Actions were run.

---

## §8: 独立した有限 Kraus 分岐を持つ測定の結果確率正規化 (2026-12-26)

Added `finiteGeneralKrausInstrumentOutcomeProbability_sum_eq_one`
to `CRPCRD/FiniteGeneralKrausInstrument.lean`. The theorem proves
that the probabilities of all outcomes sum to one even when each
outcome has its own finite Kraus-operator family. It follows by
summing the selective-output traces and applying the instrument's
global Kraus-completeness identity.

**Assumptions:** finite state, outcome, and Kraus index types; the
existing completeness condition
`∑ k, ∑ a, Kₖₐᴴ Kₖₐ = 1`; and an input positive-semidefinite
density matrix with trace one. No rank-one, single-Kraus-per-outcome,
or outcome-orthogonality assumption is imposed.

**Scope:** finite-dimensional multi-Kraus instruments and mixed
states. This is a finite Born-probability normalization theorem; it
does not establish an infinite-dimensional trace-class or
measure-theoretic result, nor a unitary apparatus dilation.

**UNVERIFIED:** code pushed to `main` in commit `5b8a09a`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending. No local build
or GitHub Actions were run.

---

## §8: 有限一般 POVM の各結果確率の上界 (2026-12-26)

Added `finiteGeneralMixedOutcomeProbability_le_one` to
`CRPCRD/FiniteGeneralMixedInstrument.lean`. For every outcome of
an arbitrary existing finite POVM and every finite mixed density
matrix, the Born probability is at most one. The proof combines
nonnegativity of each outcome probability with the normalization
identity for the complete finite outcome family. Together with the
existing nonnegativity theorem, this gives the full interval
(0 \le p_k \le 1) for each outcome of a general finite mixed-state
measurement.

**Assumptions:** finite state-coordinate and outcome types; the
existing finite POVM, including its Kraus-completeness condition; and
an input positive-semidefinite density matrix with trace one. No
outcome orthogonality, rank-one effect, nondegeneracy, or additional
normalization premise is introduced.

**Scope:** finite-dimensional matrix POVMs and mixed states only.
No infinite-dimensional trace-class or measure-theoretic probability
claim is made.

**UNVERIFIED:** code pushed to `main` in commit
`28acb1c`. Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending.
No local build or GitHub Actions were run.

---

## §8.21: 有限部分トレースによる保持系の局所期待値保存 (2026-12-26)

Added `finiteGeneralPartialTraceRight_local_expectation` to
`CRPCRD/FiniteGeneralPartialTrace.lean`. For any finite complex
matrix (M) on a retained/discarded product and any observable
matrix (L) acting only on the retained factor, the theorem proves
[
operatorname{Tr}(L,operatorname{Tr}_D M)
=
operatorname{Tr}((Lotimes I_D)M).
]
Thus the reduced matrix reproduces every retained-subsystem
expectation trace, not merely the total trace.

**Assumptions:** finite coordinate types for both factors and
arbitrary complex matrices (L,M). No positivity, Hermiticity,
normalization, or product-state assumption is required. The proof
uses the established finite partial-trace bimodule identity and
trace preservation.

**Scope:** finite matrix partial trace only; no infinite-dimensional
trace-class or operator-algebra extension is claimed.

**UNVERIFIED:** code pushed to `main` in commit
`e11a836` (module documentation follow-up `6386101`).
Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending. No local build
or GitHub Actions were run.

---

## §8: 上から抑えられた有限 Lüders 効果の確率上界 (2026-12-26)

Added `finiteGeneralLudersOutcomeProbability_le_one` to
`CRPCRD/FiniteGeneralMixedInstrument.lean`. For a finite density
matrix and a positive effect (E) whose complement (I-E) is also
positive semidefinite, the single-outcome Lüders probability is at
most one. The proof applies positivity to the complementary effect
and uses trace-one normalization to show that the two complementary
outcome weights sum to one.

**Assumptions:** finite coordinate type; (E succeq 0);
(I-E succeq 0); and an input positive-semidefinite density matrix
with trace one. Thus the operator interval (0 preceq E preceq I)
is explicit. No POVM family, orthogonality, or rank-one assumption
is required. Together with the existing nonnegativity theorem, this
gives (0 le p(E,ho) le 1) for a single bounded effect.

**Scope:** finite-dimensional matrix Lüders measurement only; no
infinite-dimensional trace-class or measure-theoretic extension is
claimed.

**UNVERIFIED:** code pushed to `main` in commit
`05f98b5` (documentation status clarified in `3171d65`).
Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending. No local build
or GitHub Actions were run.

---

## §8: finite mixed-state Born probabilities normalize across all outcomes (2026-12-26)

Added `finiteGeneralMixedOutcomeProbability_sum_eq_one` to
`CRPCRD/FiniteGeneralMixedInstrument.lean`. The theorem proves that
the scalar Born probabilities of all outcomes of a finite POVM sum
exactly to one. It combines the trace identity for each selective
Kraus output with trace preservation of the nonselective instrument
and the unit trace of the input density matrix.

**Assumptions:** finite outcome and state-coordinate types; the
existing finite POVM's Kraus-completeness relation; and an input
positive-semidefinite density matrix with trace one. No outcome
orthogonality, rank-one effect, nondegeneracy, or extra normalization
assumption is added. This is a finite-dimensional mixed-state
normalization theorem, not an infinite-dimensional or
measure-theoretic Born-rule result.

**UNVERIFIED:** code and this audit entry are pushed to `main`;
Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending. No local build
or GitHub Actions were run.

---

## Finite tetrahedral discrete Bianchi identity (2026-12-26)

Added `finiteTetrahedronBoundaryCurvature` and
`finiteTetrahedronBoundaryCurvature_eq_zero` to
`CRPCRD/FiniteGaugeCovariantDerivative.lean`. The oriented sum of
the four triangular link curvatures on the boundary of a tetrahedron
vanishes exactly when the real directed-link assignment is
antisymmetric, so each edge contribution cancels with its reverse.
This is the finite abelian cochain identity corresponding to
boundary-of-the-boundary cancellation.

**Assumptions:** an arbitrary vertex type, four vertices supplied as
arguments, and an antisymmetric real directed-link assignment
`hA : ∀ x y, A y x = -A x y`. No finiteness, distinctness,
nondegeneracy, field equation, gauge fixing, or positivity assumption
is required. Antisymmetry is essential; without it, the stated
cancellation is not valid in general.

**Scope:** this is an exact finite simplicial identity for the
specified tetrahedral boundary under antisymmetric links. It is not
a continuum differential Bianchi theorem, a non-abelian curvature
identity, or a statement about dynamics.

**UNVERIFIED:** corrected code pushed to `main` in commit
`9d02ad0`; Lean 4.19.0 / Mathlib 4.19.0 verification is pending.
No local build or GitHub Actions were run.

---

## Theorem 22.21: finite triangular curvature and Wilson-loop holonomy (2026-12-26)

Added `finiteTriangleCurvature_gauge_invariant` and
`finiteTriangleHolonomy_gauge_invariant` to
`CRPCRD/FiniteGaugeCovariantDerivative.lean`. The signed sum of
real link variables around a directed three-edge closed loop is
unchanged by the vertex gauge transformation, because the endpoint
gauge increments telescope. Its U(1) phase (the finite Wilson-loop
holonomy) is therefore gauge invariant as well.

**Assumptions:** arbitrary vertex type, three directed link values,
real-valued connection and vertex gauge parameter. The loop is
specified by the ordered vertices (x,y,z,x); no distinctness,
nonzero-area, field equation, edge weights, or positivity condition
is assumed.

**Scope:** this is a finite discrete closed-loop curvature/holonomy
identity. It does not prove a continuum Stokes theorem, classify
nontrivial homotopy sectors, or establish the conditional continuum
holonomy signature discussed in Theorem 22.21.

**UNVERIFIED:** code pushed to `main` in commit
`c3a87e7`; Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending.
No local build or GitHub Actions were run.

---

## Theorem 22.21: finite gauge-invariant field/covariant-derivative wedge (2026-12-26)

Added `finiteCovariantFieldDerivativeWedge_gauge_invariant` to
`CRPCRD/FiniteGaugeCovariantDerivative.lean`. At a directed edge
`x → y`, the finite complex field at the target vertex and its
link-covariant difference both transform by the same unit phase.
Their real/imaginary oriented wedge is therefore gauge invariant.
This formalizes a local pair-frame invariant that complements the
finite covariant edge-energy result.

**Assumptions:** arbitrary vertex type, real-valued link connection
and gauge parameter, complex vertex field, and an arbitrary directed
edge. No finiteness, edge-weight, positivity, or field-equation
assumption is needed for this pointwise identity.

**Scope:** this is a finite algebraic local wedge coefficient. It
does not construct differential forms, a Hodge operator, a manifold
covariant-gradient identity, or the full feedback/curvature bridge
of Theorem 22.21.

**UNVERIFIED:** code and audit entry pushed to `main`; Muse's Lean
4.19.0 / Mathlib 4.19.0 build is pending. No local build or GitHub
Actions were run.

---


## Theorem 22.5: finite gauge-invariant covariant edge energy (2026-12-26)

Added `finiteUnitPhase_norm`,
`finiteCovariantDifference_norm_gauge_invariant`, and
`finiteCovariantEdgeEnergy_gauge_invariant` to
`CRPCRD/FiniteGaugeCovariantDerivative.lean`. The covariant
difference transforms by the target-vertex phase, whose norm is one;
therefore every weighted finite sum of squared edge-difference norms
is unchanged by the simultaneous field/connection gauge
transformation.

**Assumptions:** a finite vertex type; real-valued link connection
and gauge parameter; complex vertex field; arbitrary real edge
weights. Weight symmetry and nonnegativity are not needed for this
gauge-invariance identity.

**Scope:** finite discrete gauge-invariant kinetic/edge energy. This
does not construct the continuum one-form wedge, Hodge operator, or
the full covariant-gradient/Hodge bridge of Theorem 22.21.

**UNVERIFIED:** pushed to `main`; Muse Lean 4.19.0 / Mathlib 4.19.0
build pending. No local build or GitHub Actions were run.


## Section 12: finite star-pinned coercivity on a sparse weighted graph (2026-12-26)

Added `finiteWeightedGraphP123Laplacian_star_pinned_coercivity`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. The theorem proves
that the Dirichlet energy controls the squared deviation from a chosen
anchor when each other vertex has a direct anchor edge whose weight is
at least `κ₀ > 0`.

**Assumptions:** finite vertex set; the existing graph's symmetric
nonnegative weights; a chosen anchor; and a uniform positive lower
bound only on the anchor-star edges. No lower bound is required on
edges between non-anchor vertices, and completeness is not assumed.
The conclusion is a finite discrete coercivity estimate, not the
regular-lattice continuum limit of Proposition 12.5.

**VERIFIED:** Muse confirmed the module
`CRPCRD.FiniteGraphSchrodingerPropagation` at commit `f868c4c`
(exit 0, zero errors). No local build or GitHub Actions were run.

## §9.4: 有限 implicit-midpoint resolvent の forcing 差に対する厳密恒等式 (2026-12-26)

Added `finiteModeCoupling_implicitMidpoint_resolvent_forcing_energy_eq`
to `CRPCRD/FiniteSpectralSectors.lean`. For two solutions driven by
different forcing vectors, the squared forcing difference is exactly
the squared solution difference plus
`(τ²/4) * Σᵢ (V(z₁-z₂)ᵢ)²`. This identifies the precise nonnegative
stability defect, rather than only bounding the solution difference.

**Assumptions:** finite real coordinate space, a real skew-symmetric
coupling matrix, arbitrary real step size, and the two displayed
implicit-midpoint solution equations. No spectral block condition,
positivity premise, or step-size restriction is imposed. This is a
finite-dimensional identity and does not assert a continuum operator
estimate.

**VERIFIED:** Muse confirmed the repaired theorem in
`CRPCRD.FiniteSpectralSectors` at commit `8ba99a8`
(exit 0, zero errors). The proof corrections were pushed in that
commit. No GitHub Actions were run.

---

## §9.4: 有限 skew-coupling implicit-midpoint resolvent の存在・一意性 (2026-12-26)

Added `finiteModeCoupling_implicitMidpoint_resolvent_bijective` and
`finiteModeCoupling_implicitMidpoint_resolvent_existsUnique` to
`CRPCRD/FiniteSpectralSectors.lean`. For any finite real mode space,
real step size, skew-symmetric coupling matrix, and forcing vector
`b`, the theorem states that
`z - (τ/2)Vz = b` has exactly one solution. The proof derives
injectivity from the finite resolvent energy identity and obtains
surjectivity from finite-dimensionality.

**Assumptions:** only finite coordinates, real entries, and
skew-symmetry of `V`; no spectral block condition, positivity
condition, or step-size restriction is added. This proves solvability
of the finite linear system, not a continuum evolution or a
time-uniform analytic estimate.

**UNVERIFIED:** code pushed to `main` in commit
`41ccd82b085e49e4b049cd85fe3a2ac83f036b89`. Lean 4.19.0 /
Mathlib 4.19.0 verification is pending. No local build or GitHub
Actions were run.

---

## §9.4: 有限 skew-coupling implicit-midpoint resolvent のノルム恒等式 (2026-12-26)

Added `finiteModeCoupling_implicitMidpoint_resolvent_energy_eq`
to `CRPCRD/FiniteSpectralSectors.lean`. For an arbitrary finite
real mode vector, a real skew-symmetric coupling matrix
(`V i j = -V j i`), and any real step size `τ`, the theorem proves

`‖(I - (τ/2)V)z‖₂² = ‖z‖₂² + (τ²/4)‖Vz‖₂²`

in coordinate-sum form. In particular, the implicit-midpoint
resolvent is norm-nondecreasing, and its homogeneous equation has
trivial kernel. No spectral block-diagonality, positivity of spectral
weights, or restriction on the step size is assumed. This is a finite
algebraic stability identity; it does not claim a continuum estimate
or solve the inhomogeneous system.

**Assumptions:** finite coordinate index `Fin n`, real entries, and
skew-symmetry of `V` only. The identity is unconditional in `z`
and `τ`.

**UNVERIFIED:** code pushed to `main` in commit
`a69bc8f512df01bb971f46b4c66b8af61d7a4b52`. Lean 4.19.0 /
Mathlib 4.19.0 build is pending. No local build or GitHub Actions
were run.

---

## §8.21: product-branch coherence under finite partial trace verified (2026-12-26)

Muse confirmed `finiteGeneralPartialTraceRight_product_outer` in
`CRPCRD.FiniteGeneralPartialTrace` at commit `f1fa529`
(exit 0, zero errors). The previously recorded product-outer identity
is therefore **VERIFIED** for arbitrary finite retained/discarded
coordinate types and arbitrary complex retained and record vectors;
no normalization or orthogonality is required for the identity.

---

## §8 / Proposition 8.21: general finite product-branch coherence under partial trace (2026-12-26)

Muse confirmed the finite partial-trace adjoint theorem at commit
`5fca36d` (module `CRPCRD.FiniteGeneralPartialTrace`, exit 0,
zero errors).

Added `finiteGeneralPartialTraceRight_product_outer` to
`CRPCRD/FiniteGeneralPartialTrace.lean`. For arbitrary finite
coordinate types A and D and arbitrary retained vectors x,y and
discarded record vectors e,f, the partial trace of the factorized
off-diagonal rank-one operator equals the retained rank-one operator
multiplied by the finite record overlap
`∑ z, e z * star (f z)`. Thus orthogonal discarded records force
the reduced off-diagonal operator to vanish.

**Assumptions:** only finite index types and complex coordinate
vectors; no normalization or orthogonality is needed for the identity
itself. Orthogonality is needed only to infer zero coherence. This
extends the finite product-branch decoherence calculation to arbitrary
finite retained and discarded coordinate sets; it is not a theorem
for arbitrary entangled pure states or infinite-dimensional
trace-class operators.

**UNVERIFIED:** the new declaration was pushed in code commit
`0f0dd7e`; Lean 4.19.0 / Mathlib 4.19.0 verification is pending.
No local build or GitHub Actions were run.

---

## §8: adjoint preservation by the general finite partial trace (2026-12-26)

Muse confirmed `finiteGeneralPartialTraceRight_prod` in
`CRPCRD.FiniteGeneralPartialTrace` at commit `45b5000`
(exit 0, zero errors).

Added `finiteGeneralPartialTraceRight_conjTranspose` to
`CRPCRD/FiniteGeneralPartialTrace.lean`. For every complex matrix on
the finite product space A × D, taking the partial trace commutes with
conjugate transpose. Consequently, Hermitian inputs have Hermitian
partial traces; the theorem itself is stated for arbitrary matrices
and does not assume positivity, Hermiticity, or normalization.

**UNVERIFIED:** the new declaration was pushed in code commit
`c293444`; Lean 4.19.0 / Mathlib 4.19.0 verification is pending.
No local build or GitHub Actions were run.

---

## Section 12: finite weighted-graph Dirichlet energy identity (2026-12-26)

Added `finiteWeightedGraphP123LaplacianAction`,
`finiteWeightedGraphP123Laplacian_energy_eq_half_edge_energy`, and
`finiteWeightedGraphP123Laplacian_energy_nonneg` to
`CRPCRD/FiniteGraphSchrodingerPropagation.lean`. For a finite
undirected weighted graph with symmetric nonnegative couplings, the
quadratic form of the positive-sign weighted graph Laplacian is exactly
one half of the sum over ordered vertex pairs of
`κᵢⱼ (xᵢ-xⱼ)^2`, and is therefore nonnegative.

The proof uses symmetry to pair the two orientations of each edge and
nonnegativity of each coupling. It does not require graph connectedness,
strictly positive edge weights, or a spectral-gap assumption. This is a
finite discrete Dirichlet-form result for the graph Laplacian already
underlying the Hamiltonian in equation (133). It does not prove the
regular-lattice continuum scaling limit in Proposition 12.5, identify
the kernel without an additional connectedness premise, or establish a
continuum PDE result.

**UNVERIFIED:** pushed to `main`; Muse's Lean 4.19.0 / Mathlib 4.19.0
build is pending. No local build or GitHub Actions were run.

---

## Proposition 9.6: finite accumulated anisotropic memory bound (2026-12-26)

Added `anisotropicMemoryKernel_finite_accumulation_bound` to
`CRPCRD/AnisotropicMemoryEstimate.lean`. For a finite horizon, assume
each stepwise kernel satisfies
`‖K k‖ ≤ |ε|² M C² q^k`, with `M,C ≥ 0` and `0 ≤ q < 1`.
The theorem proves that the sum of the stepwise kernel norms is at most
`|ε|² M C² / (1-q)`, uniformly in the horizon length.

The geometric decay estimate is an explicit hypothesis on the
stepwise kernel sequence; this theorem does not derive it from the
unresolved propagator, nor does it prove a continuous-time integral
bound or propagator decay. It adds the finite accumulation step to the
existing conditional second-order kernel estimate without hiding the
contraction/decay premise.

**UNVERIFIED:** pushed to `main`; Muse's Lean 4.19.0 / Mathlib 4.19.0
module-only build is pending. No local build or GitHub Actions were run.

---

## Theorem 9.4: exact finite implicit-midpoint conservation (2026-12-26)

Added
`finiteModeCoupling_implicitMidpoint_spectralEnergy_eq` to
`CRPCRD/FiniteSpectralSectors.lean`. For a finite real mode space,
assume the coupling matrix is skew-symmetric and has no entries between
modes with distinct declared spectral values. Assume also that one
implicit-midpoint step satisfies
`xNext - x = τ V((xNext + x)/2)`. The theorem proves exact equality
of the weighted spectral energies before and after the step.

The midpoint update relation is an explicit hypothesis; this result
does not establish existence or uniqueness of its solution. No sign
condition on the spectral values or on `τ` is required. This is a
finite discrete-time conservation result built from the verified
infinitesimal skew/block cancellation; it does not assert a continuum
evolution theorem or a continuum spherical-harmonic result.

**UNVERIFIED:** the new Lean declaration has been pushed to `main`;
Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending. No local build or
GitHub Actions were run.

---

## Theorem 9.4: skew block-coupling conserves finite spectral energy (2026-12-26)

Added `finiteModeCoupling_skew_spectralEnergy_derivative_eq_zero`
to `CRPCRD/FiniteSpectralSectors.lean`. For a finite real mode
space, assume the coupling matrix is skew-symmetric
(`V i j = -V j i`) and block diagonal with respect to the declared
spectral values (entries vanish whenever the two spectral values
differ). The theorem proves
`Σᵢ λᵢ xᵢ (Σⱼ Vᵢⱼ xⱼ) = 0`. Equivalently, along the finite
linear flow `ẋ = Vx`, the instantaneous derivative of the
quadratic spectral energy `Σᵢ λᵢ xᵢ²` is zero.

The proof uses both assumptions: skew-symmetry cancels paired
within-sector contributions, while block diagonality ensures that
nonzero couplings have equal spectral weights. No positivity of the
spectral values is needed for this conservation identity. This is a
finite-dimensional algebraic result; it does not construct the
continuum anisotropic propagator, prove its decay, or replace the
conditional kernel estimates in Proposition 9.6.

**UNVERIFIED:** pushed to `main`; Muse's Lean 4.19.0 / Mathlib 4.19.0
module-only build is pending. No local build or GitHub Actions were run.

---

## §13 classification: finite coordinate-rotation obstruction for n ≥ 5 (2026-12-26)

Added
`finiteDimensional_alternating_equivariant_return_eq_zero_of_five_le`
to `CRPCRD/FiniteGeneralDimensionalBivectorNoReturn.lean`. For every
finite (n\ge5), it proves that an alternating bilinear map
`T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)`
is zero when it is equivariant under each explicitly defined
coordinate-plane quarter-turn. The proof reuses the established
finite stabilizer argument for (n\ge4); the extra two complementary
axes needed by that argument are available in all these dimensions.

**Scope:** the equivariance premise is only for the finite family of
coordinate-plane quarter-turns indexed by distinct coordinate axes.
The theorem does not state equivariance under arbitrary rotations,
does not formalize the full abstract (SO(n))-representation
classification, and does not add any physical premise absent from
the paper. It is a finite coordinate-algebraic obstruction matching
the vanishing direction of the §13 classification.

**UNVERIFIED:** Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending.
No GitHub Actions were run.

---

## Proposition 20.2: finite seven-dimensional algebraic exclusion (2026-12-26)

Added `CRPCRD/FiniteProposition20_2SevenDimensional.lean` and imported
it from `CRPCRD.lean`. The theorem applies the existing finite
alternating-bilinear return obstruction at dimension seven, under equivariance
for every coordinate-plane quarter-turn, and combines it with the
five-form Hodge-degree calculation. The finite theorem concludes that
the return map is zero and that the Hodge complement of a two-form is
not a one-form.

The quarter-turn identities are restrictions of the paper's
orientation-preserving-isometry naturality condition; they are not
new physical premises. The result remains a coordinate-generator
formalization and does not prove the abstract SO(7) representation
classification or classify exceptional stable three-forms.

**UNVERIFIED:** Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending.
No local build or GitHub Actions were run.

---

## Theorem 24.1(f): finite discrete current-curl shear decomposition (2026-12-26)

Added `CRPCRD/FiniteTheorem24_1DiscreteShear.lean` and imported it from
`FiniteTheorem24_1DiscretePackage.lean`. The package declarations are:

- `finiteTheorem24_1_curl_shear_package`
- `finiteTheorem24_1_curl_shear_from_phase_connection_package`

The model is the finite three-dimensional Boolean cube (eight vertices),
with coordinate-flip edge differences and arithmetic endpoint averages.
For every scalar pair (f,g), each oriented edge difference satisfies
the exact identity
`D(fg) = avg(f) D(g) + avg(g) D(f)`.
The discrete curl of the density-weighted phase-flow field therefore
splits exactly into a density-weighted curl term and a density-gradient /
phase-flow shear term. The phase-flow field is explicitly represented as
the three finite differences of (S/\hbar) minus a real link-potential
field (A). The current is normalized by nonzero (m), and the shear
term by nonzero \(\hbar\).

**Model assumptions and boundary:** the finite Boolean-cube graph,
coordinate-flip difference, endpoint-average product rule, and the
nonzero normalization constants are definitions/conditions of this
discrete algebraic model. No continuum smoothness, field equation,
commuting-difference premise, or extra physical selection postulate is
assumed. The density-weighted vorticity uses the edge-average of density
on each edge; for nonconstant density it is not silently identified
with pointwise \(\rho\) times an unstaggered curl. The result is a
finite product-rule analogue of the shear decomposition, not a proof
of the paper's differential-form/Hodge identity on a manifold.

**UNVERIFIED:** the new module, its proofs, and the package imports have
not been checked by Lean 4.19.0 / Mathlib 4.19.0. No local build or
GitHub Actions were run. Muse build confirmation is pending.

---

## Theorem 24.1 finite degree and winding packages (2026-12-26)

Added three finite-model declarations to
`CRPCRD/FiniteTheorem24_1DiscretePackage.lean`:

- Conclusion (e): `finiteTheorem24_1_same_type_degree_package` packages
  the degree calculation that the Hodge complement of a two-form has
  one-form degree exactly when (n=3), for (n\ge2). This is only
  degree bookkeeping; the full SO(n)-natural primitive-free return-map
  classification and the physical minimality premise remain outside
  this finite package.
- Conclusion (g): `finiteTheorem24_1_seven_dimensional_hodge_exclusion_package`
  records that in dimension seven the Hodge complement degree is five,
  not one. It does not formalize the exceptional G2 multiplication
  structure or a classification of all seven-dimensional cross products.
- Conclusion (i): `finiteTheorem24_1_finite_winding_package` reuses the
  finite lifted-phase result that an endpoint-preserving perturbation
  preserves its integer winding label. The endpoint condition is
  explicit; this is not continuous homotopy invariance for a
  circle-valued field or a nodal-line theorem.

**UNVERIFIED:** these new declarations and their imports have not yet
been checked by the Lean 4.19.0 / Mathlib 4.19.0 build. No local build
or GitHub Actions were run.

The substantive remaining Theorem 24.1 conclusion is (f): the
transverse density--phase shear contribution to the curl of the
covariant current. A faithful finite discrete version still needs a
discrete product rule and compatible discrete exterior derivative/Hodge
or cross-product identities; the existing commuting-difference
`FiniteVectorCalculus` lemmas alone do not establish that current
decomposition. The full continuous nodal/loop result in (i), and the
full naturality/minimality classification in (e)/(g), also remain
unformalized.

---

## Theorem 24.1 finite cross-product closure clause (2026-12-26)

Added `finiteTheorem24_1_cross_product_closure_package` to
`CRPCRD/FiniteTheorem24_1DiscretePackage.lean` for conclusion (h).
It reuses the established coordinate cross-product results in
`CRPCRD/CrossProduct.lean`: the generated direction is zero exactly
when the first input is zero or the second is parallel to it; for a
nonzero first input and a nonparallel second input, the generated
direction is nonzero; and the two repeated cross products remain in
the span of the original inputs. The finite model is explicitly
`Fin 3 → ℝ`; the nonzero/independence conditions are stated in the
conditional part of the package. No additional physical or dynamical
premise is introduced.

This is the three-dimensional coordinate-algebra analogue of the
degeneracy and repeated-cross-product statements. It does not prove
the corresponding manifold-valued Hodge statement or a physical
evolution law.

**UNVERIFIED:** the new package theorem and its import have not yet
been checked by the Lean 4.19.0 / Mathlib 4.19.0 build. No local build
or GitHub Actions were run.

---

## Theorem 24.1 finite balance-readout clause (2026-12-26)

Added `finiteTheorem24_1_balance_readout_package` to
`CRPCRD/FiniteTheorem24_1DiscretePackage.lean` for conclusion (a).
For a real complementary pair `(a, -a)`, the theorem states both that
the pair is nonzero and that its additive balance readout is zero.
Its only premise is `a ≠ 0`, exactly the nonzero-pair condition in
assumption (i); addition is the balance readout specified in
assumption (ii). No extra mathematical premise is introduced.

This is the finite two-coordinate algebraic readout statement only.
It does not derive the CRP postulate or claim that every physical zero
is a cancellation.

**UNVERIFIED:** the new declaration has not yet been checked by the
Lean 4.19.0 / Mathlib 4.19.0 build. No local build or GitHub Actions
were run.

---

## Theorem 24.1 finite discrete gauge-covariance clause (2026-12-26)

Added `finiteTheorem24_1_gauge_covariance_package` to
`CRPCRD/FiniteTheorem24_1DiscretePackage.lean` for conclusion (c).
For a finite vertex set, arbitrary complex vertex fields, a real link
connection, and an arbitrary real vertex phase, the discrete
link-covariant difference transforms by the phase at its target vertex.
The oriented real/imaginary wedge of two such transformed differences
is invariant. The unit-modulus property is derived from the defined
complex exponential phase; it is not introduced as an extra premise.

This is the finite link-variable analogue of the two covariance
statements in conclusion (c). The wedge is a scalar oriented-area
analogue, not the manifold-valued Hodge expression
`⋆[Re(D_A ψ) ∧ Im(D_A ψ)]`; no continuum differential form or Hodge
star is claimed. The only model restriction is finiteness of the vertex
type for this finite discrete package. The original theorem's smooth
manifold assumptions are not asserted to follow from this finite model.

**UNVERIFIED:** the new theorem and its import dependencies have not
yet been checked by the Lean 4.19.0 / Mathlib 4.19.0 build. No local
build or GitHub Actions were run.

---

## Theorem 24.1 finite-coordinate complex-structure clause (2026-12-26)

Added `finiteTheorem24_1_complex_structure_package` to
`CRPCRD/FiniteTheorem24_1DiscretePackage.lean` for conclusion (b) of
the paper's conditional theorem. In the existing real pair-plane model,
the oriented quarter-turn squares to minus the identity, preserves the
positive pair norm, has determinant one, and corresponds to multiplication
by the imaginary unit under `pairToComplex`. The root
`CRPCRD.lean` now imports the finite Theorem 24.1 package module.

This is the exact finite two-coordinate algebraic realization of the
complex-structure conclusion. The orientation and quarter-turn exchange
are represented by the declared model; they are not derived from a
static complementary pair, and this result does not prove the paper's
continuous exchange theorem or its uniqueness statement. It adds no
premises to the paper's conditional theorem and does not claim that the
full theorem has been formalized.

**UNVERIFIED:** the package extension and root import have not yet been
checked by the Lean 4.19.0 / Mathlib 4.19.0 build. No local build or
GitHub Actions were run.

---

## Theorem 24.1 finite continuity clause package (2026-12-26)

The original theorem in Section 24 has eight assumptions and nine
conclusions. In particular, conclusion (d) is the local continuity
equation for the covariant current under assumption (viii), whose
evolution is the covariant Schrödinger equation with real potential
and the stated regularity and boundary conditions. The paper's other
conclusions include pair balance, complex structure, gauge covariance,
three-dimensional closure, transverse-current curl, degeneracy and
nodal winding; this update does not claim to formalize those conclusions
as part of one theorem.

Added `CRPCRD/FiniteTheorem24_1DiscretePackage.lean`. Its single
conditional theorem packages the existing finite Schrödinger-current
results under the finite model's Hermitian-coupling premise: local
discrete continuity, antisymmetry of the edge current, zero total
current divergence, and the exact finite-region boundary-flux balance.
The premise is stated explicitly and is the finite self-adjoint-generator
counterpart used by the existing finite current model. No continuum
regularity, boundary, gauge-field, or nodal hypotheses are silently
asserted or replaced.

The existing `FiniteVectorCalculus.lean` (commuting discrete
differences) and `FiniteWinding.lean` (endpoint-preserving perturbation
of a real lifted phase path) remain separate finite algebraic analogues.
They are not inserted into this theorem: doing so would require adding
independent commutation and endpoint-periodicity premises that are not
among the eight assumptions of the paper's Theorem 24.1. This preserves
the distinction between the paper's conditional package and unrelated
extra hypotheses needed by those chosen discrete models.

**UNVERIFIED:** the new package module has not yet been checked by the
Lean 4.19.0 / Mathlib 4.19.0 build. No local build or GitHub Actions
were run. This is only a finite formalization of clause (d)'s current
conservation component, not a proof of Theorem 24.1 as a whole.

---

## 実質項目の再照合と一般有限部分トレース（2026-12-26）

優先候補のうち、§13 Theorem 13.1 の有限版は既に
`CRPCRD/FiniteAlternatingPairFactorizationGeneral.lean` に実装済みであることを
実コードで確認した。`alternatingPairFactorN_existsUnique` は、有限実座標空間上の
交代双線形写像が、反対称行列で表した有限次元の第2外冪モデル
`PairBivectorN n` を経由して一意に因子分解することを示す。
したがって今回これを重複実装せず、監査上も既存実装として扱う。
これは有限座標版であり、無限次元の完備化・外冪の主張ではない。

§8.21 / §8.29 については、既存の
`FinitePureBranchingBroadcast.lean` が純粋分岐および共通保持記録を持つ
有限混合族の部分トレースを扱う一方、任意の有限行列に作用する一般部分トレース
演算は独立には定義されていなかった。そこで
`CRPCRD/FiniteGeneralPartialTrace.lean` を追加し、任意の有限座標空間
A, D と行列 M : Matrix (A × D) (A × D) ℂ に対し、D 因子を縮約する
`finiteGeneralPartialTraceRight` を定義した。加法性、複素スカラーとの
可換性、および入力行列の正値性・自己共役性を仮定しない全トレース保存を証明した。
さらに、捨てる座標ごとに埋め込んだベクトルの二次形式へ分解することで
正半定値性保存 `finiteGeneralPartialTraceRight_posSemidef` を追加し、
`FiniteGeneralDensityState` の部分トレースが再び有限密度状態となる
`finiteGeneralPartialTraceRightDensity` を定義した。

**未検証：** 今回追加した正半定値性保存と密度状態の系を含む新規コードは
Lean 4.19.0 / Mathlib 4.19.0 で未ビルド。Museの再ビルド確認待ち。
連続・無限次元・trace-class の主張は含まない。
GitHub Actions およびローカルビルドは実行していない。

---

## Finite weighted-graph Hamiltonian coefficient audit (2026-12-26)

A fresh source comparison confirms that the finite weighted-graph
Hamiltonian in `CRPCRD/FiniteGraphSchrodingerPropagation.lean`
already defines the diagonal coefficient as the real on-site potential
plus the sum of incident couplings, and the off-diagonal coefficient
as the negative real coupling. The off-diagonal identity
`finiteWeightedGraphP123Hamiltonian_offDiagonal_eq_neg_kappa`
was successfully built by Muse at commit `b21a92b`
(module `CRPCRD.FiniteGraphSchrodingerPropagation`, exit 0,
zero errors).

The newly added
`finiteWeightedGraphP123Hamiltonian_diagonal_eq_potential_add_couplings`
makes the diagonal coefficient an explicit theorem as well. It is a
finite algebraic identity for the declared weighted-graph model; it
does not prove a continuum limit, an infinite-dimensional statement,
or any additional physical classification. This theorem is
**UNVERIFIED** pending Muse's Lean 4.19.0 / Mathlib 4.19.0 build.
No local build or GitHub Actions were run.

This audit entry records the current code status and does not erase
historical entries elsewhere in this file. In particular, the finite
graph results do not close Proposition 12.5's regular-lattice
continuum scaling limit.

---

## Finite weighted-graph off-diagonal coefficient (2026-12-26)

The preceding finite graph locality addition is Muse-verified at
commit `3fb1da7` for module
`CRPCRD.FiniteGraphSchrodingerPropagation` (exit 0, zero errors).
The newly added theorem
`finiteWeightedGraphP123Hamiltonian_offDiagonal_eq_neg_kappa`
makes the graph Hamiltonian's off-diagonal coefficient explicit:
for distinct vertices it is exactly the negative real coupling
`-G.kappa i j`. This is a finite algebraic identity within the
weighted-graph model. It does not assert a continuum limit,
infinite-dimensional evolution, or any additional paper-level
classification. The new theorem is **UNVERIFIED** pending Muse's
Lean 4.19.0 / Mathlib 4.19.0 build. No local build or GitHub
Actions were run.

## Finite weighted-graph Hamiltonian locality (2026-12-26)

A declaration-level audit of `FiniteGraphSchrodingerPropagation.lean`
confirms that the finite weighted-graph Hamiltonian already has a
real diagonal weighted-Laplacian form, is Hermitian, and vanishes on
non-adjacent off-diagonal pairs. Its graph-distance matrix-power
argument and finite exponential tail estimate are present, as are
the finite density-rate and regional-flux identities reused from
`FiniteHermitianCurrent.lean` and `FiniteContinuity.lean`.
Accordingly, the earlier remaining-gap entry for Propositions
12.2–12.4 has been narrowed: the regular-lattice continuum scaling
of Proposition 12.5 remains open.

Muse confirmed commit `3fb1da7`, module
`CRPCRD.FiniteGraphSchrodingerPropagation`, exit 0 with zero errors.
This verifies the finite graph Hamiltonian locality declaration
`finiteWeightedGraphP123Hamiltonian_nonzero_implies_adjacent` and
the previously recorded finite graph propagation results for that
module build.

The next selected finite, self-contained result is
`finiteWeightedGraphP123Hamiltonian_offDiagonal_eq_neg_kappa`.
It states explicitly that for distinct vertices the Hamiltonian
entry equals the negative real edge coupling. This exposes the
off-diagonal coupling encoded by the finite weighted-graph
Hamiltonian without adding assumptions or extending the result
beyond the finite graph model. The new declaration is
**UNVERIFIED** pending Muse's Lean 4.19.0 / Mathlib 4.19.0 build.
No local build or GitHub Actions were run.

## Fragmentwise observer measurement completion (2026-12-26)

A source inspection of `FiniteFragmentwiseBroadcast.lean` confirms
that the finite local observer effects already have the following
properties: label outcomes are pairwise orthogonal projections,
self-adjoint and idempotent; their sum together with the residual
"no recorded label" outcome is the identity at each retained
coordinate; and distinct observer actions commute. The branchwise
correct-label and wrong-label action theorems are also present.
These declarations provide finite local measurement completeness,
not the unrestricted cross-fragment observer-consensus theorem.

The selected new finite, self-contained result is
`finiteFragmentwiseObserverResidualEffect_orthogonal`. It proves that
the residual outcome projector is orthogonal to each recorded-label
projector of the same observer. Together with the existing
completeness theorem, this closes the finite pointwise orthogonal
measurement-family calculation, including the residual outcome.
It is limited to the finite coordinate model and does not imply
continuous or infinite-dimensional observer consensus.
Muse confirmed commit `9d9a851`, module
`CRPCRD.FiniteFragmentwiseBroadcast`, exit 0 with zero errors.
The residual-outcome orthogonality declaration is therefore
Muse-verified for that module build.

## Finite reduced branch-kernel positivity (2026-12-26)

A declaration-level comparison confirms that the pure-branch reduced
entry already has its finite partial-trace factorization, orthogonal
record vanishing, and Hermitian symmetry. The newly Muse-verified
apparatus-overlap positivity result is recorded above; its earlier
UNVERIFIED label is superseded by Muse's successful build at
`eceb087`.

Muse confirmed
`finiteMultiBranchReducedKernel_posSemidef` in
`FiniteMultiBranchDecoherence.lean` at commit `cb3511b` (exit 0,
zero errors). It identifies the reduced branch kernel with the Gram
matrix of correlated branch-amplitude coordinate vectors. This is
only the finite pure-branch partial-trace result; it does not establish
a general mixed-state trace-class or continuous/infinite-dimensional
theorem.

## Finite apparatus-overlap positivity and audit reconciliation (2026-12-26)

A fresh comparison with the current Lean sources confirms that the
finite multi-branch decoherence module already proves the reduced
partial-trace factorization, vanishing coherence for orthogonal
apparatus records, and Hermitian symmetry of the overlap and reduced
branch kernels. The previous finite mixed-branch normalization theorem
`finiteMixedBranchWeight_sum_eq_one` is now confirmed by Muse at
commit `d7fd316` (module `CRPCRD.FinitePureBranchingBroadcast`,
exit 0, zero errors); it is no longer unverified.

Muse confirmed `finiteMultiBranchApparatusOverlap_posSemidef` in
`FiniteMultiBranchDecoherence.lean` at commit `eceb087` (exit 0,
zero errors). It proves positivity of the finite apparatus-overlap
kernel by a Gram-matrix factorization. This is only the finite
coordinate result.

The remaining scope limits are unchanged: this finite Gram-matrix
result does not establish a continuous or infinite-dimensional
trace-class theorem, nor does it close the Catalan noncrossing-singlet
basis or arbitrary-even-qubit invariant-subspace classification.

## Finite paired-singlet norm and current reconciliation (2026-12-26)

The previous audit entries describing two-qubit invariant-ray uniqueness as open are superseded: `FiniteQubitSingletUniqueness.lean` proves uniqueness up to phase for normalized vectors fixed by every diagonal SU(2) action, and the coefficient corollary is now inside `namespace CRPCRD`. This remains a two-qubit theorem. It does not classify invariant subspaces for arbitrary even tensor powers.

The current finite paired-action module already proves that the standard adjacent-pairing singlet is invariant under the componentwise diagonal SU(2) action for every finite `2*k`-qubit coordinate space. The new theorem `finiteQubitStandardPairingSinglet_component_normSq_zero_or_one` proves that every computational-basis component has squared magnitude either zero or one, so every nonzero component has unit magnitude. The proof factors the finite product componentwise and uses the two-qubit singlet's explicit coordinate values. This is a finite coordinate statement only; it does not define or assert an infinite tensor product. The new theorem is **UNVERIFIED** pending Muse's Lean 4.19.0 / Mathlib 4.19.0 build. No local build or GitHub Actions were run.

The existing remaining gaps are unchanged: the concrete Catalan noncrossing-singlet family is not yet proved to be an unconditional basis; the E/F/H common kernel has not been identified with the full group-fixed subspace for arbitrary even qubit count; and the mixed branching-unitary derivation / full cross-fragment consensus clauses remain incomplete. General spectral-theorem, continuous-time, and infinite-dimensional claims remain outside the finite modules.
 
## §16 finite Pauli algebra follow-up (2026-12-26)

A code-to-audit reconciliation confirmed that the older §16 status
entries saying site commutation was missing are stale: all nine
distinct-site Pauli-axis commutators and same-site anticommutators
already exist in `FiniteQubitPauliCommutation.lean`. The same module
now additionally proves the three cyclic same-site products
`XY=iZ`, `YZ=iX`, and `ZX=iY` for arbitrary finite qubit count
and arbitrary spectator-state coordinates. The reverse products follow
from the existing same-site anticommutation laws.

This is the selected new finite, self-contained item. It records the
local Pauli multiplication table in the existing bit-string model;
it does not assert an infinite tensor-product result or any new
physical classification. The new proofs and audit update are
**UNVERIFIED** pending the user's Lean 4.19.0 / Mathlib 4.19.0 build.
No GitHub Actions were run.

## Section 8.4 audit reconciliation and finite Lüders addition (2026-12-26)

The stale entries for Theorem 8.19 and Proposition 8.20 have been
removed from the remaining-gaps list after checking the actual modules:
the general finite Naimark isometry is in
`FiniteGeneralNaimarkIsometry.lean`, and the arbitrary finite Kraus
instrument is in `FiniteGeneralKrausInstrument.lean`. The finite
non-diagonal affine-effect and POVM results for Theorem 8.17 and
Corollary 8.18 are also implemented in their dedicated modules.
These are finite-dimensional formalizations only.

A standalone single-effect Lüders theorem was added to
`FiniteGeneralMixedInstrument.lean`: for a finite density matrix ρ
and a positive-semidefinite matrix E, with
p = Re Tr(Eρ) > 0, it defines (√E ρ √E)/p and states positivity,
trace-one, and probability-rescaling results. The code is explicitly
**UNVERIFIED** pending Muse's Lean 4.19.0 build. No local build or
GitHub Actions were run.

## Muse-reported proof failures and structural repair (2026-12-26)

Muse built the two target modules at base commit `914c00f` and reported exactly five known errors, with no new or regressed errors:

- `FiniteOrthogonalVectorPythagoras.lean:50:16`
- `FiniteOrthogonalVectorPythagoras.lean:58:31`
- `FiniteOrthogonalVectorPythagoras.lean:99:19`
- `SingletCorrelation.lean:176:2`
- `SingletCorrelation.lean:178:2`

The failures shared proof-normalization problems rather than a mathematical gap or a need for stronger hypotheses:

1. **Conjugate of a finite sum:** the attempted `map_sum` rewrite did not match the target. The correct finite-star identity is `star_sum`; it now rewrites the conjugated finite sum directly.
2. **Conjugate of coordinate addition:** `map_add` did not expose the star of the coordinate sum. The proof now uses `star_add` before polynomial normalization, so the four Pythagorean terms are actually present for the ring tactic.
3. **Inductive cross term:** after unfolding the inner product and exchanging the two finite sums, the remaining inner sum is definitionally the pairwise-orthogonality hypothesis. The redundant `simpa [finiteComplexCoordinateInner]` step (which made no progress) is removed; the hypothesis is applied directly.
4. **Pauli-product components:** `ring_nf` normalized products of `Complex.I` into powers such as `Complex.I ^ 2`. The proof now performs polynomial normalization first, reduces `Complex.I_sq` second, and closes the resulting commutative-ring identity last. This ordering addresses the residual imaginary-unit terms rather than merely repeating the same normalization.

No definitions, theorem statements, theorem assumptions, or paper claims were changed. No assumptions were moved into definitions or helper lemmas. The family Pythagoras theorem still assumes pairwise orthogonality of the finite coordinate vectors. It is only the vector-norm clause of Proposition 16.3, equation (169); it does not prove the separate projector equivalence (168). The Pauli product theorem is a concrete finite-spinor algebraic identity used in the proof of Proposition 16.4, equation (170); it does not assert the full classification result by itself. The singlet expectation theorem remains a finite two-qubit coordinate model, not a replacement for the paper's general SU(2) invariance statement.

Dependency review: GitHub code search found no consumers of either finite-Pythagoras theorem or of `pauliDirectionAction_product_formula` outside its defining module. The finite singlet expectation theorem is used by `FiniteSingletProbabilities.lean` and `BellCHSH.lean`; its statement and definition are unchanged. Existing `pauliDirectionAction` remains used in `TwoTurnReturn.lean`; its definition and earlier square/involution proofs are unchanged. No other downstream edits were required.

The five corresponding compiler-error lines are marked `[x]` in `error/error.md`. This repair is **UNVERIFIED** pending the next Muse build. No build or GitHub Actions were run.

## Original paper source provenance and PDF cross-check (2026-12-26)

The repository tracks two readable UTF-8 LaTeX sources under `paper/`:

| Repository source | Size / lines | Library PDF comparison |
|---|---:|---|
| `paper/crp_crd_three_dimensional_closure.tex` | 189,717 bytes / 4,871 lines | Title, author, September 4, 2026 cover date, DOI `10.5281/zenodo.22313447`, two-part/26-section contents, and inspected theorem/equation material agree with `crp_crd_three_dimensional_closure(1).pdf` (64 pages). |
| `paper/crp_crd_omnidirectional_relational_dynamics.tex` | 84,462 bytes / 2,251 lines | Title, author, DOI `10.5281/zenodo.23114723`, and 16-section contents agree with `crp_crd_omnidirectional_relational_dynamics.pdf` (31 pages), but the TeX cover metadata says October 3, 2026 whereas the PDF cover says September 21, 2026. Exact edition identity is unresolved. |

Neither PDF cover nor TeX source declares a numbered version. The DOI and cover dates are recorded rather than inventing a version number. Both source files were fetched and read as UTF-8 text. Both conditionally input `phase_papers/common_phase_preamble.tex`; that dependency is absent from the repository tree, so repository-alone XeLaTeX compilation is not established.

The comparison checks bibliographic metadata, contents/section structure, and selected theorem/equation passages against the Library PDFs. It is not a byte-for-byte source-to-PDF reproduction check, nor a proof that every paper claim is mathematically correct. The October 3 / September 21 discrepancy is documented rather than silently editing the paper. No paper source, PDF, Lean file, or `error/` file is modified by this documentation update.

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

- **Theorem 8.17 (finite-dimensional, including dimension zero):** `FiniteDensityDomainAffineReadout` supplies only a real-valued function on finite density states, the binary affine law (53), and the probability bounds. The chain through `FiniteHermitianRealLinearReadout`, `FiniteHermitianReadoutComplexification`, `FiniteHermitianReadoutDensityAgreement`, and `FiniteDensityAffineReadoutEffect` constructs the real-linear Hermitian extension and complex-linear extension, proves star compatibility and pure-vector bounds, and reconstructs an effect (E) with (0≤E≤I), the trace representation on every density state, and uniqueness. This closes the finite-dimensional affine-density-to-effect route; it is not an infinite-dimensional or continuity theorem.
- **Corollary 8.18:** `FiniteDensityAffineReadoutPOVM.lean` derives the finite POVM effect family from a finite family of density-domain affine readouts normalized on every density state. The effects sum to the identity. This is the finite-outcome, finite-matrix version.
- **Theorem 8.19:** `FiniteGeneralNaimarkIsometry.lean` bundles the square-root Kraus amplitude as a complex-linear isometry, constructs a fixed input-sector embedding and its restricted local isometry, extends it to a unitary equivalence on the finite enlarged coordinate space, and proves agreement on the embedded input and the per-outcome effect compression (K_k^†K_k=E_k). The outcome-sector probability identity is also present. The implementation is a finite coordinate/direct-sum realization; it does not claim an infinite-dimensional dilation.
- **Proposition 8.20:** `FiniteGeneralKrausInstrument.lean` treats arbitrary finite outcome and Kraus indices. It proves the effects sum to identity, selective and nonselective positivity, trace/probability identification, conditional density normalization for positive probability, trace preservation of the nonselective operation, and trace-nonincreasing outcome maps. Positivity is checked after every finite-dimensional ancilla amplification. `FiniteGeneralNaimarkIsometry.lean` also constructs the corresponding outcome × Kraus × system isometry, fixed-sector embedding, finite unitary extension, coordinate agreement, and the summed branch-effect/readout compression. `FiniteGeneralMixedInstrument.lean` now additionally proves the standalone single-effect Lüders conditional-state result for any finite positive-semidefinite E, assuming only p=Re Tr(Eρ)>0 for normalization. These are finite-dimensional algebraic results; no infinite-dimensional trace-class claim is made.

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

# Source-to-formalization audit

## Source paper identifiers

1. **Complementary Relational Dynamics and Three-Dimensional Closure: From the CRP to Pair Exchange, Phase Flux, and Same-Type Hodge Return** — DOI: [10.5281/zenodo.22313447](https://doi.org/10.5281/zenodo.22313447).
2. **Omnidirectional Complementary Relational Dynamics: Sphere-Indexed Kernels, Gauge Transport, Memory, and Two-Turn Return** — DOI: [10.5281/zenodo.23114723](https://doi.org/10.5281/zenodo.23114723).

This audit compares the current Lean files with the two source papers.
It is intentionally conservative: a file is not described as proving a
paper proposition unless its hypotheses and conclusion have actually
been represented.

## Three-Dimensional Closure paper

### Proposition 4.8 and Corollary 4.9 — complementary zero readout

Source: Section 4, equations (7)–(8) and Corollary 4.9
(PDF pp. 8–9).

ComplementaryZeroReadout.lean formalizes the pair-sum observation
B(x₊, x₋) = x₊ + x₋ and proves that every pair (a, -a) with a ≠ 0
is a nonzero state with zero readout. It then derives that this
observation is not injective. The kernel is now characterized exactly:
a pair has zero readout if and only if its second component is the
negative of its first. A corresponding fiber theorem shows that two
states have equal readouts exactly when their difference is a
complementary pair. Thus each observation fiber is a translate of the
complementary kernel. This is the finite real two-component statement
in the paper, not a claim about arbitrary observation maps.

### Theorem 6.2 and Proposition 6.3 — observation-kernel dynamics

Source: Section 6, equations (11)–(12), Theorem 6.2, and
Proposition 6.3 (PDF p. 10).

ObservationKernel.lean formalizes both statements for an arbitrary
family of linear endomorphisms and a linear observation map:
- If a state lies in the observation kernel but has a nonzero later
  readout under one allowed evolution, then replacing it by zero
  changes that later readout in the same observation channel.
- If every allowed evolution preserves the observation kernel, then
  every state initially in that kernel remains invisible to the same
  observation channel.
- Kernel preservation is now characterized in both directions: it is
  equivalent to zero future readout for every initially kernel-valued
  state. Consequently, one nonzero future readout is an explicit
  certificate that kernel preservation fails.
- A further fiber-separation result handles two distinct states with
  the same initial observation: if an allowed evolution gives them
  different readouts, their difference is an initially invisible
  state that becomes visible. This also certifies failure of kernel
  preservation.
- The observation fibers are now characterized exactly: two states
  have equal readouts if and only if their difference belongs to the
  observation kernel. Equivalently, each nonempty fiber is a translate
  of that kernel.

The formalization captures the linear-algebraic implications in the
paper and the exact equivalence between invariant-kernel preservation
and universal future-readout vanishing. The time index is abstract, so
the strict positivity of t* is not represented. It does not assume or
prove continuity, a time-parameter semigroup law, a differential
equation, or a physical realization of the evolution family. The fiber-separation
theorem additionally requires additive groups and a ring of scalars,
so that differences of states are defined. These new results are
awaiting local Lean build verification.

### Proposition 7.2 and Theorem 7.3 — oriented pair exchange

PairExchange.lean defines the standard oriented exchange on the real
pair plane ℝ². It proves J² = −I, preservation of the positive
quadratic norm, determinant one, and the identification with
multiplication by i. It also proves that every 2×2 real
skew-symmetric generator is a unique scalar multiple of this exchange
and that the explicit trigonometric rotation flow obeys the one-parameter composition law and preserves the norm.
This is the coordinate-plane version of Proposition 7.2 and
Theorem 7.3. It does not prove the corresponding classification on an
arbitrary oriented two-dimensional inner-product space or the
unbounded field-generator factorization of Theorem 8.2.

### Theorem 8.2 — finite matrix generator factorization

FiniteGeneratorFactorization.lean gives a matrix-level specialization.
From JᵀJ = I, J² = −I, Kᵀ = −K, and JK = KJ, it proves
(JK)ᵀ = JK. It then proves K = −J(JK) and uniqueness of the
factor Ω = JK. The result is restricted to finite real matrices; the
source theorem's unbounded-operator domains and Hilbert-space
self-adjointness are not formalized.


### Theorem 13.7 — degree matching

Source: Section 13, equations (148) and Theorem 13.7 (PDF pp. 34–35).

The paper assumes an oriented inner-product space and defines
R_n(α, β) = ⋆(α ∧ β). Since the inputs have degree 1 and the
output degree is n - 2, matching degrees gives n = 3.

Current Lean status: SpatialClosure.lean proves the natural-number
degree equation only. It does not construct exterior powers, a metric,
orientation, or the Hodge star. This is a faithful formalization of the
arithmetic core, not the full geometric theorem.

### Propositions 13.9–13.10 — cross-product generation

Source: Section 13, Propositions 13.9 and 13.10 (PDF pp. 35–36).

Proposition 13.9 assumes abstract linear independence of A and B,
then concludes C = A × B is nonzero, orthogonal to both, and that
span{A,B,C} has dimension 3.

Current Lean status:
- CrossProduct.lean proves the two orthogonality identities.
- NondegenerateGeneration.lean proves that nonvanishing of the
  coordinate cross product is equivalent to at least one nonzero
  2x2 coordinate minor.
- AbstractIndependence.lean bridges Mathlib's indexed
  LinearIndependent hypothesis for (A, B) to the coefficient
  criterion and then to a nonzero coordinate minor. It also states
  the combined coordinate-model result: A × B is nonzero, is
  orthogonal to both inputs, and the span of (A, B, A × B) has
  finrank 3.
- ThirdDirection.lean proves that, under the same nonzero-minor
  condition, the generated cross product is outside the explicit
  set of linear combinations of A and B.
- LinearIndependence.lean proves the coefficient criterion for the
  input pair from the coordinate-minor condition and the three-vector
  coefficient criterion for (A, B, A × B). It also contains the
  Mathlib LinearIndependent theorem for the indexed family and the
  corresponding finrank = 3 theorem under the coordinate-minor
  hypothesis.
- The coordinate-model bridge and bundled dimension conclusion were
  included in an earlier revision that passed a full build with the
  repository's pinned Lean and Mathlib versions. Later additions to
  the repository have not yet been covered by a new full build.
  The theorem remains stated in the coordinate model over ℝ³; it
  does not formalize arbitrary oriented inner-product spaces or the
  Hodge-star construction from the paper.

Proposition 13.10 also states vanishing of the wedge product and of
the Hodge return. The current file proves only the corresponding
coordinate cross-product vanishing for zero inputs or a scalar-multiple
pair. It does not formalize wedge or Hodge operations.

### Theorem 13.11 — repeated cross products

Source: Section 13, equations (152)–(154) (PDF p. 36).

The two vector triple-product identities in CrossProduct.lean
match the displayed equations, and the span-membership theorems follow
from those identities. The coordinate cross product is now also
proved antisymmetric, zero on equal inputs, additive and homogeneous
in each argument. Lagrange's identity is formalized:
|a × b|² = |a|²|b|² - (a · b)². The scalar triple product is proved
cyclically invariant and sign-reversing under an argument swap. The
general BAC-CAB identity (a × b) × c = b(a · c) - a(b · c) is also
proved, together with its orthogonality corollary. The squared norm
is proved nonnegative, and Cauchy–Schwarz for the coordinate inner
product is derived from Lagrange's identity. Equality in that
inequality is characterized exactly by vanishing of the cross
product; combined with the coordinate-minor theorem, this identifies
the equality case with the coordinate degeneracy condition. These
remain coordinate identities over ℝ³. This is the most complete
correspondence among the current geometric modules.

### Proposition 9.4 — finite pure-state ray reconstruction

Source: Section 9, equations (90)–(92) (PDF p. 24).

`FinitePureStateRay.lean` proves the finite-dimensional complex
statement: if one component of ψ is nonzero, equality
conj(ψᵢ)ψⱼ=conj(φᵢ)φⱼ for every pair (i,j) is equivalent to the
existence of one scalar θ with normSq(θ)=1 such that φ=θψ.
The proof chooses a nonzero pivot component, obtains equality of
its squared magnitudes from the diagonal kernel entry, and uses the
pivot row to recover every component with the same phase. The
diagonal identity normSq(ψᵢ)=Γᵢᵢ is also formalized, together
with equality of component supports and preservation of total
squared population. This is a finite-coordinate theorem; the continuum projective-space topology
and measurable-field versions are not covered.

### Proposition 14.1 — rectified stereo viewpoint exchange

Source: Section 14, equations (155)–(157), Proposition 14.1
(PDF p. 36).

`FiniteStereoDisparity.lean` formalizes the rectified pinhole
coordinates xL=fX/Z and xR=f(X−B)/Z. It proves d=xL−xR=fB/Z,
that exchanging the viewpoints reverses the signed disparity,
that the magnitude is unchanged, and that a second exchange
restores the original disparity. At finite nonzero depth, zero
disparity is equivalent to a zero focal-length/baseline product.
Disparity is independent of horizontal scene coordinate X and is
invariant when baseline and depth are scaled by the same nonzero
factor. Under positive focal length, baseline, and depth, the chosen
disparity is positive. For nonzero
disparity the inverse depth formula Z=fB/d is also proved. This is
the coordinate geometry only: image matching, calibration, noise,
and perceptual depth inference are not formalized.

### Propositions 15.1 and 15.3 — dark-fringe cancellation and recovery

Source: Section 15, equations (158)–(163) (PDF p. 37).

`FiniteTwoPathInterference.lean` formalizes the two-path complex
amplitude state and its coherent sum. For A>0, the state (A,−A) is
nonzero, each path component is nonzero, and the total readout is
zero. A controlled phase on the second path is represented by a
complex unit u. The shifted amplitude is exactly A(1−u). The
general coherent intensity expansion includes both path populations
and their interference cross term; for unit phase u, the dark-fringe
recovery intensity is exactly 2A²(1−Re(u)). It is strictly positive
for A>0 and u≠1. Controlled phase shifts compose by multiplication,
and the coherent intensity is invariant under a common unit-modulus
phase on both paths. In contrast, the zero state remains zero under
the same operation. This proves the observation-fiber
separation mechanism in the finite two-path model. The angle
parametrization u=(cos δ,sin δ) is also formalized, and the exact
intensity identity 4A² sin²(δ/2) from equation (163) is proved.
Strict positivity follows whenever A>0 and sin(δ/2)≠0; the phase is the identity exactly at δ=2nπ, so the readout is nonzero precisely away from integer full turns.

### Proposition 16.5 — finite two-qubit singlet generator kernel

SingletUniqueness.lean represents a two-qubit state in the
computational basis and defines the total x-, y-, and z-spin generators.
It proves that the common kernel of all three total x-, y-, and
z-spin generators is exactly the one-dimensional complex line
spanned by the singlet vector, and that every real linear combination
of those generators also annihilates the singlet line. This is the
infinitesimal simultaneous-rotation statement in a fixed basis; the
full exponentiated SU(2) representation and invariance under every
rotation remain unformalized.

### Proposition 16.6 — finite two-qubit singlet correlation

SingletCorrelation.lean proves that a one-qubit Pauli observable
squares to |a|² times the identity (and is an involution for unit
directions). It defines the Pauli observable for an arbitrary real
three-vector on each tensor factor, applies their tensor-product
action to the computational-basis singlet, proves its squared norm
is 2, and evaluates the normalized Hilbert-space expectation. It
proves exactly ⟨σ(a) ⊗ σ(b)⟩ = −a·b for arbitrary real directions
and derives the vanishing local Pauli marginals.
FiniteSingletProbabilities.lean then defines the binary joint Born
probabilities and proves their nonnegativity for unit directions,
the exact 1/2 no-signalling marginals, and recovery of the singlet
correlation from the four outcomes. This is an explicit finite
two-qubit derivation. The noncommutative CHSH square identity is separately
formalized in FiniteCHSHOperator.lean.

### Theorem 16.7 — classical and singlet CHSH bounds

BellCHSH.lean proves that four predetermined binary outcomes give
a CHSH expression with absolute value exactly 2. It then proves the
classical bound |S| ≤ 2 for any finite probability mixture of such
local assignments. This formalizes the deterministic/local-hidden-
variable side of Theorem 16.7. It also proves the sharp 2√2
bound for the explicit two-qubit singlet Pauli expectation at unit
measurement directions, using Cauchy–Schwarz and the parallelogram
identity. The sharp value is attained by an explicit coplanar
45-degree setting, which strictly exceeds the classical local bound
2.

FiniteCHSHOperator.lean proves the general algebraic identity
C² = 4I − [A₀,A₁] ⊗ [B₀,B₁] for binary involutions with cross-party
commutation, represented in an abstract unital ring. It additionally
proves that the correction vanishes when either party's two observables
commute. This is the algebraic identity (180), with the tensor-product
notation represented by multiplication of commuting cross-party
operators. The new theorem
`finiteCHSHOperator_norm_le_two_sqrt_two` proves the general operator
norm bound in a unital complex C⋆-algebra. It assumes only that each
of the four binary observables is self-adjoint and squares to the
identity, and that every A observable commutes with every B observable.
The norm-one estimates are derived from self-adjointness and
involutivity; the two commutator bounds are then derived from
submultiplicativity and the triangle inequality, and the C⋆ identity
converts the CHSH square identity into the 2√2 operator-norm bound.
This applies to arbitrary finite-dimensional Hilbert-space
representations of the tensor-product observables, without fixing
dimension, basis, or a Pauli form. The theorem is stated in the
commuting-representation algebraic form and does not construct the
tensor-product algebra itself.

The new theorem and this audit update are **UNVERIFIED** pending
Muse's Lean 4.19.0 / Mathlib 4.19.0 build. No local build or GitHub
Actions were run.


### Remaining general/analytic quantum readout and measurement results

The entries below distinguish finite-coordinate results already implemented
from the remaining general or analytic extensions in Sections 8, 10, and 16.
A finite implementation listed here is not evidence for the corresponding
infinite-dimensional or continuous theorem.

- Proposition 8.13: FiniteBranchWeight.lean proves the real pair-plane
  quadratic-form classification using invariance under normalized
  rotations (the quarter-turn member suffices) and unit normalization.
  It also proves finite pair-norm orthogonal additivity, scalar
  homogeneity, the parallelogram identity, and the polarization
  identity recovering the pair inner product, symmetry of the inner
  product, and squared Cauchy–Schwarz. The arbitrary-Hilbert-space form of Theorem 8.14 remains open. The finite-dimensional complex Hilbert-space case of dimension at least two is now formalized in FiniteDimensionalBranchWeightQuadratic.lean, including construction of the orthogonal unit direction. The dimension-independent abstract theorem is conditional on unitary transitivity and an orthogonal unit witness. `FiniteProjectiveBornRule.lean` now also derives the finite projective-measurement probability normalization directly from a complete family of pairwise-orthogonal self-adjoint idempotent coordinate projectors: the branch vectors are constructed as `Pᵢψ`, their orthogonality follows from self-adjointness and zero pairwise products, and completeness gives their sum as `ψ`. Together with the finite-coordinate Pythagoras identity, this proves that the branch weights sum to one for a normalized input. The projector conditions are explicit theorem hypotheses, not hidden in a definition. This is a finite-coordinate projective-measurement result only; the arbitrary-Hilbert-space theorem remains open. The real pair inner product is
  additionally proved additive and real-linear in each argument; this
  remains a coordinate-plane result.
- Theorem 8.17 and Corollary 8.18: completed in the finite-
  dimensional non-diagonal setting by
  FiniteDensityAffineReadoutEffect.lean and
  FiniteDensityAffineReadoutPOVM.lean, including the dimension-zero
  case. The earlier FiniteDiagonalPOVM.lean is only a two-level
  specialization. Infinite-dimensional and continuity extensions
  remain open.
- Theorem 8.19: completed for finite non-diagonal POVMs in
  FiniteGeneralNaimarkIsometry.lean, including the bundled isometry,
  finite unitary extension, outcome-sector probability, and effect
  compression. Infinite-dimensional dilation remains open.
- Proposition 8.20: completed for arbitrary finite Kraus instruments
  in FiniteGeneralKrausInstrument.lean and for the square-root POVM
  instrument in FiniteGeneralMixedInstrument.lean. The latter now
  also proves the standalone single-effect Lüders conditional state
  for arbitrary finite E with E positive semidefinite and p=Re Tr(Eρ)>0.
  The finite matrix proofs do not imply an infinite-dimensional
  trace-class theorem.
- Proposition 8.21: FiniteDecoherence.lean formalizes the
  two-branch finite model, and FiniteMultiBranchDecoherence.lean
  treats arbitrary finite branch and apparatus-coordinate types.
  The general finite matrix partial trace is formalized in
  FiniteGeneralPartialTrace.lean, including positivity, trace
  preservation, adjoint preservation, tensor-factor composition,
  and the product-outer-operator overlap formula. Infinite-dimensional
  trace-class and continuous extensions remain unformalized.
- Theorem 8.22: FinitePointerCommutant.lean proves the finite
  algebraic commutant criterion for an idempotent pointer projector.
  The equivalence with invariance under the full continuous-time
  unitary group is held open: the existing finite-dimensional
  commutant theorem alone does not prove that analytic equivalence.
- Proposition 8.23: the finite algebraic commutant step is
  formalized in `FiniteProductPointerCoupling.lean`: for an injective
  diagonal system spectrum and a nonzero environment coupling, the
  product-coupling commutator condition is equivalent to diagonality
  of the system pointer matrix. `FiniteNondegeneratePointerEigenvector.lean`
  proves that every nonzero eigenvector of an injective finite
  diagonal observable is supported on exactly one coordinate.
  `FinitePointerSpectrumBroadcast.lean` also proves that the
  rank-one matrix generated by such an eigenvector has no
  off-diagonal entries. The normalized rank-one pointer theorem in
  that module independently derives a unique supported coordinate
  from the commutant condition. `FiniteControlledInteractionExponential.lean`
  proves the finite block-diagonal exponential identity and unitarity.
  These finite-coordinate results now also include
  `finiteControlledPointerMatrix_productState_action`, the exact
  controlled action on arbitrary finite product input vectors, and
  `finiteEnvironmentRecords_rankOneProjector_perfectly_distinguishes`,
  which constructs the rank-one record projector and proves that it
  fixes its normalized ray while annihilating an orthogonal ray.
  The finite state-vector record-generation and conditional-ray
  distinguishability steps are therefore formalized. No general
  bounded-operator spectral theorem or continuous-time
  Hilbert-space result is claimed.
- Theorem 8.26: FiniteRepeatableRecords.lean formalizes the
  finite two-component product-state argument. AbstractRepeatableRecords.lean
  generalizes its algebraic core to arbitrary system and apparatus
  types with complex overlap kernels and an interaction preserving
  their factorized product. It derives the repeatability overlap
  identity and proves orthogonality when record overlap has magnitude
  below one. This remains an overlap-kernel abstraction: the tensor
  product Hilbert-space construction and derivation of overlap
  preservation from Hilbert-space unitarity are not formalized.
- Propositions 8.28–8.29: FiniteBroadcastRecords.lean formalizes the
  finite-fragment overlap product and proves that one discarded
  fragment with orthogonal records removes all off-diagonal branch
  coherence. It also gives a finite shared-branch-label pointer model:
  each fragment's diagonal projectors are idempotent, distinct
  outcomes are orthogonal, projectors commute across fragments, the
  family is complete, and nonselective readout preserves every
  diagonal branch population. Every observer reads the same branch
  label in each branch. When all self-record overlaps are normalized
  to one, the diagonal reduced coherence is exactly the branch
  amplitude times its conjugate. General spectrum-broadcast density operators,
  arbitrary fragment Hilbert spaces, and the full measurement protocol
  remain unformalized.
- Corollary 10.2: FiniteCCRObstruction.lean proves the
  finite-dimensional trace obstruction: no finite complex matrix
  pair can satisfy [X,P] = iℏI for nonzero ℏ. The paper's continuum
  canonical commutator and its unbounded-operator domain assumptions
  remain unformalized.
- Theorem 10.7: FiniteFisherInformation.lean proves the finite
  weighted-sum amplitude–phase decomposition of momentum variance
  into phase-gradient variance and the nonnegative Fisher term
  (ℏ²/4)Σ(ρ′)²/ρ for positive normalized weights. It also proves a
  finite covariance–Fisher Cauchy–Schwarz bound for positive weights,
  and an equality identity under the explicitly linear finite score
  profile. These are finite weighted-sum statements. The continuum
  differential operator, integration-by-parts identity, position–
  momentum uncertainty inequality with its continuum boundary
  hypotheses, and genuine Gaussian equality case remain unformalized.
  The new covariance–Fisher theorem is **UNVERIFIED** pending Muse's
  Lean 4.19.0 / Mathlib 4.19.0 build; no local build or GitHub Actions
  were run.
- Theorem 16.7: the arbitrary-observable Tsirelson bound is
  already formalized in `FiniteCHSHOperator.lean` as
  `finiteCHSHOperator_norm_le_two_sqrt_two`. In a unital complex
  C*-algebra, for four self-adjoint involutions A₀,A₁,B₀,B₁ with
  every A observable commuting with every B observable, it proves
  the operator-norm estimate ‖C‖ ≤ 2√2. The proof derives the
  norm-one bounds from self-adjointness and involutivity, uses the
  noncommutative CHSH square identity, and applies the C*-norm
  identity. This covers finite-dimensional matrix representations
  without restricting to Pauli observables; it does not construct
  the tensor-product algebra or its canonical commuting embeddings.
  The exact declaration and semantically equivalent C*-norm bound
  were grep-checked before this audit update; no duplicate theorem
  was added.

  **VERIFIED:** Muse confirmed that `finiteCHSHOperator_norm_le_two_sqrt_two`
  passed in the full repository build.

FiniteDensityReadout.lean and FiniteSingletProbabilities.lean cover
restricted finite-dimensional readout and singlet-probability models;
they do not close these general measurement, decoherence, pointer, or
broadcasting results.

### Definition 20.1 / Proposition 20.2 — minimal primitive structures

Source: Section 20 (PDF p. 43); the proposition is conditional on
Definition 20.1's primitive-free naturality and minimal construction
from the two one-forms, wedge, metric, orientation, and Hodge star.

The finite coordinate component is now formalized in
`CRPCRD/FiniteProposition20_2SevenDimensional.lean`. In dimension
seven it applies the existing finite (n\ge4) stabilizer theorem to
show that an alternating bilinear vector-return map equivariant under
all coordinate-plane quarter-turns is zero; it also records that the
Hodge complement of a two-form has degree five, not one. These
quarter-turns are orientation-preserving isometries, so the displayed
equivariance identities are consequences of the paper's full
naturality premise, restricted to this finite family.

**Scope limitation:** this is a finite coordinate-generator
formalization, not the abstract exterior-power/SO(7) classification
on arbitrary oriented Euclidean spaces. It does not construct or
classify the exceptional stable three-form or seven-dimensional
cross-product structure. It therefore formalizes the algebraic
obstruction available under the minimal primitive restriction, not
the physical justification for adopting that restriction.

**UNVERIFIED:** the new module and root import have been pushed to
`main`, but have not been checked by Lean 4.19.0 / Mathlib 4.19.0.
Muse build confirmation is pending. No GitHub Actions were run.

### Theorem 24.1 — main conditional package

Source: Section 24 (PDF pp. 58–59).

The theorem has eight assumptions and nine conclusions, including
pair balance, complex structure, gauge covariance, continuity,
three-dimensional closure, and nodal winding. Existing modules cover
some algebraic components in restricted models: complementary
zero-readout, the real pair-plane complex structure, finite group
gauge covariance, Hodge-degree matching, and nondegenerate
cross-product generation. The continuum continuity equation, physical current-curl construction,
topological nodal winding conservation, and the complete conditional
implication from all eight assumptions to all nine conclusions are
not formalized. FiniteContinuity.lean, FiniteVectorCalculus.lean, and
FiniteWinding.lean provide only the discrete analogues described
below. The repository does not prove Theorem 24.1 as a whole.

### Theorem 24.1 — finite discrete continuity identity

FiniteContinuity.lean defines divergence on a finite directed graph.
For antisymmetric edge currents it proves exact cancellation of the
total divergence, then defines the density derivative as its negative
and proves total-density conservation. This is a finite discrete continuity identity only; the continuum
differential equation and the physical transverse current-curl
decomposition in Theorem 24.1 remain unformalized.


### Theorem 24.1 — finite phase-increment conservation

FiniteWinding.lean proves that the sum of consecutive increments
along a finite real phase lift telescopes to the endpoint difference.
A perturbation with equal endpoint values therefore preserves the
total increment and its integer winding label. This is a finite
real phase-lift identity only; the
topological degree of a continuous circle-valued field and the full
nodal winding conservation theorem remain unformalized.

### Theorem 24.1 — finite discrete divergence-of-curl identity

FiniteVectorCalculus.lean defines curl and divergence from three
pairwise-commuting linear operators representing abstract discrete
differences and proves both that the curl of a gradient vanishes and
that the divergence of the curl vanishes identically. This is the
discrete operator-cancellation identity only; the continuum
differential operators and the paper's physical current construction
remain unformalized.

### Remaining first-paper formalization gaps

The repository also does not yet formalize several further results
from the first paper:

- Theorem 8.6: derivation of the wave and Schrödinger equations from
  the stated self-adjoint generators, including the operator-domain
  and evolution hypotheses.
- Theorems 13.1 and 13.4: the full SO(V)-equivariant classification
  of alternating pair relations and natural same-type return maps.
  SpatialClosure.lean formalizes Hodge-degree matching, but not the
  representation-theoretic uniqueness and classification.
- Sections 18–19: `PurePowerClosureAndFermatBoundary.lean` now
  defines the continuous real pure-power closure for nonnegative inputs
  and positive real exponents, proves Proposition 18.2 and the
  zero-insertion identities of Proposition 18.4, and records the
  integer Fermat equation and its exponent-two (3,4,5) example.
  Proposition 19.2 is formalized conditionally on the Fermat statement
  by constructing models with the same arithmetic statement and
  arbitrarily large independent spatial-dimension fields. The proof
  of Fermat's Last Theorem itself is not formalized. No dimension
  conclusion is inferred from the power identities or Fermat equation.
- Proposition 20.2: the conditional exclusion of the seven-dimensional
  branch under the minimal primitive-structure condition.
  Minimality.lean proves the Hodge-degree obstruction, but not the
  full naturality and exceptional-structure classification.
- Proposition 12.5: the regular-lattice continuum scaling limit,
  including its limiting hypotheses and convergence estimate, remains
  unformalized. The finite graph Schrödinger vector-field density
  identity, Hermitian edge-current conservation, regional cut-flux
  balance, graph-distance transfer-order vanishing, and finite
  matrix-exponential factorial-tail estimate for Propositions
  12.2–12.4 are implemented in
  `FiniteGraphSchrodingerPropagation.lean`,
  `FiniteHermitianCurrent.lean`, and `FiniteContinuity.lean`.
  These are finite algebraic and discrete estimates; they do not
  establish the regular-lattice continuum limit or finite propagation
  speed in the continuum.
- Theorem 22.5: FiniteGaugeCovariantDerivative.lean proves
  the discrete link-covariant difference transforms by the target
  vertex phase under simultaneous field and connection gauge
  transformations. It also proves real/imaginary wedge invariance
  under multiplication by any unit complex scalar. The continuum
  covariant derivative, one-form-valued wedge construction, and
  Hodge-output frame-independence remain unformalized.
- Proposition 22.18: FiniteHermitianCurrent.lean derives the
  exact discrete local continuity equation from the finite
  Schrödinger vector field. Under Hermitian pair coupling, the
  associated edge current is antisymmetric, vanishes on self-edges,
  cancels pairwise across opposite orientations, and has zero total
  divergence. For every finite vertex region, the regional
  density-rate sum equals the negative outward cut flux; replacing
  the region by its complement reverses that flux, so the two
  regional density-rate sums cancel exactly. Hermiticity also forces
  each diagonal coupling entry to be real. FiniteContinuity.lean
  supplies the abstract discrete conservation identity. These are
  finite-graph continuity and control-volume results. The continuum
  covariant Schrödinger equation, differential current, and local
  PDE derivation remain unformalized.
- Proposition 22.6: FinitePullbackConnection.lean proves the
  discrete gauge invariance of the phase-gradient form dS−ℏA.
  The continuum differential-form statement and treatment of phase
  defects remain unformalized.
- Theorem 22.7: FiniteTransverseShear.lean proves the
  three-coordinate Euclidean identity
  C = (m/(2ℏ))∇ρ × v = (m/(2ℏ))∇logρ × j, with j = ρv,
  and orthogonality to both input directions.
- Proposition 22.8: CrossProduct.lean proves that the coordinate
  cross product vanishes exactly when one input is zero or the
  second is a scalar multiple of the first. FiniteTransverseShear.lean
  transfers this degeneracy criterion to C when its prefactor is
  nonzero. The manifold Hodge identities, phase-defect condition,
  and full current-curl/vorticity decomposition remain unformalized.
- Proposition 22.9: FiniteTransverseShearEvolution.lean formalizes the finite-coordinate first variation of the Hodge-dual shear, its exact quadratic finite-increment remainder, and the criterion that a zero-shear state has a nonzero first-order source exactly when the linearized cross-product coefficient is nonzero. The full smooth time-dependent differential-form identity, fixed-metric Hodge differentiation, and continuum tangency statement remain unformalized.
- Proposition 22.10: the pointwise one-coordinate alignment case is
  covered by the finite parallel-input zero-shear theorem, but the
  spacetime ansatz and its preservation by an evolution remain
  unformalized.
- Proposition 22.11: FiniteShearCreationExample.lean verifies the
  pointwise coordinate calculation yielding the nonzero component
  λ/(ℏe) from transverse Gaussian-density and potential gradients.
  The Schrödinger/Madelung PDE derivation and time-evolution formula
  remain unformalized.
- Theorem 22.13: CrossProduct.lean and
  NondegenerateGeneration.lean cover the pointwise coordinate fact
  that independent gradients generate a nonzero vector orthogonal to
  both. The regular-level-set theorem, smooth embedded nodal-line
  structure, tangent-kernel identification, and metric Hodge-dual
  statement remain unformalized.
- Proposition 22.14: FiniteNodalVelocity.lean formalizes the finite
  coordinate normal-velocity construction for independent real and
  imaginary gradients. It proves the two differentiated nodal
  constraints, orthogonality to the generated nodal direction, and
  uniqueness among velocities satisfying those constraints with zero
  tangential component. Smooth nodal-line existence/transport and the
  full manifold statement remain unformalized.
- Propositions 22.15–22.16: FiniteWinding.lean proves finite
  phase-lift endpoint and winding-label identities, including the
  sampled circulation formula; FiniteNodalCreation.lean formalizes
  the displayed quadratic normal form, singular critical node, two
  positive-parameter branches, and their opposite transverse
  Jacobian signs. Continuous integer degree, homotopy invariance, and
  the global topological degree-balance argument remain unformalized.
- Proposition 22.17: FiniteWinding.lean proves the finite sampled-path
  analogue of the phase-winding circulation formula (251), separating
  the integer phase contribution from discrete connection transport.
  The continuum Stokes theorem and curvature-flux formula (252)
  remain unformalized.
- Theorem 22.21 and Propositions 22.22–22.23: the covariant-gradient
  Hodge bridge, its reinsertion into the connection update, induced
  curvature source, and conditional holonomy signature.

## Omnidirectional Complementary Relational Dynamics paper

### Sections 3.1–3.4 — finite spinor two-turn return

TwoTurnReturn.lean formalizes a two-component complex spinor with an
explicit real-linear complex structure. The declared half-angle action
obeys the physical-angle addition law and is evaluated at zero, 2π,
and 4π: it is the identity, minus the identity, and the identity,
respectively. The ordinary phase action is separately formalized and
identified with the half-angle action at twice its phase parameter.
This records the paper's distinction between a 2π ordinary phase
cycle and a 2π physical-frame turn. A finite coherent-reference readout is
then expanded into the two spinor norms and twice the real cross term.
After the one-turn sign change, the cross term reverses. The two
readouts are therefore distinct exactly when that cross term is nonzero.

This captures the algebraic endpoint and interference statements in
Sections 3.1–3.4. It does not construct the SU(2) → SO(3) covering map,
prove its topological double-cover property, construct a spin structure
or associated bundle, or establish a physical frame-rotation realization.
Those geometric and topological claims remain outside the current Lean
formalization.


### Proposition 4.2 — pure relation kernel

Source: Section 4.1, equations (30)–(34) (PDF pp. 9–10).

The rendered PDF page (not only extracted text) shows the source
convention explicitly:

- Equation (32) is Γ_Ψ(Ω,Ω') = Ψ(Ω)conj(Ψ(Ω')).
- Equation (33) places conjugation on the first test function, giving
  the Hermitian sesquilinear quadratic form and the stated absolute
  square.
- Equation (34) uses conjugation on the first coefficient.
- Equation (36) uses the same Hermitian convention for the sampled
  quadratic expression.

The earlier audit claim that these equations omitted conjugation was
incorrect. It arose from relying on text extraction that lost the
overline glyphs; the page image resolves the ambiguity.

The finite code uses ψ_code = conj(Ψ_source). Thus its Gram expression
conj(ψ_code(i))ψ_code(j) equals the source expression
Ψ_source(i)conj(Ψ_source(j)). The operator's range direction
conj(ψ_code) is the source field Ψ_source. This is a change of
feature-variable convention, not a change to the source theorem.
The finite real module's hypothetical unconjugated-product example
does not describe the source kernel and must not be cited as a
counterexample to Proposition 4.2.

`FiniteComplexPositiveKernel.lean` follows the displayed Hermitian
quadratic convention in equations (34) and (36). The finite sampling
proof does not establish the weak-convergence limit or the continuum
integral-operator statement.


The separate `FiniteComplexPureKernel.lean` formalizes the finite
complex Hermitian specialization Γ(i,j)=conj(ψᵢ)ψⱼ. Its code feature
ψ is the conjugate of the source field Ψ, so this is exactly
ΓΨ(i,j)=Ψᵢconj(Ψⱼ). It proves common unit-modulus phase invariance,
exact squared-magnitude scaling under an arbitrary common scalar,
and the norm-square factorization of the Hermitian quadratic form.
The associated operator factors through one scalar pairing; for
nonzero ψ its range spans the line generated by the conjugate
feature vector, and its nullspace is exactly the vanishing-pairing
subspace. The conjugate feature vector is an eigenvector with
eigenvalue Σᵢ normSq(ψᵢ), and the operator composition is
Kψ²=(Σᵢ normSq(ψᵢ))Kψ. A normalized state therefore gives an
idempotent rank-one projector fixing that vector. The module also
proves preservation of this pure-kernel form under nonnegative
sampling, gives the sampled diagonal and trace identities, and
bounds the normalized sampled trace in [0,1]. Separately,
`FiniteComplexPositiveKernel.lean` proves that the actual sampled
matrix trace is nonnegative and is no larger than the original trace
when all sampling weights lie in [0,1]. This is a finite
sesquilinear specialization matching the source's displayed
Hermitian convention after the explicit feature substitution
ψ_code = conj(Ψ_source). The continuum complex integral operator and
its measure-theoretic rank-one statement remain unformalized.

The earlier `FinitePureKernel.lean` real-valued algebra separately
proves the corresponding real rank-one composition, eigenvector,
nullspace, generated-range, and normalized projection identities.
Neither finite module constructs the continuum integral operator
or its measure-theoretic rank-one proof.

### Proposition 4.3 — finite complex weighted-kernel sampling

Source: Section 4.1, equations (34)–(36) (PDF pp. 10–11).

FiniteComplexPositiveKernel.lean defines a finite complex kernel with
Hermitian symmetry and positivity under the sesquilinear quadratic
form Σᵢⱼ conj(cᵢ)Kᵢⱼcⱼ. For nonnegative sampling weights, it defines
the sampled matrix √wᵢ Kᵢⱼ √wⱼ, proves that Hermiticity is preserved,
and proves the exact quadratic-form identity obtained by replacing
each coefficient cᵢ with √wᵢcᵢ. Positivity of the sampled matrix
therefore follows directly from positivity of the original finite
kernel. This is the finite weighted-sampling statement only; the
continuum kernel hypotheses, weak convergence of the discrete
measures, and the double-integral convergence in (36) are not
formalized.

Source-convention qualification: the displayed positivity formula
(34) and convergence integrand (36) omit complex conjugation on the
first coefficient/function, while the proof of Proposition 4.3
explicitly invokes c*G c. The module follows the sesquilinear
convention indicated by that proof. It does not silently assert that
the unconjugated formulas as printed are positive for arbitrary
complex coefficients.

### Proposition 4.4 — cocycle condition

Source: Section 4.2, equations (37)–(38) (PDF p. 10).

The proposition concerns transition functions of local bundle
representatives. Cocycle.lean proves the scalar triple-overlap identity
from three representative equations when one local value is nonzero.
It now also proves that nonvanishing propagates to the other two local
representatives and all three transition factors, and packages these
conclusions together. It also records a counterexample showing that the nonzero local
representative hypothesis is essential: if all representatives vanish,
the transition equations alone do not force the cocycle product to be
one. It does not formalize the bundle transition-function axioms,
open-cover structure, continuity, or the global gluing statement.

### Remaining omnidirectional results

Finite sampling positivity (Proposition 4.3) now has a general
finite real Gram-kernel specialization in FiniteGramKernel.lean:
the kernel is symmetric and its quadratic form factors as a sum of
squares for every finite feature map. The nullspace of that quadratic
form is characterized exactly by vanishing of every feature-space
coordinate, and diagonal kernel entries are nonnegative.
FinitePureKernel.lean also
covers the finite rank-one specialization. These do not establish
the paper's full complex-valued or continuum statement.

Proposition 5.1 states that one fixed detector intensity is a
non-injective linear functional on density operators when the
admitted Hilbert space has dimension at least two. SingleReadout.lean
proves a finite real linear-functional analogue: every scalar linear
functional on a three-coordinate real state space has a nontrivial
kernel and is therefore non-injective. It now also proves the general
rank-nullity statement that every real linear map from a finite-
dimensional vector space of dimension at least two into ℝ is
non-injective, and a division-ring generalization for linear maps
from finite-dimensional spaces into their scalar field. This includes
complex-linear scalar readouts on complex vector spaces of dimension
at least two.

FiniteDiagonalDensity.lean adds a three-level diagonal density-state
simplex: three nonnegative real populations with total population one.
For every real coefficient triple, it constructs a sufficiently small
trace-preserving population perturbation orthogonal to the detector
coefficients, proving that every scalar linear detector on this simplex
is non-injective. It also characterizes the constant case exactly:
the detector is constant on all states if and only if all three
coefficients are equal. The observation fibers are characterized
exactly: two states have the same detector output if and only if
their population-difference vector is orthogonal to the detector
coefficient triple. The total population difference between any two
trace-one states is also proved to be zero. It also derives non-injectivity for every complex
three-component rank-one intensity detector after restriction to the
diagonal states. This is a finite real diagonal-state specialization;
it does not formalize arbitrary-dimensional complex density operators.

FiniteDensityReadout.lean adds an explicit finite-dimensional
density-matrix example. It represents real symmetric 2×2 matrices by
their three independent entries, defines positive semidefiniteness
through the associated quadratic form, and imposes trace one. It
constructs two distinct positive trace-one states with the same
first-diagonal-entry detector result, proving non-injectivity for this
particular detector on this finite real density-state model. It also
defines a whole one-parameter family of states with fixed diagonal
entries and bounded off-diagonal coherence. Every member has the same
detector output, while every nonzero coherence parameter gives a state
different from the zero-coherence state. The parameter is restricted
by |t| ≤ 1/2 to ensure positive semidefiniteness. The module now
also defines detectors for the second diagonal entry and the
off-diagonal entry. It proves that the second-diagonal detector cannot
distinguish states whose off-diagonal coherence changes, and that the
off-diagonal detector cannot distinguish diagonal states whose
diagonal populations change while preserving trace one. Thus each of
the three independent matrix-entry readouts is individually
non-injective on this finite real density-state space. The module also treats arbitrary linear combinations of the three
matrix entries on the trace-one state space. It constructs a
sufficiently small trace-preserving perturbation in the disk
s²+t² ≤ 1/4 and proves its positive semidefiniteness by a
two-dimensional Cauchy–Schwarz estimate. For any coefficients
(α,β,γ), the detector αa+βb+γc is therefore non-injective: if its
restriction to the trace-one plane is constant, any nonzero
admissible perturbation is invisible; otherwise a nonzero perturbation
orthogonal to its coefficient direction is invisible. The exact
constant-detector condition is also characterized: the detector is
constant on all trace-one states if and only if its two diagonal
coefficients agree and its off-diagonal coefficient is zero. In addition,
for every normalized real vector (u,v), it constructs two distinct
positive trace-one real symmetric matrices whose expectation against
the rank-one detector (u,v)ρ(u,v)ᵀ is exactly 1/2 for both states.
This proves non-injectivity for every real linear entry detector and
every normalized real rank-one detector in the two-dimensional real
model. A separate `FiniteBlochBallState` model now represents a
three-coordinate unit ball and proves that every real linear scalar
detector on that ball is non-injective. It also characterizes the
constant detectors exactly: all three coefficients must vanish.
The module further writes the intensity of an arbitrary complex
two-component detector vector (p+iq,r+is) as a constant plus a real
linear functional of the Bloch coordinates, and derives
non-injectivity without requiring the detector vector to be
normalized. For normalized detector vectors, it also proves that the
three real Bloch coefficients have unit squared norm. A finite Hermitian 2×2 density-state encoding
is now defined by its two real diagonal entries and the real and
imaginary parts of the upper off-diagonal entry. Positivity is characterized exactly by the 2×2 Hermitian
criterion: at trace one, quadratic-form positive semidefiniteness is
equivalent to re²+im² ≤ a*d. The forward direction is proved by
testing the quadratic form (including the zero-diagonal boundary
case); the reverse direction is proved by completing squares. Trace
one and determinant positivity also force both diagonal entries to
be nonnegative. The module constructs conversions between this
Hermitian encoding and the three-coordinate unit ball and proves
both roundtrip identities. It also transfers the
complex rank-one detector non-injectivity theorem, without a
normalization restriction, to this Hermitian density-state encoding.
More generally, an arbitrary Hermitian 2×2 observable is encoded by
four real coefficients; its expectation is affine-linear in Bloch
coordinates, and non-injectivity is proved for every such observable.
The constant-observable case is characterized exactly: the
expectation is the same for every density state if and only if the
observable is a scalar multiple of the identity. Thus the finite
two-dimensional result is not restricted to rank-one observables. A
final identity makes the rank-one detector an explicit special case
of the general Hermitian-observable detector, and derives its
non-injectivity directly from the general theorem.
This is a finite two-dimensional complex-state formalization, not
the arbitrary-dimensional complex Hilbert-space theorem in
Proposition 5.1, which remains unformalized.

The following further omnidirectional results remain outside the
current formalization:
- Theorem 9.4 and Corollary 9.5: FiniteSpectralSectors.lean
  covers a finite diagonal-mode sector analogue. The continuum
  sphere-indexed spherical-harmonic spectrum and anisotropic-coupling
  memory bound remain unformalized.
- The continuous-time form of Theorem 10.1: the operator-valued
  variation-of-constants memory kernel and its analytic hypotheses.
  FiniteBlockMemory.lean covers only a discrete scalar analogue.
- Theorem 10.3: FiniteNonlinearMemory.lean covers discrete causal
  history dependence and exact accumulated memory. The continuum
  nonlinear Volterra equation and its Fréchet-derivative kernel remain.
- Proposition 10.4: FiniteReturnEnergyLedger.lean formalizes a finite orthogonal energy-balance ledger. With return work defined as the residual in the resolved energy balance, the full-state balance and zero initial unresolved state imply the exact negative unresolved-energy plus unresolved-dissipation identity and its nonpositive sign under nonnegative dissipation. A generalized identity allows nonzero initial unresolved energy and gives a concrete positive-return example when that stored energy is released into the resolved component; this isolates the role of the zero-initial-unresolved hypothesis. The module also supplies a two-coordinate counterexample: a Euclidean-skew rotation has zero unweighted energy rate but opposite rates at two states under one fixed positive diagonal weighted metric. The incompressible Navier–Stokes energy equality, projection commuting with the Laplacian, nonlinear weighted flux terms, and continuum boundary hypotheses remain unformalized.
- Theorem 11.1: FiniteUnitaryFeedback.lean covers a two-level
  diagonal-unitary density update, its coupled finite iteration,
  and an explicit-Euler scalar connection equation with positive
  stiffness and a diagonal-observable readout. Under the Euler step
  condition it proves the step-independent bound
  |a₀| + |λ|C/(κk). FiniteStochasticEvolution.lean is a separate
  stochastic-channel model. The infinite-dimensional trace-class
  ODE, general operator-valued feedback, and continuous-time
  global well-posedness remain.
- Proposition 12.2 and Corollary 15.1: the type-level composition
  is encoded in TypedGlobalUpdate.lean; existence of the physical
  promotion/re-insertion maps and the global analytic closure theorem
  remain unproved.
- Proposition 14.2: the physical loop model's radial and short-time
  asymptotics. PhaseContrast.lean formalizes only the exact four-cell
  cancellation identity.
- Sections 3.2–3.5: TwoTurnReturn.lean formalizes a finite
  half-angle spinor action and coherent-reference sign readout. It
  now instantiates the complex-structure generator as Jₙ = −iσ(n)
  for every unit Pauli direction and proves its square is −I. The
  actual SU(2) matrix double-cover map, associated spinor bundle over
  a general SO(3) frame bundle, global lift, and topological loop
  classification remain unformalized.
- Sections 4 and 7: FiniteGramKernel.lean and FinitePureKernel.lean
  cover finite real Gram positivity and finite pure kernels. Continuous
  positive-kernel sampling, continuous-path interference, and
  positivity preservation for coherently reference-routed transported
  kernels in curved connections remain unformalized.
- Sections 6.1–6.2: calibrated multiview ray relations, visibility
  probabilities, occlusion-weighted transverse precision, uniqueness
  of the promoted scene estimate, and its error/covariance bounds are
  not formalized.
- Proposition 11.2: FinitePullbackConnection.lean formalizes the
  discrete cochain identities for pullback of connection, gauge
  covariance, triangle curvature, path-integral pullback, closed-loop
  additive holonomy invariance, path concatenation, and functoriality.
  The concatenation theorem proves that two based closed loops remain
  closed when concatenated and that their additive holonomies sum. Smooth principal-bundle connections,
  differential-form curvature, and equality of continuum
  angular/spatial loop holonomies remain unformalized.
- Section 14: the listed stereoscopic, coherence-network, holonomy,
  feedback, two-turn, and factorial-phase tests are operational
  protocols rather than formalized mathematical theorems.



### Section 8.3 — finite group-valued gauge transport

GaugeTransport.lean defines arrow transport elements valued in an
arbitrary group, with composition convention
g(j,k) * g(i,j) = g(i,k). It proves that vertex-wise changes of frame
preserve this cocycle, that successive gauge changes compose by
pointwise group multiplication, and that transport along every finite
vertex path is conjugated by the frame changes at its endpoints. For a
closed path this gives conjugacy of holonomy at the base vertex; the
three-edge theorem is a special case. Path concatenation is also
formalized, with the composite transport equal to the second-segment
transport multiplied by the first-segment transport. It also proves
that every conjugacy-invariant observable of closed-path holonomy is
gauge-invariant, and that the holonomy element itself is unchanged
when the structure group is abelian. The model also proves preservation of the inverse-edge law g(j,i) = g(i,j)⁻¹ under gauge transformation and gives the one-edge loop conjugation identity. For every finite path satisfying the inverse-edge law, it constructs the reversed vertex sequence and proves that transport along the reversed path is the inverse of forward transport. The single-edge reverse and immediate edge-roundtrip identities are special cases. For two paths with the same endpoints, it identifies the relative-loop transport as the inverse transport of the first path multiplied by the transport of the second. It also proves that traversing any finite path followed by its constructed reverse path has identity transport and returns to the starting vertex. This is a purely algebraic
finite-path statement. It does not construct a
principal bundle, a topological cover, a continuous connection, or
parallel transport along general paths.


### Theorem 9.1 and Proposition 9.2 — predictive closure and error floor

ObservationKernel.lean now includes a set-level result independent of
linearity: a deterministic reduced evolution on the image of a readout
exists exactly when the readout fibers are preserved by every admitted
evolution. It also formalizes the two-state prediction-error lower
bound in an arbitrary pseudometric target space. If two states have
the same readout, every deterministic predictor assigns them the same
prediction; the maximum of their two target errors is at least half
the distance between their true targets.


### Proposition 9.3 — finite weighted-graph Dirichlet form

FiniteDirichlet.lean defines a weighted finite directional energy as a
sum of nonnegative edge weights times squared differences. It proves
nonnegativity, exact equality with the expanded off-diagonal kernel
expression, and zero energy for constant profiles. For complete
finite graphs with strictly positive weights, it also characterizes
zero-energy profiles exactly as the constant profiles. This is a finite graph analogue; the sphere-
indexed continuum Laplacian, its spectrum, and its analytic domain
remain unformalized.


### Theorem 9.4 and Corollary 9.5 — finite spectral-sector analogue

FiniteSpectralSectors.lean formalizes nonnegativity, strict
monotonicity, injectivity, and the unique zero at degree zero for the
scalar degree eigenvalue ℓ(ℓ+1), then defines a diagonal finite-mode operator
and proves that an eigenvector is supported only on modes carrying
its eigenvalue. It also proves that a coupling matrix with zero
entries between distinct spectral values preserves each spectral
sector. This is a finite coordinate analogue only; the continuum
sphere-indexed Laplacian, construction of spherical harmonics, and
anisotropic coupling estimates are covered algebraically by `AnisotropicMemoryEstimate.lean`: assuming the off-diagonal coupling blocks have norm at most |ε| C_V and the unresolved propagator has norm at most M exp(−α(t−s)), it proves the second-order memory-kernel bound and the first-order initial-forcing bound. The propagator decay estimate itself and the continuous-time evolution construction remain unformalized.


### Proposition 9.6 — anisotropic memory-kernel estimates

`AnisotropicMemoryEstimate.lean` works in a normed algebra and represents the memory kernel as the product of the resolved-to-unresolved coupling, unresolved propagator, and reverse coupling. Under the explicit bounds `‖L_PQ‖, ‖L_QP‖ ≤ |ε| C_V` and `‖V_Q(t,s)‖ ≤ M exp(−α(t−s))`, submultiplicativity gives the stated second-order bound `|ε|² M C_V² exp(−α(t−s))`. The initial unresolved-state forcing is bounded at first order in |ε|. These estimates are conditional on the propagator bound; no continuous-time semigroup or decay theorem is established.


### Theorem 10.1 — finite discrete block-memory analogue

FiniteBlockMemory.lean defines a coupled two-component scalar
discrete-time system and proves an exact resolved-state decomposition:
the resolved component equals the free propagation of its initial
value plus a causal memory accumulator driven by the unresolved
trajectory. It also proves that this memory term vanishes when the
unresolved trajectory is identically zero. This is a finite discrete
analogue only; the continuous-time variation-of-constants formula,
operator-valued memory kernel, and Banach-space regularity hypotheses
of Theorem 10.1 remain unformalized.



### Theorem 10.3 — finite nonlinear causal memory

FiniteNonlinearMemory.lean models the nonlinear forcing at each
discrete step as an arbitrary functional of the history truncated at
that step. It proves that histories agreeing through the current step
produce identical forcing, and that every trajectory of the recurrence
has an exact decomposition into homogeneous evolution plus accumulated
nonlinear memory. The continuum nonlinear Volterra equation and its
Fréchet-derivative memory kernel remain unformalized. The module also proves a finite-step sensitivity estimate: under a contraction condition on the unresolved self-feedback and a uniform δ bound on the difference of two resolved histories, the unresolved trajectories differ by at most (|B|+Lx)δ/(1−|A|−Ly). This is a discrete analogue of estimate (100); the continuous Banach-space fixed-point argument and its function-space regularity remain unformalized.

### Theorem 11.1 — finite unitary feedback analogue

FiniteUnitaryFeedback.lean gives a two-level discrete-time analogue
of the paper's unitary kernel–connection feedback. Diagonal unitary
phase conjugation preserves the Hermitian trace-one positivity
conditions and composes by addition of phases. The coupled finite
iteration preserves admissible density states at every step. The
scalar connection update includes an explicit-Euler
specialization of ȧ = −κka + λj for scalar stiffness k>0. A
diagonal two-level observable supplies a readout whose bound follows
directly from the density-state positivity and trace-one conditions.
Under 0<δκk≤1, the Euler iteration satisfies the step-independent
bound |a₀| + |λ|C/(κk). This does not formalize the infinite-dimensional
trace-class equation, the general affine operator H(a), the
matrix-valued connection system, or continuous-time local/global
well-posedness.

FiniteStochasticEvolution.lean is a separate supplementary model:
column-stochastic kernels preserve finite probability states, compose
associatively, and act compatibly with successive evolution. It is
not the unitary feedback system in equations (110)–(111).

### Proposition 14.1 — factorial phase contrast

PhaseContrast.lean formalizes the four-cell contrast under reversal of
the prepared-flow sign and loop orientation. It proves exact
cancellation of the preparation-only and loop-only terms, leaving the
double-odd prepared-flow contribution plus the residual interaction
contrast. It also proves that a residual independent of either sign
has zero double-odd contrast. This is the scalar algebraic identity;
the physical loop model and its radial/short-time asymptotics are not
formalized.


### Propositions 12.2 and Corollary 15.1 — typed global update composition

TypedGlobalUpdate.lean packages the observation, promotion,
re-insertion, and evolution maps with explicit source and target
types, then defines their global composition. It proves the composed
update is a total map from state × input to state. This is the
type-level composition only; existence of the physical promotion and
reconstruction maps, and the global well-posedness theorem, remain
unproved.


## Verification

A full `lake build` succeeded at an earlier checkpoint with the
repository's pinned Lean 4.19.0 and Mathlib v4.19.0 toolchain. That
checkpoint predates subsequent additions. The following newer results
remain unverified by a later full local build, so the project is still
in progress:

- Finite spinor half-angle composition law and return at 0, 2π, and 4π, together with the coherent-reference interference expansion and the exact cross-term criterion for readout equality.
- Exact finite discrete block-memory decomposition for a coupled resolved–unresolved scalar system.
- Nonlinear causal-history dependence and exact homogeneous-plus-accumulated-memory decomposition for a finite discrete recurrence.
- Positivity and total-mass preservation under finite column-stochastic evolution, closure and associativity of kernel composition, and sequential/composed evolution equivalence.
- Two-level diagonal-unitary conjugation preserving Hermitian trace-one positivity, phase-composition law, and a bounded-readout scalar damped connection recurrence estimate.
- Exact four-cell double-odd phase contrast and cancellation of preparation-only and loop-only terms.
- Finite weighted-graph Dirichlet positivity, expanded off-diagonal kernel identity, and exact constant-profile characterization of the zero-energy kernel for positive complete graphs.
- Nonnegativity, strict monotonicity, injectivity, and unique zero mode of the scalar spherical degree eigenvalue ℓ(ℓ+1), finite spectral-sector support, and preservation under block-diagonal mode coupling.
- Finite complex weighted-kernel sampling: Hermiticity and the exact square-root-weighted quadratic-form identity, with positivity inherited from the original finite sesquilinear kernel.
- Finite antisymmetric-current divergence cancellation and total-density conservation.
- Finite phase-increment telescoping and preservation of its integer winding label under endpoint-preserving perturbations.
- Discrete curl-of-gradient and divergence-of-curl cancellation for three pairwise-commuting linear operators.
- Type-level global update composition with explicit observation, promotion, re-insertion, and evolution maps.
- Oriented pair exchange, its complex-number correspondence, norm-preserving trigonometric flow and one-parameter composition law, and unique coordinate classification of real 2×2 skew-symmetric generators.
- Finite real matrix factorization of a commuting skew generator through an orthogonal complex structure.
- Deterministic CHSH identity and the classical bound for finite mixtures of local binary assignments, plus the Pauli-derived sharp 2√2 singlet bound and an explicit strict violation.
- Finite two-qubit common-kernel characterization of the singlet under all three total Pauli-spin generators, including annihilation by arbitrary real linear combinations.
- Pauli observable square identity and unit-direction involution, plus explicit finite two-qubit singlet expectation −a·b, singlet norm-squared normalization, and vanishing imaginary amplitude.
- Finite binary singlet joint probabilities, nonnegativity for unit settings, exact no-signalling marginals, and recovery of the two-qubit correlation.
- General set-level predictive-closure factorization and the two-state prediction-error lower bound.
- Exact observation-fiber characterization and trace-difference identity for three-level diagonal density states.
- Finite-path reverse transport, relative-loop holonomy for two paths with common endpoints, and identity transport for a path followed by its reverse.
- Real and division-ring rank-nullity theorems for scalar readouts.
- Observation-kernel equivalence, contrapositive, fiber separation,
  and exact fiber characterization.
- Rank-one operator composition, normalized idempotence, eigenvector
  identity, residual orthogonality, and the generated-range
  characterization.
- Complementary-readout kernel and fiber characterizations.
- Cocycle counterexample showing the necessity of a nonzero local
  representative.
- Complex pure-kernel global-phase behavior and the finite
  unconjugated-versus-conjugated positivity contrast.
- General finite real Gram-kernel symmetry and sum-of-squares positivity for arbitrary finite feature maps.
- Finite real density-state disk perturbation and arbitrary real
  linear detector results.
- Bloch-ball detector results, including the complex rank-one
  intensity formula and its unit-sphere coefficient identity.
- The exact equivalence between the 2×2 Hermitian determinant
  criterion and quadratic-form positive semidefiniteness, together
  with Bloch/Hermitian conversions and roundtrips.
- Non-injectivity for arbitrary Hermitian observables and its
  rank-one specialization.
- New cross-product algebra, Lagrange identity, scalar triple-product
  identities, BAC-CAB identity, Cauchy–Schwarz inequality, and its
  exact equality characterization.
- Three-level diagonal density-simplex perturbation, non-injectivity,
  constant-detector characterization, and complex rank-one specialization.
- Group-valued gauge cocycle preservation, gauge composition,
  finite-path endpoint covariance, closed-loop holonomy conjugacy,
  path concatenation laws, conjugacy-invariant observables, exact
  abelian-group holonomy invariance, inverse-edge preservation,
  one-edge loop conjugation, reverse-edge transport inversion,
  inverse transport along the reversed sequence of any finite path,
  relative-loop transport from two paths with the same endpoints,
  and identity transport for a path followed by its reverse.

- Discrete pullback of edge connections, compatibility with exact gauge changes, triangle-curvature and path-integral pullback, closed-loop additive holonomy invariance, and functoriality under composition.
- Finite Hermitian-coupling quantum edge-current antisymmetry and total-divergence cancellation.
- Finite rotation-invariant quadratic pair-weight classification and Pythagorean additivity for orthogonal pair vectors.
- Two-level diagonal effects with probability bounds, uniqueness within the diagonal class, finite diagonal POVM normalization, coarse-grained event additivity, and a norm-preserving square-root Naimark lift with matching pointer-sector weights.
- Two-branch finite apparatus-overlap decoherence, quantitative off-diagonal suppression, orthogonal-record cancellation, and preservation of the total correlated branch norm.
- Finite repeatable-record overlap identity and orthogonality of unchanged system states for distinguishable records.
- Finite multi-fragment record-overlap product, orthogonal-record suppression of off-diagonal coherence, and normalized branch populations.
- Finite amplitude–phase momentum-variance decomposition into phase-gradient variance and nonnegative Fisher information.
- Finite-dimensional canonical-commutator trace obstruction for nonzero ℏ.
- Three-coordinate transverse density–phase shear formula with the exact m/(2ℏ) prefactor, factorization through logarithmic density gradient and current, orthogonality to both inputs, and equivalence between zero shear and linear dependence when the prefactor is nonzero.
- Discrete link-covariant derivative gauge covariance under simultaneous field and connection transformations.
- Abstract finite inner-product-space curvature-energy pairing under an adjointness hypothesis, together with the Young-inequality dissipation/source bound corresponding to Proposition 22.22. It now also proves an explicit-Euler one-step energy increment identity and bound: assuming the same adjointness relation, a nonnegative step size, and positive damping, the linear increment is controlled by the dissipation/source estimate and the exact quadratic step correction is retained. This is a finite algebraic update only; it does not formalize differential-form operators, a PDE evolution, or manifold boundary analysis.
- Finite discrete closed-loop feedback identity corresponding to Proposition 22.23: the exact temporal-gauge contribution telescopes to zero, leaving damping and returned-source loop integrals. An affine-in-time discrete connection gives an exact phase-increment identity; source reversal flips the returned contribution, and a zero loop-integrated source gives a null control. This does not prove the continuum Taylor expansion, smooth PDE solution, or operational identification of connection holonomy with an interferometric phase.
- Idempotent pointer-projector commutant equivalence with invariance of range and kernel.
- The noncommutative CHSH square identity for binary involutions with cross-party commutation, including the commuting-party zero-correction cases.
- Finite rotation-invariant quadratic pair-weight classification and orthogonal pair-norm additivity.
- Finite Gram-kernel nullspace characterization by vanishing feature coordinates and nonnegative diagonal entries.
- Normalized-record diagonal coherence identity in the finite redundant-fragment model.
- Coarse-grained finite diagonal POVM event linearity, disjoint-event additivity, complement normalization, conditional post-measurement state positivity/trace normalization and selective-population reconstruction, and probability-weighted nonselective reconstruction of both input populations when all outcome probabilities are strictly positive.
- Finite branch-weight homogeneity, parallelogram identity, polarization, inner-product symmetry and bilinearity in both arguments, and squared Cauchy–Schwarz. Lagrange's identity gives the exact squared-determinant remainder and characterizes equality by vanishing of the coordinate determinant.
- Three-coordinate branch-weight parallelogram identity, polarization identity, exact sum/difference expansions, inner-product symmetry and bilinearity, and squared Cauchy–Schwarz, in addition to nonnegativity, degree-two homogeneity, orthogonal additivity, and positive definiteness.
- Abstract radial factorization of a norm-invariant branch weight through a one-variable profile, with independence from the chosen unit reference vector.
- Covariance of the coordinate cross product under the cyclic orientation-preserving coordinate permutation, together with preservation of the coordinate inner product and squared norm.
- Finite spectrum-broadcast pointer projectors: idempotence, orthogonality, cross-fragment commutation, completeness, nonselective preservation of diagonal branch populations, and shared-label agreement.

The root file currently declares 94 direct project-module imports.
No full `lake build` has been run on the current repository state
after the recent additions. A repository-wide source review found no
`sorry` or `admit` proof placeholders and no `axiom` declarations in
Lean code. Literal keyword hits in explanatory comments or this audit
text are not declarations. This source review is not a substitute for
compilation.
The earlier successful full build predates the recent additions and
does not certify the current state. Warnings previously reported in
AbstractIndependence.lean concerned unreachable tactics and
redundant `ring` calls; they did not prevent that earlier build
from succeeding. No claim is made that the full source papers, their
continuum results, or their global geometric conclusions have been
formalized.


### Abstract radial reduction for Theorem 8.14

`AbstractRadialBranchWeight.lean` proves that on a real normed space,
any weight that is constant on equal-norm vectors factors through the
norm using a chosen unit reference vector. It also proves that this
one-variable radial profile is independent of the chosen unit vector.
This isolates the radial-factorization step, conditional on equal-norm
invariance. It does not derive that invariance from the source
theorem's unitary invariance, and it does not formalize continuity,
orthogonal additivity's scalar functional equation, or the final
quadratic uniqueness conclusion.

### Necessity of the dimension bound in Theorem 8.14

`FiniteDimensionalBranchWeightOneDimCounterexample.lean` formalizes a one-dimensional counterexample. On ℂ, the ordinary norm is nonnegative, normalized at 1, invariant under all complex-linear isometric equivalences, and additive on orthogonal pairs because one factor of every orthogonal pair vanishes. At z = 2 it gives 2 rather than the squared-norm value 4. Thus the source theorem's complex-dimension-at-least-two hypothesis is essential.

### Theorem 8.14 — continuous unitary-invariant branch weights

Source: Section 8.3, Theorem 8.14, equations (49)–(51), and Remark 8.15 (PDF pp. 16–17).

The source theorem assumes a complex Hilbert space of dimension at least two and a continuous map w : H → [0,∞). Its three hypotheses are unitary invariance, additivity on orthogonal sums, and value one on unit vectors. The proof first uses unitary invariance to factor the weight through the norm, w(v)=f(‖v‖); orthogonal additivity then gives f(√(r²+s²))=f(r)+f(s). The substitution g(x)=f(√x) produces a continuous additive function on the nonnegative reals, and normalization fixes its slope to one. The conclusion is w(v)=‖v‖². Equation (50) then uses the mutually orthogonal projected branches Pₖψ, their sum ψ, and normalization to obtain total probability one.

Current status: the finite-dimensional complex Hilbert-space theorem for dimension at least two is formalized by combining finite-dimensional unitary transitivity, orthogonal-unit-vector construction, radial reduction, and the squared-radius functional equation. The abstract dimension-independent theorem is also formalized conditionally on unitary transitivity and an orthogonal unit witness. What remains open is the construction of the required unitary equivalences in arbitrary infinite-dimensional Hilbert spaces and the general projective-measurement consequence (50). The scalar uniqueness step does not require the source's continuity assumption: nonnegativity and the Pythagorean additive equation give monotonicity and rational-density uniqueness. The source's own Remark 8.15 also explicitly leaves the physical origin of Hilbert-orthogonal alternatives, noncontextuality, and apparatus realization outside this theorem.

### Theorem 13.4 — natural same-type return

Source: Section 13, Definition 13.3 and Theorem 13.4 (PDF pp. 34–35).

The source is stronger than the degree-counting statement in Theorem 13.7. It assumes an oriented Euclidean space V of dimension n ≥ 2 and asks whether a nonzero linear map T : Λ² V* → V* exists that is equivariant under every orientation-preserving isometry. It proves nonexistence for n ≥ 4 using the stabilizer of e₁ ∧ e₂, nonexistence for n = 2 using planar rotations, and in dimension three proves that every such map is λ⋆. Existence in dimension three requires λ ≠ 0.

Current status is dimension-specific. For n = 2, FiniteTwoDimensionalReturn.lean proves the coordinate alternating-bilinear obstruction from quarter-turn equivariance. For n = 3, FiniteThreeDimensionalBivectorClassification.lean identifies the bivector coordinate model with ℝ³ by the Hodge map and proves that equivariance under every proper coordinate rotation forces T to be c times that map; the scalar is unique, and injectivity is equivalent to c ≠ 0. For n ≥ 4, FiniteGeneralDimensionalBivectorNoReturn.lean proves that an alternating bilinear return map equivariant under all distinct-axis coordinate-plane quarter-turns is identically zero. It constructs two complementary axes for each input coordinate pair and uses the stabilizer family to force every basis-pair image to vanish. FiniteGeneralDimensionalStabilizer.lean supplies the underlying fixed-vector and coordinate-rotation lemmas. The theorem remains a coordinate representation: the formalization does not yet package these transformations as orientation-preserving isometries on an arbitrary oriented Euclidean space or construct the exterior-power/Hodge transport. Thus the dimension-specific coordinate obstructions and the three-dimensional classification are formalized, while the source theorem's fully abstract all-dimensions statement remains incomplete.


### Finite three-dimensional inner-product and rotation-covariance extensions

The three-coordinate branch-weight module now also records symmetry,
additivity and real scalar linearity of the coordinate inner product,
together with squared Cauchy–Schwarz. A separate
`Finite3DRotationCovariance.lean` module proves that the cyclic
coordinate permutation (x,y,z) ↦ (y,z,x) preserves the inner product
and squared norm and commutes with the coordinate cross product. This
is one explicit orientation-preserving rotation check. It does not
prove covariance under every rotation in SO(3), nor the all-dimensional
equivariant-map classification in Theorem 13.4.

### Finite three-dimensional branch-weight extension

Added `CRPCRD/FiniteThreeDimensionalBranchWeight.lean`. It defines the squared coordinate norm on `ℝ³` as a branch weight and proves nonnegativity, degree-two homogeneity, orthogonal additivity, positive definiteness, the parallelogram identity, and recovery of the coordinate inner product by polarization. These are finite real-coordinate identities related to the Pythagorean step in Theorem 8.14. They do not establish the theorem's uniqueness claim for arbitrary complex Hilbert spaces and do not prove the unitary-invariance/radial-reduction or continuous-additive-functional-equation steps.


### Additional finite subgroup and support formalizations

The new `FiniteSO3HalfTurns.lean` module checks the three coordinate-axis π-rotations: involution, preservation of the coordinate inner product and squared norm, and covariance of the cross product. It also records their composition law. These checks cover the coordinate Klein-four subgroup only; they do not establish equivariance under all of SO(3), and they do not close Theorem 13.4.

The existing `TwoTurnReturn.lean` module now includes the exact criterion for relational visibility of the 2π/4π distinction: the two retained-reference intensities differ if and only if the real reference-state pairing is nonzero. This matches the operational qualification in Paper 2, Proposition 3.4. It remains a finite spinor algebra result, not a construction of the global SU(2) → SO(3) covering map or a spin structure.

The new `FiniteWeightedKernelZeros.lean` module proves zero-row, zero-column, and zero-entry results for samples with zero endpoint weights. These are finite consequences of the weighted-kernel formula in Paper 2, Proposition 4.3. The weak-convergence step for discrete measures and the continuous double-integral limit remain unformalized.


### Theorem 8.14 — squared-radius functional equation

The `AbstractBranchWeightEquation.lean` module formalizes the substitution in the source proof after equation (51). Assuming the Pythagorean profile identity `f(sqrt(r²+s²)) = f(r) + f(s)` for nonnegative radii, it proves that `g(x)=f(sqrt x)` is additive on nonnegative inputs, and transfers unit normalization and nonnegativity to `g`. It now also proves that `g(x)=x` on the nonnegative domain is equivalent to `f(r)=r²` for nonnegative radii. The module additionally proves that nonnegativity and additivity make `g` monotone on the nonnegative reals, and that unit normalization fixes `g` on all nonnegative natural-number inputs. The module also proves natural-number homogeneity `g(n*x)=n*g(x)` for nonnegative inputs, as an intermediate step toward rational values. The continuity/rational-density step extending this to every nonnegative real input, and the derivation of radiality from unitary invariance, remain open. The full theorem remains open.


### Theorem 13.4 — two-dimensional stabilizer obstruction

`CRPCRD/FiniteTwoDimensionalReturn.lean` formalizes the planar
(`n = 2`) obstruction in coordinates. The oriented area coordinate
of two planar vectors is invariant under the proper quarter-turn. If
a map from that area coordinate to planar vectors is equivariant under
the quarter-turn, its output must be fixed by the quarter-turn; the
only fixed vector is zero. Thus the map is identically zero. This
matches the stabilizer mechanism used by the source proof for
Theorem 13.4 in dimension two. The higher-dimensional coordinate stabilizer argument and the three-dimensional Hodge-intertwiner classification are formalized in separate modules. The fully abstract oriented-Euclidean-space statement, including its exterior-power representation, remains outside the current formalization.

### Theorem 8.14 — rational values of the squared-radius profile

AbstractBranchWeightEquation.lean now derives the reciprocal values
g(1/n) = 1/n for positive natural n, and then
g(m/n) = m/n for natural m and positive natural n, from the
nonnegative-domain additive law and unit normalization. The argument
uses natural-number homogeneity and cancellation by a nonzero
denominator. This establishes the normalized profile on a dense
nonnegative rational subset. It does not yet establish the extension
to every nonnegative real input, prove continuity from the source
hypotheses, or derive radiality from unitary invariance on a general
Hilbert space. The new proofs have not yet been locally Lean-build
verified.

### Theorem 8.14 — sequential continuity bridge

AbstractBranchWeightEquation.lean adds a limit theorem: if a sequence
of nonnegative rational inputs (each explicitly represented by a
natural numerator and positive natural denominator) converges to x,
and the squared-radius profile is continuous at x, then the profile
at x equals x. The proof combines the rational-value result with
uniqueness of limits. This is the continuity bridge, not yet a
complete all-real uniqueness proof: a rational approximation
sequence for each nonnegative real has not yet been constructed
inside Lean, and the source's unitary-invariance-to-radiality step
remains outside the current formalization. The new theorem has not
been locally Lean-build verified.

### Theorem 8.14 — continuity transfer

The module now proves that global continuity of the original radial
profile f implies continuity of g(x) = f(sqrt x), by composition with
the continuous real square-root map. It packages this with the
rational-sequence limit theorem, so a supplied convergent sequence of
nonnegative rationals is enough to conclude g(x) = x at its limit.
The construction of rational approximants for arbitrary nonnegative
real x and the preceding Hilbert-space radiality argument remain
unformalized. These additions have not yet been locally Lean-build
verified.

A local variant is also included: continuity of f only at sqrt(x) suffices for continuity of the squared-radius profile at x and for the rational-sequence limit conclusion. This still assumes the convergent rational sequence as input; it does not construct that sequence.


### Theorem 8.14 — order-density uniqueness route

A further theorem,
`squaredRadiusBranchProfile_eq_id_of_rational_density`, combines
the established monotonicity and rational-value results. Under an
explicit density hypothesis stating that every interval between two
distinct nonnegative reals contains a fraction with natural numerator
and positive natural denominator, it proves that the normalized
nonnegative additive profile equals the identity at every
nonnegative real input. This avoids choosing a rational sequence and
does not require continuity once that density property is supplied.
The density property is still a hypothesis rather than a construction
proved in this module. The general Hilbert-space radiality argument
and the remaining measurement-theoretic conclusion of Theorem 8.14
remain unformalized. This addition has not yet been locally Lean-build
verified.


The scalar argument is now packaged end-to-end in
`radialBranchProfile_eq_sq_of_rational_density`. Given the source
Pythagorean profile equation, unit normalization, nonnegativity, and
the explicit nonnegative-rational density hypothesis, it concludes
`f(r) = r^2` for every nonnegative radius. Thus the one-variable
functional-equation uniqueness step is represented under that stated
density assumption. The Hilbert-space derivation of radiality from
unitary invariance and the general projection-measurement conclusion
of Theorem 8.14 remain unformalized. This addition has not yet been
locally Lean-build verified.


### Status correction — Theorem 8.14 scalar uniqueness

The scalar functional-equation component is no longer wholly open.
The module derives the squared-radius additive equation, its
nonnegative monotonicity, normalized values on nonnegative rational
fractions, and the identity conclusion on all nonnegative reals under
an explicit rational-density hypothesis. The packaged theorem
`radialBranchProfile_eq_sq_of_rational_density` then gives
`f(r)=r^2` for nonnegative radii under the source Pythagorean
profile equation, normalization, nonnegativity, and that density
hypothesis. Still open are (i) deriving equal-norm invariance/radiality
from unitary invariance for arbitrary complex Hilbert spaces,
(ii) proving the rational-density property internally rather than
assuming it, and (iii) the general projection-measurement conclusion.
No new Lean build has been run for these additions.


### Theorem 8.14 — internal rational-density proof

nonneg_rational_density now proves the required nonnegative rational-density property inside Lean, using Mathlib's Archimedean exists_rat_btwn result and converting the positive rational's canonical numerator and denominator to natural numbers. The new radialBranchProfile_eq_sq theorem applies this result directly, removing the externally supplied density hypothesis from the scalar uniqueness result. This does not close Theorem 8.14: deriving radiality from unitary invariance on arbitrary complex Hilbert spaces and the general projection-measurement conclusion remain unformalized. The new proofs have not been Lean-build verified.


### Theorem 8.14 — unitary-to-radiality bridge

AbstractRadialBranchWeight.lean now proves the conditional group-action step: if any two equal-norm vectors are related by a complex-linear isometric equivalence, invariance under all such equivalences gives equal-norm invariance and therefore radial factorization. The transitivity premise remains explicit. Establishing this transitivity constructively for arbitrary complex Hilbert spaces remains open, so this is not a complete proof of Theorem 8.14. No new Lean build has been run.

### Theorem 8.14 — finite-dimensional extension of local isometries

FiniteDimensionalIsometryExtension.lean formalizes the extension step available in Mathlib v4.19.0: a complex-linear isometry defined on a subspace of a finite-dimensional complex inner-product space extends to a linear isometry of the entire space. The companion mapping lemma states that a vector in the original subspace retains its prescribed image after extension.

This addresses only the extension stage. It does not construct the initial isometry between the one-dimensional spans of two arbitrary equal-norm vectors, so finite-dimensional unitary transitivity is not yet proved. It also does not cover infinite-dimensional Hilbert spaces. The declarations were included in the successful repository-wide build at ed97643; subsequent code changes remain unverified pending the next full build.

The finite-dimensional extension module has been strengthened: the extension is now packaged as a linear isometric equivalence, using injectivity of a linear isometry and the finite-dimensional injective-implies-surjective theorem. Inner-product preservation is exposed as a separate result, and the zero-vector case of equal-norm transitivity is discharged. The remaining finite-dimensional construction is the local isometry between the spans of arbitrary nonzero equal-norm vectors. These declarations have not been checked by a Lean build.
The equivalence interface additionally exposes reusable norm-preservation, injectivity, and surjectivity results. These support later equal-norm transitivity arguments but do not themselves construct the local map between two nonzero vector spans. No repository Lean build has verified these declarations.

### Theorem 13.4 — additional finite-subgroup consequences

The cyclic coordinate rotation and the three coordinate half-turns now have explicit cross-product norm-preservation consequences. The cyclic rotation also transports both cross-product orthogonality identities. These strengthen the finite-subgroup calculations only; they do not prove full SO(3)-equivariance or the complete dimension classification. No Lean build has verified these additions.



### Additional coordinate-rotation invariants

The coordinate half-turn module now proves preservation of both cross-product orthogonality relations and of the scalar triple product under each of the three coordinate-axis half-turns. The cyclic-rotation module also proves scalar-triple-product preservation and packages the two orthogonality identities with oriented-volume preservation. These are explicit finite subgroup checks in the coordinate model; they do not establish covariance under arbitrary elements of SO(3), nor the classification in Theorem 13.4. The additions have not been verified by a repository-wide Lean build.


The coordinate half-turn module additionally verifies the complete multiplication relations of the three nonidentity coordinate half-turns: each is an involution, they commute pairwise, the product of any two distinct ones is the third, and the product of all three is the identity. Together with the inner-product, cross-product, orthogonality, and scalar-triple-product identities, this gives a concrete verification of the coordinate Klein-four subgroup. It remains a finite subgroup result, not a proof for all of SO(3).


The coordinate half-turn module now also formalizes the conjugation action of the cyclic coordinate rotation: it permutes the three coordinate-axis half-turns cyclically. This records the semidirect interaction between the order-three cyclic rotation and the Klein-four half-turn subgroup at the explicit coordinate level. It remains a finite generated subgroup calculation, not a classification of all proper rotations.


### Four-dimensional stabilizer fixed-vector obstruction

`CRPCRD/FiniteFourDimensionalStabilizer.lean` formalizes a coordinate n = 4 fragment of the stabilizer argument in Theorem 13.4. The oriented area coordinate of the 12-plane is invariant under quarter-turns in the 12-plane and its complementary 34-plane. A vector fixed by both rotations has all four coordinates zero; consequently any output invariant under both stabilizer actions vanishes. The module does not yet define the full exterior-square representation or prove that an arbitrary equivariant linear map must satisfy these invariance hypotheses. It is therefore a stabilizer lemma, not the complete n ≥ 4 theorem. No repository-wide Lean build has verified this addition.


The four-dimensional stabilizer module has been extended to verify that both quarter-turns are Euclidean isometries, preserve squared norm, and commute. This makes the two independent plane rotations explicit as a commuting pair of proper coordinate isometries, in addition to their preservation of the 12-plane area coordinate and their trivial common fixed-vector space. The full equivariant-map argument remains open.


A further theorem, `equivariant_area_coordinate_map_eq_zero`, packages the fixed-vector argument for a real-linear map from the stabilized 12-plane area coordinate (modeled by ℝ) into the four-dimensional vector representation. If its output is invariant under both stabilizer quarter-turns, the linear map is zero. This is a concrete one-coordinate model of the equivariance obstruction; it is not yet the full map from Λ²V* to V*.


The four-dimensional stabilizer development now includes an explicit six-coordinate model of Λ²(ℝ⁴), with the induced actions of the two independent plane quarter-turns. The distinguished 12-plane bivector is fixed by both actions. Both induced actions preserve the Euclidean inner product and squared norm and commute. The formalized equivariance lemma states that any bivector fixed by both actions must have zero image under an equivariant linear map into the four-dimensional vector representation; in particular, the 12-plane bivector maps to zero. This is a genuine finite-dimensional representation fragment, but it still does not establish the full classification of all equivariant maps Λ²V* → V* for every n ≥ 4.


### Coordinate-rotation commutant in three dimensions

`CRPCRD/FiniteRotationCommutant.lean` proves that a real-linear endomorphism of the three-dimensional coordinate representation commuting with all three coordinate half-turns and the cyclic coordinate rotation is a scalar multiple of the identity. The half-turn conditions force the matrix to be diagonal, and the cyclic condition equates its three diagonal coefficients. This is a finite-generator commutant theorem and provides a concrete algebraic step toward the n = 3 uniqueness part of Theorem 13.4; it does not yet establish equivariance under every element of SO(3), nor does it itself identify the bivector representation with the vector representation.


### Three-dimensional bivector-to-vector intertwiner classification

`CRPCRD/FiniteThreeDimensionalBivectorClassification.lean` defines the three-coordinate bivector model and its Hodge identification with the vector representation. In addition to the four-generator reduction, it proves the classification under the full proper-rotation predicate `IsProperRotation3`: every equivariant linear map is a scalar multiple of the Hodge map. The scalar is unique; the map is nonzero and injective exactly when that scalar is nonzero. This closes the SO(3)-level coordinate classification. The general oriented-Euclidean-space exterior-power statement of Theorem 13.4 remains to be established.


The three-dimensional classification module now adds the bivector-side Hodge coordinate maps and transports the coordinate rotation generators to the bivector representation. Under the four generator-intertwining hypotheses, it reduces a bivector-to-vector linear map to an endomorphism of the vector representation and applies the scalar-commutant result. The resulting statement is that the map is a scalar multiple of the coordinate Hodge identification. The new Lean declarations have not yet been checked by a local Lean build; the result is restricted to the chosen finite set of coordinate generators.


### General n ≥ 4 coordinate stabilizer lemma

`CRPCRD/FiniteGeneralDimensionalStabilizer.lean` provides the coordinate quarter-turn and fixed-vector lemmas. The dedicated module `FiniteGeneralDimensionalBivectorNoReturn.lean` uses them to construct two complementary axes for each distinct basis pair and proves that the entire alternating bilinear return map vanishes for every finite coordinate dimension n ≥ 4 under equivariance with all distinct-axis coordinate-plane quarter-turns. The remaining step is the abstract exterior-square representation and its identification with the full orientation-preserving isometry action in Theorem 13.4.


The three-dimensional bivector classification module now also gives explicit coordinate formulas for the induced exterior-square actions of all four rotation generators and proves that the Hodge coordinate identification preserves the Euclidean inner product and squared norm. This makes the finite-generator classification's representation correspondence explicit rather than leaving it only as an abstract transported action.


### Minimal Hodge-degree restriction and the seven-dimensional boundary

`CRPCRD/FiniteHodgeDegree.lean` formalizes the degree calculation behind Proposition 20.2: in dimension n, the Hodge dual of a two-form has degree n−2. For n ≥ 2, this is a one-form exactly when n = 3; in dimension seven it is a five-form. This establishes the degree mismatch for a Hodge-only same-type return and records why the seven-dimensional vector cross product requires additional algebraic structure outside the minimal primitive class. It does not formalize the exceptional three-form or classify seven-dimensional cross products.


### Four-dimensional coordinate-equivariant map vanishes identically

`CRPCRD/FiniteFourDimensionalBivectorNoReturn.lean` strengthens the single-plane stabilizer result. It defines all six coordinate bivector basis elements as explicit wedge products in ℝ⁴ and the six coordinate-plane quarter-turns. For each bivector basis element, the turn in its own plane and the turn in the complementary plane both preserve that wedge; equivariance forces the output to be fixed by two turns covering all four coordinates, hence zero. Since the six wedge basis elements span the six-coordinate bivector model, linearity gives the zero map. This proves the complete n = 4 coordinate-generator nonexistence statement. The separate FiniteGeneralDimensionalBivectorNoReturn.lean module supplies the corresponding coordinate-generator result for every n ≥ 4. The passage from arbitrary SO(n) equivariance on an abstract oriented Euclidean space to this coordinate representation remains a separate step.


The four-dimensional bivector module also now verifies the coordinate wedge product's alternating and bilinear laws: self-wedge vanishes, swapping inputs negates the bivector, and the operation is additive and homogeneous in each input. These lemmas provide the basic exterior-algebra structure used by the coordinate nonexistence proof.


All six four-dimensional coordinate-plane quarter-turns now also have explicit proofs of inner-product preservation and fourth-power identity. This records their orthogonal and order-four behavior alongside the wedge-fixing and equivariant-map arguments. The current formalization still uses the finite coordinate generator family and does not claim a full SO(4) group classification.


Verification status: these coordinate-rotation and bivector-classification additions were included in the successful repository-wide build at ed97643; subsequent code changes remain unverified pending the next full build. Their mathematical scope is deliberately stated at the finite coordinate-generator level; they were covered by the successful repository-wide build at ed97643; subsequent code changes remain unverified pending the next full build.


### Finite-dimensional unitary transitivity and radiality

`FiniteDimensionalIsometryExtension.lean` now constructs the local complex-linear isometry between the one-dimensional spans of any two nonzero equal-norm vectors: c·x is sent to c·y. The coefficient is extracted uniquely from membership in the singleton span, and equal norms give norm preservation. The existing finite-dimensional extension theorem then produces a global linear isometric equivalence. The zero vector is handled separately. `AbstractRadialBranchWeight.lean` uses this construction to remove the previously explicit transitivity hypothesis and prove that every unitary-invariant weight on a finite-dimensional complex inner-product space depends only on the norm, then factors through a radial profile. This closes the finite-dimensional radiality bridge for Theorem 8.14; the infinite-dimensional case remains open in this formalization. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.

### Finite-dimensional quadratic branch-weight result

`CRPCRD/FiniteDimensionalBranchWeightQuadratic.lean` combines finite-dimensional unitary transitivity, radial factorization, and the squared-radius additive equation. It retains a theorem with an explicit orthogonal unit witness and also proves the dimension-bounded form `finiteDimensional_unitaryInvariant_branchWeight_eq_normSq_of_dim_ge_two`. The latter uses `CRPCRD/FiniteDimensionalOrthogonalUnit.lean` and the orthogonal-complement dimension formula to construct a unit vector orthogonal to any given unit vector whenever the complex dimension is at least two. Thus the finite-dimensional complex Hilbert-space version of Theorem 8.14 no longer requires an auxiliary orthogonal vector as input. The infinite-dimensional case and Lean build verification remain open.


The three-dimensional intertwiner result has been strengthened from four explicit generator assumptions to a proper-rotation hypothesis. `IsProperRotation3` is defined by preservation of the Euclidean inner product together with preservation of the oriented cross product, encoding an orientation-preserving orthogonal linear map in the coordinate model. The coordinate cyclic rotation and three half-turns are proved to satisfy this predicate. Consequently, a bivector-to-vector linear map equivariant under every such proper rotation is a scalar multiple of the Hodge identification. This closes the SO(3)-level coordinate classification in the stated representation model; the remaining generalization is to arbitrary oriented Euclidean spaces and the paper's abstract formulation.


### Finite complex Gram-kernel positivity

`CRPCRD/FiniteComplexGramKernel.lean` adds a complex-valued finite feature-map construction. For feature vectors φ(i,·), the kernel is `K(i,j)=Σₖ conj(φ(i,k)) φ(j,k)`. Its Hermitian property is proved directly, and the sesquilinear quadratic form factors exactly as `Σₖ normSq(Σᵢ c(i)φ(i,k))`, giving nonnegativity and reality. The construction is packaged as `FiniteComplexPositiveKernel`. Every finite positive kernel is also proved to have real nonnegative diagonal entries by testing its quadratic form on coordinate vectors; finite and weighted traces are nonnegative, and a uniform sampling-weight bound yields a multiplicative weighted-trace bound. The trace of the actual square-root-weighted sampled matrix is identified with this weighted diagonal trace. Common and coordinatewise unit-modulus phases preserve the Gram kernel;The construction is packaged as `FiniteComplexPositiveKernel`. Common and coordinatewise unit-modulus phases preserve the Gram kernel; more generally, every finite unitary feature-basis change satisfying the row-orthonormality identity preserves it. The same invariance is proved after nonnegative weighted sampling. The result is extended beyond square unitary matrices to rectangular isometric embeddings into a larger finite feature space; both the unweighted and weighted Gram kernels retain positive semidefiniteness under these embeddings. This is a finite algebraic Gram-kernel result supporting the reference-fiber positivity mechanism; it does not establish the continuous line-bundle or path-transport theorem. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


### Finite complex pure-kernel rank-one structure

`CRPCRD/FiniteComplexPureKernel.lean` formalizes a finite complex Hermitian specialization of Proposition 4.2. Its code feature ψ is the conjugate of the source field Ψ, so the kernel `conj(ψ(i))ψ(j)` is exactly the source kernel `Ψ(i)conj(Ψ(j))`. The Hermitian quadratic form is `normSq(Σᵢ c(i)ψ(i))`. The associated operator factors through one scalar pairing; its range is the one-dimensional space generated by `conj(ψ)`, which corresponds to the source-field direction Ψ. Nonnegative sampling preserves this pure-kernel representation with feature vector `sqrt(wᵢ)ψ(i)`; the diagonal becomes `wᵢ normSq(ψᵢ)`. The operator satisfies `Kψ² = (Σᵢ normSq(ψᵢ))Kψ`; hence a normalized state gives an idempotent rank-one projector. For normalized ψ and weights in [0,1], the sampled trace lies in [0,1]. The continuum integral operator and its trace-class setting remain unformalized.

### Finite reference-routed transport and path changes

`CRPCRD/FiniteReferenceRoutedKernel.lean` specializes Theorem 8.5 to a finite family of complex feature vectors. Each endpoint is multiplied by its own selected transport phase into a common reference fiber; the resulting relation kernel is exactly a complex Gram kernel and is therefore Hermitian and positive semidefinite even when the phases vary with direction. A change of path at endpoint i by a unit phase ρᵢ changes the kernel by `conj(ρᵢ) K(i,j) ρⱼ`; diagonal populations remain invariant. This formalizes the finite algebraic content of coherent reference routing and its endpoint-holonomy covariance, not continuous path integrals or bundle topology. A further edge-level theorem formalizes Proposition 8.3 algebraically: simultaneous unitary transformation of endpoint fields and edge transport leaves the transported two-point relational amplitude unchanged. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


The reference-routed finite kernel is now also packaged as a `FiniteComplexPositiveKernel`, and `finiteWeightedReferenceRoutedKernel_positive` combines it with the nonnegative finite quadrature-weight theorem. Thus both coherent endpoint transport and nonnegative finite sampling preserve the sesquilinear positive-kernel condition in the finite model. Continuous-measure limits remain outside the current formalization.


The weighted reference-routed kernel now has an explicit Gram-feature representation containing both endpoint transport and square-root sampling weights. Its endpoint path-change law and detector-readout gauge invariance are also proved after sampling, so the finite weighted sesquilinear readout is unchanged under the corresponding contragredient coefficient transformation.

The finite reference-routed kernel now also includes a gauge-invariance theorem for the actual sesquilinear detector readout. When each endpoint route changes by a unit phase ρᵢ, the kernel transforms as `conj(ρᵢ)Kᵢⱼρⱼ`; transforming the detector coefficients contragrediently by `conj(ρᵢ)` leaves the full finite quadratic readout unchanged. This is stronger than diagonal-population invariance and records cancellation of endpoint gauge phases in the measured relational quantity. It remains a finite algebraic statement, not a continuous detector-integral theorem.


### General-dimensional stabilizer: alternating bilinear return maps

`FiniteGeneralDimensionalStabilizer.lean` has been extended beyond the fixed-vector lemma. It now defines the standard coordinate basis and proves that the 01-plane quarter-turn and all complementary 2k-plane quarter-turns preserve the canonical oriented-area coordinate. It then shows that any alternating bilinear map `T : ℝⁿ × ℝⁿ → ℝⁿ` equivariant under this stabilizer family must satisfy `T(e₀,e₁)=0` for every n≥4. This formalizes the stabilizer calculation at the canonical oriented coordinate pair. It does not yet prove transitivity on all oriented two-frames or the full exterior-power classification. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


### Nonnegative phase variance and Fisher lower bound

`FiniteFisherInformation.lean` now proves that for normalized nonnegative finite density weights, the weighted phase-gradient variance is a sum of weighted squares and hence nonnegative. Combining this with the finite amplitude–phase decomposition yields `finiteMomentumVariance_ge_amplitudeFisher`: the momentum variance is bounded below by the amplitude Fisher-information contribution `(ℏ²/4) Σᵢ (ρᵢ')²/ρᵢ`. This is a finite weighted-sum result; the continuum operator-domain and integration-by-parts assumptions remain unformalized. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


### Finite complex relational Dirichlet identity

`CRPCRD/FiniteComplexDirichlet.lean` extends the finite graph energy model to complex amplitudes and their rank-one relational kernel. It proves the exact identity `|ψᵢ−ψⱼ|² = |ψᵢ|²+|ψⱼ|²−2 Re Γᵢⱼ`, summed with arbitrary finite weights, and proves nonnegative energy for nonnegative coupling and edge weights. With strictly positive pair weights and positive coupling, zero energy is equivalent to a constant complex amplitude field. This is the finite algebraic specialization of Proposition 9.3; it does not establish the continuous S² integral or L² operator theory. The module additionally proves a concrete two-point example in which equal pointwise intensities coexist with different relational dissipation, as well as invariance under a common unit-modulus phase. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


### Exact finite spectral-tail energy identity

`FiniteSpectralSectors.lean` now defines a finite diagonal mode energy, the energy retained by an arbitrary decidable mode selection, and its discarded tail. It proves that total energy splits exactly into retained plus discarded contributions, that the truncation error equals the discarded tail, and that the tail is nonnegative whenever all mode eigenvalues are nonnegative. This is the finite algebraic analogue of the exact omitted-tail identity in Theorem 9.4; it does not construct spherical harmonics or the continuum Funk–Hecke operator. It also proves that retained energy, discarded-tail energy, and total spectral energy are nonincreasing under diagonal heat evolution for nonnegative damping and nonnegative mode eigenvalues. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build. The module additionally proves an explicit spectral-gap estimate: if every discarded mode has eigenvalue at least μ, then for nonnegative κ and t the discarded tail at time t is at most exp(−2κtμ) times its initial value. The estimate is conditional on the uniform lower bound over the discarded sector and is finite-dimensional/diagonal; it is not a continuum spectral theorem.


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


The finite spectral module now also includes a diagonal heat evolution `finiteModeHeatEvolution`. It proves the semigroup law, exact commutation with every decidable coordinate cutoff, and an explicit formula for the discarded-tail energy at time `t`. This is the finite diagonal analogue of Corollary 9.5: a rotation-invariant diagonal generator does not transfer information between retained and discarded mode sectors. It further proves monotonicity in time of the retained, discarded-tail, and total spectral energies under nonnegative damping and nonnegative mode eigenvalues. It does not construct the continuum spherical-harmonic semigroup. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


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

The factorial-contrast module now defines the odd projections under prepared-flow reversal and loop reversal, proves that these projections commute and are idempotent, and identifies the four-cell contrast with the double-odd component. Linearity and invariance under adding terms even in either variable are explicit. The vector feedback module also gives an exact finite-sum identity for total squared deviation from the constant-readout equilibrium, mode by mode; under common damping this is expressed as the squared geometric factor times the initial squared deviation. These are algebraic finite-dimensional statements; they do not supply a physical noise model or a continuous-time limit. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


The factorial contrast is now placed within a full four-sector parity decomposition of an arbitrary two-sign phase table: even-even, even-odd, odd-even, and odd-odd. The four components reconstruct the original table exactly, and the double-odd sector is identified with the composition of the commuting flow-odd and loop-odd projections. This makes explicit which symmetry sector the four-cell experimental contrast selects; it does not by itself establish that a physical phase signal obeys the assumed parity structure.


### Common-damping Lyapunov estimate for vector feedback

The vector feedback module now also proves a discrete Lyapunov inequality: under a common damping factor `0 ≤ r ≤ 1` with `r ≠ 1` and constant readout, the total squared deviation from equilibrium cannot increase. Combined with the exact identity, the result is the explicit contraction factor `r^(2n)` multiplying the initial squared deviation. This is a finite-dimensional, constant-readout statement; it does not establish convergence for arbitrary state-dependent readouts. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


### Mode-dependent damping Lyapunov estimate

The same discrete Lyapunov inequality is now proved for heterogeneous diagonal damping: each mode may use its own factor `rᵢ ∈ [0,1]`, provided `rᵢ ≠ 1`, while the readout is constant in time. The total squared deviation from the modewise equilibrium is nonincreasing without requiring a common damping rate. This remains a finite-dimensional diagonal result, not a theorem for coupled non-diagonal operators. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


### Stepwise Lyapunov energy monotonicity

The diagonal-mode feedback module now proves the one-step Lyapunov inequality as well: for constant readout and every mode factor `0 ≤ rᵢ ≤ 1` with `rᵢ ≠ 1`, the total squared deviation from the modewise equilibrium at step `n+1` is no greater than at step `n`. This is stronger in form than a bound only against the initial energy, while retaining the same finite-dimensional diagonal and constant-readout scope. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.

### Coupled finite-dimensional connection contraction

CRPCRD/FiniteVectorConnectionFeedback.lean now includes a finite real matrix update with arbitrary off-diagonal coupling and a sum-of-squares energy. Assuming the one-step matrix update contracts that energy by q², it proves one-step energy monotonicity for q² ≤ 1 and the iterated geometric estimate Eₙ ≤ q^(2n) E₀. The contraction inequality is an explicit premise, not yet a consequence proved from symmetric positive-definite K. The continuous trace-class ODE, global existence, positivity preservation for the infinite-dimensional kernel, and finite-time Lipschitz dependence in Theorem 11.1 remain unformalized. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.

### Uniform stability with bounded forcing in a coupled connection system

`CRPCRD/FiniteVectorConnectionFeedback.lean` now defines a finite coupled recurrence with time-dependent forcing. Under an absolute row-sum bound `Σⱼ |Aᵢⱼ| ≤ r < 1` and a uniform forcing bound `|fₙᵢ| ≤ C`, it proves `|aᵢ(n)| ≤ M + |λ|C/(1-r)` from `|aᵢ(0)| ≤ M`. This is a discrete sup-norm stability theorem for non-diagonal coupling and bounded time-dependent forcing. The row-sum condition is not derived from symmetric positive-definite `K`; the continuous semigroup estimate (114), trace-class unitary kernel evolution, global existence, and finite-time Lipschitz dependence in Theorem 11.1 remain unformalized. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.

The same coupled forced recurrence now also has a finite-time estimate `|aᵢ(n)| ≤ rⁿ M + |λ|C Sₙ(r)`, where `Sₙ` is the finite geometric-memory factor already defined for scalar feedback. This separates the damped initial contribution from accumulated forcing; the uniform estimate is the stable `r<1` consequence. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.

### Non-diagonal kernel–connection feedback with density invariants

`CRPCRD/FiniteVectorKernelConnectionDynamics.lean` now contains a finite discrete coupled update with a general real connection matrix. The current connection determines the phase of the next two-level density-state unitary conjugation; the connection is updated by the matrix recurrence with the current density readout as forcing. The module proves positivity and unit-trace preservation at every step, gives an exact representation by the forced matrix recurrence, and proves a uniform connection bound under bounded readout and an absolute row-sum contraction. The state update is a commuting diagonal-Hamiltonian specialization rather than a general noncommuting H(a). This is not the continuous trace-class ODE of Theorem 11.1, and the row-sum condition is not derived from positive definiteness of K. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.

The same non-diagonal coupled model now includes a diagonal-observable specialization. Each connection coordinate is driven by its own two-level diagonal expectation. The componentwise readout bound is derived from positivity and unit trace of the density state, together with a common coefficient envelope; no independent trajectory-wise readout-bound premise is needed in this specialization. The matrix absolute row-sum contraction remains an explicit stability hypothesis. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.

A finite-time initial-data sensitivity result is now included for the coupled forced recurrence. Two trajectories with the same forcing sequence and initial coordinatewise difference bounded by M satisfy a coordinatewise difference bound `rⁿ M`. This is a discrete Lipschitz estimate for initial connection data under the absolute row-sum contraction; perturbations of the density state or forcing law remain outside this result. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.

### Positive diagonal stiffness and implicit Euler

`CRPCRD/FiniteVectorConnectionFeedback.lean` derives `rᵢ = 1/(1+τκᵢ)` from positive diagonal stiffness coefficients and a positive time step. It proves strict mode damping, the exact `rᵢⁿ` solution, and coordinatewise nonincrease in absolute value. The diagonal stiffness case therefore no longer assumes an unrelated damping factor. A general non-diagonal positive-definite matrix K, its spectral/operator-norm estimate, and the continuous semigroup bound in Theorem 11.1 remain unformalized. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.

The positive diagonal stiffness specialization now includes the forced implicit-Euler discretization of `aᵢ' = -κᵢaᵢ + λjᵢ`, with previous-step readout. Exact recurrence, finite-time bounds, and uniform bounds for bounded readouts are included. This remains a diagonal finite-dimensional discretization; it is not the continuous non-diagonal theorem 11.1.


### Theorem 11.1 — general symmetric implicit connection energy

Source: Paper 2, Section 11, equations (108)–(116), especially the
symmetric positive-definite stiffness matrix in (111) and the
variation-of-constants estimate in (114)–(116) (PDF pp. 23–24).

`CRPCRD/GeneralSymmetricImplicitConnection.lean` proves an exact
implicit-step energy identity for a self-adjoint positive-semidefinite
linear operator (K) on a real inner-product space. If
(x=y+τKy), then
(\langle Kx,x\rangle =
\langle Ky,y\rangle + 2τ\langle Ky,Ky\rangle +
τ^2\langle K(Ky),Ky\rangle).
Self-adjointness and positive semidefiniteness make the two additional
terms nonnegative for (τ≥0), so the K-energy is nondecreasing from
the new state (y) to the old state (x). This result does not require
diagonalization or an absolute row-sum contraction and is applicable
to general non-diagonal self-adjoint positive operators.

This is a finite-step resolvent identity, not the full continuous-time
Theorem 11.1. The module does not construct a resolvent solution, derive
the Euclidean estimate from the smallest eigenvalue (k_*), prove the
trace-class commutator evolution, or establish local/global existence,
uniqueness, positivity preservation for the full coupled flow, or
finite-time Lipschitz dependence. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


The same module also proves an ambient inner-product norm identity
for the implicit step:
\(\langle y+τKy,y+τKy\rangle =
\langle y,y\rangle + 2τ\langle Ky,y\rangle +
τ^2\langle Ky,Ky\rangle\).
Under positive semidefiniteness and (τ≥0), this yields
nonexpansiveness of the resolvent step in the Hilbert norm, in addition
to monotonicity of the K-energy. This is still a one-step algebraic
result and does not establish the continuous semigroup estimate (114).
The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


The general symmetric implicit module additionally proves monotonicity
of the resolvent relation and uniqueness for a fixed right-hand side:
two candidate solutions of (x=y+τKy) must agree when (K) is
self-adjoint positive semidefinite and (τ≥0). This is uniqueness
conditional on candidate existence; surjectivity/existence of the
resolvent for every right-hand side is not established. Lean build
verification remains pending.

### General resolvent nonexpansiveness and data stability

`CRPCRD/GeneralSymmetricImplicitConnection.lean` now proves the norm estimate `‖dy‖ ≤ ‖dx‖` from `dx = dy + τ K dy` under positive semidefiniteness and `τ ≥ 0`. The proof combines resolvent monotonicity with the real inner-product Cauchy–Schwarz inequality. Consequently, any two existing solutions depend Lipschitz-continuously on their right-hand sides with constant one. This is conditional stability of existing solutions, not a surjectivity or existence theorem. The continuous-time trace-class estimate and well-posedness claims in Theorem 11.1 remain outside this module. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.

The module also packages this as a direct two-solution theorem: for candidate equations `x₁ = y₁ + τKy₁` and `x₂ = y₂ + τKy₂`, it proves `‖y₁−y₂‖ ≤ ‖x₁−x₂‖`. This is a Lipschitz-one estimate for the solution map on its domain of existence. It does not prove that the domain is all of the Hilbert space. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.

### Coercive spectral-gap estimate for the general resolvent

`CRPCRD/GeneralSymmetricImplicitConnection.lean` now derives `(1 + τκ₀)‖y‖ ≤ ‖x‖` from the resolvent equation `x = y + τKy`, assuming `τ ≥ 0` and the coercivity lower bound `⟨Kz,z⟩ ≥ κ₀‖z‖²` with `κ₀ > 0`. This is the implicit-step contraction estimate corresponding to a positive smallest stiffness eigenvalue, proved abstractly on a real inner-product space and without diagonalization. It is conditional on a candidate solution and does not prove resolvent surjectivity or the continuous-time estimate (114)–(116). The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.

The coercive one-step estimate is now iterated along an arbitrary discrete trajectory. Under the recurrence `uₙ = uₙ₊₁ + τKuₙ₊₁`, the module proves `(1+τκ₀)ⁿ‖uₙ‖ ≤ ‖u₀‖` for every natural-number time index. The geometric decay factor is derived from the coercivity lower bound. This remains a discrete implicit-Euler statement and does not identify the limit with the continuous semigroup solution. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.

### Finite-dimensional resolvent existence and uniqueness

`CRPCRD/GeneralSymmetricImplicitConnection.lean` defines `Rτ = I + τK`. Under positive semidefiniteness of `K` and `τ ≥ 0`, the module proves injectivity using the previously established resolvent uniqueness argument. In finite dimension, `LinearMap.injective_iff_surjective` yields surjectivity, and therefore every right-hand side admits exactly one solution of `x = y + τKy`. This is a genuine finite-dimensional existence theorem. It does not establish the corresponding infinite-dimensional surjectivity result, nor a continuous-time generation theorem or trace-class variation-of-constants formula. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.

### Linear-equivalence representation and inverse stability

The finite-dimensional resolvent is now packaged as the linear equivalence `symmetricImplicitConnectionResolventEquiv`, obtained from injectivity of `I + τK` and the finite-dimensional injective-implies-surjective theorem. Its inverse is shown to solve the implicit equation and to be nonexpansive in norm. Hence the solution operator is an explicit Lean object with Lipschitz constant one in the positive-semidefinite case. The stronger coercive estimate remains separately available when a positive lower bound is assumed. This does not extend the surjectivity result to infinite-dimensional Hilbert spaces. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.

### Sharp coercive stability of the inverse resolvent

Under `⟨Kz,z⟩ ≥ κ₀‖z‖²` with `κ₀ > 0`, the finite-dimensional inverse resolvent is now proved Lipschitz with constant `1/(1+τκ₀)`. Positive semidefiniteness is derived from coercivity, and the two-solution coercive estimate is applied to the difference of the two right-hand sides. This is sharper than the general nonexpansive estimate and expresses the finite-step spectral-gap contraction at the operator level. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.

### Constant-forcing implicit trajectory

The coercive geometric estimate is extended to a constant-forcing recurrence relative to a supplied equilibrium `q`: if `uₙ = uₙ₊₁ + τK(uₙ₊₁−q)`, then `(1+τκ₀)ⁿ‖uₙ−q‖ ≤ ‖u₀−q‖`. This follows by subtracting `q` and applying the homogeneous iterated resolvent estimate. It covers a constant-readout forced implicit step, not arbitrary time-dependent forcing or the continuous trace-class dynamics. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.

### Time-dependent forcing and discrete variation of constants

For the finite-dimensional implicit scheme `uₙ₊₁ = Rτ⁻¹(uₙ + τfₙ₊₁)`, the module now proves `‖uₙ‖ ≤ ‖u₀‖ + τ∑ₖ₌₁ⁿ‖fₖ‖` for arbitrary time-dependent forcing. This follows from inverse-resolvent nonexpansiveness and the triangle inequality and does not require a constant equilibrium. It is a finite-horizon discrete estimate, not the continuous-time integral formula or trace-class well-posedness theorem. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


### Coercive one-step estimate with time-dependent forcing

The finite-dimensional forced implicit scheme now has the sharper estimate
‖uₙ₊₁‖ ≤ (‖uₙ‖ + τ‖fₙ₊₁‖)/(1+τκ₀) under
⟨Kz,z⟩ ≥ κ₀‖z‖², κ₀>0, and τ≥0. It follows by applying the
coercive Lipschitz estimate for the inverse resolvent to the input
uₙ + τfₙ₊₁ and zero, then using the triangle inequality. This is
stronger than the unweighted finite-horizon accumulation bound at the
single-step level. The iterated weighted discrete-convolution estimate
and continuous-time trace-class variation-of-constants formula remain
unformalized. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


### Coercive discrete variation of constants with weighted forcing

The finite-dimensional coercive implicit scheme now has an iterated
weighted-forcing estimate. With `ρ = 1/(1+τκ₀)`, the recurrence
`uₙ₊₁ = Rτ⁻¹(uₙ + τfₙ₊₁)` satisfies
`‖uₙ‖ ≤ ρⁿ‖u₀‖ + τ Σₖ₌₀ⁿ⁻¹ ρ^(n−1−k)‖fₖ₊₁‖`.
This follows by induction from the coercive inverse-resolvent bound;
earlier forcing terms acquire one additional factor of `ρ` at each
subsequent step. It is a discrete finite-dimensional convolution
estimate, not the continuous-time integral formula or trace-class
well-posedness result in Theorem 11.1. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


### Cumulative coercive Lyapunov dissipation

A further finite-step consequence is now formalized for an implicit
trajectory with self-adjoint `K` and coercivity
`⟨Kz,z⟩ ≥ κ₀‖z‖²`. Each step obeys
`2τκ₀‖uₙ₊₁‖² ≤ ‖uₙ‖²−‖uₙ₊₁‖²`; telescoping yields
`2τκ₀ Σₖ₌₀ⁿ⁻¹ ‖uₖ₊₁‖² ≤ ‖u₀‖²−‖uₙ‖²`.
This controls the accumulated squared state along the discrete path.
It is not a continuous-time energy identity and does not prove the
trace-class evolution or well-posedness in Theorem 11.1. Lean build
verification is pending.


### Weighted discrete forcing convolution

The coercive finite-dimensional implicit recurrence now has an iterated
bound `‖uₙ‖ ≤ ρⁿ‖u₀‖ + τ Σₖ₌₀ⁿ⁻¹ ρ^(n−1−k)‖fₖ₊₁‖`, where
`ρ = 1/(1+τκ₀)`. This is a discrete convolution estimate for
arbitrary time-dependent forcing, not the continuous integral formula.

### Cumulative coercive dissipation

With self-adjoint `K` and coercivity `⟨Kz,z⟩ ≥ κ₀‖z‖²`, the module
also proves `2τκ₀ Σₖ₌₀ⁿ⁻¹ ‖uₖ₊₁‖² ≤ ‖u₀‖²−‖uₙ‖²` along an implicit
trajectory. The result follows by summing the one-step squared-norm
loss. It controls accumulated discrete energy but does not establish
the continuous trace-class flow or its well-posedness. Lean build
verification is pending.


### Sharp coercive forcing convolution

The forced coercive implicit recurrence now has the sharper estimate
‖uₙ‖ ≤ ρⁿ‖u₀‖ + τ Σₖ₌₀ⁿ⁻¹ ρ^(n−k)‖fₖ₊₁‖, where
ρ = 1/(1+τκ₀). This retains the resolvent contraction at the step
where each forcing increment enters; the previous exponent
n−1−k gave a valid but looser upper bound. The result remains a
finite-dimensional discrete estimate, not the continuous-time
integral formula or trace-class evolution in Theorem 11.1. Lean build
verification is pending.


### Uniform bound for bounded time-dependent forcing

The coercive finite-dimensional forced recurrence now also satisfies
`‖uₙ‖ ≤ ‖u₀‖ + C/κ₀` whenever `‖fₙ‖ ≤ C` for every n.
The proof combines the one-step factor `ρ = 1/(1+τκ₀)` with
`ρ(C/κ₀ + τC) = C/κ₀`. No summability assumption on the forcing
sequence is needed. This is a uniform discrete-time bound, not the
continuous trace-class evolution in Theorem 11.1. Lean build
verification is pending.


### Initial-data stability for a common forced input

For two finite-dimensional coercive implicit trajectories with the same
forcing sequence, the module proves
`‖uₙ−vₙ‖ ≤ ρⁿ‖u₀−v₀‖`, with `ρ = 1/(1+τκ₀)`.
The common forcing cancels in the difference of the two resolvent
inputs, after which the sharp inverse-resolvent Lipschitz estimate
applies at every step. This is discrete initial-data stability; it
does not cover perturbations of the forcing law or the continuous-time
trace-class dynamics. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


### Input-to-state stability under forcing perturbations

For two finite-dimensional coercive implicit trajectories with
possibly different initial data and forcing sequences, the module
proves
`‖uₙ−vₙ‖ ≤ ρⁿ‖u₀−v₀‖ + τ Σₖ₌₀ⁿ⁻¹ ρ^(n−k)‖fₖ₊₁−gₖ₊₁‖`,
where `ρ = 1/(1+τκ₀)`. The estimate separates geometric decay of the
initial discrepancy from the weighted history of input perturbations.
It is a discrete finite-dimensional input-to-state stability result,
not the continuous-time trace-class formula in Theorem 11.1. Lean
The repository-wide build at ed97643 passed; subsequent code changes remain unverified pending the next full build.


### Sharp diagonal implicit-feedback radius

For the positive diagonal stiffness specialization, the implicit-Euler
geometric forcing radius has been simplified exactly:
`|τ λ (1+τκᵢ)⁻¹| Cᵢ / (1−(1+τκᵢ)⁻¹) = |λ| Cᵢ/κᵢ`.
The module therefore proves the all-step bound
`|aₙ,ᵢ| ≤ |a₀,ᵢ| + |λ| Cᵢ/κᵢ` for uniformly bounded readout.
This eliminates the apparent time-step dependence in the earlier
geometric-series expression and matches the scale of equation (114)
in the diagonal case. Scope remains finite-dimensional, diagonal,
and discrete; it is not a proof of the full matrix-valued trace-class
ODE theorem. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


### Exact constant-readout solution for diagonal implicit feedback

For a time-independent readout in each positive diagonal stiffness
mode, the module now proves the closed form
`aₙ,ᵢ = ρᵢⁿ a₀,ᵢ + (λjᵢ/κᵢ)(1−ρᵢⁿ)`, with
`ρᵢ = (1+τκᵢ)⁻¹`. This identifies the exact discrete equilibrium
and geometric transient for each mode. It is a finite-dimensional
diagonal recurrence identity, not a solution of the continuous
trace-class coupled ODE. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


The constant-readout result also proves that the modewise equilibrium
`a₀,ᵢ = λjᵢ/κᵢ` is stationary under every discrete update when the
readout is held fixed. This is an exact invariance statement for the
diagonal recurrence.


### Weighted Gram feature representation and isometric invariance

The finite complex Gram module proves that nonnegative weighted
sampling has an explicit Gram factorization using square-root-scaled
feature vectors. It also proves invariance under an arbitrary finite unitary change
of feature basis, assuming the coordinate row-orthonormality identity.
Independent coordinate phases are the diagonal-unitary special case,
and a common phase is a further special case. The transformed Gram
kernel is also shown directly to remain Hermitian positive
semidefinite. These remain finite algebraic results and do not cover
continuous kernels or weak convergence of measures. Lean build
verification is pending.


### Finite multiview normal-equation solvability

Strict positivity of the information quadratic form now yields
injectivity of the finite-dimensional endomorphism. Finite-dimensional
injective endomorphisms are surjective, so every right-hand side has
exactly one normal-equation solution. Combined with the existing
strict objective expansion, this closes the algebraic existence and
uniqueness step after the information operator has been assembled.
The geometric assembly from visibility-weighted rays remains outside
the formalization. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.

A combined theorem now states that this unique normal-equation solution
is also the unique global minimizer of the quadratic objective,
connecting solvability, characterization, and minimizer uniqueness.


### Two-dimensional alternating-return obstruction

A direct bilinear-map version of the n = 2 case of Theorem 13.4
has been added. Equivariance under the proper coordinate quarter-turn
forces the image of the canonical oriented pair to be fixed by that
turn; the fixed-vector space is zero. Alternation and bilinearity then
extend the vanishing to every pair of inputs. This remains a finite
coordinate model. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


The three-dimensional SO(3)-equivariant classification now includes
the nondegeneracy equivalence: the intertwiner is nonzero if and only
if its scalar Hodge coefficient is nonzero.


### Finite-dimensional Theorem 8.14 branch-weight closure

Added an end-to-end finite-dimensional complex inner-product-space theorem that no longer assumes unitary transitivity as an external hypothesis. The proof uses the existing extension of a one-dimensional local isometry to a global linear isometric equivalence, then applies the orthogonal-additivity functional equation and its continuity-free monotone/rational-density uniqueness argument to obtain `w(x) = ‖x‖²`. A unit vector orthogonal to the chosen normalized reference vector is still supplied explicitly; deriving that witness solely from `dim H ≥ 2` is not yet included. The infinite-dimensional extension remains open. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


### Proposition 14.1 — deterministic residual envelope

Added `finiteDoubleOddContrast_abs_le_corner_mean`: the absolute residual four-cell contrast is bounded by the arithmetic mean of the absolute residuals at the four sampled corners. A follow-on corollary states that a common cornerwise residual bound ε is inherited unchanged by the normalized contrast error. These bounds have now been generalized to `finiteDoubleOddPart` at arbitrary prepared-flow and loop amplitudes, with both the four-corner mean bound and the uniform-ε consequence. The arbitrary-amplitude double-odd projection also recovers the bilinear signal exactly as k·s·A, cancels terms depending on only one amplitude, and reduces the aligned-null case to the residual projection. These are deterministic algebraic envelopes and identities; they do not presume independent, Gaussian, or otherwise stochastic noise and are not experimental confidence intervals.

### Additional finite results added in the current continuation

- `FinitePureStateRay.lean`: equality of finite pure Hermitian relation kernels iff the generating vectors differ by a common unit-modulus phase (given a nonzero pivot), plus equality of component support and total squared population.
- `FiniteComplexPureKernel.lean`: common unit-modulus phase invariance, arbitrary common-scalar squared-magnitude scaling, exact complex rank-one nullspace and range, eigenvalue and composition laws, normalized projector behavior, and weighted pure-kernel trace bounds.
- `FiniteComplexPositiveKernel.lean`: the weighted sample is packaged as a new finite Hermitian positive-kernel structure. The trace of the actual square-root-weighted sampled matrix is identified with the weighted diagonal trace; it is nonnegative and does not exceed the original trace when all weights are at most one.
- `FiniteStereoDisparity.lean`: pinhole stereo disparity, viewpoint-exchange sign reversal, magnitude invariance, double-exchange return, positivity, inverse depth, horizontal-position independence, common baseline/depth scale invariance, and the finite-depth zero-disparity degeneracy criterion.
- `FiniteTwoPathInterference.lean`: nonzero two-path dark-fringe state, zero coherent readout, exact phase-shifted amplitude, general two-path intensity expansion, unit-phase contrast `2A²(1−Re(u))`, strict recovery positivity, controlled-phase composition, and common-phase intensity invariance.
- `FiniteDimensionalBranchWeightOneDimCounterexample.lean`: a one-dimensional counterexample showing that nonnegativity, normalization, unitary invariance, and orthogonal additivity do not imply squared norm when the complex dimension is one.

These latest additions have been committed and fetched back from the repository. They have not yet been checked by a local Lean build; the current environment does not provide `lean` or `lake`. No GitHub Actions workflow was invoked.


### Theorem 9.7 — finite complete dephasing and irreversible diagonal reduction

Added `CRPCRD/FiniteDiagonalDephasing.lean`. The finite diagonal-reduction map is proved to preserve diagonal entries, erase off-diagonal entries, and be idempotent. A concrete two-component pure-kernel pair has identical diagonal populations and distinct off-diagonal relational entries, so both reduce to the same diagonal kernel. This establishes non-injectivity of diagonal reduction on the exhibited pure kernels and makes the loss of relative-phase information explicit. The witness is an unnormalized equal-magnitude sign pair; normalization is not needed for the non-injectivity argument. This is a finite algebraic counterpart of Theorem 9.7, not a formalization of the full quantum dephasing channel on arbitrary density operators. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


### Proposition 22.9 — exact finite first variation of transverse shear

Added `CRPCRD/FiniteTransverseShearEvolution.lean`. For the coordinate Hodge-dual representation by a cross product, the module proves an exact finite-increment expansion under simultaneous perturbations of both one-form inputs. It isolates the linear first-variation term and the quadratic increment remainder. When the initial shear vanishes, the linear source is the sum of the contribution from variation of the density gradient and the contribution from variation of the gauge-invariant phase one-form. This is a finite algebraic counterpart of equations (231)–(232); it does not formalize smooth time-dependent fields, exterior differentiation, or well-posedness of the coupled PDE. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


### Proposition 22.11 — explicit nonzero source from a zero-shear preparation

Added `CRPCRD/FiniteTransverseShearCreation.lean`. The finite coordinate module evaluates the cross-product source from the Gaussian density gradient at the selected point and the gradient of the transverse potential (V=λxy). It proves the exact vector ((0,0,λ/(ℏe))), and proves nonvanishing when the potential coefficient and denominators are nonzero. This captures the local calculation in equations (234)–(239), not the Schrödinger time evolution, Gaussian Madelung derivation, or PDE existence theory. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.

### Proposition 22.10 and Theorem 22.13 — one-coordinate degeneracy and regular nodal direction

Added `FiniteOneCoordinateShear.lean`. The common one-coordinate ansatz is represented by two scalar multiples of the same vector, and the cross-product identity proves that the shear vanishes for arbitrary scalar coefficients, including time-dependent coefficients evaluated at any time. This gives a finite-coordinate invariance statement for the degenerate class. The module also proves the pointwise regular-node algebra: independent real- and imaginary-part gradients have a nonzero cross product orthogonal to both gradients. It does not formalize the smooth regular-level-set theorem, embedded defect-line structure, or manifold tangent-bundle claims. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.
### Proposition 2.2 — angular indexing and physical Hodge degree

Added `FiniteAngularHodgeDegree.lean`. An angular parameter is represented by a finite index with the three parameter-space dimensions (S¹, S², SO(3)). The physical Hodge output degree depends only on physical dimension and input form degree. The module proves that a two-form family has one-form output for every angular index exactly in physical dimension three (assuming dimension at least two), and that the degree is constant across all three angular domains. This is discrete degree bookkeeping, not a formalization of smooth parameterized differential forms or bundles.
### Theorem 9.1 — observation-fiber criterion for predictive closure

Added `FiniteObservationFiberClosure.lean`. For arbitrary state and readout types, the module proves the exact equivalence between fiber invariance under the evolved readout and existence of a deterministic reduced evolution on the readout image. It also derives the obstruction from two states in one observation fiber with distinct future readouts, the injective-readout sufficient condition, and identity evolution. This is the set-theoretic theorem; no topology or analytic dynamics is assumed.
The same module additionally proves Proposition 9.2 in a normed additive group: for two states with a common readout, every deterministic predictor based on that readout has maximum target error at least half the distance between the two target values. This is the exact two-state lower bound, with no assumption that the readout fibers are singletons.
The observation-fiber equivalence is also lifted to an arbitrary indexed family of admitted evolutions: exact reduced dynamics at every index is equivalent to preservation of every observation fiber by every indexed future readout.


### Finite-horizon sensitivity for nonlinear unresolved memory

`FiniteNonlinearMemory.lean` adds a perturbation estimate allowing nonidentical initial unresolved states. At step n, the bound is the propagated initial discrepancy `(|A|+Ly)^n D₀` plus the accumulated resolved-input discrepancy multiplied by the exact finite geometric sum. This finite-horizon estimate does not require a strict contraction factor; it is distinct from the uniform-in-time contraction result. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.

A further uniform estimate permits an initial unresolved discrepancy bounded by D₀. Under the same strict contraction condition, all future discrepancies are bounded by D₀ + (|B|+Lx)δ/(1−|A|−Ly), separating the nondecaying initial-error allowance from the persistent input contribution.


### Proposition 11.2 — discrete inverse transport and path reversal

`FinitePullbackConnection.lean` now defines the reverse vertex sequence of a finite path and proves that it returns to the original starting vertex. For an antisymmetric real edge connection, additive transport along the reversed path is exactly the negative of transport along the original path. Together with the existing pullback, gauge endpoint-shift, closed-loop gauge-invariance, and concatenation identities, this completes the basic finite Abelian path laws at the cochain level. It remains a discrete graph result; smooth path integrals, non-Abelian path ordering, and continuum bundle holonomy are not formalized. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


The same module now also proves two consequences of the inverse law. A path followed by its reverse is closed and has exactly zero additive transport. For an antisymmetric edge connection, the transport around an oriented three-edge triangle equals the discrete coboundary curvature; the triangular holonomy is therefore invariant under exact gauge changes. These identities give a finite graph-level Stokes relation. They do not establish the smooth Stokes theorem or non-Abelian holonomy. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


`FiniteNodalVelocity.lean` now also proves uniqueness of the normal solution. If a velocity satisfies both differentiated nodal constraints and is orthogonal to the nodal tangent, it must equal the explicitly constructed normal velocity. The proof applies the three-dimensional vector triple-product identity to show that the difference is parallel to the nodal tangent, then uses orthogonality and nonzero tangent length to force that difference to vanish. This closes the finite pointwise algebraic uniqueness statement in Proposition 22.14; it does not establish smooth nodal-line existence or transport. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


### Proposition 22.16 — singular normal form for nodal-line pair creation

`FiniteNodalCreation.lean` formalizes the displayed family ψₜ(x,y,z)=x²−t+iy. It proves that no transverse node exists for t<0; at t=0 the only transverse node is x=y=0 and the transverse Jacobian vanishes; and for t>0 the only possible branches are x=±√t, both branches are realized, and their transverse Jacobian determinants have opposite signs. This captures the local algebraic normal form and its opposite branch orientations. It does not prove the global topological degree balance, nor does it derive this kinematic family from a physical evolution equation. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


### Proposition 22.17 — finite winding and connection circulation

`FiniteWinding.lean` now defines a sampled connection integral and a finite covariant circulation for a lifted phase path. It proves that the circulation splits into the endpoint phase increment scaled by ℏ/m minus the connection transport, and that an integer winding label N gives the contribution (ℏ/m)·2πN minus that transport. This is a finite sampled-path analogue of equation (251). It does not formalize smooth differential forms, the continuum Stokes step to curvature flux in equation (252), or topological degree of a continuous circle-valued field. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


The nodal normal-form formalization was further completed with an iff criterion: the family has a transverse zero exactly for nonnegative parameter. A classification theorem states that every zero is either the singular critical origin or one of the two positive-parameter square-root branches. The normal-velocity module documentation was also corrected to reflect the newly added uniqueness theorem.


Theorem 11.1's finite feedback coverage has been extended with an exact constant-readout solution in `FiniteUnitaryFeedback.lean`. The equilibrium is `λJ/(1-r)`, and the deviation from equilibrium is exactly multiplied by `r^n) after n updates. This supplies a closed-form finite recurrence result in addition to positivity/trace preservation and uniform boundedness. It remains a discrete scalar-connection model, not the continuous trace-class ODE.


The discrete pullback module now states the path-holonomy bridge explicitly: transport along a path with the pulled-back connection equals transport along its mapped path, and exact gauge changes of the pulled-back connection leave every closed spatial path's additive holonomy unchanged. These strengthen the finite path-level counterpart of Proposition 11.2. The smooth pullback formula for differential forms and continuum loop holonomy remain unformalized.


For constant readout, the finite feedback result now includes an exact absolute-error identity and a nonincreasing-error theorem for (0 le r < 1). The deviation from equilibrium is precisely (r^n) times the initial deviation, so the discrete scalar recurrence is contractive toward its equilibrium. This does not establish convergence rates or stability for the full continuous operator-valued feedback system beyond the finite model.


The finite coupled feedback module also now proves an exact phase-accumulation identity: its density component at step n equals the initial density conjugated by the sum of the connection-dependent phase increments over all preceding steps. This makes explicit how the feedback trajectory composes its unitary relational updates. It is a finite two-level/discrete-time identity and does not establish the corresponding infinite-dimensional continuous-time evolution.


The nodal pair-creation normal form additionally proves exact cancellation of the two signed transverse Jacobians, with equal absolute Jacobian magnitudes. This is the local orientation-balance identity of the displayed pair; it is not by itself a proof of the global topological degree theorem for arbitrary fields.


## Proposition 4.4 — finite overlap cocycle and reference-frame trivialization

`CRPCRD/FiniteOverlapGluing.lean` strengthens the scalar triple-overlap calculation in `Cocycle.lean`. For a finite family of patches, the module assumes exact composition of transition factors on every triple and a unitary normalization relative to a distinguished patch. It then reconstructs each transition as the product of the two reference-relative frame factors and proves that the corresponding reference-frame transformation trivializes every transition. It also derives identity diagonal transitions and inverse laws for reversed edges. This is the finite algebraic coboundary statement. It does not construct a topological open cover, continuous transition maps, a line bundle, or a sheaf-theoretic gluing result. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.

## Arbitrary-index algebraic extension of Proposition 4.4

Source: "Omnidirectional Complementary Relational Dynamics", Section 4.2,
Proposition 4.4, equation (38) (PDF p. 11).

CRPCRD/GeneralCocycleGluing.lean replaces the finite patch index in
FiniteOverlapGluing.lean by an arbitrary type and replaces complex
unitary scalars by an arbitrary group. Under the exact transition
composition law g_ij g_jk = g_ik, it proves:
- every transition factors through any selected reference index as
  g_ij = g_ir g_jr^{-1};
- every diagonal transition is the identity;
- oppositely oriented transitions are mutual inverses;
- any compatible family of local representatives satisfies
  s_i = g_ir s_r, so its values are reconstructed from the reference
  representative.

This is stronger than the previous finite-index algebraic result in
the index and structure-group generality of the pointwise identities.
It is not a construction of the source paper's continuous open cover,
continuous transition functions, complex line bundle, or global
topological section. The source proposition states the cocycle
condition as a necessary compatibility condition and gives a
coboundary trivialization when the transition functions globally have
that form; the Lean result proves the algebraic factorization only
under a globally defined group-valued cocycle on the full index type.
No extra topological conclusion is inferred.

The module also defines the reference-index potential p_r(i) = g(i,r)
and proves that every transition is p_r(i) * p_r(j)^{-1}. Conversely,
a transition system built from any potential satisfies the cocycle
composition law. If two potentials represent the same transition
system, they differ by one common right factor independent of the
index; changing the reference index has exactly this form. These are
pointwise group identities and do not add continuity or bundle data.

The potential declarations were moved inside
CRPCRD.Omnidirectional. They had previously appeared after the
namespace was closed, where the module's implicit type variables were
out of scope. This is a declaration-scope correction, not a change to
the mathematical hypotheses.

Verification: source equations and hypotheses were checked against
the attached September 21, 2026 paper. The new Lean module and the
updated root import have not been run through the pinned Lean 4.19.0 /
Mathlib build in this environment. No claim of build success is made.


## Proposition 8.3 — transported relational comparison under gauge changes

Source: "Omnidirectional Complementary Relational Dynamics", Section 8.2,
Proposition 8.3, equations (59)--(61) (PDF pp. 15--16).

`CRPCRD/GeneralTransportedRelationalComparison.lean` formalizes the
gauge-invariance mechanism of equation (60) on finite paths. The source
uses a Hermitian line bundle with U(1) connection and a path integral.
The Lean extension instead uses an arbitrary group, group-valued edge
transports, and vertex representatives. It proves that path transport
changes by the endpoint gauge element and inverse starting gauge
element, and that the transported endpoint-to-startpoint comparison
is invariant under the simultaneous gauge transformation.

The arbitrary-group statement is an algebraic generalization of the
endpoint-cancellation identity. It is not a construction of the
source's continuous line bundle or differential connection. Equation
(61), which identifies the ratio of two continuum path comparisons
with inverse loop holonomy, is not claimed here; nor are smooth
curvature, Stokes' theorem, or continuous path integration formalized.

Verification: the source definition and gauge law were checked against
the attached paper, Section 8.2. The new Lean module and root import
have not been run through the pinned Lean 4.19.0 / Mathlib build in
this environment. No build-success claim is made.


## Proposition 11.2 — angular-to-spatial pullback transport

Source: "Omnidirectional Complementary Relational Dynamics", Section 11.1,
Proposition 11.2, equations (117)--(119) (PDF pp. 25--26).

`CRPCRD/GeneralGroupTransportPullback.lean` gives a finite-path,
group-valued discrete analogue. It defines pullback of edge transport
along a map of vertex sets and proves compatibility with endpoint gauge
transformation and composition of maps. It also proves that transport
along a pulled-back path equals transport along its mapped path.

The source proposition is a smooth differential-form statement:
pullback commutes with exterior differentiation and line integration.
The Lean result does not formalize smooth manifolds, differential
forms, exterior differentiation, or continuum line integrals. The
closed-path statement is the finite-path transport identity, not an
independent continuum holonomy theorem.

Verification: source equations (117)--(119) were checked against
Section 11.1. The new module and root import have not been built with
the pinned Lean 4.19.0 / Mathlib toolchain in this environment.


### Additional finite-path group identities

The transported-comparison module also proves the concatenation law for
group-valued path transport and the conjugation law for closed-loop
holonomy under a vertex gauge transformation. In a noncommutative group,
the loop element is generally conjugated rather than fixed as an element;
its conjugacy class is the gauge-invariant datum. These are algebraic
finite-path statements, not smooth holonomy results. Build verification
remains pending.


## Finite non-Abelian triangular holonomy

`CRPCRD/GeneralGroupTriangleHolonomy.lean` adds an arbitrary-group
finite-graph result alongside the discrete pullback identities. The
oriented triangle is encoded as the based path i → j → k → i. Its
holonomy is proved to be a closed-path transport, to transform by
conjugation at the base vertex under a vertex gauge change, and to
commute with pullback of both the edge transport and gauge field.

This is a finite non-Abelian holonomy identity. It is not the smooth
curvature 2-form in Proposition 11.2, does not define exterior
differentiation or surface integration, and is not a continuum
non-Abelian Stokes theorem. The source paper's equations (117)--(119)
remain the smooth Abelian differential-form statement; the present
module is explicitly a discrete algebraic extension, not a proof of
those continuum analytic constructions. The source's distinction
between pullback of the same connection and an independent spatial
degree of freedom is unchanged.

The module also proves cyclic basepoint-change formulas. Changing
the base vertex from i to j conjugates the triangle holonomy by the
transport along i → j; changing it from i to k uses the transport
along i → j → k. With inverse transport on reversed edges, reversing
the triangle orientation inverts its holonomy. These statements make
the basepoint and orientation dependence explicit in the non-Abelian
case.

The declarations for these cyclic and reversal laws were moved inside
the module's namespace. This corrects their declaration scope; it does
not change the mathematical assumptions or promote the finite model
to a smooth connection theorem.

The module and root import have been committed but have not been
checked by the pinned Lean 4.19.0 / Mathlib build in this environment.
No build-success claim is made.


The group-valued pullback module also records that a closed finite
path remains closed after applying the vertex map. For a gauge change
of the pulled-back connection, its closed-path transport is conjugated
by the gauge element at the mapped base vertex. These are finite-path
endpoint and gauge identities; they do not add smooth holonomy or
curvature claims.



## Proposition 22.14 — complete finite nodal-velocity parametrization

`CRPCRD/FiniteNodalVelocity.lean` now also proves the tangential
freedom stated after equation (246). Under the regular-node condition
that the two spatial gradients are independent, every velocity
satisfying both differentiated nodal constraints decomposes uniquely
as the displayed normal velocity plus a scalar multiple of the nodal
tangent. The scalar is explicitly recovered by projection onto the
nonzero tangent. This is still pointwise Euclidean vector algebra; it
does not establish a smooth nodal submanifold, the implicit-function
theorem, or existence of a time-dependent nodal-line flow. Source
checked against Proposition 22.14, equations (245)--(247), PDF p. 50.
The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


## Functoriality of group-valued finite-path transport

`CRPCRD/GeneralGroupTransportPullback.lean` now also proves
that pulling an arbitrary-group edge transport back along a composite
vertex map gives exactly the same finite-path transport as applying
the two pullbacks successively. The result follows from the edge-level
composition identity and is stated directly at the path-transport
level. It is an algebraic functoriality property of the finite model;
it does not add a smooth pullback theorem or differential-form
construction. The source comparison remains Proposition 11.2,
equations (117)--(119), whose proof uses smooth pullback and exterior
differentiation. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


## Uniqueness of the nodal tangential coefficient

`CRPCRD/FiniteNodalVelocity.lean` now states coefficient
uniqueness separately from the decomposition identity. If a velocity
is represented as the normal solution plus a scalar multiple of the
nodal tangent, the scalar must equal the projection coefficient
already defined in the module. The proof uses orthogonality of the
normal component and non-vanishing of the regular nodal direction.
This is still a pointwise Euclidean algebra result for Proposition
22.14; it does not establish smooth time-dependent nodal-line
existence. The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


## Tetrahedral boundary identity for discrete curvature

The finite simplicial connection module now proves
`discreteTetrahedronBoundaryCurvature_eq_zero`: the oriented
alternating sum of the triangle coboundary on the four faces of a
tetrahedron vanishes. Two companion results record compatibility with
vertex-map pullback and invariance under exact discrete gauge changes.
This formalizes the finite cochain identity corresponding to
\(\partial^2=0\), not the smooth Stokes theorem in Proposition
22.17, equations (251)--(252), nor the smooth pullback/exterior
derivative statement in Proposition 11.2, equation (118). The source
papers use smooth differential forms and surface/loop integration;
those continuum constructions remain outside this module. Lean build
verification remains pending.


The same module additionally proves
`discreteTetrahedronBoundaryHolonomy_eq_zero`, expressing the
tetrahedral face-curvature cancellation as an alternating sum of
finite triangular loop transports when the edge connection is
antisymmetric. This remains a finite path/cochain statement; it does
not replace the smooth Stokes argument used in Proposition 22.17.

## Finite simplicial curvature and tetrahedral boundary cancellation

Source: "Complementary Relational Dynamics and Three-Dimensional Closure",
Proposition 22.17, equations (251)--(252), PDF pp. 51--52; and
"Omnidirectional Complementary Relational Dynamics", Proposition 11.2,
equations (117)--(119), PDF pp. 25--26.

`CRPCRD/FiniteSimplicialCurvature.lean` defines the oriented triangle
curvature of a real edge cochain and proves exact vertex-gauge
invariance, compatibility with pullback along a vertex map, orientation
reversal under edge antisymmetry, and cancellation of the alternating
sum of the four face curvatures on a tetrahedron.

The tetrahedral identity is finite simplicial boundary-of-boundary
cancellation. It is not the smooth Stokes theorem used to pass from the
loop integral of a connection to the surface integral of its curvature
in equation (252). Pullback compatibility is likewise an edge-cochain
identity, not a formalization of smooth differential forms or exterior
differentiation. The continuum analytic statements remain unformalized.

The source equations were checked directly against the supplied PDFs.
The module has been committed, but the pinned Lean 4.19.0 / Mathlib
build was covered by the successful repository-wide build at `ed97643`; later code changes remain unverified pending the next full build. No build-success claim is
made.

## Quadrilateral subdivision and finite closed-path holonomy

The finite simplicial curvature module was extended with:
- the oriented quadrilateral boundary circulation;
- its decomposition into two oriented triangle curvatures along
  either diagonal;
- equality of the two diagonal decompositions, assuming edge
  antisymmetry;
- gauge invariance of additive holonomy on any finite closed path.

These statements refine the finite cochain analogue of the circulation
and curvature relation in Proposition 22.17, equation (252). They do
not establish independence under arbitrary smooth surface
triangulations or the continuum Stokes theorem. The closed-path result
uses the endpoint telescoping identity for an exact discrete gauge
change; it is not a theorem about general continuous connections.


## Non-Abelian quadrilateral holonomy subdivision

`CRPCRD/GeneralGroupQuadrilateralHolonomy.lean` adds a finite
non-Abelian four-edge loop and proves:
- its endpoint is the base vertex;
- its ordered transport factors into the two based triangular
  holonomies formed by the diagonal i--k;
- gauge transformation conjugates the holonomy at the base vertex;
- vertex-map pullback preserves the quadrilateral holonomy and the
  ordered diagonal factorization.

The diagonal factorization explicitly assumes that reversing an edge
inverts its group transport. The order of the two triangle factors is
essential and follows the path-transport convention; no commutativity
is assumed. This is a finite graph identity and does not establish
smooth surface holonomy, a non-Abelian Stokes theorem, or the
continuum curvature formula in Proposition 11.2. The new source module
and root import are committed, but the pinned Lean 4.19.0 / Mathlib
build was covered by the successful repository-wide build at `ed97643`; later code changes remain unverified pending the next full build.


The quadrilateral module also proves the alternative j--l
subdivision. The triangle based at j is transported to the base
vertex i by the explicit conjugation A(j,i) * H(j,k,l) * A(i,j),
and is multiplied on the right of the triangle holonomy based at i.
This is the correct ordered factorization for the declared
path-transport convention; it does not assume that the group is
Abelian. The result remains finite and algebraic, with no continuum
surface-holonomy claim.


Additional pullback compatibility was added for the alternative
j--l diagonal subdivision and for gauge conjugation of quadrilateral
holonomy. In the j--l formula, the conjugating edge transport is
pulled back along with the two triangular holonomies. The gauge
identity likewise uses the pulled-back vertex gauge at the original
basepoint. These are formal finite-graph consequences of the
existing transport laws and make no claim about smooth bundles or
differential-form curvature.

## Continuous-calculus pullback of real one-forms

Source: "Omnidirectional Complementary Relational Dynamics", Section 11.1,
Proposition 11.2, equations (117)--(119), PDF pp. 25--26.

`CRPCRD/GeneralOneFormPullback.lean` represents a real one-form on a
real normed vector space as a pointwise continuous linear functional.
For a map q, its pullback is defined by
(q* A)(x) = A(q(x)) ∘ Dq(x), using the Fréchet derivative.

The module proves:
- additivity of pullback in the one-form;
- pullback of an exact one-form: q*(dχ) = d(χ ∘ q);
- the gauge-shift identity q*(A + dχ) = q*A + d(χ ∘ q);
- functoriality of pullback under composition of differentiable maps.

These are pointwise Fréchet-calculus statements under explicit
differentiability assumptions. They formalize the chain-rule and
exact-gauge portion of equation (118), not the entire proposition.
No exterior derivative for arbitrary one-forms, curvature 2-form,
loop or surface integral, principal bundle, or Stokes theorem is
constructed. The curvature pullback identity in (118) is proved in the coordinate exterior-derivative module for affine maps (including continuous linear maps); the general nonlinear-map case and holonomy identity in (119) remain unformalized. A pinned Lean 4.19.0 build
was covered by the successful repository-wide build at `ed97643`; later code changes remain unverified pending the next full build.


## Declaration-order correction in finite group pullback

A source review found that the closed-loop pullback gauge-conjugation
corollary referred to `groupPathTransport_pullback_gauge_covariant`
before that theorem was declared. The theorem block has been moved
above the corollary. Lean declarations are sequential, so the former
order was invalid even though the intended algebraic identity was
correct. The theorem statements and mathematical assumptions were
not changed. The affected module still requires a pinned Lean build
to confirm the full dependency chain.


The closed-path pullback declaration was strengthened after review.
Its former closedness premise was unused and the conclusion stated
only the general path-transport pullback equality. It now concludes
the mapped endpoint is the mapped basepoint together with the
transport equality. Thus the closed-loop wording is supported by
an explicit endpoint result rather than an unused hypothesis.


## Continuous-calculus pullback of real two-forms

Source: "Omnidirectional Complementary Relational Dynamics", Section 11.1,
Proposition 11.2, equation (118), PDF pp. 25--26.

`CRPCRD/GeneralTwoFormPullback.lean` represents a continuous real
two-form by a continuous alternating bilinear map on a real normed
vector space. For a differentiable map q, it defines pullback by
precomposing both tangent-vector arguments with the Fréchet
derivative Dq. It proves the pointwise evaluation formula,
additivity in the two-form, and functoriality under composition
using the Fréchet chain rule.

This is the pullback operation for a two-form, not a construction of
curvature from a connection. The module does not define the exterior
derivative dA, prove F = dA, or identify the pulled-back two-form
with the curvature of a pulled-back connection. Loop integration,
holonomy, and equation (119) remain outside the formalization.
The repository-wide build at `ed97643` passed with Lean 4.19.0 / Mathlib 4.19.0; later code changes remain unverified pending the next full build.


### Arbitrary-degree continuous differential-form pullback

The same module now generalizes the pullback construction to every
finite degree k. `RealDifferentialForm E k` is represented by a
continuous alternating k-linear map, and `pullbackDifferentialForm`
applies the Fréchet derivative to every argument. The pointwise
evaluation formula, additivity, and functoriality under composition
are proved for arbitrary k. The two-form definitions remain as a
specialized interface for curvature-oriented work.

This degree-general pullback operation does not itself define the
exterior derivative or curvature of a connection. No identity
F = dA, curvature pullback theorem for an induced connection, loop
integral, or holonomy result follows from this module alone.


## Coordinate exterior derivative of a real one-form

`CRPCRD/CoordinateExteriorDerivative.lean` defines the pointwise
antisymmetrized Fréchet derivative
`(D A(x)[u])(v) - (D A(x)[v])(u)` on real normed spaces. It proves
antisymmetry, vanishing on repeated arguments, additivity and real
homogeneity in each tangent argument, and vanishing for constant
one-forms. This captures the first-derivative coordinate-free formula
for the exterior derivative of a one-form.

The construction is a scalar-valued two-argument operation, not yet
packaged as a bundled continuous alternating two-form field. It proves
pullback naturality for affine maps and closure of pulled-back exact
one-forms under the stated C² composition condition. General nonlinear
pullback naturality, Stokes' theorem, and curvature as the exterior
derivative of a general connection remain explicit formalization gaps.


### Exact one-forms are closed under a C² hypothesis

The coordinate exterior-derivative module now proves
`coordinateExteriorDerivative (exactRealOneForm χ) x u v = 0`
when `χ` is C² at `x`. The proof uses the Mathlib theorem that the
second Fréchet derivative of a C² real-valued function is symmetric.
This formalizes the local identity (d(d\\chi)=0) under the stated
regularity assumption. It does not establish global exactness from
closedness or the Poincaré lemma.


### Local abelian gauge invariance of the exterior derivative

The module proves that adding the exact one-form (d\\chi) to a
one-form (A) leaves the antisymmetrized derivative unchanged, under
explicit assumptions that (A) and (d\\chi) are differentiable at
the point and that \\(\\chi\\) is C² there. The proof applies
`fderiv_add` and symmetry of the second Fréchet derivative. This is
the local abelian gauge-invariance identity for the curvature
represented by (dA); it is not yet a nonabelian connection result.


## Local abelian curvature of a connection potential

`CRPCRD/CoordinateAbelianCurvature.lean` packages the pointwise
antisymmetrized Fréchet derivative as a local abelian curvature.
It exposes alternation and real bilinearity in both tangent arguments,
and proves additivity in the connection potential, vanishing for
constant potentials, vanishing for exact potentials under a C²
hypothesis, and invariance under addition of a C² exact gauge term.
The gauge-invariance theorem reuses the second-derivative symmetry
argument from `CRPCRD/CoordinateExteriorDerivative.lean`.

This remains a local real-normed-space construction. It proves
curvature pullback naturality for affine maps, including continuous
linear maps, and closure of pulled-back exact one-forms under the
stated regularity assumptions. It is not a bundled smooth
principal-bundle connection theory: general nonlinear curvature
pullback naturality, Stokes' theorem, line integration, and the
holonomy equality in equation (119) remain unformalized. The module
was included in the successful repository-wide build at `ed97643`; later code changes remain unverified pending the next full build
toolchain.


## Proposition 12.2 — pairwise availability does not ensure global kernel admissibility

Source: "Omnidirectional Complementary Relational Dynamics",
Proposition 12.2, equations (121)--(122), PDF pp. 25--26.

`CRPCRD/FinitePairwiseKernelCounterexample.lean` gives a two-point
kernel defined on every ordered pair. It is Hermitian and has unit
positive diagonal and strictly positive entries, but its quadratic form is negative on (1,-1), so it is not positive semidefinite. Therefore pairwise availability,
Hermiticity, and positive diagonal entries do not by themselves imply
positive semidefiniteness. This is a concrete finite counterexample
supporting the paper's distinction between pairwise data and global
admissibility. It does not challenge the separate construction of
positive kernels under the paper's explicit positivity assumptions.

The source proposition also discusses overlap/cocycle consistency,
reconstruction or promotion, and compatibility with subsequent
evolution. Those additional global closure requirements are not
proved by this counterexample. The new module has not been built with
the pinned Lean 4.19.0 / Mathlib toolchain.


## Proposition 12.2 — pairwise transitions need not satisfy overlap consistency

Source: "Omnidirectional Complementary Relational Dynamics",
Proposition 12.2, equations (121)--(122), PDF pp. 25--26.

`CRPCRD/FinitePairwiseCocycleCounterexample.lean` assigns a group
element to every ordered pair of three indices. Diagonal values are
the identity and off-diagonal values are non-identity, but the
composition law fails on the triple (0,1,2). Thus pairwise
availability, even with normalized diagonal values, does not imply
the triple-overlap/cocycle condition. The example uses the permutation group of the three-element set:
all off-diagonal transitions are the same transposition. In addition
to normalized diagonal values, the data are symmetric under reversal
of each pair, yet the triple-composition law still fails. It is a
finite group counterexample, not a continuous U(1) bundle construction.

Together with `FinitePairwiseKernelCounterexample.lean`, this
separates two independent admissibility conditions named in
Proposition 12.2: positivity of the relation kernel and consistency
of overlap transitions. The source's further reconstruction,
promotion, and evolution-typing requirements remain separate.
The module was included in the successful repository-wide build at `ed97643`; later code changes remain unverified pending the next full build.


## Definition 12.1 and equation (120) — typed local-to-global update

Source: "Omnidirectional Complementary Relational Dynamics",
Definition 12.1 and equation (120), PDF p. 25.

`CRPCRD/TypedLocalToGlobalClosure.lean` represents the update
chain as four separately typed maps: state-to-kernel extraction,
kernel-to-promoted-state reconstruction, an explicit embedding of
that promoted state into the next evolution's input type, and
evolution back to the declared CRD state type. The composition is
proved covariant under a common group action when each stage is
covariant. The embedding makes the type-compatibility alternative
in Definition 12.1(ii) explicit; if no embedding is needed, the
promoted and evolution-input types can be identified.

The theorem is structural: it proves covariance of a declared
well-typed composition. It does not prove that a particular
extraction or promotion exists, that overlap data can be globally
reconstructed, or that the chosen evolution is analytically
well-posed. The absence of undeclared external converters is
reflected by the explicit list of maps, but is not a physical
completeness theorem. The module was included in the successful repository-wide build at ed97643; subsequent code changes remain unverified pending the next full build. Earlier build-status wording in this entry is historical.
the pinned Lean 4.19.0 / Mathlib toolchain.


## Linear operations on local abelian curvature

CRPCRD/CoordinateAbelianCurvature.lean now includes the negation and subtraction laws for the connection-potential argument. Under pointwise differentiability, negating a potential negates its antisymmetrized Fréchet derivative, and the curvature of a difference is the difference of the curvatures. The proof of subtraction reuses the previously established addition law and differentiability of the negated potential. The module now also proves homogeneity under every real scalar, using the Fréchet derivative's constant-scalar rule. Together with addition, negation, and subtraction, this establishes real-linearity in the connection-potential argument under the stated pointwise differentiability condition for the scalar-multiplication theorem. It does not prove the missing smooth pullback naturality, Stokes, or holonomy statements. The pinned Lean 4.19.0 build remains unverified.

The negation theorem has no differentiability premise: it is a pointwise identity for the Fréchet derivative expression, which is defined even where the derivative map is zero by convention. The theorem documentation has been corrected to match its actual assumptions.


## Curvature naturality under affine pullback

`CoordinateExteriorDerivative.lean` now proves that the local
antisymmetrized Fréchet derivative commutes with pullback along an
affine map q(y) = L(y) + b. The proof factors pullback through the
continuous linear operator that precomposes each covector with the
fixed linear part L, then applies the Fréchet chain rule. The
corresponding corollary in `CoordinateAbelianCurvature.lean` states
the same result in the local abelian-curvature interface. This is
the affine-map case of Proposition 11.2's curvature pullback
identity; arbitrary nonlinear smooth maps and the holonomy equality
(119) remain unformalized.
The affine theorem covers every map of the form q(y) = L(y) + b. The translation term does not contribute to the derivative; continuous linear maps are the special case b = 0. A separate theorem also proves that the pullback of an exact one-form remains closed when the map and potential are globally differentiable and the composed potential is C² at the point. The global differentiability hypotheses ensure the pointwise chain-rule identity holds as an equality of one-form fields, so their Fréchet derivatives can be compared. This exact-form result does not establish naturality for a general non-exact one-form. The Lean 4.19.0 build was covered by the successful repository-wide build at `ed97643`; later code changes remain unverified pending the next full build.


### Complementary-region conservation for the finite Hermitian current

`CRPCRD/FiniteHermitianCurrent.lean` now specializes the general finite cut-flux complement identity to the current induced by a Hermitian coupling. It also proves that the instantaneous density-rate sums over a region and its complement cancel exactly. This makes the finite control-volume conservation result explicit for the quantum current defined in the module. It remains a finite graph result and does not establish the continuum covariant-current equation of Proposition 22.18.

The regional identity is pointwise in the finite Hamiltonian and amplitude data and applies to every finite vertex subset. It is an exact cut-flux statement, not a limit theorem for expanding regions or a continuum boundary-integral result.


### Identity and constant-map pullback laws

The continuous one-form module now includes the identity-map law and
shows that pulling a one-form back along a constant map gives zero,
reflecting the vanishing differential of a constant map. The
arbitrary-degree differential-form module includes the identity-map
law for every finite degree. These are structural pullback laws; they
do not supply the missing general nonlinear exterior-derivative,
Stokes, or holonomy results. The additions have not been verified by
a pinned Lean 4.19.0 build.


### Field-level composition laws

The one-form and arbitrary-degree differential-form pullback modules
now package the pointwise chain-rule composition results as equalities
of complete form fields under global differentiability of both maps.
This strengthens the interface needed for later differentiation of
pullback identities. It does not establish naturality of the exterior
derivative for general nonlinear maps. Build verification remains
outstanding.


### Global exact-form and gauge-shift pullback identities

The continuous one-form interface now packages exact-form pullback
and exact-gauge covariance as equalities of complete fields under
global differentiability assumptions. The exact-form closure proof
uses this field-level identity. These additions do not establish
general nonlinear curvature naturality for arbitrary one-forms;
that remains a separate second-derivative cancellation result.


### Global affine pullback interfaces

The affine pullback identities for one-forms and arbitrary-degree
forms have been lifted to field-level equalities by function
extensionality. This records the base-point and tangent-map roles
separately and provides a reusable interface for subsequent calculus.
The general nonlinear exterior-derivative naturality gap remains.


### Field-level linearity and zero laws

For one-forms and arbitrary finite-degree continuous forms, pullback
additivity, scalar homogeneity, and zero preservation are now packaged
as equalities of complete fields, in addition to the pointwise laws.
This is an interface consolidation; no new regularity assumptions or
continuum curvature/integration result is inferred from it. Build
verification remains outstanding.


### Degree-two field-level pullback API

The specialized two-form pullback now exposes field-level composition,
additivity, scalar homogeneity, zero preservation, and identity laws.
These are wrappers around the arbitrary-degree pullback identities and
introduce no additional geometric claims. Compilation remains to be
checked with the pinned toolchain.


The degree-two interface also exposes the affine pullback formula
as a complete-field equality, matching the arbitrary-degree and
one-form interfaces. The base-point translation and fixed tangent
map are therefore explicit without unfolding the specialization.


## Identity and constant-map laws for arbitrary-degree forms

`CRPCRD/GeneralTwoFormPullback.lean` now states the identity-map
and constant-map pullback laws for forms of every finite degree, both
pointwise and as equalities of complete fields. The constant-map
theorem uses the vanishing Fréchet derivative. The form values are
continuous alternating multilinear maps at each base point; this
representation does not itself assume continuity of the field in its
base-point argument. The new declarations were included in the successful repository-wide build at ed97643; subsequent code changes remain unverified pending the next full build.
with the pinned Lean 4.19.0 / Mathlib toolchain.


## Degree-two identity and constant-map specializations

The degree-two curvature-facing API now provides pointwise identity
invariance and constant-map vanishing, plus a field-level constant-map
equality. These results are specializations of the arbitrary-degree
pullback theorems; they do not define curvature as an exterior
derivative or establish nonlinear curvature naturality. Build
verification remains outstanding.


## Build-error corrections (2026-12-13)

The form aliases in `GeneralTwoFormPullback.lean` were corrected to
include the base-point field argument:
`E → (E [⋀^Fin k]→L[ℝ] ℝ)`, with the degree-two specialization
adjusted identically. This resolves the root type-shape mismatch that
generated the downstream application/extensionality errors in that
module. In `GeneralOneFormPullback.lean`, the exact-pullback and
composition proofs now explicitly reduce the remaining continuous
linear-map applications after the Fréchet chain rule. These edits
were covered by the successful repository-wide build at `ed97643`; later code changes remain unverified pending the next full build.


## Additional Lean build repairs (2026-12-13)

The internal-spur cancellation proof in
`FinitePullbackConnection.lean` now applies edge antisymmetry
locally instead of unfolding it through recursive simplification.
The nonlinear unresolved-memory estimate now declares its nonlinear
term with both real-valued inputs, matching the trajectory and
Lipschitz hypotheses. Reserved/unsupported identifier tokens were
renamed in the affected spectral, density, stereo, and implicit
connection modules. These corrections have not yet been validated
by a new Lean build.


## Section 12 finite-graph Schrödinger propagation batch (pending build)

Implementation: `CRPCRD/FiniteGraphSchrodingerPropagation.lean`, imported by the root `CRPCRD.lean`. The module explicitly defines an undirected finite weighted graph with symmetric nonnegative couplings supported on adjacent pairs and a real on-site potential. Its Hamiltonian diagonal is `Vᵢ + ∑ₖ κᵢₖ`, including the weighted graph-Laplacian degree term, and its off-diagonal entries are `−κᵢⱼ`; irreflexivity forces self-couplings to vanish. The generator is scaled by a strictly positive ℏ. Hermiticity is proved and the existing general-Hermitian current is connected to equation (134). Existing results provide total pair-weight derivative conservation, antisymmetric edge flux, regional cut-flux balance, and complementary-region balance. Proposition 12.4's matrix-power coefficient vanishing below graph distance is also formalized under one-edge support and the distance triangle inequality.

Mathlib 4.19.0 provides `NormedSpace.exp` and its factorial series. Equation (138) is now formalized for the finite matrix exponential. `Matrix.tsum_apply` performs coefficient extraction and `Summable.sum_add_tsum_nat_add` splits the series into its finite prefix and shifted tail; the finite prefix vanishes by `finiteGraphP124_matrixPower_eq_zero_below_distance`. The chosen matrix norm is the L-infinity induced operator norm, equal to the maximum absolute row-sum norm. The paper states `‖H‖ ≤ M` and refers to an operator-norm estimate, but Proposition 12.4 does not further specify the underlying operator-space norm; this is therefore an explicit valid convention, not a claim that the paper uniquely fixes the row-sum norm. The entry bound is obtained from the maximum absolute row-sum definition; the matrix-power bound is proved by induction from this norm's submultiplicativity (not by a generic `norm_pow` theorem). Equation (139) is now formalized. `finiteGraphP124_factorial_mul_le_factorial_add` obtains `r! * k! ≤ (r+k)!` from `Nat.factorial_mul_factorial_dvd_factorial_add`; `finiteGraphP124_real_factorial_tail_le_exp` reindexes the tail, applies `Summable.tsum_le_tsum`, factors the constant with `Summable.tsum_mul_left`, and identifies the real exponential series with `Real.exp_eq_exp_ℝ` and `NormedSpace.exp_eq_tsum_div`. `finiteGraphP124_schrodingerPropagator_norm_le` combines equation (138), `Matrix.norm_apply_le_norm`, `norm_pow`, and the scalar tail theorem for `A = −i(t/ℏ)H`, under `ℏ > 0` and `‖H‖ ≤ M`. The matrix norm is explicitly the L-infinity induced operator norm (maximum absolute row-sum norm), selected with `Matrix.Norms.Operator`; Proposition 12.4 itself does not uniquely prescribe a matrix norm convention. Proposition 12.5's regular-lattice continuum limit remains excluded. This code is unverified pending the next full Lean 4.19.0 / Mathlib 4.19.0 build.

Scope: first paper, Section 12, Propositions 12.2–12.4. The intended
formalization is the finite weighted-graph model only: conservation of
total pair weight, antisymmetric edge flux and regional balance, and
the graph-distance lower bound on the first possible transfer order.
The continuum-limit argument in Proposition 12.5 is not included.
This batch is unverified and awaits the next full Lean 4.19.0 /
Mathlib 4.19.0 build. The successful build at `ed97643` predates
this batch and does not verify it.

## Second paper, Section 6 — finite multiview stereopsis (in progress)

Source: Omnidirectional Complementary Relational Dynamics, Section 6, Definition 6.1 / Proposition 6.2 / Definition 6.3 / Theorem 6.4, equations (42)–(51), PDF pp. 12–13.

CRPCRD/FiniteMultiviewRayReconstruction.lean introduces finite calibrated ray data with unit directions r_q, centers c_q, nonnegative correspondence weights w_q, and the transverse projector P_q = I-r_q r_qᵀ. It defines the exact finite residual objective in (44), information operator and right hand side in (45), and the normal-equation quadratic. The Proposition 6.2 uniqueness theorem is conditional on self-adjointness and strict positive definiteness of the assembled information operator; the paper's degeneracy warning is retained rather than replaced by a full-angular-coverage assumption.

For Definition 6.3, the module separately encodes posterior visibility probabilities π_q ∈ [0,1], transverse precision operators W_q (self-adjoint and positive on nonzero transverse vectors), and calibrated transverse corrections e_q. It defines the exact weighted residual objective (47), information operator and right-hand side (48), and the equation-(51) forcing vector. Certified occlusion is represented by π_q=0.

Theorem 6.4 is only partially formalized at this stage:
- Conditional uniqueness of the normal-equation quadratic follows from the existing finite positive-definite normal-equation theorem.
- A squared-norm error estimate is proved from a supplied coercivity lower bound m, and the error equation uses the exact visibility-weighted forcing expression.
- The Gaussian covariance operator is defined as the inverse of the finite positive-definite information operator, with the inverse identity proved.

Remaining source-level gap:
1. The Gaussian covariance statement is represented by an algebraic independent-score model whose per-view covariance additivity is supplied as model data. A probabilistic derivation from a specified joint Gaussian likelihood and statistical independence assumptions is not formalized.
2. The exact necessary-and-sufficient criterion is now formalized: positive definiteness is equivalent to transverse coverage by the positively weighted views (`finiteMultiviewRayInformation_positiveDefinite_iff_coverage`). The two-nonparallel-ray condition remains a convenient sufficient geometric test, not a necessary two-view characterization; other finite ray families can satisfy coverage collectively.

No continuous-camera, continuum-angular, or arbitrary binary-mixture marginalization claim is included. The finite model is not build-verified; the successful historical build at ed97643 predates this module and does not verify it.


### Follow-up proof work — equations (44)–(51), Section 6 (pending build)

**Objective expansion and square completion.** `finiteMultiviewRayObjective_eq_normalObjective_add_constant` proves the exact equation-(44) expansion, including the constant `Σ_q w_q ‖P_q c_q‖²`. `finiteVisibilityRayObjective_eq_normalObjective_add_constant` proves the corresponding equation-(47) expansion with constant `Σ_q π_q ⟨W_q(P_qc_q+e_q),P_qc_q+e_q⟩`. The `*_difference` theorems give the exact square-completion identity around a solution of the normal equations. Strict minimality follows under self-adjointness and positive definiteness. These identities rely on the calibrated unit-ray projector being self-adjoint and idempotent and each transverse precision operator being self-adjoint.

**Geometric nondegeneracy.** The module defines transverse coverage as: for every nonzero displacement, some strictly positive-weight (or strictly positive-visibility) ray has a nonzero transverse projection of that displacement. The corresponding information quadratic is proved to be a finite sum of nonnegative transverse energies and is strictly positive under this condition. A stronger, easy-to-check sufficient condition is also formalized: two positively weighted (or positively visible) unit ray directions with nonzero cross product. The proof uses `cross3_eq_zero_iff_parallel` to show that a nonzero displacement cannot be parallel to both. This makes the additional geometric hypothesis explicit rather than inferring positive definiteness from an unspecified number of views.

**Gaussian covariance.** `FiniteGaussianInformationModel` is an algebraic independent-score model. It separately records each ray's information and score-covariance contribution, identifies those contributions, and represents independence by additivity of aggregate score covariance. `finiteGaussianEstimatorCovariance_eq_inverse` proves that the inverse-information linear estimator has covariance operator `H⁻¹`. `finiteGaussianInformationModel_inverse_selfAdjoint` records that the inverse estimator factor is self-adjoint. This is an algebraic covariance identity only; no Gaussian density, normalization integral, or measure-theoretic independence theorem is formalized.

**Spectral coercivity and norm form.** The module now defines `finiteVec3EuclideanEquiv` from `Vec3` to `EuclideanSpace ℝ (Fin 3)` and proves that it preserves `dot3). The information operator is transported by conjugation; `finiteVec3EuclideanOperator_isSymmetric` derives its self-adjointness from the original dot3 identity. Mathlib 4.19.0's `LinearMap.IsSymmetric.eigenvectorBasis` and `eigenvalues` do not sort the chosen basis: the source comments explicitly leave the ordering as a TODO. The earlier fixed-index definition was therefore incorrect. It has been replaced by the minimum of all three eigenvalues in the finite three-dimensional eigenvalue family. `finiteVec3EuclideanOperator_rayleigh_lower_bound` now uses that actual minimum, and `finiteVec3SmallestEigenvalue_coercive` and `finiteVec3SmallestEigenvalue_pos` use the corrected definition. No ordering hypothesis is added. Theorem `finiteVisibilityRay_error_bound_norm` gives the multiplied square-root norm estimate, and `finiteVisibilityRay_error_bound_norm_div` gives the divided form of equation (50). These additions have not yet been build-verified.

All these additions remain unverified pending the next full Lean 4.19.0 / Mathlib 4.19.0 build. `error/error.md` remains user-managed and untouched.


The Gaussian information interface is specialized by `finiteVisibilityGaussianInformationModel` to the exact per-ray equation-(48) contributions `π_q P_qᵀ W_q P_q`, and `finiteVisibilityGaussianEstimatorCovariance_eq_inverse` states the inverse-information covariance identity for this finite visibility-weighted model. The precision operator is represented as a self-adjoint extension to `ℝ³`; strict positivity is imposed only on the transverse plane, while the projected information operator uses no action outside that plane.


Finally, `finiteMultiviewRayObjective_minimizer_iff_normal_equation` and `finiteVisibilityRayObjective_minimizer_iff_normal_equation` prove both directions: under the declared self-adjointness and positive-definiteness assumptions, a point globally minimizes the original residual objective if and only if it satisfies the corresponding normal equation.

### Section 8 — general finite-dimensional quantum measurement (partial; build pending)

A new module, `CRPCRD/FiniteGeneralQuantumMeasurement.lean`, takes
finite Hermitian effect matrices and a finite normalized positive family
as input. It proves pure-vector quadratic readout bounds and outcome
normalization, defines the square-root Kraus amplitudes, and proves the
outcome-sector quadratic identity and total direct-sum norm preservation.
It defines the normalized selective pure-state update for the
one-square-root-Kraus (Lüders) choice.

The module does not derive Theorem 8.17 from an arbitrary affine
probability functional on all density operators: the effect matrix is
input data. The companion `FiniteAffineQuantumReadout.lean` proves
reconstruction only after a complex-linear extension and
star-compatibility are supplied; deriving those from the paper's affine
density-state premise remains open. The direct-sum amplitude map is not
in this module packaged as a Hilbert-space linear isometry with the full
operator identity V†ΠₖV=Eₖ. Proposition 8.20's arbitrary Kraus family
and mixed-state instrument are not proved here; this module treats pure
inputs and the square-root Kraus choice only. Separate mixed-instrument
and Naimark-isometry modules cover parts of that territory with their
own hypotheses and gaps.

The basis-sensitive information-loss interpretation is retained: a scalar readout is only one outcome probability and does not recover coherences or the full state. No infinite-dimensional Hilbert-space, trace-class, or measure-theoretic extension is included. The new module has not been built with Lean 4.19.0 / Mathlib 4.19.0. The existing files were not modified, and `error/error.md` remains untouched.


Further finite matrix identities have been added: positivity of the complement of each normalized POVM effect is derived by summing the other positive outcomes; this gives the upper bound on each outcome readout. The square-root Kraus family satisfies the completeness relation `Σₖ Kₖ†Kₖ=I`. Each outcome-labelled pointer projection is idempotent. Compatibility with the prior diagonal two-level effect is explicit: `finiteDiagonalEffect2_asGeneral` embeds its two eigenvalues into a diagonal matrix effect, and the two basis-vector readouts recover those eigenvalues. This is a basis-state compatibility check; a full equivalence theorem for all mixed two-level density matrices is not claimed.


The outcome-labelled pointer projections are pairwise orthogonal: `finiteGeneralPointerProjection_orthogonal` proves that selecting two distinct outcome sectors successively yields zero. This supplies the orthogonal pointer-sector algebra for the finite direct-sum dilation. It does not yet package the lift as a bundled linear isometry or prove the full affine representation theorem for mixed states.


### Theorem 8.17 / Corollary 8.18 / Theorem 8.19 / Proposition 8.20 — finite general quantum measurement follow-up

Two new finite-dimensional modules were added.

`FiniteAffineQuantumReadout.lean` defines a scalar readout together with a complex-linear extension to all matrices, a star-compatibility law, and probability bounds on all rank-one pure-state matrices. It explicitly reconstructs the coefficient matrix by
`E[i,j] = L(stdBasisMatrix j i 1)`, proves the trace-pairing identity `L(A)=Tr(AE)`, proves that E and I−E are positive semidefinite, and gives a four-projector polarization identity for each matrix unit. The polarization formula shows how off-diagonal entries are recovered from pure-state restrictions, and the uniqueness theorem uses it to show that agreement on every pure rank-one projector forces equality of the full complex-linear functionals.

**Historical status superseded:** the finite density-domain affine-extension route is now implemented across `FiniteDensityAffineExtension.lean`, `FiniteDensityAffineRealExtension.lean`, `FiniteHermitianRealLinearReadout.lean`, `FiniteHermitianReadoutComplexification.lean`, `FiniteHermitianReadoutDensityAgreement.lean`, `FiniteDensityAffineReadoutEffect.lean`, and the supporting shift/normalization modules. The finite public result derives the Hermitian effect from an affine readout on trace-one density states; its hypotheses are not supplied as extra fields in the public density-domain structure. This closes the finite-dimensional Theorem 8.17 representation step, not an infinite-dimensional or continuity extension.

`FiniteGeneralMixedInstrument.lean` defines the selective mixed-state operation `KₖρKₖ†`, proves it preserves positive semidefiniteness, identifies its trace with `Tr(ρEₖ)`, defines the normalized conditional density matrix when the outcome probability is strictly positive, and proves that the sum over all outcomes is positive and trace one. Trace preservation follows from the previously formalized Kraus completeness identity.

**Historical status superseded:** `FiniteGeneralNaimarkIsometry.lean` now bundles the outcome-labelled lift as a finite-dimensional `LinearIsometry`, constructs the fixed input-sector embedding and restricted local isometry, and proves the finite-dimensional unitary extension and outcome compression. The corresponding finite multi-Kraus lift and extension are also present. This is finite-coordinate code; it does not claim an infinite-dimensional dilation.

All these additions are finite-dimensional. No infinite-dimensional Hilbert-space or trace-class extension is claimed. All new declarations are awaiting a full Lean 4.19.0 / Mathlib 4.19.0 build. Existing mathematical declarations in the earlier modules were not changed; the POVM readout definition was only moved before the theorems that refer to it so the Lean declaration order is valid. `error/error.md` remains untouched.


`FiniteGeneralNaimarkIsometry.lean` also constructs the fixed input-sector submodule, its bundled local isometry, and the finite-dimensional unitary extension. The earlier statement that these constructions remained open is superseded by the later implementation.


Additional mixed-state conclusions in `FiniteAffineQuantumReadout.lean`: the value on any finite density matrix is explicitly `Re Tr(ρE)`; its interval bound [0,1] is derived by applying trace positivity to the positive matrices (E^{1/2}ρE^{1/2}) and ((I-E)^{1/2}ρ(I-E)^{1/2}). The polarization identity is used to prove uniqueness of the reconstructed effect from agreement on every pure rank-one projector. These results remain conditional on the complex-linear extension data described above.


The bundled Naimark module proves the per-outcome compression identity `Kₖ†Kₖ=Eₖ`; the finite embedded-sector unitary extension is also implemented. The infinite-dimensional extension remains outside scope.


### Section 8 — arbitrary finite Kraus instruments (pending build)

New module: `CRPCRD/FiniteGeneralKrausInstrument.lean`. It generalizes the earlier square-root-POVM instrument from one Kraus operator per outcome to an arbitrary finite family `Mₖα` with independent outcome and Kraus indices. The module defines the outcome effects `Eₖ = Σα Mₖα† Mₖα`, proves their sum is identity from the global Kraus completeness relation, defines selective mixed-state outputs `Σα Mₖα ρ Mₖα†`, proves positivity of selective and nonselective outputs, identifies each selective trace with `Tr(ρEₖ)`, defines the normalized conditional density matrix for positive-probability outcomes, and proves trace preservation of the nonselective sum.

Scope remains finite-dimensional. The fully ancilla-amplified complete-positivity theorem and a unitary apparatus dilation for arbitrary multi-Kraus instruments are not claimed in this module. The existing Naimark POVM lift is separately bundled as a complex-linear `LinearIsometry` in `FiniteGeneralNaimarkIsometry.lean`, with its pointer-sector Kraus compression identity; the generic finite-dimensional local-isometry extension lemma is reused there. No changes were made to existing mathematical definitions or the user-managed `error/error.md`. This new module and its import have not been verified by a Lean build.


### Section 8 follow-up — spectral density data and general Kraus complete positivity (pending build)

`FiniteDensitySpectralDecomposition.lean` supplies finite spectral data, and `FiniteDensitySpectralMixture.lean` packages eigenvector columns as rank-one density states and proves the eigenvalue-weighted finite mixture identity. Separately, the finite affine-density extension chain now derives the effect representation from the density-domain affine premise. These are finite-dimensional results; no unrestricted infinite-dimensional or continuity theorem is claimed.

The arbitrary finite Kraus instrument module now additionally proves complete positivity by showing positivity after amplification with the identity on every finite-dimensional ancilla, and proves that each selective outcome map is trace-nonincreasing. Together with the already proved nonselective trace preservation, this covers the CP and trace claims in Proposition 8.20 at the finite-dimensional matrix level. The unitary apparatus extension for the general multi-Kraus isometry and the full-space unitary extension of the Naimark isometry remain open. The exact missing construction is an explicit isometric embedding of the input system as a subspace of an enlarged apparatus-system Euclidean space, followed by a bundled local isometry from that subspace to the Naimark/Kraus image, to which `finiteDimensional_localIsometry_extends` can be applied. No existing definitions or claims were modified, and `error/error.md` was not changed. These additions have not been verified by a Lean build.


## Section 8 spectral rank-one decomposition — finite step completed in code

The already imported module `CRPCRD/FiniteDensitySpectralMixture.lean`
packages every eigenvector column of the finite Hermitian spectral
unitary as a normalized rank-one density state. It proves the exact
finite convex-mixture identity: the original density matrix is the sum
of those rank-one density matrices weighted by the corresponding
nonnegative eigenvalues; the eigenvalues sum to one by
`FiniteDensitySpectralDecomposition.lean`. The module also gives the
weighted readout identity when a complex-linear readout extension is
already supplied.

This completes the specifically requested finite spectral-mixture
step in the proof route for Theorem 8.17. It does **not** derive a
complex-linear extension from an arbitrary affine function defined
only on density states, and it does not assert the unrestricted
affine-readout theorem. No infinite-dimensional or general
Hilbert-space claim is made. The declarations are already imported by
`CRPCRD.lean`; their Lean build status remains unverified pending the
user's local Lean 4.19.0 / Mathlib 4.19.0 build.


## Section 8 — Batches 3 and 4 status (2026-12-16)

The verified historical baseline remains commit `ed97643`: the repository-wide Lean 4.19.0 / Mathlib 4.19.0 build passed there (113 modules plus the root import, zero reported errors). This is not verification of later commits. The third-batch finite-dimensional general quantum-measurement additions, including the affine readout/POVM route, finite Kraus instruments, Naimark isometries, fixed input-sector embeddings, and global unitary extensions, are committed in later revisions and remain **unverified** pending a new full build.

For the fourth batch, the existing finite specializations already cover:
- Proposition 8.21: `FiniteDecoherence.lean`, two system branches and a two-coordinate apparatus; overlap factorization, suppression bound, orthogonal-record decoherence, and preservation of the correlated branch norm.
- Theorem 8.22: `FinitePointerCommutant.lean`, the algebraic equivalence between commutation of an idempotent with a finite interaction generator and invariance of its range and kernel. It does not construct the continuous unitary group.
- Theorem 8.26: `FiniteRepeatableRecords.lean`, the two-component product-overlap identity and orthogonality of unchanged system states when records have overlap magnitude below one.
- Theorem 8.28 and Proposition 8.29: `FiniteBroadcastRecords.lean`, finite branch labels and finite fragments, product-overlap suppression, diagonal branch populations, commuting local pointer selectors, same-label observer agreement, and nonselective preservation of branch populations.

The missing Proposition 8.23 finite algebraic step is supplemented by `FiniteProductPointerCoupling.lean`: for a finite diagonal system observable with distinct eigenvalues and a nonzero finite environment coupling, the product-coupling commutator equation forces the system pointer matrix to be diagonal. This is deliberately only the commutant/diagonality step. Rank-one spectral-projector classification, controlled exponential evolution, and conditional-environment distinguishability are still not claimed. The broader missing extensions are: arbitrary-branch partial-trace treatment for 8.21; continuous-time unitary-group equivalence for 8.22; and general density-operator spectrum-broadcast states with orthogonal-support fragment projectors for 8.28–8.29. Finite-dimensional statements are not identified with the continuous or general Hilbert-space results.

All additions after `ed97643`, including Batches 3 and 4, are unverified. No existing mathematical declarations were changed. The user-managed `error/` directory was not modified.


## §8 fourth-batch source-to-code audit

| Paper statement | Existing finite formalization | Exact scope / outstanding gap |
|---|---|---|
| Proposition 8.21 | `FiniteDecoherence.lean` | Two branches and a two-coordinate apparatus. No general density-matrix partial trace or arbitrary branch count. |
| Theorem 8.22 | `FinitePointerCommutant.lean` | Idempotent commutant iff range and kernel invariance for a finite linear generator. No exponential/unitary-group equivalence. |
| Proposition 8.23 | `FiniteProductPointerCoupling.lean` (new) | Finite diagonal nondegenerate observable: product-coupling commutator forces a pointer matrix to be diagonal. Full rank-one spectral-projector classification and controlled exponential formula remain open. |
| Theorem 8.26 | `FiniteRepeatableRecords.lean` | Two-component finite product inner product; repeatability overlap identity and orthogonality for record overlap strictly below one. |
| Theorem 8.28 | `FiniteBroadcastRecords.lean` | Shared finite branch-label model; commuting diagonal selectors, deterministic agreement, and nonselective preservation of branch populations. Not a general tensor-product density-state proof. |
| Proposition 8.29 | `FiniteBroadcastRecords.lean` | Finite fragment overlap product and decoherence when any discarded fragment has orthogonal records. General partial trace and spectrum-broadcast density operators with orthogonal supports are not formalized. |

The new Proposition 8.23 module is an algebraic finite matrix-entry theorem, not a continuous-time theorem and not a claim that finite coordinate models establish the general Hilbert-space result. The current fourth batch is therefore a partial finite formalization, not a completion of every statement in §8.


### Status correction for the finite Naimark extension

Earlier historical paragraphs in this document that describe the embedded input sector, local isometry, or global unitary extension as still outstanding are superseded by the later code in `CRPCRD/FiniteGeneralNaimarkIsometry.lean`. The finite POVM case now has an explicit fixed-sector embedding, restricted local isometry, global finite-dimensional unitary equivalence, agreement on the embedded input, and effect compression. The multi-Kraus case has corresponding constructions on the outcome × Kraus-branch × system coordinate space. These are code-level additions only and remain **unverified** by Lean 4.19.0 / Mathlib 4.19.0. The unrestricted affine-density representation gap for Theorem 8.17 remains open.


### §8 fourth-batch continuation — arbitrary finite branches

`FiniteMultiBranchDecoherence.lean` now treats arbitrary finite branch and apparatus-coordinate types. Its reduced matrix entry is an explicit finite sum over apparatus coordinates, and the factorization theorem proves the Proposition 8.21 overlap formula for every pair of labels. Orthogonal record vectors give exact vanishing of the corresponding off-diagonal entry. This extends the prior two-branch/two-coordinate specialization but remains a pure-branch finite-dimensional model; no general density-operator partial trace or infinite-dimensional trace-class claim is made.

Still outstanding: (i) Proposition 8.23 rank-one spectral-projector classification and controlled evolution beyond the already committed diagonality criterion; (ii) Theorem 8.28 / Proposition 8.29 for arbitrary mixed density operators with orthogonal-support fragment records; and (iii) Theorem 8.22's continuous-time unitary-group equivalence, kept separate as an analytic result. All code after the `ed97643` verified baseline remains unverified. `error/` is user-managed and untouched.


### §8 Proposition 8.23 and mixed spectrum-broadcast extension (pending build)

New module `FinitePointerSpectrumBroadcast.lean` adds the rank-one finite classification consequence of the product-coupling commutant: the rank-one vector has at most one nonzero coordinate, and normalization gives a unique occupied coordinate. This is the rank-one spectral-ray classification for a finite nondegenerate diagonal observable. The module defines the finite controlled pointer propagator as a block-diagonal matrix whose environment blocks are the conditional finite matrix exponentials in (70), and defines branch-conditioned environment records. It does not prove a continuous-time operator theorem or infinite-dimensional functional calculus.

The same module introduces `FiniteSpectrumBroadcastDensityData`: normalized finite branch weights; arbitrary mixed finite density operators per branch and fragment; and orthogonal support projectors, complete on each fragment. It proves the local conditional trace rule `tr(Q_j ρ_k)=δ_jk` and nonselective local measurement invariance for each mixed record. This formalizes the operational mixed-record support content of Theorem 8.28 in finite dimensions. It does not yet assemble the full global tensor-product state or prove Proposition 8.29's derivation from a branching unitary in the general mixed-state setting. The finite pure-fragment overlap-product mechanism remains in `FiniteBroadcastRecords.lean`.

Theorem 8.22's equivalence between commutation with a bounded self-adjoint generator and invariance under its full continuous-time unitary group is analytic and remains separate; it is not claimed from finite matrix algebra. All code after the `ed97643` successful full-build baseline remains unverified. No existing declarations were modified and `error/` remains untouched.

The global finite spectrum-broadcast matrix is defined on `K × (R → ι)`. Both trace one and positive semidefiniteness are derived from the local density matrices, orthogonal support data, and normalized branch weights; neither is accepted as a redundant field in `FiniteSpectrumBroadcastGlobalDensity`. The general mixed branching-unitary derivation of Proposition 8.29 remains a separate gap.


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


### §16 finite tensor coordinates

`FiniteTensorCoordinates.lean` adds finite two-factor tensor coordinate arrays, pair-basis expansion, factorization of product-amplitude inner products, and a finite linear extension candidate for a bilinear composition. The Hilbert-completion/unitary-extension statement for arbitrary infinite-dimensional Hilbert spaces remains unformalized.


### §16 / §13 / §20 追加形式化の範囲と未実装項目

- §16 Theorem 16.1: `FiniteTensorCoordinates.lean` が有限二因子テンソル座標、基底展開、積振幅内積の因子分解、双線形合成の有限線形拡張を形式化。Hilbert 完備化と無限次元ユニタリ同定は未実装。
- §16 Pauli: `FiniteQubitPauliTensor.lean` が任意有限 qubit 配置の各サイトに Pauli X/Y/Z を持ち上げ、それぞれの二乗が恒等であることを証明。`FiniteQubitPauliCommutation.lean` は異なるサイトの全9軸組の可換性、同一サイトの異なる軸の反交換、および今回追加した循環積 `XY=iZ`, `YZ=iX`, `ZX=iY` を形式化済み。これらは有限 bit-string 座標モデルの演算則であり、無限テンソル積の主張ではない。
- §16 singlet: 二量子ビットの singlet kernel / Pauli 相関 / Born probability は形式化済み。`FiniteQubitTensorSU2Action.lean` は任意の偶数個の qubit に対する標準隣接ペアリング singlet の不変性を有限成分表示で証明する。`FiniteQubitSingletMultiplicity.lean` は標準的な完全可約性・重み空間データを仮定した条件付き多重度公式を証明する。一方、具体的 bit-string 作用について不変部分空間全体の基底・次元を無条件に分類する定理、および Clebsch–Gordan 分解そのものは未実装。
- §13 Theorem 13.1: `FiniteAlternatingPairFactorizationGeneral.lean` が任意有限座標次元の一意因子化を証明。抽象的な任意実ベクトル空間での座標非依存版は未実装。
- §13 Theorem 13.4: 今回 n=2 の quarter-turn obstruction を追加。既存 n≥4 の座標 stabilizer obstruction と n=3 の SO(3) 座標 intertwiner 分類を合わせ、有限座標モデルの次元ケースを補完。任意 oriented Euclidean space の抽象表現論パッケージングは未実装。
- §20 Proposition 20.2: 既存 `Minimality.lean` の Hodge-degree 結果は Definition 20.1 の最小 primitive 構成条件下でのみ成立。追加の G₂ 型テンソルを許す一般 vector cross product には適用しない。

これらは原論文の明示した仮定に対応する条件付き有限座標形式化であり、CRP 単独から量子テンソル構成や物理的空間次元を導くものではない。今回を含む `ed97643` 後の追加コードは、ローカル Lean 4.19.0 / Mathlib 4.19.0 のビルド成功まで未検証。


## §16 finite continuation — universal property, local commutation, singlet multiplicity

- Theorem 16.1 finite algebraic universal property: `FiniteTensorCompositionUniversalProperty.lean` proves pure-tensor reproduction and uniqueness of the linear extension, assuming the stated bilinear composition. Infinite-dimensional Hilbert completion and unitary identification remain analytic and unformalized.
- Local Pauli algebra: `FiniteQubitPauliCommutation.lean` proves all nine cross-site commutation laws, same-site anticommutation, and the cyclic same-site products `XY=iZ`, `YZ=iX`, and `ZX=iY` in the finite bit-string model.
- Multi-qubit singlet count: `FiniteQubitSingletMultiplicity.lean` derives the even-2k multiplicity C(2k,k)−C(2k,k+1), and odd-n obstruction, from explicit standard SU(2) complete-reducibility/weight-space hypotheses. This is conditional character counting, not a proof of the Clebsch–Gordan decomposition or an explicit basis of the invariant subspace in the concrete tensor-coordinate action.

The paper's Proposition 16.5 proves uniqueness of the invariant normalized state only for two qubits. The arbitrary-n extension uses the additional standard spin-half tensor-product SU(2) representation assumptions stated above; it is not attributed to the paper as a proved claim. All post-`ed97643` code remains unverified pending a local Lean 4.19.0 / Mathlib 4.19.0 build. Existing declarations are unchanged and `error/` remains user-managed and untouched.


### §16 — concrete two-qubit SU(2) action and singlet invariance (unverified)

`FiniteQubitSU2Action.lean` defines SU(2) as
`Matrix.specialUnitaryGroup (Fin 2) ℂ`, inheriting its group
operations from Mathlib. The two-qubit diagonal action is the
Kronecker matrix (U\otimes U). The module proves the Kronecker
mixed-product identity `(UV)⊗(UV)=(U⊗U)(V⊗V)` and the
corresponding representation law: the action of `U*V` is `U`
acting after `V`. It defines the unnormalized computational
singlet `|01⟩−|10⟩` and proves that every SU(2) element fixes it,
using `det U=1` and the explicit 2×2 determinant formula.

These are finite two-qubit matrix statements. They do not by
themselves construct a basis or classify the invariant subspace for
arbitrary numbers of qubits. The module is **unverified** pending
the repository's Lean 4.19.0 / Mathlib 4.19.0 build. No existing
mathematical declarations are modified; `error/` remains untouched.


## §16 任意有限 qubit の成分表示 SU(2) 作用 — 第1段階（未検証）

新規 `CRPCRD/FiniteQubitTensorSU2Action.lean` は、bit-string
`x y : Fin n → Fin 2` に対して
`A(U) x y = ∏ i, U (x i) (y i)` と成分表示で作用行列を定義し、
`A(1)=1` を証明する。これは任意有限 qubit 数に対する成分表示の導入と
単位元恒等性だけを対象とする。

関数上の和と積の交換を要する合成則、および標準隣接ペアリング
`(0,1),(2,3),...` の singlet 成分表示・不変性は本コミットに含めない。
これらを既存二量子ビット命題（Proposition 16.5 の有限モデル）と混同せず、
追加の有限テンソル表現論の拡張として別途扱う。

本追加は Lean 4.19.0 / Mathlib 4.19.0 のローカルビルド前であり**未検証**。
既存宣言は変更していない。ユーザー管理の `error/` 配下は変更していない。


## §16 任意有限 qubit の SU(2) 作用 — 合成則（未検証）

`FiniteQubitTensorSU2Action.lean` に
`finiteQubitDiagonalSU2Matrix_mul` を追加し、
`A(U * V) = A(U) * A(V)` を成分表示で示す。
核となる関数上の和と積の交換には Mathlib 4.19.0 の
`Finset.prod_univ_sum` を用い、`simp` による
`Fintype.piFinset_univ` の簡約で全 bit-string の和に対応させる。
その後、各サイトの和を `Matrix.mul_apply` による行列積へ戻す。

この追加は Lean 4.19.0 / Mathlib 4.19.0 のローカルビルド前であり**未検証**。
標準ペアリング singlet の構成と不変性はまだ含まない。


## §16 標準隣接ペアリング singlet（定義段階・未検証）

`finiteQubitStandardPairingSinglet` を追加した。2k qubit の bit-string 成分を
各隣接ペア `(2j,2j+1)` の成分の積として定義し、等しいビットでは 0、
`|01⟩` では +1、`|10⟩` では -1 とする。
`finiteQubitStandardPairingSinglet_one_apply` により k=1 の成分が
既存の `finiteTwoQubitSU2Singlet` と一致することを示す。

一般 k の対角 SU(2) 不変性は本追加に含まない。原論文 Proposition 16.5 は
既存の二量子ビット singlet 不変性の範囲であり、任意偶数 qubit の標準ペアリング
singlet はその追加拡張である。本追加は Lean 4.19.0 / Mathlib 4.19.0 の
ローカルビルド前であり**未検証**。


## §16 標準ペアリング singlet 不変性 — 局所縮約補題（未検証）

`finiteQubitPairSinglet_contraction` は、任意の SU(2) 元に対して
`∑ a, ∑ b, U i a * U j b * singlet (a,b) = singlet (i,j)`
を示す局所二量子ビット補題である。既存の二量子ビット singlet 不変性を
行列成分の二重和として取り出したもので、標準ペアリングの各因子に適用する。

未解決点は、全ビット列 `Fin (2*k) → Fin 2` 上の和をペア添字上の
二重和の反復へ再編成すること。具体的には `Fin (2*k) ≃ Fin k × Fin 2`
に相当する添字同値と、その同値での関数空間上の和・積の交換が必要である。
この再編成および一般 k の不変性定理は未実装。追加は Lean 4.19.0 /
Mathlib 4.19.0 のビルド前であり未検証。Proposition 16.5 の二量子ビット結果とは
区別して扱う。


### 状態更新

直前の局所縮約補題の記録は dc53c92 時点の履歴である。その後、添字再編成と和分解
`finiteQubitPairing_sum_prod` に加え、一般 k の標準隣接ペアリング singlet 不変性
`finiteQubitStandardPairingSinglet_invariant` も実装済み（詳細は後続節）。


## §16 ペア局所作用項の因数分解（未検証）

`finiteQubitPairing_actionTerm_factorization` は全座標の行列係数積を
`finiteQubitPairingIndexEquiv` でペア添字に再編成し、標準ペアリング singlet の積と合わせて、
各ペアの局所二量子ビット singlet 縮約へ因数分解する。一般 k 不変性は後続節で実装済み。
当時の記録として残し、現状の未検証ステータスは後続節を参照。


### §16 — general-k standard-pairing singlet invariance (pending build)

Added `finiteQubitStandardPairingSinglet_invariant` in `FiniteQubitTensorSU2Action.lean`. The proof follows the componentwise calculation: expand `Matrix.mulVec`; apply `finiteQubitPairing_actionTerm_factorization` to each summand; apply `finiteQubitPairing_sum_prod` to exchange the sum over all bit strings with the product of pair-local double sums; then apply `finiteQubitPairSinglet_contraction` at every pair. The remaining product is the defining component of `finiteQubitStandardPairingSinglet`.

This formalizes invariance for the concrete finite even-qubit componentwise action and standard adjacent-pairing state. It is an algebraic extension of, and must not be conflated with, the paper's two-qubit Proposition 16.5. The new theorem and all post-`ed97643` additions are **unverified** until a local Lean 4.19.0 / Mathlib 4.19.0 build. No existing declarations were changed; `error/` remains unchanged.


---

# 2026-12-16 全体棚卸し — 2論文の未コード化範囲と実装経路

この節は、原論文2本と、この時点の main（`a6bbe5e`）の Lean ファイルを照合した追加監査である。古い節に残る「未実装」という記述は当時の履歴として保持し、この節の現在状況を優先する。コードが存在することと Lean 4.19.0 / Mathlib 4.19.0 でビルド検証済みであることは区別する。検証済みの全体ビルド基準は引き続き `ed97643` のみであり、`ed97643` 後の追加は次のローカル全体ビルドまで未検証である。

## 判定区分

- **(a) 有限・離散・代数で直ちに進められる**：有限次元行列、有限グラフ、有限群・有限添字、有限和、有限次元表現の具体計算で閉じられるもの。無限次元版を含意しない。
- **(b) Mathlib の解析・幾何 API で進められる**：定義域・正則性・測度・境界条件が明示されれば、既存の位相・微分・積分・ノルム・内積・ODE API を組み合わせて進められるもの。Mathlib 4.19.0 の個別宣言名は実装時に確認する。
- **(c) 仮定の明確化が先、または現状では負担が大きいもの**：物理モデルの選択が定理の前提として不足しているもの、無限次元作用素・表現論・幾何解析の大きな基盤を要するもの、または主張自体が数学的定理ではなく実験・モデル選択に属するもの。

## I. Three-Dimensional Closure 論文（DOI 10.5281/zenodo.22313447）

### (a) 有限・離散・代数で先に進められる範囲

1. **§16 非交差ペアリング singlet の具体的基底化（最優先）**
   - 現在の `FiniteQubitTensorSU2Action.lean` は、任意の (k) に対する一つの標準隣接ペアリング状態
     `finiteQubitStandardPairingSinglet_invariant` の不変性までをコード化した。これは singlet 不変部分空間全体の基底定理ではない。
   - 各非交差完全ペアリング (P) に対し、各ペア ((i,j)), (i<j) に二量子 singlet (|0_i1_j\rangle-|1_i0_j\rangle) を置き、テンソル積ベクトル (v_P) を定義する。サイト置換は成分表示の対角 (U^{\otimes 2k}) と可換なので、各 (v_P) の SU(2) 不変性は既存の局所縮約から移せる。
   - **線形独立性の見通し：** 非交差ペアリングの各左端を 0、右端を 1 とした Dyck 語を対応させる。非交差条件の下では Dyck 語からスタック規則でペアリングを復元できる。各 (v_P) の展開でこの語を辞書式先頭項として選び、他の語との三角性または先頭項の一意性を示せば独立性が得られる。符号規約と基底順序を固定し、係数が ±1 であることを明示する。
   - **profile から相手写像への回復：** `FiniteQubitLadderOperators.lean` の `finiteQubitPerfectPairingNoncrossing_partner_eq_of_profile_eq` は、二つの非交差完全ペアリングで Dyck-prefix profile が一致すれば、全サイトで partner involution が一致することを示す。profile から二値 Dyck word を復元し、既存の非交差 matching 一意性定理へ接続した。これは補助的なペア番号・端点向きまで含む構造体の等式ではなく、非交差の**非ラベル付きマッチング**の一意性である。Muse が commit `85211e9` の対象モジュール成功を確認済み。
   - **今回追加した条件付き基底定理：** `finiteQubitPerfectPairingSinglet_basis_of_catalan` は、有限集合 `S` の全要素が非交差であり、profile 写像が単射、かつ `S.card = catalan k` であれば、対応する singlet が有限の E/F/H 共通核 `finiteQubitMiddleWeightInfinitesimalInvariantSubspace k` の Basis をなすことを示す。各 singlet の共通核への所属、profile による線形独立性、Catalan 数と共通核の finrank の一致を組み合わせた。コードは追加済みだが **未検証**。
   - **残る仮定・射程：** 具体的な全 Dyck word から recursive pairing plan を選び、その像を `S` として重複なく構成すること、およびその `S` について profile 単射性と `S.card = catalan k` を証明することは未完了である。したがって現時点で「全非交差ペアリング族」への無条件基底結論とはしていない。また、対象は有限 bit-string 表現の E/F/H 共通核であり、SU(2) 群作用の固定部分空間との同一視（Lie 代数から群への積分）も未形式化。連続・無限次元の主張は含まない。
   - **張ることの見通し：** 重み (0) 部分空間の次元は \(\binom{2k}{k}\)、重み (2) 部分空間の次元は \(\binom{2k}{k+1}\)。昇降演算子 (E,F,H) を bit-string 上に具体的に定義し、\([E,F]=H\)、随伴関係 (E^*=F) を証明する。重み (2) 上で対応する降下写像が単射であることから、重み (0\to2) の (E) が全射となり、
     \[
       \dim\ker(E|_{W_0})=
       \binom{2k}{k}-\binom{2k}{k+1}
     \]
     を得る。重み 0 で (E v=0) なら随伴関係から (Fv=0) でもあり、Lie 代数の不変ベクトルとなる。SU(2) 群不変部分空間との同値は、指数写像で生成されること／SU(2) の連結性を別途示す。
   - 非交差完全ペアリング数は Catalan 数
     \(C_k=\frac{1}{k+1}\binom{2k}{k}\)
     であり、上の次元差と一致する。したがって独立性と次元勘定を合わせて基底性が得られる。
   - 既存 `FiniteQubitSingletMultiplicity.lean` は、完全可約性と重み多重度を `FiniteEvenQubitSU2WeightData` に仮定した**条件付き文字計算**である。具体 bit-string 表現からその重みデータを導く証明はまだない。今回の作業は、この仮定を具体表現から導き、非交差ペアリング基底と同じ次元差に接続するものとする。
   - この一般 (2k) 基底定理は Proposition 16.5 の主張そのものではない。原論文 Proposition 16.5 は二量子ビットの一意性であり、任意 (2k) への基底・Catalan 多重度は明示的な追加拡張として記録する。

2. **§16 有限次元テンソル積・射影・CHSH の補完**
   - Theorem 16.1 の代数テンソル積の普遍性、純テンソル上の内積因子化、線形拡張の一意性は既存有限座標形式化がある。有限次元での座標同値・基底独立性を補強できる。
   - Proposition 16.3 の有限個の直交射影について、積が零であることと像の直交性、射影和の Pythagoras 恒等式を一般有限行列で補完できる。
   - **検証済み：** `FiniteProjectorRangeOrthogonality.lean` の `finiteCoordinateProjector_finite_coarse_graining_comp_member` は、有限個の自己共役冪等射影が相異なる添字間で積ゼロを満たすとき、選択部分族の和射影が各選択射影を合成でそのまま保持することを示す。有限添字・有限複素座標、相互直交、選択添字の所属を仮定し、完全性・状態正規化は不要。修正コード commit `a1d8f38`。Muse は監査 commit `058971a` について対象モジュール成功（exit 0、エラー0）と全体ビルド成功を確認。
   - Theorem 16.7 の一般量子 CHSH 上界は、まず有限次元複素行列で自己共役 involution、作用素ノルム、交換子ノルムを接続する。現行の一般 C*-代数証明とは区別し、有限行列の具体スペクトル・ノルム証明を独立に行う。

3. **§8 有限一般測定の残り**
   - Theorem 8.17：有限密度行列のスペクトル凸分解と線形拡張付き読出しはある。残りは「密度行列上のアフィン関数」だけから Hermitian 行列への実線形拡張を構成し、複素線形化・トレース対との一意性につなぐこと。有限凸集合／Hermitian 行列空間の線形代数で進められる。
   - Corollary 8.18 / Theorem 8.19 / Proposition 8.20：有限 POVM・Kraus・CP・選択／非選択 instrument・有限次元 Naimark の大部分は実装済み。対角特例との完全な同値、全ての仮定のもとでの合成・圧縮等式を最終照合する余地がある。無限次元への拡張はここに含めない。
   - Propositions 8.21, 8.28–8.29：有限純粋分岐と有限 fragment は実装済み。全体 pointer × fragment 行列の positivity・trace-one と pointer marginal は実装済み。今回 `finiteSpectrumBroadcastGlobalMatrix_fragmentPartialTrace_eq_mixture` を追加し、pointer と他 fragment を部分トレースした任意の一 fragment の reduced density matrix が、枝重み付き条件付き mixed-record の混合になることを示した。残りは複数 fragment の同時部分トレース・相関構造を一般形で整理すること。
   - Proposition 8.23：有限非退化積結合の対角性、rank-one 分類、有限行列指数のブロック表示は追加済み。条件付き環境識別を含む各結論の仮定・同値を一つの有限行列定理パッケージに整理できる。

4. **§12・§13・§20 の有限代数補完**
   - Propositions 12.2–12.5 の有限グラフ Schrödinger 更新、局所・領域保存、距離依存移送の有限版は `FiniteGraphSchrodingerPropagation` 等の現在コードを原論文の式ごとに再照合し、未接続の式を補う。格子連続極限は (b)。
   - Theorems 13.1 / 13.4：有限次元の alternating bilinear map、外積の普遍性、SO(n) 作用との intertwiner 条件を具体行列で整理する。既存の座標安定化群・有限回転・bivector 分類を接続し、全次元の有限座標分類を完結させる余地がある。
   - Proposition 20.2：有限次元の equivariant map の分類結果を Definition 20.1 の「許される primitive tensor がない」という仮定に接続する。ただし G₂ 等の追加構造を禁止する条件は明記し、一般の vector cross product まで排除したと主張しない。

### (b) Mathlib の解析・幾何 API で進められる範囲

1. **§7–§8、§22 の微分形式・ゲージ幾何**
   - `GeneralOneFormPullback`, `GeneralTwoFormPullback`, `CoordinateExteriorDerivative`, `CoordinateAbelianCurvature` にある有限／座標版から、滑らかな多様体上の微分形式、外微分、pullback、曲率、Stokes 型恒等式へ進める。
   - 利用候補は `ContDiff`、`HasFDerivAt`、`ContinuousLinearMap`、`ContinuousAlternatingMap`、`Module.AlternatingMap`、`ExteriorAlgebra`、`MeasureTheory.integral` 系。多様体上の微分形式の既存 API が必要な箇所と、座標チャートで自前定義する箇所を先に分ける。Hodge star は計量・向き・有限次元接空間から構成する必要があり、名前だけで利用可能な一般 Hodge API があるとは仮定しない。
2. **§8.6、§10、§22 の連続時間発展**
   - 有界生成子の有限／Banach 空間 ODE は `NormedSpace`、`ContinuousLinearMap`、`HasDerivAt` / `HasFDerivAt`、`ODE`／Picard–Lindelöf 系、積分・Gronwall 不等式を使う。非有界自己共役生成子では作用素の定義域、閉性、強連続一パラメータユニタリ群、生成子との対応が必要で、単なる行列指数の延長ではない。
   - Theorem 10.1–10.3 は `MeasureTheory.integral`、Bochner 積分、`ContinuousMap`／`Lp` の関数空間、Banach 固定点定理を使う。時間依存作用素の可測性・強連続性・一様有界性・Lipschitz 定数・積分可能性を定理仮定として明記する。
3. **§9 の球面スペクトル**
   - (S^2) 上の (L^2)、球面調和関数、角運動量作用素、球面 Laplacian の固有値・完全性、Parseval と tail identity は解析・幾何バッチ。候補 API は `MeasureTheory.Measure`、`MeasureTheory.Lp`、`InnerProductSpace`、`ContinuousMap`、`ContDiff`、`HasFDerivAt`、有限次元固有値・対称線形写像 API。球面調和関数の完全正規直交基底やスペクトル定理がそのまま使えるとは見なさず、調和多項式の制限から構成する可能性を前提にする。
4. **§10.4、§11 の連続系エネルギーと feedback**
   - Navier–Stokes のエネルギー等式、直交射影と Laplacian の可換性、境界項消失、trace-class 密度作用素の unitary conjugation、無限次元 kernel–connection ODE は解析バッチ。Sobolev 空間・弱微分・Bochner 積分・半群・trace-class ノルムといった基盤が必要。有限次元 `Matrix` の結果だけで代用しない。
5. **§14 の連続ステレオ・連続干渉**
   - 有限多視点の正規方程式と誤差評価はコード化が進んでいる。連続カメラ配置・測度付き視点集合・積分情報作用素・確率的可視性・連続干渉核は、測度論・積分作用素の解析として形式化可能。ただしカメラ較正、対応関係、ノイズ分布、独立性は別途仮定する。

### (c) 仮定の明確化が先、または現状では大きな困難がある範囲

1. **CRP から物理モデルを一意に選ぶ主張**
   - 接続、曲率、Hamiltonian、kernel、観測族、promotion map、再挿入則、境界条件を CRP 単独から選ぶ定理は原論文自身も主張していない。具体的なモデルと選択原理を定義しない限り形式化対象にならない。
2. **Theorems 13.1 / 13.4、Proposition 20.2 の仮定**
   - 「自然性」がどの群のどの表現に関する equivariance か、対象が全ての alternating bilinear map か、固定された metric/orientation を保存する map か、追加 invariant tensor を許すかを固定する必要がある。特に 7 次元の cross product は G₂ 型の追加構造を持つため、「SO(n)-自然性」「primitive-free」「追加テンソル禁止」を曖昧にしたまま排除定理を一般化してはならない。
3. **Theorem 8.6 / §10 / §11 の無限次元作用素**
   - 非有界 Hamiltonian、作用素定義域の不変性、強連続性、trace-class 性、時間依存性などが不足したままでは、微分方程式・ユニタリ発展・global well-posedness は成立しない。まず各定理の最小仮定を本文の式に沿って確定する。
4. **Theorem 16.7 の一般 C*-代数版**
   - 有限行列版は (a) として先に閉じられるが、一般 C*-代数での交換子ノルム・自己共役性・tensor product norm を扱う証明は作用素代数 API とノルム補題が必要。Mathlib 4.19.0 に必要な一連の一般 C*-代数定理が揃っていると仮定せず、有限行列版と一般版を分離する。
5. **§19 Fermat の最終定理**
   - 原論文の論理的境界比較は条件付き形式化済み。Fermat の最終定理そのものを CRP-CRD の形式化目標に含めるのは別個の大規模整数論プロジェクトであり、空間次元の結論にも使わない。
6. **§22 の物理的 feedback・nodal topology**
   - nodal line の存在・滑らかさ・時間発展、位相 winding の連続ホモトピー不変性、連続曲率フラックス、holonomy を測定可能な予測にする部分は、場の正則性・非退化条件・境界条件・観測手続きが明確でなければ定理にならない。実験プロトコル自体は証明ではなく、データ・誤差モデルを別途指定する。

## II. Omnidirectional Complementary Relational Dynamics 論文（DOI 10.5281/zenodo.23114723）

### (a) 有限・離散・代数で先に進められる範囲

1. **§6 多視点ステレオの残り**
   - `FiniteMultiviewRayReconstruction.lean` の有限視点モデルは、目的関数展開、正規方程式、幾何学的 transverse coverage、最小固有値による誤差評価、有限独立 score の共分散恒等式まで追加されている。原論文の式 (44)–(51) の仮定と結論を最終照合し、Gaussian score の共分散加法がどこまで独立性を表しているかを明記する。Gaussian 密度の積分論的導出は (b)。
2. **§8 有限群 transport / cocycle / curvature**
   - 有限群値 transport の path concatenation、reverse、triangle/quadrilateral holonomy、subdivision、functoriality は既存モジュールにある。有限 simplicial complex の境界二乗ゼロ・離散 curvature cancellation もある。未接続の有限複体のセル分割・貼り合わせ補題を追加する。
3. **§9 有限スペクトル・有限異方性**
   - `FiniteSpectralSectors`, `FiniteDirichlet`, `AnisotropicMemoryEstimate`, `FiniteComplexDirichlet` は有限モード、有限グラフ、条件付き memory bound を扱う。有限モード切断の tail identity と coupling block の誤差を一つの仮定付き有限行列定理へ接続できる。
4. **§10–§11 有限時間離散 feedback**
   - 有限 block-memory、非線形履歴、有限 stochastic evolution、Lyapunov/resolvent/implicit Euler、有限 kernel–connection feedback の各結果は個別に存在する。離散時間の合成系で positivity・trace・energy・入力安定性を同時に保つ不変量パッケージを作ることは (a)。ただし連続時間定理の代替とはしない。
5. **§12 local-to-global**
   - `TypedGlobalUpdate` 等で型付き写像の合成はコード化済み。有限データについて kernel の Hermitian 性・positive semidefinite 性・cocycle consistency・promotion の型整合性を一つの有限 admissibility record に束ね、Proposition 12.2 の反例と十分条件を接続することは (a)。

### (b) Mathlib の解析・幾何 API で進められる範囲

1. **§3.2–3.5 SU(2) double cover と spinor bundle**
   - `TwoTurnReturn.lean` は半角位相・有限 spinor action・参照位相に対する符号読出しを扱う。残りは (SU(2)\to SO(3)) の群準同型・核 ({\pm1\})・被覆写像、principal (SO(3))-bundle の associated complex spinor bundle、loop lift の幾何である。行列群・Lie 群・連続写像・path/homotopy API を使う。一般 frame bundle の spin lift は第二 Stiefel–Whitney 類等の障害条件を含むため、単に「任意の SO(3) bundle に spinor bundle がある」とは置かない。
2. **§4–§5 連続正値 kernel と観測**
   - 有限 Gram positivity は実装済み。連続 Hermitian positive kernel の積分作用素、trace-class kernel、有限 sampling から連続二重積分への弱収束は、`MeasureTheory` の積分・弱収束・compactness と `Lp`／Hilbert 空間 API を使う。一般 trace-class operator の完全な理論は別途必要。
3. **§7–§8 連続 path interference・gauge transport**
   - 接続一形式の線積分、path ごとの parallel transport、holonomy の gauge invariance / conjugacy、curvature と path deformation の関係を滑らかな多様体上で定式化する。候補は `ContDiff`、微分形式・pullback、path integral、`Complex.exp`、群作用・連続写像。monopole charge や bundle の非自明性は整数分類・位相条件を伴う。
4. **§9 球面調和と連続 angular tail**
   - (S^2) の球面 Laplacian のスペクトル、球面調和関数の完全性、rotation-invariant kernel の対角化、Parseval による discarded-tail identity は解析・幾何の主要バッチ。有限モードの固有値計算からは自動的に連続完全性は出ない。
5. **§10–§11 連続 memory / feedback**
   - Theorem 10.1–10.3 の Banach-valued variation of constants、Bochner 積分、Fubini、Banach contraction、causal Volterra functional、Theorem 11.1 の trace-class density と有限次元接続変数の連成 ODE は (b)。仮定として強可測性・強連続性・一様有界性・Lipschitz 条件・初期 trace-class positivity を明示する。

### (c) 仮定の明確化が先、または現状の基盤では重い範囲

1. **§3 spinor lift の存在条件**
   - 一般の (SO(3)) frame bundle に対する global (SU(2)) lift は自動ではない。基底多様体、principal bundle、spin structure の存在、loop の homotopy class、物理的 frame rotation と内部 phase の区別を仮定として明記する。
2. **§4–§5 continuum kernel の状態クラス**
   - pure (L^2) field、positive trace-class kernel、一般 positive-definite function のどれを基本状態とするかで命題が変わる。核の連続性・Hermitian 性・trace class・積分可能性・measure の有限性を決める必要がある。
3. **§6 visibility probability の統計モデル**
   - (pi_q) を重みとする式は特定の information-weighted quadratic model として形式化済み。任意の binary occlusion mixture の exact marginalization と同一ではない。Bernoulli visibility、noise likelihood、view independence、correspondence uncertainty を指定しない限り、一般の確率的推定量としては結論できない。
4. **§10.4 Navier–Stokes 比較**
   - incompressibility、領域、境界条件、projection と Laplacian の可換性、非線形項の regularity が必要。単なる finite energy ledger は連続 PDE のエネルギー等式を証明しない。
5. **§11 global well-posedness**
   - trace-class Banach 空間での commutator vector field の定義域、Hamiltonian の boundedness / self-adjointness、接続方程式の coercivity、positivity・trace preservation を保つ解の構成を明示する。物理的な (H(a), C_k, K, \kappa, \lambda) の選択はモデル仮定である。
6. **§14 operational tests**
   - stereoscopic network、coherence network、holonomy、feedback、two-turn、factorial phase contrast は検証プロトコルであり、現状では数学的定理として追加する対象ではない。観測量、ノイズ、帰無仮説、識別可能性、誤差幅を決めた後に統計モデル部分を形式化する。

## III. §16 非交差ペアリングと多重度の結論

現在の状態を三段階に分ける。

- **完了したコード上の段階：** 二量子ビット singlet の SU(2) 不変性、任意 (2k) の成分表示作用、標準隣接ペアリング状態、全ビット列和のペア分解、局所縮約、標準ペアリング状態の一般 (k) 不変性。
- **既存の条件付き段階：** `FiniteQubitSingletMultiplicity.lean` が
  \(\binom{2k}{k}-\binom{2k}{k+1}\)
  を、既に与えられた完全可約性・重み多重度データから導く。具体表現からデータを導いていない。
- **未実装の具体的段階：** 非交差完全ペアリング全体のベクトル族の構成、各ベクトルの不変性、線形独立性、全不変部分空間を張ること、および具体表現の多重度公式への接続。

推奨証明順序は、(1) 任意のペアリング置換に対する作用の可換性、(2) 非交差ペアリングの Catalan 個の添字型、(3) Dyck word 先頭項による独立性、(4) bit-string 上の (E,F,H) と ([E,F]=H)、随伴関係、(5) 重み 2 から重み 0 への階数・全射性、(6) 不変空間の次元差、(7) Catalan 数との一致による基底性、(8) 既存 `FiniteQubitSingletMultiplicity` の仮定を具体定理で置き換える、である。群不変性と Lie 代数不変性の同値は、SU(2) の連結性または指数写像による生成を明示して別補題にする。

この証明は有限次元の明示行列・組合せ論・線形代数を中心とするため、主分類は **(a)**。ただし SU(2) 群不変性と Lie 代数不変性の同値、最高ウェイト理論を抽象化する部分は **(b)** の Lie 群・表現 API を使う選択肢がある。Mathlib の一般 SU(2) 表現論パッケージが必要な証明を全て提供すると仮定せず、最初は bit-string 上の具体 (E,F,H) を定義して証明する方針を推奨する。

## IV. 推奨する次のバッチ

**第1推奨：§16 非交差ペアリング singlet の独立性・基底性・具体多重度接続。** 今回到達した一般 (k) 不変性を直接利用でき、有限代数・組合せ論で閉じる見通しが最も明確である。まず (k) を一般のまま扱い、Dyck word と先頭項の辞書式順序を固定する。次に (E,F,H) の交換関係と随伴関係から不変空間の次元を計算し、Catalan 個の独立ベクトルがその次元に一致することを示す。最後に既存の条件付き多重度構造体とは別に、具体 bit-string 表現からの多重度定理を追加する。既存構造体・主張は変更しない。

**第2候補：§8 有限密度状態上の一般 affine readout 表現。** 密度行列のスペクトル凸分解と rank-one readout は揃っているため、凸集合上の affine 性から Hermitian 行列との trace pairing を導く有限線形代数バッチとして進められる。

**第3候補：§13.1 / §13.4 の有限次元 equivariant classification の統合。** 既存の座標安定化群・bivector・外積普遍性の証明を同じ群作用の枠組みに整理し、Theorem 13.4 の仮定（SO(n) 自然性、primitive tensor の禁止）を厳密に固定する。

## V. 検証・範囲に関する注意

この棚卸しは原論文の定理・定義・仮定と、main のコード・既存 `SOURCE_AUDIT.md` を照合した**コード範囲の監査**であり、新しい定理の Lean ビルド検証ではない。Lean 4.19.0 / Mathlib 4.19.0 のローカル全体ビルドが必要である。特に `a6bbe5e` の一般 (k) singlet 不変性を含む `ed97643` 後の全追加は未検証。既存モジュールの定義・主張は変更しない。ユーザー管理の `error/` は変更しない。


## 2026-12-16 correction and §16 implementation status

The earlier §8 inventory wording understated the finite affine-readout work.
The finite-dimensional Theorem 8.17 representation chain is implemented
across FiniteDensityAffineShiftExistence, FiniteDensityCommonShift,
FiniteDensityShiftWitnessIndependence, FiniteDensityAffineRealExtension,
FiniteHermitianRealLinearReadout, FiniteHermitianReadoutComplexification,
FiniteHermitianReadoutDensityAgreement, FiniteDensityAffineReadoutEffect,
and FiniteDensityAffineReadoutPOVM. The older statements describing the
affine representation itself as still outstanding are historical and should
not be read as the current implementation status. This is a code-scope
correction only; post-ed97643 build verification remains outstanding.

The mixed-density spectrum-broadcast implementation is also further along
than the earlier summary implied. FinitePointerSpectrumBroadcast encodes
arbitrary finite mixed density matrices per branch and fragment, orthogonal
support projectors, local readout and nondisturbance, and the global
pointer/fragment matrix package. FinitePureBranchingBroadcast additionally
constructs a finite mixed spectrum-broadcast density state from a finite
classical mixture of pure branching data. The remaining distinction is that the most general global matrix package
still requires positivity explicitly (trace-one is now derived), and the
general mixed branching-unitary derivation of Proposition 8.29 is not thereby
established. The unused requirement that the orthogonal support projectors
sum to identity has since been removed; Definition 8.27 requires orthogonal
supports, not exhaustive supports. These finite mixed-state constructions
remain unverified pending the next user-run build.

For §16, FiniteQubitLadderOperators.lean begins the explicit bit-string
weight-space route: it defines the zero/one counts, the E/F/H actions, the
weight-layer index type, and its coordinate delta vectors. At this stage it
does not yet prove the three commutator identities, the E/F/H annihilation
of the standard pairing singlet, or the binomial dimension formula. Those
are separate next proof obligations. This addition is unverified pending a
local Lean 4.19.0 / Mathlib 4.19.0 build.


## 2026-12-16 — §16 中央重み層の無限小不変部分空間への接続（未検証）

### 追加した具体計算

CRPCRD/FiniteQubitLadderOperators.lean に以下を追加した。

- finiteQubitLadderE_zero_implies_F_zero_on_middle_weight：
  重み層 k の v について E v = 0 なら F v = 0。既存のノルム恒等式と
  finiteQubitLadderH_weight_subspace から中央重みで H v = 0 となることを使い、
  Fv の二乗ノルムがゼロであることを座標ごとの実部・虚部に分解して示す。
- finiteQubitMiddleWeightInfinitesimalInvariantSubspace：
  重み層 k の内部で E v = F v = H v = 0 を満たす部分空間を定義した。
- finiteQubitMiddleWeightEKernel_eq_infinitesimalInvariant：
  上記部分空間と E の核が一致することを証明した。
- finiteQubitMiddleWeightInfinitesimalInvariant_finrank：
  その次元が C(2k,k) - C(2k,k+1) であることを、既存の核次元定理に接続した。

### 既存の条件付き多重度公式との関係

FiniteQubitSingletMultiplicity.lean の finiteEvenQubit_singlet_multiplicity は、
FiniteEvenQubitSU2WeightData に符号化された完全可約性・重み多重度を仮定する
条件付き公式であり、今回その既存構造体や定理文は変更していない。

今回の具体計算で置き換えられるのは、重み多重度に関する仮定である。
bit-string の重み層の次元が C(2k,k)、隣接する重み層の次元が
C(2k,k+1) であることは既存の座標基底・二項係数次元定理で具体的に計算され、
中央層の E-kernel（同値に E,F,H の共通核）の次元差も今回接続した。
ただし、完全可約性・既約分解を今回の具体計算だけから導いたわけではない。
したがって既存の条件付き character-counting 公式の完全可約性仮定は残る。

原論文 Proposition 16.5 の直接の範囲は二量子ビットである。
任意の 2k qubit への一般化は Proposition 16.5 自体の主張ではなく、
追加の表現論的拡張として扱う。具体的な有限 bit-string 上の E・F・H の計算と、
任意 k の SU(2) 表現の完全可約性・既約分解を示す表現論的議論は別の課題である。

### 検証状態

この追加はコード上の証明・文書接続であり、Lean 4.19.0 / Mathlib 4.19.0 の
型検査・ビルドは未実行。未検証として扱う。既存モジュールの定義・主張は変更せず、
error/ 配下も変更していない。


## 2026-12-16 — 一般完全ペアリングとsingletベクトル（定義追加・未検証）

CRPCRD/FiniteQubitLadderOperators.lean に以下を追加した。

- FiniteQubitPerfectPairing：有限サイトを (ペア番号, ペア内位置) に分解する同値として
  ラベル付き完全ペアリングを定義した。ペア内位置の交換から誘導される
  finiteQubitPerfectPairingPartner は対合であり、固定点を持たない。
- finiteQubitPerfectPairingNoncrossing：i < j < p(i) < p(j) となる交差が存在しない条件。
- finiteQubitPerfectPairingSinglet：各ペアの二ビットが異なるときだけ局所因子を非ゼロとし、
  第一端点が 0 のとき +1、1 のとき -1 とする局所符号の積。
- finiteQubitStandardPerfectPairing と finiteQubitPerfectPairingSinglet_standard：
  既存の隣接標準ペアリングを一般構造に埋め込み、そのsingletが既存の
  finiteQubitStandardPairingSinglet と一致することを述べた。

### 非交差singletの基底構成に向けた証明見通し

非交差完全ペアリングはDyck語（Catalan個）と対応する。各ペアの左端を 0、
右端を 1 とした支持ビット列を対応するDyck語として用いる。
線形独立性は、各singletの支持条件と標準Dyck語に対する係数行列を、
弧の入れ子・包含に沿った順序で三角化し、対角係数が非零（各ペア因子 ±1 の積）
であることを示す方針である。ただし、この三角化と線形独立性はまだ証明していない。

既存の不変部分空間次元 C(2k,k)-C(2k,k+1) はCatalan数
C_k=(1/(k+1))C(2k,k) と一致する。したがってCatalan個の非交差singletの
線形独立性を確立できれば、次元一致により基底性が従う。
Catalan数の一致、線形独立性、および基底定理は次段階であり、今回の追加には含まれない。

### 検証状態

Lean 4.19.0 / Mathlib 4.19.0 の型検査・ビルドは未実行。追加コードは未検証である。
既存宣言の定義・主張は変更せず、error/ 配下にも変更を加えていない。


## 2026-12-16 — 一般完全ペアリング singlet の E・F・H 消滅（未検証）

`CRPCRD/FiniteQubitLadderOperators.lean` にサイト置換による一般化を追加した。
任意の `FiniteQubitPerfectPairing` が誘導するサイト同値を定義し、
一般 singlet が標準隣接ペアリング singlet の置換像であることを示す補題を追加した。
サイト置換と E・H の可換性、および置換後の zero/one count 保存を用いて、
一般 singlet の中央重み支持と E 消滅・H 消滅を接続した。
F 消滅は既存の `finiteQubitLadderE_zero_implies_F_zero_on_middle_weight` を使い、
中央重み層での E 消滅から導いた。

証明は標準ペアリングでの条件付き符号反転・ペアごとの相殺を、
任意ペアリングの誘導置換へ移す構成である。追加コードは Lean 4.19.0 /
Mathlib 4.19.0 で未ビルドのため、**未検証**。既存定義・定理文は変更せず、
`error/` 配下にも変更を加えていない。


## 2026-12-16 — 非交差ペアリングの先頭ビット列・Dyck条件（未検証）

`CRPCRD/FiniteQubitLadderOperators.lean` に、各サイトが相手より左なら0、右なら1となる
`finiteQubitPerfectPairingDyckWord` を追加した。ペアの二端点のビットが異なること、
一般singletの当該成分が非零であること、左端集合が異なる場合に語も異なることを追加した。

さらに、総0数と総1数の一致、および全接頭辞で0数が1数以上となる条件を
`finiteQubitDyckWord` として定義し、相手写像による全単射・接頭辞内単射で証明する定理を追加した。
この接頭辞不等式は実際には非交差性を要しない。左端集合の一致だけから非交差ペアリングを
復元する強い単射性は今回証明せず、依頼で許容された左端集合の異なる場合の識別性までとした。

Lean 4.19.0 / Mathlib 4.19.0 のビルドは未実行であり、追加コードは未検証である。
既存の定義・主張を変更せず、`error/` 配下にも変更を加えていない。


## 2026-12-16 — Dyck-prefix dominance and triangular support (unverified)

Added a prefix-count profile for each pairing's left-endpoint Dyck word and
the dominance relation P ≤ Q meaning that every prefix of P has at least
as many left endpoints as the corresponding prefix of Q. Reflexivity and
transitivity are formalized. Mutual dominance yields equality of prefix
profiles, giving antisymmetry on profiles; it does not claim that profiles
identify arbitrary labelled/oriented pairing structures.

The core support theorem states that a nonzero P-singlet coefficient at
Q's Dyck word forces every P-pair to split the Q-word's zero and one
positions. The prefix injection sends each Q-left endpoint to the earlier
endpoint of its P-pair. This proves P ≤ Q and gives the triangular
zero-pattern needed for a linear-independence argument. Noncrossing
hypotheses are not needed for this implication; they are needed for
indexing the Catalan family by noncrossing pairings.

Lean 4.19.0 / Mathlib 4.19.0 build not run for this change; the additions
are **unverified**. Existing declarations and theorem statements were not
changed, and no files under error/ were modified.


## 2026-12-16 — Noncrossing interval closure (unverified)

Added
`finiteQubitPerfectPairingNoncrossing_partner_inside_interval`.
For a noncrossing pairing P with partner(i)=j and i<x<j, the lemma proves
i<partner(x)<j. If partner(x)<i, the pairs (partner(x),x) and (i,j)
cross; if j<partner(x), the pairs (i,j) and (x,partner(x)) cross.

Consequently the open interior of a paired interval is closed under the
partner involution and consists of complete pairs. This is the structural
step needed to show equal left/right endpoint counts inside the interval.
The first-return minimality characterization and injectivity from equal
Dyck words are not yet included; this commit deliberately records the
proved prerequisite rather than claiming the requested uniqueness result.

Build not run; this addition is **unverified**. Existing declarations and
theorem statements were not modified, and no files under error/ were changed.


## 2026-12-16 — 左右端の閉区間内個数の一致（未検証）

非交差ペアリング P が i と j（i < j）を結ぶ場合について、
相手写像が閉区間 [i,j] を保つ補題を追加した。端点は交換され、
内部点は先行する非交差区間閉性補題により内部にとどまる。
この区間制限上で、相手写像がDyck語の0位置と1位置を交換する全単射を構成し、
区間内の左端数と右端数が等しいことを定理化した。

i ≤ t < j での厳密不等式・最初の釣り合い点の最小性は未実装。
Lean 4.19.0 / Mathlib 4.19.0 のビルドは実行しておらず、追加は**未検証**。
既存宣言の定義・主張は変更せず、error/ 配下も変更していない。


## 2026-12-16 — 最初の釣り合い点の最小性（未検証）

finiteQubitPerfectPairingNoncrossing_interval_strict_prefix_balance を追加した。P が i と j（i < j）を結ぶとき、i ≤ t < j の区間 [i,t] の右端から相手への写像は、非交差性による [i,j] の区間閉性と右端の定義から [i,t] 内の左端へ写る。対合性から写像は単射であり、i は左端だが像には含まれない。このため区間内の左端数が右端数より厳密に多いことを有限濃度の比較で示す構成とした。

Lean 4.19.0 / Mathlib 4.19.0 のビルドは実行しておらず、追加は**未検証**。既存定義・主張は変更せず、error/ 配下も変更していない。


## 2026-12-16 — Dyck語から非交差ペアリングの相手写像を復元（未検証）

finiteQubitPerfectPairingNoncrossing_partner_eq_of_DyckWord_eq を追加した。
同一Dyck語を持つ非交差ペアリング P,Q について、左端 i の相手を最初の区間釣り合い点
として特徴づける。59f8a3d の区間左右端数の一致と 7aa7407 の厳密な先行不均衡を
両方のペアリングに適用し、Dyck語一致による区間端数の一致から相手の一致を導く。
右端については相手写像の対合性で導き、全サイトの相手写像が一致する。

表現上の注意：FiniteQubitPerfectPairing はペア番号とペア内の向きを含むラベル付き構造体であり、
Dyck語が一意に決めるのはラベルなしのペア集合（相手写像）である。したがって新定理は
構造体の文字どおりの等式ではなく、相手写像の一致を主張する。

Lean 4.19.0 / Mathlib 4.19.0 のビルドは実行していないため、追加は未検証。
既存の定義・定理文は変更せず、error/ 配下も変更していない。

## 2026-12-16 — §16 Catalan dimension bridge and conditional family criterion (UNVERIFIED)

`CRPCRD/FiniteQubitLadderOperators.lean` now connects the two already
formalized counts in a single theorem:
`finiteQubitDyckWordType_card_eq_middleInvariant_finrank` states, for
`k > 0`, that the number of Dyck words of semilength `k` equals the
finrank of `finiteQubitMiddleWeightInfinitesimalInvariantSubspace k`.
The proof rewrites the Catalan count using
`finiteQubitDyckWordType_card_eq_choose_sub` and the concrete
invariant-subspace dimension using
`finiteQubitMiddleWeightInfinitesimalInvariant_finrank`.

A second theorem,
`finiteQubitPerfectPairingSinglet_catalan_family_dimension`, packages
the existing triangular-profile linear-independence result with the
dimension equality. For a finite set `S` of labelled perfect pairings,
it assumes noncrossing, injectivity of the Dyck-prefix-profile map, and
`S.card = catalan k`; it concludes linear independence and equality of
`S.card` with the invariant-subspace dimension.

This remains a **conditional** criterion, not the requested unconditional
basis theorem. The recursive Dyck pairing plan already has a noncrossing
pair-list theorem and a left-endpoint-list = U-position-list theorem;
`c58d768` also added the endpoint-list equivalence and a conversion into
`FiniteQubitPerfectPairing`. However, the conversion has not yet been
proved to preserve the plan's left endpoints / Dyck word, nor has the
resulting concrete family been shown to have injective prefix profiles
and Catalan cardinality. Therefore the conditional hypotheses are not
yet discharged. The family is not yet proved to span the invariant
subspace, and no basis claim is made.

No Lean build was run for this batch. Both additions and the surrounding
recent §16 additions remain **UNVERIFIED** pending the user's
Lean 4.19.0 / Mathlib 4.19.0 build. No existing declarations were
changed and `error/` was not modified.


## 2026-12-17 — source-level cross-check of the current finite modules

The following distinctions are authoritative for the current code state.
The source papers were read directly from the Library PDFs, not inferred
from Mathlib or from generic textbook formulations.

### Omnidirectional paper, Section 6, Definitions 6.1 and 6.3, Proposition 6.2 and Theorem 6.4 (PDF pp. 12–13)

`FiniteMultiviewRayReconstruction.lean` represents the finite calibrated
ray objective (44), the information pair (45), the visibility-weighted
objective (47), the information pair (48), the normal-equation residual
(51), and the finite error estimate (50). The assumptions on unit rays,
nonnegative weights, posterior visibility values, transverse corrections,
and transverse-positive self-adjoint precision extensions are explicit.
The uniqueness result is conditional on positive definiteness, as the
paper requires. Two positively weighted/visible nonparallel rays are
proved sufficient for positive definiteness; this is not asserted to be
necessary and does not replace the paper's H ≻ 0 condition.

The spectral correction is substantive: Mathlib 4.19.0 explicitly leaves
the ordering of `eigenvectorBasis` / `eigenvalues` unspecified. The old
definition selected index 2 and therefore did not define λ_min. The
definition now takes the minimum over all three eigenvalues. The Rayleigh
bound, coercivity theorem, positivity theorem, and norm form of (50) use
that minimum. No sorted-basis assumption is introduced.

The independent-Gaussian covariance statement remains an algebraic
information-model interface: additivity of score-covariance contributions
is an explicit premise. It is not a derivation of a Gaussian likelihood,
statistical independence, or an arbitrary binary-occlusion mixture.
This respects Remark 6.5, which explicitly warns that posterior
visibility weights are not generally exact marginalization of a binary
occlusion mixture. No continuous camera field or continuum angular
coverage is claimed.

### First paper, Section 8.4, Theorem 8.17, Corollary 8.18, Theorem 8.19, Proposition 8.20 (PDF pp. 17–18)

`FiniteGeneralQuantumMeasurement.lean` is the finite matrix-effect / pure
input construction. The finite density-domain affine representation is
now supplied by the later affine-extension and Hermitian-complexification
modules; the older claim that it remains open is superseded. This is not
an infinite-dimensional representation theorem.

The finite outcome normalization and square-root Kraus completeness
identities are represented. The outcome-labelled amplitude map preserves
the total squared norm and each pointer-sector squared norm gives the
corresponding POVM readout. The later `FiniteGeneralNaimarkIsometry.lean`
module adds the bundled isometry, fixed-sector embedding, finite unitary
extension, and effect compression. The pure-state conditional update in
this original module is for the square-root Kraus choice; the general
finite Kraus family and mixed-state instrument are handled by the
companion instrument modules.
No infinite-dimensional or trace-class claim is made.

### First paper, Section 12, Propositions 12.2–12.4 (PDF pp. 31–32)

`FiniteGraphSchrodingerPropagation.lean` defines the finite undirected
weighted-graph Hamiltonian from (133), with symmetric nonnegative
edge weights, real on-site potential, and the graph-Laplacian diagonal.
The Hermitian identity, current (134), antisymmetry, and finite-region
balance (135)–(136) are represented. Proposition 12.2 is encoded as an
algebraic instantaneous density-derivative identity for finite Hermitian
generators, with a separate specialization to the declared weighted
graph generator. It is not a solution-existence or ODE-regularity theorem.

The Proposition 12.4 matrix-power vanishing and exponential-tail
estimate (137)–(139) are finite-matrix statements. The distance structure
used by the algebraic core only requires a natural-valued function with
zero diagonal and the triangle inequality; it does not itself enforce
symmetry or separation. To read it as the paper's undirected graph
distance, instantiate it with the usual graph metric and the one-edge
support condition. The norm convention is explicitly the L-infinity
induced matrix norm (maximum absolute row sum), because the paper does
not specify an operator-space norm. The matrix-power estimate is proved
by this norm's submultiplicativity and induction. Proposition 12.5's
regular-lattice continuum limit is not included. The estimate does not
imply finite propagation speed or a relativistic causal cone; the paper
itself states that continuous-time Schrödinger evolution generally has
a tail at arbitrary graph distance.

### First paper, Section 16, Proposition 16.5 and its infinitesimal proof (PDF pp. 38–39)

`FiniteQubitSU2Action.lean` proves that the unnormalized two-qubit
vector |01⟩−|10⟩ is fixed by every U⊗U with U∈SU(2). This matches the
invariance part of Proposition 16.5 up to normalization. It does not
prove the proposition's uniqueness-up-to-phase statement for all
normalized invariant vectors.

`FiniteQubitTensorSU2Action.lean` extends the matrix action to any
finite number of qubits and proves invariance of one specific product
of adjacent two-qubit singlets on 2k sites. This is a finite tensor
extension of Proposition 16.5, not a separate theorem stated in the
paper. It does not classify the full invariant subspace or prove that
these pairing vectors span it.

`FiniteQubitLadderOperators.lean` defines the finite bit-string
operators E, F, H and proves the sl₂ commutators, the common
infinitesimal kernel dimension C(2k,k)−C(2k,k+1), and annihilation of
paired-singlet vectors. The paper uses infinitesimal generators only
inside the two-qubit proof of Proposition 16.5. The arbitrary-2k
dimension and pairing/Dyck-word work is a separate finite
representation-theoretic extension. The current code does not prove
that this E/F/H common kernel equals the fixed-vector subspace of the
group action in `FiniteQubitTensorSU2Action.lean`; the integration
from Lie-algebra invariance to group invariance is not formalized. The
conditional Catalan-family theorem still assumes noncrossing,
profile-injectivity, and the required cardinality; no unconditional
Catalan basis or spanning theorem is claimed.

`FiniteQubitSingletMultiplicity.lean` is also conditional: its
`FiniteEvenQubitSU2WeightData` structure takes the complete-reducibility
decomposition and the weight-zero/weight-one multiplicity identities as
fields. The binomial-difference theorem is a valid character-counting
consequence of those fields, not a proof that the concrete bit-string
action has that decomposition. The odd-power obstruction assumes the
central-action equation `(-1)^n v = v`; it does not derive that equation
from the concrete tensor action in this file. Its header already records
these limits, and the arbitrary-even-qubit multiplicity is an extension
beyond the two-qubit scope of Proposition 16.5.

The paper explicitly says in Remarks 16.2 and 16.8 that tensor-product
composition, the singlet model, and local observables are premises of
the quantum model, not consequences of the CRP alone. The Lean files
are finite formalizations inside those declared structures and do not
upgrade that physical premise into a derivation from CRP.

All code changes described above are **UNVERIFIED** pending the user's
Lean 4.19.0 / Mathlib 4.19.0 build. No files under `error/` were
modified. This audit distinguishes source propositions from finite
extensions and does not claim continuum or general-Hilbert-space
results where only finite-coordinate results are present.


---

## Current build status (2026-12-25)

The user reports that the full local build completed successfully on
the current `main` state, whose head at the time of the report was
`4eb5bc947ee3212b454c347466612c148272a966` (Lean 4.19.0 / Mathlib
4.19.0). The final line of `error/error.md` is
`Build completed successfully.` This is a user-reported verification;
the assistant did not run the build or GitHub Actions. Older dated
entries below are historical snapshots and are superseded where they
conflict with this current status.

### Current Section 8.4 formalization status

- **Theorem 8.17 (finite-dimensional, including dimension zero):** `FiniteDensityDomainAffineReadout` supplies only a real-valued function on finite density states, the binary affine law (53), and the probability bounds. The chain through `FiniteHermitianRealLinearReadout`, `FiniteHermitianReadoutComplexification`, `FiniteHermitianReadoutDensityAgreement`, and `FiniteDensityAffineReadoutEffect` constructs the real-linear Hermitian extension and complex-linear extension, proves star compatibility and pure-vector bounds, and reconstructs an effect (E) with (0\le E\le I), the trace representation on every density state, and uniqueness. This closes the finite-dimensional affine-density-to-effect route; it is not an infinite-dimensional or continuity theorem.
- **Corollary 8.18:** `FiniteDensityAffineReadoutPOVM.lean` derives the finite POVM effect family from a finite family of density-domain affine readouts normalized on every density state. The effects sum to the identity. This is the finite-outcome, finite-matrix version.
- **Theorem 8.19:** `FiniteGeneralNaimarkIsometry.lean` bundles the square-root Kraus amplitude as a complex-linear isometry, constructs a fixed input-sector embedding and its restricted local isometry, extends it to a unitary equivalence on the finite enlarged coordinate space, and proves agreement on the embedded input and the per-outcome effect compression (K_k^\dagger K_k=E_k). The outcome-sector probability identity is also present. The implementation is a finite coordinate/direct-sum realization; it does not claim an infinite-dimensional dilation.
- **Proposition 8.20:** `FiniteGeneralKrausInstrument.lean` treats arbitrary finite outcome and Kraus indices. It proves the effects sum to identity, selective and nonselective positivity, trace/probability identification, conditional density normalization for positive probability, trace preservation of the nonselective operation, and trace-nonincreasing outcome maps. Positivity is checked after every finite-dimensional ancilla amplification. `FiniteGeneralNaimarkIsometry.lean` also constructs the corresponding outcome × Kraus × system isometry, fixed-sector embedding, finite unitary extension, coordinate agreement, and the summed branch-effect/readout compression. The finite-dimensional algebraic content is represented; no infinite-dimensional trace-class claim is made.

**Dimension-zero completion:** the public affine-effect theorem and density-domain POVM constructor now cover every finite dimension. An actual density state proves positive dimension through `FiniteGeneralDensityState.card_pos`; if the index type is empty, the density-state domain is empty and the zero-dimensional matrix algebra is a singleton. The public conclusions are handled in that branch without a positive-dimension assumption. The explicit `hn` remains only on internal affine-extension helpers that use the maximally mixed reference state; it is not an independent hypothesis of Theorem 8.17 or Corollary 8.18.

### Next selected finite formalization unit

The global mixed spectrum-broadcast state in
`FinitePointerSpectrumBroadcast.lean` now derives both trace-one and
positive semidefiniteness from the local mixed density matrices and
normalized nonnegative branch weights. The caller supplies neither
global conclusion as a field. The positive-semidefinite proof uses
pointer-block congruence lifts, finite sums, a Gram-factor proof of the
finite Schur product theorem, and a diagonal weight matrix. This remains
a finite matrix result corresponding to the finite scope of Definition
8.27 / Theorem 8.28; it is not the unrestricted infinite-dimensional
claim or Proposition 8.29's pure-branching derivation.

The older Section 8 batch notes below are retained as development
history; this section is the authoritative current status.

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

The latest user-reported build identified six errors in the global
positivity proof. The repair addresses each actual goal: the missing
fragment argument to branch lifts; the reversed dummy-index order in
the Gram double sum; the empty finite product; the insertion step for
the fragment product (with a non-shadowing binder); the pointwise
complex nonnegativity of branch weights; and the global entrywise
identity for the diagonal pointer blocks. The six corresponding error
lines in `error/error.md` are marked `[x]`. The current code has not
been built and remains **unverified**. No other `error/` files were
changed.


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


### One-error fragment-lift follow-up (2026-12-25)

The remaining diagnostic was caused by a mismatch between a matrix-valued
sum followed by entry evaluation and a scalar-valued sum of entries. The
entry lemma now explicitly rewrites the former with `Matrix.sum_apply`
(Mathlib 4.19.0, `Mathlib/Data/Matrix/Basic.lean`) before applying
`Fintype.sum_eq_single`. This keeps the matrix-level definition and all
statement-level assumptions unchanged. The single current error line is
marked `[x]`; no other file under `error/` was modified. Build status:
**unverified** pending the user's local build.


### Two-error branch-lift follow-up (2026-12-25)

The current build reported an unsolved selected-branch entry and a
`simp made no progress` diagnostic for a nonselected branch. Both arose
because simplification was asked to discover the conditional matrix-entry
formula inside the congruence-defined branch lift. The proof now invokes
`finiteSpectrumBroadcastBranchLift_apply` explicitly in both cases, then
uses `hab` for the selected pointer block and `hka` for the zero block.
This is a proof-only change; the global state definition, hypotheses, and
theorem statements are unchanged. Exactly two error lines are checked.
No other `error/` file is changed. Build remains **unverified**.


### Pair-coordinate root-cause correction (2026-12-25)

The branch-entry simplification failure had a more specific cause than a
missing simplification rule. `finiteSpectrumBroadcastBranchLift_apply`
is formulated on explicit pair constructors, but the failed goal supplied
abstract variables `a` and `b`. The simplifier could not match the theorem
through the projections `a.1`, `a.2`, `b.1`, and `b.2`. The proof now
cases both pair variables into their coordinates before invoking the entry
lemma, then separates selected and nonselected pointer branches. No theorem
or definition statement is changed. No analogous uses of this entry lemma
exist elsewhere in the repository. The two current diagnostics are the
only checked lines; build remains **unverified**.


### Selected-branch equality-direction correction (2026-12-25)

The latest user-reported rebuild contains one residual goal in
`hfragmentEntry` after pair destructuring:
`¬kb = ka → 0 = (S.record r ka).matrix (xa r) (xb r)`.
This is the selected-branch conditional's false branch, not a failure
of the nonselected summand. The local hypothesis still had the
projected form `(ka, xa).1 = (kb, xb).1`; the simplifier did not use
that expression to discharge the branch condition `kb = ka`.
The proof now explicitly changes it to `hab : ka = kb), proves the
selected condition `ka = ka ∧ kb = ka` using `hab.symm`, and
separately proves for a nonselected summation label `k` that both
`ka ≠ k` and `kb ≠ k`. This makes both coordinates of the
branch-lift entry condition explicit rather than relying on simp to
infer the direction.

A related correct pattern was checked in
`FiniteFragmentwiseBroadcast.lean`: its retained-branch sum already
derives the opposite-coordinate exclusion `hkb` from the same-block
hypothesis and the selected-coordinate exclusion. The present proof
now follows that explicit derivation pattern. The simpler one-coordinate
sum in `FinitePureBranchingBroadcast.lean` has only one pointer
coordinate and does not have this two-coordinate obligation.
`FiniteControlledInteractionExponential.lean` has no matching
branch-lift sum pattern. The umbrella `CRPCRD.lean` imports the target
module, but the checked pure/fragmentwise/controlled modules do not
import or consume its branch-lift definitions; no downstream statement
or definition needs alteration. No preventive source edit was needed.

The mathematical statements and all data definitions are unchanged.
The repair adds no hypotheses and does not move any paper assumption
into a definition or helper lemma. The one current error line is marked
`[x]`; no other file under `error/` is changed. Build status remains
**unverified** pending the user's build.

Source check: *Complementary Relational Dynamics and Three-Dimensional
Closure*, §8.4.1, Definition 8.27, equations (76)–(77), PDF p.20;
Theorem 8.28, equation (78), PDF pp.20–21; Proposition 8.29,
equations (79)–(81), PDF p.21. Definition 8.27 requires pairwise
orthogonal supports, not completeness of the support projectors.
Theorem 8.28 is the operational source statement. The current Lean
file directly proves the local fragment trace-readout identity and
branchwise nondisturbance for each fragment; it does not yet formalize
commutation of measurement operators on distinct fragments or the
joint all-observer consensus claim in the theorem's full wording.
Proposition 8.29 has its own pure-branching and discarded-fragment
orthogonality assumptions and is not used as an assumption for the
arbitrary mixed-record construction. The Lean result
remains a finite-matrix construction, not the paper's unrestricted
continuous or general-Hilbert-space statement.

The related Library paper *Omnidirectional Complementary Relational
Dynamics*, §13 (PDF p.26), explicitly distinguishes its local-to-global
kernel/connection task from the preceding three-dimensional closure
paper. It does not add assumptions to, or alter, the spectrum-broadcast
claims in §8.4.1 of the primary paper. Muse was not directly consulted;
there is no direct Muse conversation channel available here.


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


### §16 Theorem 16.1 — finite-dimensional surjectivity from product-span (2026-12-25)

FiniteTensorCompositionUniversalProperty.lean now proves finiteTensorCompositionExtension_surjective_of_pure_span. For a complex-bilinear finite-coordinate composition, if the set of product outputs spans the codomain as a complex submodule, then the unique coordinate-linear extension is surjective. The proof uses the existing pure-tensor agreement theorem to place every product output in the range, then the span hypothesis to conclude that the range is top.

This is the finite-dimensional algebraic counterpart of the dense product-amplitude span premise in Theorem 16.1. In finite dimension, the relevant density statement is represented by equality of the algebraic span with the whole codomain. The theorem does not prove inner-product preservation and is not itself a unitary-extension theorem. The premise remains explicit; it is not derived from bilinearity or from CRP. No infinite-dimensional Hilbert completion is claimed. This code and documentation update is UNVERIFIED pending the user's next local Lean 4.19.0 / Mathlib 4.19.0 build.


### §16 Proposition 16.4 — same-site Pauli anticommutation (2026-12-25)

`FiniteQubitPauliCommutation.lean` now proves the three distinct-axis same-site identities
`X Y = - Y X`, `X Z = - Z X`, and `Y Z = - Z Y` as equalities of operators on arbitrary finite bit-string state spaces. The proofs are pointwise and preserve all spectator coordinates. Together with the already present involution identities X²=Y²=Z²=I and distinct-site commutation, these provide the local Pauli algebra needed for the Pauli product calculation in Proposition 16.4.

This is a finite-coordinate operator identity. It does not itself prove the full proposition's unique real-vector representation of every traceless Hermitian 2×2 matrix, nor the arbitrary-n singlet basis. It does not add assumptions to the paper's proposition or claim a continuum result. The new proofs and this documentation are **UNVERIFIED** pending the user's next Lean 4.19.0 / Mathlib 4.19.0 build. The previous user-reported build passed before this change.


### §16 Proposition 16.3 — finite-coordinate Pythagoras (2026-12-25)

`FiniteOrthogonalVectorPythagoras.lean` adds the squared-norm identity
for a finite family of pairwise orthogonal complex coordinate vectors.
This formalizes the finite-coordinate Pythagorean content of equation
(169), with pairwise vector orthogonality as an explicit theorem
hypothesis. `FiniteProjectorRangeOrthogonality.lean` now proves the
finite-coordinate equivalence in equation (168): for the existing
self-adjoint coordinate projectors, the product is zero exactly when
all vectors in their ranges are mutually orthogonal. The converse is
proved by testing against each coordinate basis vector, so no
nondegeneracy premise is hidden. These are finite-coordinate results;
the corresponding arbitrary-Hilbert-space statement is not claimed.

### §16 Proposition 16.4 — Pauli product identity (2026-12-25)

`SingletCorrelation.lean` adds the explicit one-qubit product formula
\(\sigma(a)\sigma(b)=(a\cdot b)I+i\sigma(a\times b)\)
for every pair of real coordinate directions and every complex
spinor. This uses the existing concrete Pauli action and the existing
coordinate dot/cross products. It strengthens the previous same-site
anticommutation results and supplies the algebraic product identity
used in the paper's proof of \((a\cdot\sigma)^2=|a|^2I\).

This still does not prove the full converse/classification clause of
Proposition 16.4: existence and uniqueness of a unit vector
representation for every traceless Hermitian 2×2 matrix. The finite
spinor identity is not described as that matrix-classification theorem.
Both additions are **UNVERIFIED** pending the user's next local Lean
4.19.0 / Mathlib 4.19.0 build. No build or GitHub Actions were run.


### Seven-error repair — finite Pythagoras and Pauli product (2026-12-25)

The user's rebuild reported exactly five compiler errors in `FiniteOrthogonalVectorPythagoras.lean` and two in `SingletCorrelation.lean`. The five finite-Pythagoras failures had distinct elaborated causes: (1) both coordinate inner-product/norm definitions depended on `Complex.instNormedAddCommGroup` but were declared computable; (2) the `map_sum` rewrite was attempted in the wrong direction for the goal `∑ star (star (x i) * y i) = star (∑ star (x i) * y i)`; (3) the expanded complex-coordinate summand was not in the polynomial normal form expected by `ring`; (4) the family induction attempted a definitional `change` without unfolding `finiteComplexCoordinateInner`, so the nested finite sums were not exposed. The repair marks the two definitions noncomputable, reverses the `map_sum` rewrite, uses `ring_nf` on the expanded summand, and unfolds the inner product before distributing the product over the finite sum and swapping summation order. The two Pauli-product goals are explicit first/second component polynomial identities after coordinate expansion; the log itself suggested `ring_nf`, so each component now uses that normalizer instead of `ring`.

The user's hypothesis was therefore partly correct: computability was the root cause of two errors, but not of the remaining five. The proof structure was changed to match the actual elaborated goals rather than changing theorem statements or adding hypotheses. No definitions' mathematical content or theorem statements were changed. The exact seven compiler-error lines are marked `[x]` in `error/error.md`; linter warnings and build-summary lines are not checked.

Dependency review: repository code search found no consumers of the new `finiteComplexCoordinateInner`, `finiteComplexCoordinateNormSq`, or `pauliDirectionAction_product_formula` declarations outside their defining file. Existing `pauliDirectionAction` is used by `TwoTurnReturn.lean`, but its definition and existing theorems were not modified. The same-file preceding Pauli square, involution, singlet marginal, and correlation proofs were inspected and left unchanged. The root `CRPCRD.lean` import is unchanged. No preventive edits were needed outside the two target source files and documentation/error log.

Paper check: *Complementary Relational Dynamics and Three-Dimensional Closure*, §16, Theorem 16.1 and Remark 16.2, PDF p.37; Proposition 16.3, equations (168)–(169), PDF p.38; Proposition 16.4, equation (170), PDF p.39; Proposition 16.5, equations (171)–(173), PDF p.39. The finite Pythagoras theorem assumes pairwise orthogonality of the coordinate vectors explicitly; it does not prove the projector-range equivalence (168). The Pauli product formula is an algebraic finite-spinor identity used by the paper's proof of (170); it is not the full classification of every traceless Hermitian 2×2 involution. These changes remain **UNVERIFIED** pending the user's next build. No build or GitHub Actions were run. Muse was not directly consulted; this environment has no direct Muse conversation channel.


### Muse follow-up — one remaining finite-Pythagoras error (2026-12-26)

Muse's rebuild of `77cc06e` confirms that `SingletCorrelation` passes with linter warnings only, and that the previous three diagnostics in `FiniteOrthogonalVectorPythagoras` at 50:16, 58:31, and 99:19 are resolved. The single remaining diagnostic at 98:10 exposes a distinct elaboration issue: `change` demanded definitional equality between the opaque-looking application `finiteComplexCoordinateInner ...` and its expanded coordinate sum, but the target did not reduce to that proposed nested-sum expression by definitional equality. The correction explicitly unfolds the named definition in the proof state, after which the existing sum-distribution and sum-order argument is retained. This changes only proof structure; the public definitions, theorem statements, and explicit pairwise-orthogonality hypothesis are unchanged.

The prior `[x]` marks on the three finite-Pythagoras diagnostic lines have been removed because the module as a whole has not yet passed; the two SingletCorrelation lines remain marked `[x]` based on Muse's module-success report. The new 98:10 diagnostic is recorded as outstanding. No new hypothesis or paper premise was introduced, and no assumption was moved into a definition or helper lemma.

Dependency/regression review: the change is confined to the induction cross-term proof in `FiniteOrthogonalVectorPythagoras.lean`; the earlier conjugate-symmetry and two-vector Pythagoras proofs are untouched. The induction still invokes the original pairwise orthogonality hypothesis for each distinct pair in the inserted finite set. The downstream declarations and imports remain unchanged. Paper scope remains the finite-coordinate vector-norm identity corresponding to equation (169), not the separate projector-range equivalence in equation (168), nor a continuous/general Hilbert-space result. This proof-only update is **UNVERIFIED** until Muse rebuilds the new commit. No local build or GitHub Actions were run.


### Finite Pythagoras — expose function-valued sum pointwise (2026-12-26)

The rebuild of `4e0e74f` showed the previous `Finset.mul_sum` rewrite was being applied too early. After unfolding `finiteComplexCoordinateInner`, the goal has the form `∑ k, star (v a k) * (∑ i ∈ s, v i) k = 0`. The inner finite sum is still a sum in the function space `κ → ℂ`, evaluated at the outer coordinate; it is not yet syntactically a scalar sum, so the `?a * ∑ i ∈ ?s, ?f i` pattern required by `Finset.mul_sum` is absent. The proof now uses `simp only [Finset.sum_apply]` to convert the function-valued sum into its pointwise scalar sum before applying `Finset.mul_sum`, then continues with `Finset.sum_comm` and the original pairwise-orthogonality hypothesis. This follows the same Mathlib 4.19 idiom already used elsewhere in this repository for evaluating finite sums of functions.

This is a proof-shape correction only. The pairwise orthogonality premise remains explicit and unchanged; no additional premise was introduced or relocated. The earlier three Pythagoras diagnostics are still not marked complete until the whole module passes. `SingletCorrelation` remains marked complete based on Muse's successful module result. The finite theorem remains scoped to the coordinate-vector norm identity corresponding to equation (169), not the projector equivalence (168) or any continuous/general theorem. Build status is **UNVERIFIED** pending the next Muse run; no local build or Actions were run.

### Finite Pythagoras — rewrite under the coordinate-sum binder (2026-12-26)

Muse's rebuild of `4e86ed0` confirms that `Finset.sum_apply` has already converted the function-valued finite sum into the pointwise scalar form, but the product-to-sum rewrite still failed at 100:14. The elaborated goal is `∑ x, star (v a x) * ∑ c ∈ s, v c x = 0`: the product and scalar inner sum are inside the body of the outer `Fintype` sum, and the coefficient depends on its bound coordinate. Thus the issue is not an unexpanded function-valued sum anymore; it is rewrite traversal beneath the outer binder. The proof now uses `simp_rw [Finset.mul_sum]`, which rewrites the scalar product-sum expression beneath that binder, then retains the existing sum exchange and pairwise-orthogonality argument.

This is a proof-structure-only adjustment. The public finite-family theorem, its explicit `horth` premise, and all definitions are unchanged. No paper premise was moved into a definition or helper lemma, and no new premise was introduced. Repository code search found no external consumers of `finiteComplexCoordinateNormSq_sum_of_pairwise_orthogonal`; the only match is its defining file. The induction still derives the cross term solely from the original pairwise orthogonality premise for distinct indices. The earlier conjugate-symmetry and two-vector Pythagoras proofs are untouched, and `SingletCorrelation` is unchanged and remains successful per Muse. No import or downstream statement requires modification.

Paper correspondence remains §16, Proposition 16.3, equation (169), PDF p.38: this is only the finite-coordinate vector-norm identity. It does not prove the separate projector-range equivalence (168), nor the paper's general/continuous setting. The new binder-aware rewrite is **UNVERIFIED** pending Muse's next Lean 4.19.0 / Mathlib 4.19.0 build. No local build or GitHub Actions were run.


### Muse-confirmed module pass — finite Pythagoras and singlet correlation (2026-12-26)

Muse reports exit code 0 for both `FiniteOrthogonalVectorPythagoras` and `SingletCorrelation` at commit `7455bab`. This confirms the binder-aware `simp_rw [Finset.mul_sum]` repair in the finite-family cross-term proof, together with the earlier conjugate-symmetry and two-vector norm repairs. All three historical Pythagoras diagnostics (50:16, 58:31, and 99:14) are marked `[x]` in `error/error.md`; the two SingletCorrelation diagnostics retain their earlier completion marks. Muse reports no recurrence and only existing warnings. The full 158-file `lake build` remains in progress, so this confirmation is limited to the two named modules.

The theorem and definitions are unchanged, and the explicit pairwise-orthogonality premise remains on the theorem. No additional premise was introduced or relocated. The paper correspondence remains §16, Proposition 16.3, equation (169), PDF p.38: this is the finite-coordinate vector-norm identity only. It does not establish the separate projector-range equivalence (168), or a continuous/general Hilbert-space theorem. The Pauli calculation remains the finite spinor algebraic identity associated with Proposition 16.4, not its full matrix-classification statement. Repository-wide verification is pending Muse's full build.


### Full repository build — Muse verification (2026-12-26)

Muse reports a successful full `lake build` for the Lean source at commit `7455bab`: all 158 files completed (`6809/6810 Built CRPCRD`), exit code 0, zero errors. Existing warnings remain and are non-fatal. The target modules `FiniteOrthogonalVectorPythagoras` and `SingletCorrelation` had each passed individually before the full build. The later `8886bde` commit contains only README, SOURCE_AUDIT, and `error/error.md` updates; no Lean source changed between the tested code and the current documentation state. The Pythagoras result remains a finite-coordinate vector-norm identity corresponding to §16, Proposition 16.3, equation (169), not the separate projector-range equivalence (168) or a continuous/general Hilbert-space theorem. The SingletCorrelation result remains the finite spinor algebraic identity associated with Proposition 16.4, not its full matrix-classification claim. This is verification reported by Muse; ChatGPT did not run a local build or GitHub Actions.


### Theorem 8.14 — finite orthogonal-branch probability normalization

`CRPCRD/FiniteProjectiveBornRule.lean` now proves that, for a finite
family of pairwise orthogonal complex coordinate branch vectors whose
sum is a normalized state, the real squared-amplitude weights are
nonnegative and sum to one. The proof reuses the independently proved
finite-coordinate Pythagoras identity and takes real parts; it adds no
hypotheses beyond the explicit orthogonal decomposition and
normalization used by this finite statement.

This formalizes the orthogonal-branch normalization step in
Theorem 8.14, equation (50). The module constructs the branch vectors
as (P_k\psi) from a finite family of mutually orthogonal, complete
self-adjoint projectors and proves their weights sum to one. This is
the finite-coordinate projective-measurement normalization step; the
arbitrary-Hilbert-space result remains open. The new
module is unverified pending Muse's Lean 4.19.0 build.


### Current correction — Theorem 8.17 spectral-mixture step and Theorem 8.22 hold

The finite spectral-mixture step requested for Theorem 8.17 is present
in `FiniteDensitySpectralMixture.lean` and imported by the root
`CRPCRD.lean`: eigenvector columns are normalized rank-one density
states, and the finite eigenvalue-weighted sum is proved equal to the
original density matrix. This is the finite spectral-decomposition
step; the separate finite density-domain affine-extension chain also
establishes the finite-dimensional effect representation. Neither
route claims an infinite-dimensional or continuity theorem.

Theorem 8.22 remains on hold because the existing finite-dimensional
algebraic commutant theorem alone does not establish equivalence with
invariance under the full continuous-time unitary group. That analytic
equivalence is not claimed or weakened by adding hypotheses here.
## Current code reconciliation and new finite SU(2) step (2026-12-26)

The following corrections take precedence over older historical paragraphs above.

- **Theorem 8.14:** `FiniteProjectiveBornRule.lean` does construct the branch vectors as `Pᵢψ` from the finite self-adjoint idempotent projector family. Pairwise orthogonality follows from self-adjointness and zero pairwise products; completeness gives their sum as the input state. The probability weights are proved to sum to one. The arbitrary-Hilbert-space extension remains open.
- **Theorem 8.17 / Corollary 8.18:** the finite density-domain affine representation and finite POVM construction are implemented across the affine-extension, Hermitian complexification, effect, and POVM modules. The spectral-mixture module is a separate finite spectral decomposition route and does not itself establish the affine extension. No infinite-dimensional representation is claimed.
- **Theorem 8.19 / Proposition 8.20:** the finite POVM Naimark isometry, fixed input-sector embedding, restricted local isometry, unitary extension, and effect compression are implemented in `FiniteGeneralNaimarkIsometry.lean`. The arbitrary finite multi-Kraus instrument and its finite-dimensional Naimark construction are also present. This does not establish an infinite-dimensional dilation.
- **Theorem 8.28:** `FinitePointerSpectrumBroadcast.lean` derives global positive semidefiniteness and trace one from the local finite data. The remaining mixed-state issue is the full branching-unitary derivation of Proposition 8.29 and the theorem's complete cross-fragment observer-consensus formulation; the local readout/nondisturbance statements alone should not be described as the full unrestricted theorem.
- **§16 noncrossing singlets:** `FiniteQubitLadderOperators.lean` now contains the recursive Dyck pairing plan, its conversion to a labelled perfect pairing, noncrossing, partner compatibility, and conditional Catalan-sized linear independence/dimension results. The unconditional Catalan family/basis theorem is still not established: the plan-to-family injectivity and resulting prefix-profile/cardinality hypotheses have not yet been assembled into one concrete family.
- **Proposition 16.5:** `FiniteQubitSU2Action.lean` now also defines the normalized two-qubit singlet and states its unit squared norm and diagonal SU(2) invariance. Uniqueness up to phase among all invariant normalized vectors remains open.

### New self-contained item — normalized finite two-qubit singlet

`FiniteQubitSU2Action.lean` adds `finiteTwoQubitNormalizedSU2Singlet`, its unit squared-coordinate-norm theorem, and its invariance under the diagonal finite-dimensional SU(2) action. This matches the normalized vector in Proposition 16.5. It does not prove the proposition's uniqueness clause or derive invariance from the infinitesimal generators. The code addition is **UNVERIFIED** pending the user's Lean 4.19.0 / Mathlib 4.19.0 build. No local build or GitHub Actions were run.


## Current code-to-audit reconciliation and finite commutant addition (2026-12-26)

This section supersedes earlier status sentences that are inconsistent with
the current source tree; older development notes remain as history.

- **Theorem 8.14:** the finite projective branch construction and
  probability normalization are implemented in
  `FiniteProjectiveBornRule.lean`. The arbitrary-Hilbert-space extension
  remains open.
- **Theorem 8.17 / Corollary 8.18:** the finite affine-density-to-effect
  and finite POVM routes, including the zero-dimensional public cases,
  are implemented in their dedicated modules. The finite spectral-mixture
  lemma is also present. No infinite-dimensional or continuity claim is
  made.
- **Theorem 8.19 / Proposition 8.20:** the finite Naimark isometry and
  finite multi-Kraus instrument constructions are present, including
  finite complete positivity, trace properties, and the finite unitary
  extension. These do not establish infinite-dimensional dilation.
- **Theorem 8.21:** `FiniteMultiBranchDecoherence.lean` proves the
  finite pure-branch overlap factorization and vanishing from orthogonal
  apparatus records. A general mixed-state partial-trace theorem remains
  open.
- **Theorem 8.22:** the continuous-time equivalence between commutation
  with a bounded self-adjoint generator and invariance under its full
  unitary group remains an analytic open item; finite matrix commutant
  algebra is not treated as its proof.
- **Proposition 8.23:** `FiniteProductPointerCoupling.lean` proves the
  finite product-coupling diagonality criterion. The new
  `finiteDiagonalCommutator_iff_diagonal` isolates the finite
  nondegenerate-diagonal commutant calculation. Rank-one spectral-projector
  classification and the controlled-exponential evolution formula remain
  unimplemented.
- **Theorem 8.28 / Proposition 8.29:** the finite mixed-record data,
  local readout/nondisturbance, and global positive trace-one broadcast
  matrix are implemented in `FinitePointerSpectrumBroadcast.lean`.
  Derivation from a general branching unitary and the unrestricted
  observer-consensus statement remain open.
- **§16:** the finite tensor-coordinate and Pauli algebra results, finite
  ladder/weight-space calculations, and the normalized two-qubit
  singlet invariance are implemented. The unconditional Catalan
  noncrossing-singlet basis theorem, full concrete invariant-subspace
  classification for arbitrary even qubit count, and Clebsch–Gordan
  decomposition remain open. The normalized two-qubit singlet theorem
  does not prove uniqueness among all invariant normalized vectors.
- **§13:** the current finite-coordinate factorization and dimension-case
  obstruction/intertwiner results remain finite-coordinate results;
  abstract coordinate-independent representation-theoretic packaging
  in arbitrary oriented Euclidean spaces remains open.

### New finite self-contained result — diagonal commutant

`FiniteProductPointerCoupling.lean` now proves that if a finite real
diagonal observable has pairwise distinct diagonal entries, then every
complex matrix whose entrywise commutator with it vanishes is diagonal.
This is a finite algebraic commutant lemma only. It supplements the
product-coupling criterion; it does not claim rank-one spectral
classification, controlled time evolution, continuous-time invariance,
or any infinite-dimensional result.

The new Lean declaration is **UNVERIFIED** pending the user's Lean 4.19.0 /
Mathlib 4.19.0 build. The audit reconciliation is a source inspection,
not a build verification. No GitHub Actions were run.


## Follow-up source reconciliation and finite Hermiticity result (2026-12-26)

A further declaration-level inspection corrects two overly broad
"remaining" labels in the preceding reconciliation:

- **Proposition 8.23 rank-one finite classification:** this finite part
  is already implemented in `FinitePointerSpectrumBroadcast.lean`.
  The declarations `finiteProductPointer_rankOne_offDiagonal_zero`,
  `finiteProductPointer_rankOne_support_subsingleton`, and
  `finiteProductPointer_rankOne_exists_unique_coordinate` show that a
  normalized rank-one pointer vector satisfying the finite commutant
  condition has exactly one nonzero coordinate. The arbitrary
  bounded-operator spectral theorem is not inferred from this result.
- **Proposition 8.23 controlled evolution:** the file contains finite
  controlled-evolution data and the block-diagonal matrix, but the
  conditional exponential formula is a structure field (an input
  premise), not derived by a new theorem in this module. The finite
  derivation of that formula remains open; no continuous functional
  calculus claim is made.

### New finite self-contained result — Hermiticity of branch overlaps

`FiniteMultiBranchDecoherence.lean` now proves conjugate symmetry of
the finite apparatus-overlap kernel and Hermiticity of the resulting
finite reduced branch matrix:
`finiteMultiBranchApparatusOverlap_conj_symm` and
`finiteMultiBranchReducedEntry_conj_symm`. These are finite-sum
identities for the explicitly defined pure-branch partial-trace model.
They do not prove a general mixed-state partial trace or an
infinite-dimensional trace-class result.

The new declarations are **UNVERIFIED** pending the user's Lean 4.19.0 /
Mathlib 4.19.0 build. No GitHub Actions were run.


## Current finite-code reconciliation and pairing-singlet invariant subspace (2026-12-26)

This entry supersedes stale remaining-gap labels in older audit
paragraphs where the current code already contains a finite derivation.

- **Proposition 8.23, rank-one pointer classification:** the finite
  classification is implemented in
  `FinitePointerSpectrumBroadcast.lean` by
  `finiteProductPointer_rankOne_offDiagonal_zero`,
  `finiteProductPointer_rankOne_support_subsingleton`, and
  `finiteProductPointer_rankOne_exists_unique_coordinate`. The
  arbitrary bounded-operator spectral theorem is not claimed.
- **Proposition 8.23, controlled exponential:** the finite matrix
  exponential/block-propagator identity is derived in
  `FiniteControlledInteractionExponential.lean` by
  `finiteControlledInteractionGenerator_eq_blockDiagonal` and
  `finiteControlledInteraction_exponential_eq_blockPropagator`.
  The same module derives Hermiticity of the interaction Hamiltonian,
  skew-Hermiticity of the generator, and unitarity of the finite
  propagator. Therefore the finite controlled-exponential identity is
  implemented, not an outstanding gap. Separately,
  `FinitePointerSpectrumBroadcast.lean` retains a data structure whose
  `conditional_formula` field is an input premise; that field alone is
  not a derivation. No continuous functional calculus or
  infinite-dimensional propagator result is claimed.
- **Theorem 8.21 / Proposition 8.29 finite branching:**
  `FiniteMultiBranchDecoherence.lean` proves finite pure-branch overlap
  factorization and orthogonal-record decoherence, while
  `FinitePureBranchingBroadcast.lean` derives the pure and common-retained-
  record classical-mixture partial-trace formulas, positivity, and
  trace-one. The unrestricted mixed-state partial trace and the fully
  general observer-consensus formulation remain outside these finite
  constructions.
- **§16 pairing singlets:**
  `FiniteQubitLadderOperators.lean` already proves that every labelled
  perfect-pairing singlet is in the middle-weight layer and is
  separately annihilated by E, F, and H. The new theorem
  `finiteQubitPerfectPairingSinglet_mem_middleWeightInfinitesimalInvariant`
  packages these three results as membership in the finite
  infinitesimal-invariant subspace. This is a finite algebraic
  membership result. It does not complete the unconditional Catalan
  noncrossing-singlet family/basis theorem: injectivity of the concrete
  Dyck-plan-to-family map, unconditional profile separation, and the
  resulting basis identification remain open. The general
  Clebsch--Gordan decomposition also remains open.
- **§16 mixed-state and tensor scope:** the finite tensor-coordinate
  equivalence, algebraic universal property, finite mixed-instrument
  results, and finite spectrum-broadcast constructions remain finite
  results only. Hilbert completion, infinite-dimensional dilation,
  trace-class partial trace, and continuous spectrum-broadcast claims
  are not inferred from them.

The new pairing-singlet membership theorem is **UNVERIFIED** pending
Muse's Lean 4.19.0 / Mathlib 4.19.0 build. No local build or GitHub
Actions were run.

## Current source reconciliation and finite singlet orthogonality (2026-12-26)

This entry supersedes earlier "remaining" labels where later source
inspection or Muse verification established the finite result:

- **Proposition 8.23, rank-one pointer classification:** the finite
  normalized rank-one commutant classification is implemented in
  `FinitePointerSpectrumBroadcast.lean`. The follow-up theorem
  `finiteProductPointer_rankOne_eq_spectralProjector` now identifies
  the normalized rank-one matrix itself with the coordinate spectral
  projector `Matrix.stdBasisMatrix k k 1`, not merely with its ray/support.
  Its finite hypotheses are the injective real diagonal spectrum,
  a nonzero environment matrix entry, nonzero coupling, and vector
  normalization. This is a coordinate-eigenbasis statement and does
  not imply a general bounded-operator spectral theorem. The explicit
  matrix-identification addition is **UNVERIFIED** pending Muse's build.
- **Proposition 8.23, controlled evolution:** the finite exponential
  and block-propagator identity is derived in
  `FiniteControlledInteractionExponential.lean`; the
  `conditional_formula` field in the separate broadcast data structure
  is an input premise, not the derivation. No continuous functional
  calculus result is claimed.
- **Theorem 8.21 / Proposition 8.29:** the finite pure-branch overlap
  factorization and orthogonal-record decoherence are in
  `FiniteMultiBranchDecoherence.lean`; pure-branch and common-retained-
  record mixture partial-trace formulas, positivity, and trace-one are
  in `FinitePureBranchingBroadcast.lean`. General mixed-state
  partial-trace and unrestricted observer-consensus results remain open.
- **§16:** the finite pairing-singlet E/F/H annihilation and membership
  in the middle-weight infinitesimal-invariant subspace are implemented
  in `FiniteQubitLadderOperators.lean`. The unconditional Catalan
  noncrossing-singlet basis theorem, concrete full invariant-subspace
  classification for arbitrary even qubit count, and
  Clebsch--Gordan decomposition remain open. The normalized two-qubit
  singlet invariance is finite; uniqueness of the invariant ray remains
  open.

### New finite self-contained result — singlet orthogonality to symmetric vectors

`FiniteQubitSU2Action.lean` adds
`finiteTwoQubitSU2Singlet_orthogonal_of_swap_symmetric`: the
antisymmetric two-qubit singlet is orthogonal in the finite coordinate
inner product to every vector invariant under swapping the two
coordinates. This is a finite algebraic lemma relevant to the
uniqueness analysis of Proposition 16.5. It does not prove that every
SU(2)-invariant vector is swap-antisymmetric, and does not prove
uniqueness up to phase.

The new declaration is **UNVERIFIED** pending Muse's Lean 4.19.0 /
Mathlib 4.19.0 build. No local build or GitHub Actions were run.



## Latest source-to-code reconciliation and finite singlet coefficient (2026-12-26)

This section is authoritative where older audit paragraphs below
describe results as missing that are present in the current source tree.

- **Proposition 16.5, two-qubit uniqueness:** the concrete finite theorem
  `finiteTwoQubitSU2_invariant_normalized_unique` is already implemented
  in `FiniteQubitSingletUniqueness.lean` and imported by the root
  `CRPCRD.lean`. It proves that every unit-norm vector fixed by every
  diagonal SU(2) action is a phase multiple of the normalized singlet.
  Thus the earlier audit statements that this two-qubit uniqueness clause
  remains open are stale. The theorem is a finite two-qubit result; it
  does not prove a general even-qubit invariant-subspace classification
  or a Clebsch--Gordan decomposition.
- **Proposition 8.23:** the finite rank-one pointer classification is in
  `FinitePointerSpectrumBroadcast.lean`, and the finite controlled
  exponential/block-propagator identity is derived in
  `FiniteControlledInteractionExponential.lean`. These finite items
  are implemented. General bounded-operator spectral theory and
  continuous functional calculus remain open.
- **Theorem 8.21 / Proposition 8.29:** pure-branch overlap factorization,
  orthogonal-record decoherence, and finite pure/common-retained-record
  mixture partial-trace formulas are implemented in
  `FiniteMultiBranchDecoherence.lean` and
  `FinitePureBranchingBroadcast.lean`. General mixed-state
  trace-class partial trace and unrestricted observer consensus remain
  open.
- **§16 noncrossing singlets:** recursive pairing plans and conditional
  finite independence/dimension results exist in
  `FiniteQubitLadderOperators.lean`; the unconditional Catalan
  basis theorem and concrete arbitrary-even-qubit invariant-subspace
  classification remain open.
- **Theorem 8.22:** the continuous-time equivalence with invariance
  under the full unitary group remains an analytic open item. Finite
  commutant calculations are not a proof of that equivalence.

### New finite self-contained consequence — singlet coefficient

`FiniteQubitSingletUniqueness.lean` now also proves
`finiteTwoQubitSU2_invariant_normalized_01_coefficient`. It extracts
the fixed `|01⟩` coordinate from the existing uniqueness theorem:
for every normalized diagonally SU(2)-invariant two-qubit vector,
there is a phase of norm one such that this coordinate is that phase
times (1/\sqrt{2}). This is a finite two-qubit coordinate consequence
of Proposition 16.5, not an extension to arbitrary tensor powers.

The new declaration and this audit update are **UNVERIFIED** pending
Muse's Lean 4.19.0 / Mathlib 4.19.0 build. No local build or GitHub
Actions were run.

## §16 singlet-family independence: remove redundant noncrossing premise (2026-12-26)

A source-level dependency review of
`FiniteQubitLadderOperators.lean` found that the triangular-support
proof of
`finiteQubitPerfectPairingSinglet_relation_zero_of_profiles_injective`
and its linear-independence corollary never used the supplied
noncrossing-family hypothesis. The proof only needs injectivity of
the Dyck-prefix-profile map: a nonzero coefficient is detected at a
maximal profile, and profile injectivity isolates its corresponding
singlet coordinate.

The unused premise has therefore been removed from both the
relation-zero theorem and
`finiteQubitPerfectPairingSinglet_linearIndependent_of_profiles_injective`.
It has also been removed from
`finiteQubitPerfectPairingSinglet_catalan_family_dimension`, whose
linear-independence conclusion now requires only profile injectivity;
the Catalan cardinality premise remains for the dimension equality.
Repository code search found no consumers outside this module, and
the in-module call sites were updated.

This is a genuine weakening of sufficient hypotheses for the finite
triangular-independence result, not a proof that the concrete
Dyck-plan-to-pairing map is injective or that its prefix profiles are
distinct. The unconditional Catalan noncrossing-singlet basis and the
identification of the full infinitesimal-invariant subspace therefore
remain open. No continuous, infinite-dimensional, or general
Clebsch--Gordan claim is made.

The source change and this audit entry are **UNVERIFIED** pending
Muse's Lean 4.19.0 / Mathlib 4.19.0 build. No local build or GitHub
Actions were run.

## §16 noncrossing singlet profile recovery: left-endpoint stage (2026-12-26)

Following the successful build of the profile-injective triangular
independence result, added
`finiteQubitPerfectPairing_leftEndpoints_eq_of_profile_eq` in
`FiniteQubitLadderOperators.lean`. It proves that equality of two
perfect pairings' Dyck-prefix profiles forces equality of their
left-endpoint sets. The proof factors through the already established
profile-to-binary-word theorem and the equivalence between a zero bit
and being a left endpoint.

This is a concrete recovery step, but it is not yet injectivity of the
noncrossing-pairing family: equal left-endpoint sets do not determine
an arbitrary perfect matching. The remaining task is to prove that
noncrossing forces the unique stack/LIFO partner assignment (or an
equivalent first-return recursive reconstruction), then use it to
show equality of partner maps and of the pairing structures. Until
that step is formalized, the profile-injectivity hypothesis in the
Catalan-family criterion remains unresolved.

The new theorem and this audit entry are **UNVERIFIED** pending
Muse's Lean 4.19.0 / Mathlib 4.19.0 build. No continuous or
infinite-dimensional statement is involved. No local build or
GitHub Actions were run.


## §16 noncrossing singlet profile recovery: outer first-return partner (2026-12-26)

Added `finiteQubitDyckPairingPlan_zero_partner_eq_firstReturn` in
`FiniteQubitLadderOperators.lean`. For a nonempty Dyck word and its
recursive first-return pairing plan, the partner of position zero is
proved to be the closing position of the first-return decomposition
(the interior-word length plus one). The proof identifies the plan's
unique pair containing zero with its explicitly constructed outer
pair, then reads off the opposite endpoint. This establishes the
outermost LIFO/stack step for the recursively constructed finite
pairing.

This is not yet the converse theorem for every arbitrary noncrossing
perfect pairing with a given left-endpoint set. The remaining work is
to prove that an arbitrary noncrossing pairing is forced to agree with
the first-return decomposition, recurse on the interior and exterior
intervals, and derive partner-map/pairing injectivity from equal
profiles. The new Lean theorem is **UNVERIFIED** pending Muse's
Lean 4.19.0 / Mathlib 4.19.0 build. No continuous or
infinite-dimensional statement is involved. No local build or
GitHub Actions were run.

## §16 recursive Dyck-plan image family (2026-12-26)

`FiniteQubitLadderOperators.lean` now defines
`finiteQubitDyckWordType_toPerfectPairing` by choosing a recursive
first-return pairing plan for each Dyck word, and defines
`finiteQubitDyckPlanPairingSet` as the finite image of all such
words. A conditional cardinality theorem reduces the Catalan count to
injectivity of this chosen map. The definition and theorem are
**UNVERIFIED** pending Muse's Lean 4.19.0 / Mathlib 4.19.0 build.
The injectivity proof, noncrossing-family transfer, and application of
the conditional singlet-basis theorem remain open. No GitHub Actions
were run.


## §16 chosen Dyck-plan endpoint bridge (2026-12-26)

Added `finiteQubitDyckWordType_toPerfectPairing_leftEndpoints_eq_uPositions`
in `FiniteQubitLadderOperators.lean`. It transports the established
plan-level left-endpoint/U-position identity through the noncomputable
choice used by the concrete Dyck-word-to-pairing map. This isolates the
endpoint correspondence needed for the next prefix-count/profile
comparison. It does **not** yet prove equality of the pairing's
`finiteQubitPerfectPairingDyckPrefixProfile` with the source Dyck-word
prefix profile, nor injectivity of the chosen map. The declaration is
**UNVERIFIED** pending Muse's Lean 4.19.0 / Mathlib 4.19.0 build.
No GitHub Actions were run.


## §16 concrete Catalan noncrossing-singlet basis (2026-12-26)

The concrete family
`finiteQubitDyckPlanPairingSet k` is now connected to the
conditional singlet-basis criterion. The chosen Dyck-word-to-pairing
map is injective (Muse verified the supporting injectivity/profile
proofs at commit `0ffce40`), so the image family has exactly
`catalan k` members. The recursive pairing-plan theorem
`finiteQubitDyckPairingPlan_toPerfectPairing_noncrossing` supplies
noncrossing for each chosen pairing; the new transfer theorem
`finiteQubitDyckPlanPairingSet_noncrossing` establishes it for every
member of the image set. The existing concrete profile-injectivity
theorem supplies the remaining triangular-independence hypothesis.

The new theorem
`finiteQubitDyckPlanPairingSet_singlet_basis` applies
`finiteQubitPerfectPairingSinglet_basis_of_catalan` with all three
conditions discharged. Its conclusion is the two basis conditions:
the singlet family is linearly independent, and its span is the whole
finite middle-weight infinitesimal-invariant subspace
(the common kernel of E, F, and H). The source module's scope note has
been updated accordingly.

**UNVERIFIED:** the new chosen-map noncrossing transfer, concrete
family noncrossing theorem, concrete basis theorem, and source-audit
update have been pushed but have not yet been built by Muse. No local
build or GitHub Actions were run. This does not identify the E/F/H
common kernel with the fixed-vector subspace of the full SU(2) group
action; the Lie-algebra-to-group integration step and any broader
Clebsch–Gordan classification remain open. This is a finite
representation-theoretic extension, not a claim that the paper states
a general (2k)-qubit Catalan basis theorem.


### Proposition 8.23 — exact finite rank-one/spectral-projector identification (2026-12-26)

The theorem `finiteProductPointer_rankOne_eq_spectralProjector` in
`FinitePointerSpectrumBroadcast.lean` strengthens the earlier support
classification: a normalized rank-one matrix satisfying the finite
product-coupling commutant equation is equal as a matrix to one of the
coordinate spectral projectors `Matrix.stdBasisMatrix k k 1`. The proof uses
the existing nondegenerate diagonal-spectrum and nonzero-coupling
commutant lemma, the unique-coordinate support theorem, and the unit
norm to fix the surviving diagonal entry to one. No new mathematical
assumption is added beyond the finite data already explicit in the
module and normalization of the rank-one vector. The result is in the
observable's eigenbasis; it is not an arbitrary-basis or
infinite-dimensional spectral theorem. This code addition is
**UNVERIFIED** pending Muse's Lean 4.19.0 / Mathlib 4.19.0 build.
No local build or GitHub Actions were run.


## Theorem 8.26: arbitrary finite-dimensional repeatable-record orthogonality (2026-12-26)

Generalized the existing two-coordinate proof in
`CRPCRD/FiniteRepeatableRecords.lean` to arbitrary finite coordinate
spaces for both the system and apparatus. The new declarations
`finitePureInner`, `finiteSystemApparatusInner`,
`FiniteUnitaryInteraction`, and
`finiteRepeatableRecord_orthogonal_general` use the standard finite
complex inner products and an inner-product-preserving interaction.
The apparatus input is normalized, and distinguishability is expressed
by the strict record-overlap condition `Complex.abs ... < 1`.
The overlap identity is derived directly from preservation of the
product inner product; no dimension-two restriction remains.

Theorem 8.28 and Proposition 8.29 already have finite matrix
formalizations in `FinitePointerSpectrumBroadcast.lean`,
`FinitePureBranchingBroadcast.lean`, and
`FiniteFragmentwiseBroadcast.lean`: arbitrary finite mixed fragment
records with orthogonal support projectors; derived global positivity
and trace-one; finite partial-trace reduction for pure branching with
orthogonal discarded records; a finite common-retained-record classical
mixture; and commuting, complete local observer effects. These are
finite-coordinate/tensor-basis constructions, not infinite-dimensional
trace-class or general continuous-environment results. Their existing
hypotheses (including orthogonal support and, for the mixed branching
extension, common retained records) are explicit and have not been
weakened or replaced.

**UNVERIFIED:** the new arbitrary-finite-dimensional Theorem 8.26
declarations have not yet been checked by Lean 4.19.0 / Mathlib 4.19.0.
No GitHub Actions were run.


## Corollary 10.2: finite no-simultaneous-sharpness criterion (2026-12-26)

Added `CRPCRD.FiniteCanonicalUncertainty` and imported it from the
root module. For arbitrary finite coordinate spaces, the theorem
`finiteCommonEigenvector_commutator_eq_zero` proves that a common
eigenvector of two complex-linear observables is annihilated by their
commutator. The theorem
`finiteNoSimultaneousSharpness_of_commutator_scalar` then rules out a
nonzero common eigenvector whenever the commutator acts on that state
as a nonzero scalar.

This is the finite algebraic no-simultaneous-sharpness consequence.
It does not assert a global finite-dimensional canonical commutation
relation, does not overcome the finite trace obstruction, and is not
the full Robertson--Schrödinger inequality.

The existing `FiniteFisherInformation.lean` proves the finite
amplitude--phase momentum-variance decomposition, nonnegativity of
the phase variance and Fisher term, and the lower bound by the Fisher
contribution. The continuum integration-by-parts Cramér--Rao step and
the position--momentum uncertainty theorem remain unformalized.

**UNVERIFIED:** the new finite no-simultaneous-sharpness declarations
and this audit update await Muse's Lean 4.19.0 / Mathlib 4.19.0 build.
No GitHub Actions were run.


## Theorem 10.7: finite covariance–Fisher inequality (2026-12-26)

Added `finitePositionScoreCovariance_sq_le_variance_mul_fisher`
to `CRPCRD/FiniteFisherInformation.lean`. For arbitrary finite
strictly positive weights, finite positions, and finite density
derivatives, it proves
`Cov_ρ(x, ρ'/ρ)^2 ≤ Var_ρ(x) · Σ(ρ')²/ρ`
by finite weighted Cauchy–Schwarz. No normalization or linear-score
assumption is added. This is not the continuum integration-by-parts
identity `Cov(x,ρ'/ρ) = -1`, and therefore does not establish the
Cramér–Rao bound with right-hand side one or the continuum Gaussian
equality case.

**UNVERIFIED:** pushed to `main`; Muse's module-only build is pending.
No local build or GitHub Actions were run.

## Theorem 10.7: finite Gaussian-score equality (2026-12-26)

Added `finitePositionVariance`,
`finitePositionScoreCovariance`, and
`finiteGaussianScore_fisher_equality` to
`CRPCRD/FiniteFisherInformation.lean`. Under strict positivity of the
finite weights and the explicit score-profile hypothesis
`ρ' i = -λ * (x i - μ) * ρ i`, the theorem proves the exact identity
`Covρ(x,ρ'/ρ)^2 = Varρ(x) * I_F(ρ)`. Thus the finite
covariance--Fisher product is saturated by a linear centered score.

**Scope:** this is the finite algebraic equality case corresponding to
the Gaussian score condition. It does not claim that a finite-support
density is a Gaussian on the real line, and it does not infer the
continuum integration-by-parts relation
`Covρ(x,ρ'/ρ) = -1`. Therefore it is not a finite proof of the
full Kennard position--momentum inequality or of a discrete
Cramér--Rao bound. Those require a separately stated finite
difference/boundary structure; none has been silently added.

**UNVERIFIED:** the new Lean declaration and documentation have been
pushed to `main`; Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending.
No GitHub Actions were run.


## Theorem 8.6: finite compatible field-generator identity (2026-12-26)

Added `CRPCRD.FiniteCompatibleFieldGenerator` and imported it from the
root module. The theorem `finiteCompatibleFieldGenerator_second_order_identity`
proves the finite-coordinate algebraic identity
`J(Ω(J(Ω x))) = -Ω(Ω x)` from the stated complex-structure relation
`J²=-1` and commutation `JΩ=ΩJ`. This is the finite operator identity
behind the second-order wave-generator relation. It does not derive a
continuum Laplacian, impose or infer a linear dispersion law, or establish
Stone's theorem / a strongly continuous unitary group. The additional
operator assumptions are exactly the finite counterparts of the stated
compatibility hypotheses, not consequences of complementary-pair balance
alone.

**UNVERIFIED:** new finite field-generator module and root import; no
GitHub Actions run.


### §18–19: finite quadratic and pure-power boundary identities (2026-12-26)

Added `CRPCRD.FiniteQuadraticFermatBoundary` and imported it from the
root module. The finite-coordinate results are:
- `finitePythagorean_identity`: orthogonal finite real coordinate vectors
  satisfy the quadratic Pythagorean identity, with orthogonality stated as
  vanishing of the coordinate inner product.
- `finiteParallelogram_identity`: the finite-coordinate parallelogram
  identity, with no orthogonality assumption.
- `integerPurePower_zero_insertion`: the trivial integer zero-input
  identity under the explicit nonzero-exponent hypothesis `n ≠ 0`
  (the zero-exponent case is false), explicitly not a nonzero Fermat solution.

These supplement the existing continuous real pure-power closure and
conditional arithmetic-boundary formalization. They do not prove Fermat's
Last Theorem, do not establish nonzero integer closure for exponents above
two, and do not infer any spatial-dimension result. The finite quadratic
identities are the exponent-two inner-product content only; no higher-power
analogue is claimed.

**UNVERIFIED:** new module and root import; no GitHub Actions run.


## §22 Proposition 22.22: finite explicit-Euler energy monotonicity (2026-12-26)

Added `finiteCurvatureEnergy_explicitEuler_nonincreasing` to
`CRPCRD/FiniteCurvatureEnergy.lean`. In the existing finite real
inner-product-space curvature model, with positive damping parameter
and nonnegative explicit-Euler step, the theorem proves that the
updated curvature norm-squared does not exceed its initial value if
the stated one-step condition holds: the damping margin
`τ * (η * ‖codifferential curvature‖^2 -
(coupling^2 / η) * ‖source‖^2)` dominates the exact quadratic
correction `τ^2 * ‖d(velocity)‖^2`.

The step condition is explicit and state-dependent; it is a sufficient
discrete dissipation condition, not an unconditional stability claim.
The model still assumes the finite adjunction relation between
`d` and `codifferential`. No differential forms on a manifold,
boundary integration, continuum solution, or PDE energy inequality
is proved by this addition.

**UNVERIFIED:** Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending.
No GitHub Actions were run.


## Theorem 11.1: finite coupled implicit-Euler energy contraction (2026-12-26)

Added `finiteCoupledImplicitEuler_energy_nonincreasing_of_posDef`
to `CRPCRD/FiniteVectorConnectionFeedback.lean`. For a finite real
symmetric stiffness matrix whose quadratic form is strictly positive
on every nonzero vector, and a nonnegative step size, the theorem
proves that any implicit-Euler step satisfying
`x = y + τ K y` is nonexpansive in the finite Euclidean
sum-of-squares energy:
`Σᵢ yᵢ² ≤ Σᵢ xᵢ²`. The proof expands the exact one-step energy
identity; the positive-definite quadratic term and squared increment
are both nonnegative. This derives an energy contraction from the
paper's symmetric positive-definite stiffness condition, rather than
assuming a separate contraction factor.

**Scope:** this is a one-step finite-dimensional implicit-Euler
estimate. It does not prove existence or uniqueness of the implicit
step, a non-diagonal sup-norm/row-sum estimate, the continuous
trace-class semigroup bound, or global existence for the ODE. The
matrix symmetry and positive-definite quadratic-form conditions and
the discrete step relation are explicit.

**UNVERIFIED:** pushed to `main`; Muse's Lean 4.19.0 / Mathlib 4.19.0
module-only build is pending. No local build or GitHub Actions were run.


## Theorem 11.1: finite coupled affine implicit-Euler stability (2026-12-26)

Added `finiteCoupledImplicitEuler_affine_energy_nonincreasing_of_posDef`
to `CRPCRD/FiniteVectorConnectionFeedback.lean`. For a finite real
symmetric positive-definite stiffness matrix, a nonnegative step size,
and an explicit equilibrium condition (b=Ae), the theorem considers
the forced implicit-Euler relation
(x=y+\tau(Ay-b)). It proves that the squared Euclidean energy of
the deviation from equilibrium cannot increase in one step:
\(\|y-e\|_2^2\le\|x-e\|_2^2\).

The equilibrium balance is an explicit hypothesis; the theorem does
not assert existence or uniqueness of an equilibrium or of an implicit
step. It is a finite-dimensional affine, non-diagonal discrete
stability result. It does not establish the continuous-time
trace-class feedback equation, matrix-valued ODE well-posedness, or
uniform bounds under time-varying forcing.

**UNVERIFIED:** pushed to `main`; Muse's Lean 4.19.0 / Mathlib 4.19.0
module-only build is pending. No local build or GitHub Actions were run.


## Theorem 10.1: explicit finite convolution kernel for block memory (2026-12-26)

Added `finiteResolvedMemory_eq_finite_convolution` to
`CRPCRD/FiniteBlockMemory.lean`. For the scalar discrete recurrence
(m_{n+1}=A m_n+B y_n), (m_0=0), it identifies the accumulated
causal memory exactly with the finite convolution
\(m_n=\sum_{k<n} A^{n-1-k}B y_k\). Thus each past unresolved input
is weighted by its remaining number of resolved-sector propagation
steps. No positivity, stability, or bounded-input assumption is
needed for this algebraic identity; the scalar constant-coefficient
recurrence and zero initial memory are part of the definition.

This strengthens the existing finite block-memory result by exposing
the discrete memory kernel explicitly. It does not prove the
continuous-time operator-valued Volterra kernel, semigroup estimates,
or Banach-space regularity in Theorem 10.1.

**UNVERIFIED:** pushed to `main`; Muse's Lean 4.19.0 / Mathlib 4.19.0
module-only build is pending. No local build or GitHub Actions were run.


## Proposition 9.6: finite bounded-input memory response

Added `anisotropicMemoryResponse_finite_bound` to
`CRPCRD/AnisotropicMemoryEstimate.lean`. For a finite causal
convolution at horizon n, assume each kernel coefficient satisfies
`‖K k‖ ≤ |ε|² M C² q^k`, with M,C ≥ 0 and 0 ≤ q < 1, and every
input sample in the history has norm at most B, with B ≥ 0. The
theorem bounds the norm of the accumulated response by
`B |ε|² M C²/(1-q)`, uniformly in the finite horizon.

This is a finite discrete input-to-response estimate, not merely a
kernel-sum statement. It does not derive geometric decay from the
unresolved propagator, nor prove a continuous-time Volterra estimate.

**UNVERIFIED:** pushed to `main`; Muse's Lean 4.19.0 build is pending.
No local build or GitHub Actions were run.


## §22 Proposition 22.22: velocity-bound CFL criterion for finite explicit Euler

Added `finiteCurvatureEnergy_explicitEuler_nonincreasing_of_velocity_bound`
to `CRPCRD/FiniteCurvatureEnergy.lean`. In the existing finite
adjoint curvature model, assume positive damping `η>0`, nonnegative
step `τ≥0`, an explicit update-velocity bound
`‖d(velocity)‖≤V` with `V≥0`, and the sufficient step condition
`τ V² ≤ η‖codifferential curvature‖² -
(coupling²/η)‖source‖²`. The theorem derives the one-step
nonincrease of curvature energy by establishing the quadratic
Euler correction bound and applying the existing energy estimate.

The CFL-style condition is state-dependent and conditional on the
supplied velocity bound; it does not derive V from an operator norm,
prove unconditional stability, or establish the continuum PDE result.

**UNVERIFIED:** pushed to `main`; Muse's Lean 4.19.0 build is pending.
No local build or GitHub Actions were run.


## Theorem 10.3: finite-horizon sensitivity with time-varying input errors

Added `finiteNonlinearUnresolved_finite_horizon_sensitivity_varying_input`
to `CRPCRD/FiniteNonlinearMemory.lean`. Assume the nonlinear unresolved
recurrence, separate Lipschitz bounds `Lx,Ly ≥ 0), initial discrepancy
at most `D₀ ≥ 0), and a per-step resolved-history error envelope
`|x k-x' k| ≤ δ k` with every `δ k ≥ 0`. The theorem derives the
finite causal estimate with the exact geometric weights:
`r^n D₀ + (|B|+Lx) Σ_{k<n} r^(n-1-k) δ k`, where
`r=|A|+Ly`. No strict contraction assumption is needed for this
finite-horizon bound. This strengthens the constant-envelope estimate
by retaining the time profile of the input perturbation; it is not a
continuous Volterra sensitivity theorem.

**UNVERIFIED:** pushed to `main`; Muse's Lean 4.19.0 build is pending.
No local build or GitHub Actions were run.


## Theorem 10.3: nonautonomous finite nonlinear-memory stability

Added `finiteNonlinearUnresolved_varying_coefficients_error_bound`
to `CRPCRD/FiniteNonlinearMemory.lean`. This extends the finite
sensitivity result to step-dependent resolved/unresolved coefficients
and step-dependent nonlinear Lipschitz constants. Assume both
trajectories satisfy the stated nonautonomous recurrence, the nonlinear
term obeys the per-step bound with `Lx n,Ly n ≥ 0`, the resolved
history discrepancy is bounded by `δ n ≥ 0`, and the initial
unresolved discrepancy is at most `D₀ ≥ 0`. The theorem bounds every
finite-time unresolved discrepancy by the recursively accumulated
envelope with feedback factor `|A n|+Ly n` and input gain
`|B n|+Lx n`. No uniform contraction assumption is needed on a
finite horizon. This is a discrete nonautonomous Grönwall estimate,
not a continuous-time Volterra result.

**UNVERIFIED:** pushed to `main`; Muse's Lean 4.19.0 build is pending.
No local build or GitHub Actions were run.

## Section 12: kernel characterization for a positively weighted finite graph (2026-12-26)

Added `finiteWeightedGraphP123Laplacian_eq_zero_iff_constant` to
`CRPCRD/FiniteGraphSchrodingerPropagation.lean`. For a finite graph,
assuming every off-diagonal coupling is strictly positive, the theorem
proves that a vector is annihilated by the weighted graph Laplacian
exactly when it is constant across all vertices. The forward direction
uses the Dirichlet-energy identity and nonnegativity of every edge term;
strict positivity of off-diagonal weights then forces every pairwise
difference to vanish. The reverse direction is direct substitution.

The strict positivity premise is deliberately explicit and is stronger
than connectedness of a general sparse graph: this theorem covers the
complete positive-weight case only. It does not claim the kernel
characterization for arbitrary connected weighted graphs, nor a
spectral-gap or continuum result.

**UNVERIFIED:** the Lean declaration and this audit update have been
pushed to `main`; Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending.
No local build or GitHub Actions were run.


## Section 12: kernel characterization on arbitrary finite weighted graphs (2026-12-26)

Added `finiteWeightedGraphP123Laplacian_eq_zero_iff_edgewise_constant`.
For any finite undirected weighted graph with symmetric nonnegative
couplings, the Laplacian kernel consists exactly of functions equal
across every pair whose coupling is strictly positive. The proof uses
the Dirichlet-energy identity and nonnegativity to show each
edge-energy term vanishes; conversely, each positive-weight edge has
zero difference, while zero-weight pairs contribute nothing.

Unlike the complete-positive-weight special case, this theorem makes
no connectedness or completeness assumption. It characterizes
constancy separately on positive-coupling components; it does not
identify those components with graph-theoretic paths, prove a
spectral-gap estimate, or establish a continuum limit.

**UNVERIFIED:** the Lean declaration and this audit update have been
pushed to `main`; Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending.
No local build or GitHub Actions were run.



## Section 12: componentwise kernel characterization for sparse finite graphs (2026-12-26)

Added `FiniteWeightedGraphP123PositiveConnected`, the finite-chain
relation generated by strictly positive coupling pairs, and
`finiteWeightedGraphP123Laplacian_eq_zero_iff_constant_on_components`.
For every existing finite weighted graph with symmetric nonnegative
couplings, the theorem identifies the Laplacian kernel exactly with
functions constant along every finite chain of positive-weight edges.
It follows from the Dirichlet-energy kernel criterion; no completeness,
global connectedness, or uniform positive lower bound is assumed.
The relation describes the components directly by positive coupling,
without requiring an additional graph-connectivity API.

**Scope:** this is a finite sparse-graph component characterization.
It does not prove a quantitative spectral gap, a Poincaré constant, or
a continuum limit.

**UNVERIFIED:** code and audit pushed to `main`; Muse build pending.
No local build or GitHub Actions were run.



## §16: exact computational support of the finite paired singlet (2026-12-26)

Added `finiteQubitStandardPairingSinglet_ne_zero_iff` to
`FiniteQubitTensorSU2Action.lean`. For the standard adjacent pairing
on (2k) qubits, a computational-basis coefficient is nonzero exactly
when every pair ((2j,2j+1)) contains opposite bits. This identifies
the support of the state explicitly, complementing the existing
zero-or-one squared-magnitude theorem: on that support the coefficient
is necessarily (+1) or (-1), and outside it the coefficient is zero.

The result assumes the fixed adjacent-pairing convention in the
existing definition. It is a finite coordinate support theorem; it
does not classify all SU(2)-invariant vectors or prove that these
vectors span the full invariant subspace.

**UNVERIFIED:** code and audit pushed to `main`; Muse's Lean 4.19.0 /
Mathlib 4.19.0 build is pending. No local build or GitHub Actions were run.



## §16: exact finite norm of the standard paired singlet (2026-12-26)

Muse confirmed the preceding support theorem
`finiteQubitStandardPairingSinglet_ne_zero_iff` at commit
`2405619` (target module succeeded, exit 0, zero errors).

Added `finiteQubitStandardPairingSinglet_sum_normSq` to
`CRPCRD/FiniteQubitTensorSU2Action.lean`. For the unnormalized
standard adjacent-pairing singlet on (2k) qubits, it proves that the
sum of squared magnitudes of all computational-basis coefficients is
exactly (2^k). The proof reindexes the full bit-string sum into
independent adjacent-pair sums; each pair has precisely two nonzero
coefficients, each of squared magnitude one. Thus the exact norm
squared is derived rather than assumed, and the normalized vector has
normalization factor (2^{-k/2}).

**Assumptions:** only the existing finite adjacent-pairing definition
and finite bit-string basis; no additional physical premise or
normalization hypothesis is introduced. This is a finite norm identity,
not a classification of the full SU(2)-invariant subspace.

**UNVERIFIED:** the new theorem is pushed to `main`; Muse's
Lean 4.19.0 / Mathlib 4.19.0 build is pending. No local build or
GitHub Actions were run.


## §16: exact cardinality of the finite paired-singlet computational support (2026-12-26)

Added `finiteQubitStandardPairingSinglet_support_card` to
`CRPCRD/FiniteQubitTensorSU2Action.lean`. For the unnormalized
standard adjacent-pairing singlet on (2k) qubits, exactly (2^k)
computational-basis strings have nonzero coefficients. The proof
combines the previously established zero-or-one squared coefficient
norm with the exact total squared norm (2^k), identifying the norm
sum with the cardinality of the support.

**Assumptions:** the existing finite adjacent-pairing definition and
the finite computational basis only. No normalization, additional
physical premise, or continuum assumption is introduced. This counts
the support of this particular product-singlet vector; it does not
classify the full SU(2)-invariant subspace or count all noncrossing
pairings.

**UNVERIFIED:** code and this audit entry have been pushed to `main`;
Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending. No GitHub
Actions were run.


## Section 12: local finite weighted-graph maximum principle (2026-12-26)

Added `finiteWeightedGraphP123Laplacian_maximum_principle` to
`CRPCRD/FiniteGraphSchrodingerPropagation.lean`. If a vertex is a
global maximum of a real-valued function and the weighted graph
Laplacian vanishes at that vertex, then every vertex joined directly
to it by a strictly positive coupling has the same value.

**Assumptions:** the existing finite graph structure supplies
nonnegative weights; the chosen vertex is a global maximum; the
Laplacian is zero at that vertex; and the conclusion is restricted to
its strictly positive-weight neighbors. The proof uses the vanishing
weighted sum and nonnegativity of each summand to force each such
neighbor term to vanish.

**Scope correction:** the earlier claim of constancy throughout the
entire positive-weight connected component was too strong. Harmonicity
at the initial maximum vertex does not imply harmonicity at other
vertices in that component. The theorem therefore makes only the
one-edge adjacency conclusion; no propagation along arbitrary paths
is claimed. This is a local finite graph statement, not a continuum
elliptic maximum principle.

**VERIFIED:** Muse confirmed the corrected declaration at commit
`56cce28` (module `CRPCRD.FiniteGraphSchrodingerPropagation`,
exit 0, zero errors). No GitHub Actions were run.


## §8: finite partial trace on elementary tensor-product operators (2026-12-26)

Added `finiteGeneralPartialTraceRight_kronecker` to
`CRPCRD/FiniteGeneralPartialTrace.lean`. For arbitrary finite index
types A and D and arbitrary complex matrices M on A and N on D, the
partial trace over D of their Kronecker product is exactly
`(Matrix.trace N) • M`. This gives the expected action of the partial
trace on elementary tensor-product operators.

**Assumptions:** only finite coordinate index types and the existing
Kronecker-product/partial-trace definitions. M and N need not be
positive, self-adjoint, or normalized. This is a finite matrix identity;
it does not assert an infinite-dimensional trace-class result or a
continuum quantum-channel theorem.

**VERIFIED:** Muse confirmed the target module
`CRPCRD.FiniteGeneralPartialTrace` at commit `bf170ce`
(exit 0, zero errors). The proof correction was pushed at
`f9a2db0`. No GitHub Actions were run.


## §8: retained-factor bimodule law for the general finite partial trace (2026-12-26)

Added `finiteGeneralPartialTraceRight_lift` and
`finiteGeneralPartialTraceRight_bimodule` to
`CRPCRD/FiniteGeneralPartialTrace.lean`. For arbitrary finite complex
matrices L and R acting on the retained factor and an arbitrary joint
matrix M, the partial trace of
`(L ⊗ I) M (R ⊗ I)` equals
`L (partialTrace_D M) R`.

**Assumptions:** only finite index types and the explicitly defined
identity action on the discarded factor. No positivity, self-adjointness,
invertibility, or normalization assumptions are imposed. This is the
finite-dimensional retained-system bimodule property; it does not
establish an infinite-dimensional trace-class result.

**UNVERIFIED:** initially pushed at `8996dbd`; Muse reported that
the lift definition and theorem were outside the section carrying the
finite-index assumptions. After the first move at `416dd55`, a stray
`end` still closed the section before the lift declaration. That
`end` was removed at `3ea7ccd`, leaving the section-closing `end`
and `end CRPCRD` at the file end. Muse then reported a no-progress
`simp_rw` at line 157; that command was removed at `8b03286`.
Muse then reported that the final `simp` block at lines 157-158
also made no progress because the preceding `simp` had closed the goal;
that redundant block was removed at `2c23069`. Muse then reported
unsolved goals after the broad `simp`; its verified `simp only` rewrite
was applied at `9f1df27`. Muse then identified the missing finite
product-sum expansion and index-sum exchange; its verified full proof
was applied at `1760501`. Awaiting Muse's Lean 4.19.0 / Mathlib 4.19.0
rebuild. No local build or GitHub Actions were run.


## Theorem 9.4: uniqueness of the finite implicit-midpoint update (2026-12-26)

Added `finiteModeCoupling_implicitMidpoint_unique` to
`CRPCRD/FiniteSpectralSectors.lean`. For a fixed initial finite mode
state, if two candidate next states both satisfy the same implicit-
midpoint equation for a skew-symmetric real coupling matrix, then the
two next states are equal. The proof uses cancellation of the
skew-symmetric quadratic form. No spectral block-diagonality, positivity
of spectral weights, or restriction on the real step size is required.

This establishes uniqueness conditional on a solution satisfying the
update equation; it does not establish existence or provide a numerical
solver. The result is finite-dimensional and discrete-time, and does
not prove a continuum evolution theorem.

**UNVERIFIED:** pushed to `main`; Muse's Lean 4.19.0 / Mathlib 4.19.0
build is pending. No local build or GitHub Actions were run.


Proof-structure follow-up: the uniqueness proof was refined in code
commit `657909` to expose the finite-sum linearity and the skew
quadratic cancellation explicitly. It remains **UNVERIFIED** pending
Muse's rebuild.


Muse reported four Lean errors for the finite implicit-midpoint
uniqueness theorem at audit commit `0157a73`. The proof was revised
according to Muse's verified corrections in code commit `1b4caad`
(hstep subtraction, sum-factor rewrites, removal of an unnecessary
congruence step, and the final coordinate-square argument).
The theorem remains **UNVERIFIED** until Muse rebuilds this revision.

## Theorem 9.4: finite implicit-midpoint uniqueness verified (2026-12-26)

Muse confirmed `finiteModeCoupling_implicitMidpoint_unique` in
`CRPCRD.FiniteSpectralSectors` at commit `88513a2` (module build
exit 0, zero errors). The result gives uniqueness conditional on the
implicit-midpoint update equation, under skew-symmetry alone; it does
not establish existence.

## §8: composition law for two finite partial traces (2026-12-26)

Added `finiteGeneralPartialTraceRight_prod` to
`CRPCRD/FiniteGeneralPartialTrace.lean`. For finite index types
A, D, and E and an arbitrary complex matrix on
A × (D × E), tracing out E first and then D gives exactly the same
matrix as tracing out the combined discarded factor D × E. The
re-association of the triple product coordinates is made explicit in
the theorem.

**Assumptions:** only finiteness and decidable equality of the three
coordinate types. The input matrix need not be positive, Hermitian, or
normalized. This is the finite-dimensional composition law for partial
trace; it makes no claim about infinite-dimensional trace-class
operators.

**UNVERIFIED:** the theorem was pushed to `main` in code commits
`2117f79` and `186609f` (the latter corrects the explicit
re-association map). Lean 4.19.0 / Mathlib 4.19.0 verification is
pending. No local build or GitHub Actions were run.


## §9.4: 有限 skew-coupling implicit-midpoint resolvent の逆写像ノルム評価 (2026-12-26)

Added `finiteModeCoupling_implicitMidpoint_resolvent_norm_le` to
`CRPCRD/FiniteSpectralSectors.lean`. If a finite real vector (z)
solves (z-(τ/2)Vz=b), the theorem proves
(sum_i z_i^2lesum_i b_i^2). Thus the uniquely solvable
implicit-midpoint resolvent has a nonexpansive inverse in the
Euclidean norm.

**Assumptions:** finite coordinate index `Fin n), real entries,
skew-symmetry (V_{ij}=-V_{ji}), and the displayed solution equation.
There is no step-size restriction or spectral block assumption.
This is a finite-dimensional estimate; it does not assert an
infinite-dimensional operator-norm or continuum evolution bound.

**UNVERIFIED:** code pushed to `main` in commit
`083714fa9ed314473d18ece5dc78b208abfdaae4`. Muse's Lean 4.19.0 /
Mathlib 4.19.0 rebuild is pending. No local build or GitHub Actions
were run.


## §9.4: 有限 implicit-midpoint resolvent の forcing に関する非拡大的安定性 (2026-12-26)

Added `finiteModeCoupling_implicitMidpoint_resolvent_forcing_stability`
to `CRPCRD/FiniteSpectralSectors.lean`. For two finite solutions
`z₁,z₂` corresponding to forcing vectors `b₁,b₂`, it proves
`Σᵢ (z₁ᵢ-z₂ᵢ)² ≤ Σᵢ (b₁ᵢ-b₂ᵢ)²`. Thus perturbations in the
forcing cannot be amplified in Euclidean norm by the implicit-midpoint
resolvent. This is an input-stability estimate, not merely existence
or uniqueness of the linear solve.

**Assumptions:** finite real coordinate space, skew-symmetric real
coupling matrix, arbitrary real step size, and the two stated
implicit-midpoint solution equations. No spectral block condition,
positivity condition, or step-size restriction is imposed. The result
is finite-dimensional and does not claim a continuum operator estimate.

**UNVERIFIED:** code pushed to `main` in commit
`4f84b1781ce764003606a92722270f03d2440c57`. Muse's Lean 4.19.0 /
Mathlib 4.19.0 rebuild is pending. No local build or GitHub Actions
were run.


## Section 12: pinned coercivity estimate for a complete finite weighted graph (2026-12-26)

Added `finiteWeightedGraphP123Laplacian_pinned_coercivity` to
`CRPCRD/FiniteGraphSchrodingerPropagation.lean`. If every
off-diagonal coupling is bounded below by a common constant
`κ₀ > 0`, then the finite graph Dirichlet energy is at least
`(κ₀/2) * Σᵢ (xᵢ - xₐ)²` for every real state `x` and every
chosen anchor vertex `a`. Thus energy controls deviation from a
pinned value, not merely the kernel.

**Assumptions:** finite vertex set `Fin n`, symmetric
nonnegative graph weights from the existing graph structure, and a
uniform strictly positive lower bound on every off-diagonal weight.
This is a quantitative finite complete-graph estimate; it does not
claim a Poincare constant for arbitrary sparse connected graphs,
nor a continuum limit.

**UNVERIFIED:** code pushed to `main` in commit
`8159577f5a842204b071f57ceffdc85255d3e820`. Lean 4.19.0 /
Mathlib 4.19.0 verification is pending. No local build or GitHub
Actions were run.


## §8: 有限部分トレースにおける環境記録の直交性と干渉消失の同値条件 (2026-12-26)

Added `finiteGeneralPartialTraceRight_product_outer_eq_zero_iff_record_orthogonal`
to `CRPCRD/FiniteGeneralPartialTrace.lean`. For a factorized off-diagonal
rank-one operator, if both retained branch vectors are nonzero, its
partial trace vanishes exactly when the discarded record vectors have
zero overlap. This gives an exact finite criterion for complete
suppression of that coherence term by the discarded record.

**Assumptions:** finite coordinate types A and D; arbitrary complex
vectors x, y, e, f; and explicitly nonzero retained vectors x and y.
No normalization, positivity, or orthogonality assumption is imposed
on the record vectors. Their orthogonality is the theorem's conclusion
characterizing vanishing coherence.

**Scope:** factorized rank-one off-diagonal operators on finite
coordinate spaces only. This does not assert a general decoherence
theorem for arbitrary states, dynamics, or infinite-dimensional
environments.

**UNVERIFIED:** code pushed to `main` in commit `e57cc9a`. Muse's
Lean 4.19.0 / Mathlib 4.19.0 build is pending. No local build or
GitHub Actions were run.

---


## §8: 合成に関する有限 Kraus instrument の閉性 (2026-12-26)

Added `finiteGeneralKrausInstrumentCompose` to
`CRPCRD/FiniteGeneralKrausInstrument.lean`. Given two finite
Kraus instruments on the same finite state-coordinate space, with
the first instrument applied before the second, their sequential
composition is represented as a finite Kraus instrument. The
composite outcome and Kraus labels are Cartesian products, and each
composite Kraus operator is the second operator multiplied by the
first. The completeness proof is intended to follow by applying the
second instrument's completeness identity between the first
instrument's adjoint and operator.

**Assumptions:** both instruments have finite outcome and Kraus-index
types with decidable equality, act on the same finite coordinate type,
and satisfy their explicit Kraus-completeness identities. No
positivity, state normalization, or rank restriction is added.

**Scope:** algebraic closure under sequential composition for finite
matrix Kraus instruments. This does not assert an infinite-dimensional
instrument-composition theorem or a unitary dilation.

**UNVERIFIED:** code and this audit entry pushed to `main`; Muse's
Lean 4.19.0 / Mathlib 4.19.0 build is pending. No local build or
GitHub Actions were run.


## §8: 有限 Kraus instrument の結果別 Schrödinger–Heisenberg 双対性 (2026-12-26)

Added `finiteGeneralKrausInstrumentSelectiveHeisenbergApply` and
`finiteGeneralKrausInstrumentSelectiveApply_trace_pairing` to
`CRPCRD/FiniteGeneralKrausInstrument.lean`. For each fixed outcome
k, the trace pairing of its selective Schrödinger operation with an
arbitrary observable equals the pairing of the input matrix with the
outcome's Heisenberg adjoint. Unlike the existing nonselective
duality, this identity retains the selected outcome branch.

**Assumptions:** finite state, outcome, and Kraus-index types with
decidable equality, as encoded by the existing instrument structure.
The theorem accepts arbitrary complex input and observable matrices.
No positivity, Hermiticity, trace-one normalization, or
nonzero-outcome-probability assumption is imposed.

**Scope:** finite-dimensional outcome-resolved matrix maps only.
No infinite-dimensional trace-class or continuum instrument theorem
is claimed.

**UNVERIFIED:** code and this audit entry pushed to `main`;
Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending. No local build
or GitHub Actions were run.


## §8: sequential finite Kraus outcome probability marginalization (2026-12-26)

Added `finiteGeneralKrausInstrumentSequentialOutcomeProbability_marginal`
to `CRPCRD/FiniteGeneralKrausInstrument.lean`. For two sequential
finite instruments, summing the joint probabilities over every
second-stage outcome recovers the probability of the selected
first-stage outcome. The identity is stated for the original
unnormalized first-stage branch, so it remains valid even when that
branch has zero probability; no conditional-state division is used.

**Assumptions:** both instruments satisfy their existing finite
Kraus-completeness identities; outcome and Kraus-index types are finite
with decidable equality; the input is an existing finite density state.
No full-rank, nonzero-branch, or additional normalization assumption
is added.

**Scope:** finite-dimensional sequential instruments and discrete
outcome marginalization only. No continuous-outcome or
infinite-dimensional instrument theorem is claimed.

**UNVERIFIED:** code and this audit entry are pushed to `main`;
Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending. No local build
or GitHub Actions were run.


## §8: 有限 Kraus instrument の逐次合成における第一段階結果の周辺化 (2026-12-26)

Added `finiteGeneralKrausInstrumentSequentialFirstOutcomeProbability_marginal`
to `CRPCRD/FiniteGeneralKrausInstrument.lean`. Summing the joint
probabilities over all first-stage outcomes gives the probability of
a fixed second-stage outcome after applying the first instrument
nonselectively. This complements the second-stage marginalization
identity and makes explicit which intermediate outcome information
is discarded.

**Assumptions:** both instruments satisfy their existing finite
Kraus-completeness identities; outcome and Kraus-index types are
finite with decidable equality; and the input is a finite density
state. No invertibility, nonzero-branch, or additional normalization
assumption is imposed.

**Scope:** finite-dimensional matrix instruments with discrete
outcomes only. No continuous-outcome or infinite-dimensional
instrument theorem is claimed.

**UNVERIFIED:** code and audit entry pushed to `main`; Muse's
Lean 4.19.0 / Mathlib 4.19.0 build is pending. No local build or
GitHub Actions were run.


## §9.4: 有限 skew-coupling implicit-midpoint のユークリッドノルム保存 (2026-12-26)

Added `finiteModeCoupling_implicitMidpoint_normSq_eq` to
`CRPCRD/FiniteSpectralSectors.lean`. Every solution of the finite
implicit-midpoint update preserves the Euclidean squared norm exactly.
The result does not require spectral block-diagonality or a restriction
on the real step size.

**Assumptions:** finite real coordinate space `Fin n`, a
skew-symmetric real coupling matrix, and the stated coordinatewise
implicit-midpoint update equation. No existence premise is hidden:
the theorem is conditional on a candidate `xNext) satisfying that
equation. No positivity or spectral decomposition assumption is used.

**Scope:** exact norm conservation for finite-dimensional,
discrete-time updates only; no continuum evolution or infinite-
dimensional operator result is claimed.

**UNVERIFIED:** code and audit entry pushed to `main`; Muse's Lean
4.19.0 / Mathlib 4.19.0 build is pending. No local build or GitHub
Actions were run.


## Section 12: finite weighted-graph Dirichlet-energy upper bound (2026-12-26)

Added `finiteWeightedGraphP123Laplacian_energy_upper_bound` to
`CRPCRD/FiniteGraphSchrodingerPropagation.lean`. For every real
field on a finite weighted graph whose couplings are uniformly bounded
above by K, the Laplacian quadratic form is at most
`2 * K * n * Σᵢ xᵢ²`. This supplies an explicit finite-dimensional
upper bound complementary to the existing coercive lower estimates.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric,
nonnegative graph couplings; an explicit `0 ≤ K` and pointwise
uniform upper bound `κ(i,j) ≤ K); and an arbitrary real field.
No connectedness, positive lower bound, mean-zero condition, or
continuum limit is assumed.

**Scope:** a finite-dimensional quadratic-form bound only. It does
not claim a sharp operator norm or an infinite-dimensional estimate.

**UNVERIFIED:** code and this audit entry pushed to `main`; Muse's
Lean 4.19.0 / Mathlib 4.19.0 build is pending. No local build or
GitHub Actions were run.


## 有限重み付きグラフ resolvent の L² 安定性評価 (2026-12-27)

Added `finiteWeightedGraphP123Laplacian_resolvent_l2_bound` to
`CRPCRD/FiniteGraphSchrodingerPropagation.lean`. For a solution of
`(c I + L)x = f` with `c > 0`, the theorem proves
`c² Σᵢ xᵢ² ≤ Σᵢ fᵢ²`. The argument combines the exact resolvent
energy identity, nonnegativity of the weighted Dirichlet energy, and
finite Cauchy–Schwarz. This is an L² stability estimate, not merely
a coordinatewise maximum-norm bound.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric,
nonnegative weighted-graph structure; `c > 0`; real fields `x,f`;
and the explicit coordinatewise resolvent equation. No connectedness,
uniform positive lower edge-weight bound, or separate existence
premise is required. The statement is conditional on a candidate
solution.

**Scope:** finite-dimensional Euclidean L² stability for the shifted
graph resolvent. It does not claim an infinite-dimensional operator
bound or a continuum resolvent theorem.

**UNVERIFIED:** code commit `7847003` and this audit entry are pushed
to `main`; Muse's Lean 4.19.0 / Mathlib 4.19.0 module build is
pending. No local build or GitHub Actions were run.


## 有限 column-stochastic evolution の L¹ / total-variation contraction (2026-12-27)

Added `finiteStochasticEvolution_l1_contraction` to
`CRPCRD/FiniteStochasticEvolution.lean`. For any two finite
probability states `ρ` and `σ`, and any column-stochastic kernel
`K`, the theorem proves that the sum of absolute coordinate
differences after one stochastic step is no larger than before:
`Σᵢ |(Kρ)ᵢ − (Kσ)ᵢ| ≤ Σⱼ |ρⱼ − σⱼ|`.
Thus the finite Markov evolution is nonexpansive in total variation
(the conventional factor 1/2 cancels on both sides). The proof uses
the triangle inequality, nonnegative transition weights, and unit
column sums.

**Assumptions:** finite state space `Fin n`; the existing
`FiniteStochasticKernel` with nonnegative entries and column sums
equal to one; and two existing `FiniteProbabilityState` values.
No irreducibility, reversibility, strictly positive transition
probabilities, or stationary distribution is assumed.

**Duplicate check:** grep searched the exact proposed declaration
`finiteStochasticEvolution_l1_contraction` and semantic variants
for finite column-stochastic L¹ / total-variation contraction.
No matching theorem was found in the repository. Existing results
establish state preservation, composition, and associativity, but
not this distance-contraction estimate.

**UNVERIFIED:** code commit `245b36b` and this audit entry are
pushed to `main`. Muse's Lean 4.19.0 / Mathlib 4.19.0 build is
pending. No local build or GitHub Actions were run.


## 有限 column-stochastic kernel の符号付きベクトルに対する L¹ 非拡大性 (2026-12-27)

Added `finiteStochasticKernel_l1_operator_bound` to
`CRPCRD/FiniteStochasticEvolution.lean`. A finite column-stochastic
kernel contracts the ℓ¹ norm of every real vector, including signed
vectors with arbitrary total mass:
`Σᵢ |Σⱼ Kᵢⱼ xⱼ| ≤ Σⱼ |xⱼ|`.
This is the operator-norm form of the data-processing bound and
does not require the input to be a probability state or have zero
total mass.

**Assumptions:** finite coordinate type `Fin n`; the existing
`FiniteStochasticKernel`, whose entries are nonnegative and whose
columns sum to one; and an arbitrary real vector. No normalization,
positivity of the input vector, irreducibility, or reversibility is
assumed.

**Duplicate check:** searched the exact proposed declaration name
and semantic variants for ℓ¹ contraction of arbitrary signed vectors
under finite column-stochastic kernels. No matching theorem was
found. The existing `finiteStochasticEvolution_l1_contraction`
applies only to differences of probability states; this result gives
the full operator bound for arbitrary real vectors.

**UNVERIFIED:** code commit `232cd1c` and this audit entry are pushed
to `main`. Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending.
No local build or GitHub Actions were run.


## 有限 column-stochastic kernel の一様正下限制約による L¹ 厳密縮小 (2026-12-27)

Added `finiteStochasticKernel_l1_zeroMass_strict_contraction`
to `CRPCRD/FiniteStochasticEvolution.lean`. For a zero-total-mass
real vector, if every kernel entry is at least ε > 0, then
`‖Kx‖₁ ≤ (1 - nε) ‖x‖₁`. The proof subtracts the common
ε component from every entry; the common component vanishes because
the input has total mass zero, while the residual column sums are
exactly 1 - nε.

**Assumptions:** finite coordinate type `Fin n`; an existing
nonnegative column-stochastic kernel; a uniform lower bound
`0 < ε ≤ K.weight i j` for every pair; `nε ≤ 1`; and a real
input vector with `∑ j, x j = 0`. No irreducibility or
reversibility assumption is used. The result is the finite
Doeblin-type strict contraction estimate on the zero-mass subspace.

**Duplicate check:** searched the exact proposed declaration name
and semantic variants for strict ℓ¹ contraction of finite stochastic
kernels under a uniform positive entrywise lower bound. No matching
theorem was found. The existing arbitrary-vector ℓ¹ nonexpansive
bound has no strict factor and does not use a zero-mass hypothesis.

**UNVERIFIED:** code commits `1cf521c` (addition) and `d3ec008`
(proof factorization correction), plus this audit entry, are pushed
to `main`. Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending.
No local build or GitHub Actions were run.


## 一様正値な有限確率核の不変確率状態の一意性 (2026-12-27)

Added `finiteStochasticKernel_invariant_probability_unique` to
`CRPCRD/FiniteStochasticEvolution.lean`. If two finite probability
states are both fixed by the same column-stochastic kernel, and every
kernel entry has a common strictly positive lower bound, then the two
states are equal. The proof applies the strict ℓ¹ contraction on the
zero-mass subspace to their difference.

**Assumptions:** finite state space `Fin n`; the existing
nonnegative column-stochastic kernel; `ε > 0`; every entry is at
least `ε`; `n * ε ≤ 1` and explicitly `0 < n * ε`; and two
existing probability states satisfying their respective invariance
equations. The last positivity condition makes the contraction factor
strictly less than one. The theorem proves uniqueness only, not
existence of an invariant state or convergence of iterates.

**Duplicate check:** searched the exact proposed declaration and
semantic variants for uniqueness of invariant/stationary probability
states under strictly positive finite stochastic kernels. No matching
theorem was found. The existing L¹ contraction results do not state
invariant-state uniqueness.

**UNVERIFIED:** code commit `2e7b3b0` and this audit entry are pushed
to `main`; Muse's Lean 4.19.0 / Mathlib 4.19.0 module build is
pending. No local build or GitHub Actions were run.


## 有限一様正値確率核の不変状態への幾何収束評価 (2026-12-27)

Added `finiteStochasticEvolutionIterate` and
`finiteStochasticEvolutionIterate_l1_geometric_bound` to
`CRPCRD/FiniteStochasticEvolution.lean`. For a finite
column-stochastic kernel whose entries are uniformly bounded below
by ε > 0, the ℓ¹ distance between the m-step evolution of any
initial probability state and a supplied invariant probability state
is at most
`(1 - nε)^m` times the initial ℓ¹ distance. This upgrades the
one-step strict contraction and invariant-state uniqueness results
to an explicit finite-time geometric convergence estimate.

**Assumptions:** finite state space `Fin n`; the existing
nonnegative column-stochastic kernel; a uniform entrywise lower bound
ε > 0; `n * ε ≤ 1` and explicitly `0 < n * ε`; an arbitrary
initial finite probability state; and a supplied invariant finite
probability state. The invariant-state premise is explicit: this
result does not establish existence. It is a discrete finite-state
estimate only and makes no continuous-time or infinite-dimensional
claim.

**Duplicate check:** searched the exact declaration name
`finiteStochasticEvolutionIterate_l1_geometric_bound` and semantic
variants for iterated finite stochastic evolution, geometric ℓ¹
convergence, and Doeblin-type convergence to an invariant state.
No matching declaration or equivalent estimate was found. The
existing strict contraction is one-step, and the existing invariant
state theorem proves uniqueness but not convergence of iterates.

**UNVERIFIED:** code commit `5221ae0` and this audit entry are
pushed to `main`. Muse's Lean 4.19.0 / Mathlib 4.19.0 build is
pending. No local build or GitHub Actions were run.


## 有限一様正値確率核による任意2初期状態間の幾何的混合評価 (2026-12-27)

Added `finiteStochasticEvolutionIterate_l1_pairwise_geometric_contraction`
to `CRPCRD/FiniteStochasticEvolution.lean`. For any two initial
finite probability states, their distributions after m applications
of the same uniformly positive finite column-stochastic kernel have
ℓ¹ distance at most `(1 - nε)^m` times their initial ℓ¹ distance.
This is a pairwise loss-of-memory / mixing estimate: unlike the
existing convergence-to-invariant-state theorem, it does not assume
or choose a stationary state.

**Assumptions:** finite state space `Fin n`; the existing
nonnegative column-stochastic kernel; a uniform entrywise lower
bound `0 < ε ≤ K.weight i j`; `n * ε ≤ 1` and explicitly
`0 < n * ε`; and two arbitrary finite probability states.
No irreducibility or reversibility assumption is added beyond the
stated uniform positivity. This is a finite discrete-time estimate.

**Duplicate check:** searched the exact proposed name
`finiteStochasticEvolutionIterate_l1_pairwise_geometric_contraction`
and semantic variants for pairwise geometric contraction / mixing
of two iterated finite Markov distributions. No matching declaration
or equivalent pairwise estimate was found. The existing
`finiteStochasticEvolutionIterate_l1_geometric_bound` compares
one evolving state to a supplied invariant state and therefore has
a strictly narrower premise; it does not establish this two-start
bound.

**UNVERIFIED:** code commit `545d242` and this audit entry are
pushed to `main`. Muse's Lean 4.19.0 / Mathlib 4.19.0 build is
pending. No local build or GitHub Actions were run.


## 有限時間依存確率核列の一様幾何的混合評価 (2026-12-27)

Added `finiteStochasticEvolutionNonautonomousIterate` and
`finiteStochasticEvolutionNonautonomousIterate_l1_pairwise_geometric_contraction`
to `CRPCRD/FiniteStochasticEvolution.lean`. The transition kernel may
change at every discrete time step. If all kernels share one uniform
entrywise lower bound ε, then the L¹ distance between the evolutions
of any two initial probability states is at most
(1 - nε)^m times their initial distance after m steps. This extends
the homogeneous pairwise mixing estimate to nonautonomous finite
Markov evolution, without assuming a stationary distribution.

**Assumptions:** a fixed finite state space Fin n; at each time m, a
nonnegative column-stochastic kernel K m; one common ε > 0 satisfying
ε ≤ K m.weight i j for all m,i,j; nε ≤ 1 and 0 < nε; and two
arbitrary finite probability initial states. No time-homogeneity,
invariant state, reversibility, or stationarity is assumed.

**Duplicate check:** searched the exact declaration name and
semantically equivalent finite time-varying stochastic-kernel /
nonhomogeneous Markov-chain geometric L¹ contraction formulations.
No matching declaration was found. The existing homogeneous
pairwise theorem uses one fixed kernel and does not cover a changing
kernel sequence.

**UNVERIFIED:** code and this audit entry are pushed to `main`;
Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending. No local build
or GitHub Actions were run.


## 時刻ごとに異なる minorization に対する有限非自律混合評価 (2026-12-27)

Added `finiteStochasticEvolutionNonautonomousIterate_l1_time_dependent_geometric_contraction` to
`CRPCRD/FiniteStochasticEvolution.lean`. Unlike the preceding
common-lower-bound result, each time step may have its own minorization
constant ε m. The L¹ distance between two arbitrary initial
probability states is bounded after m steps by the initial distance
times `∏ r ∈ Finset.range m, (1 - n * ε r)`. Thus the estimate records
the accumulated contraction rather than replacing all stepwise bounds
by a single uniform minimum.

**Assumptions:** a fixed finite state space; a sequence of nonnegative
column-stochastic kernels K m; ε m > 0 and
ε m ≤ K m.weight i j for every m,i,j; n * ε m ≤ 1 and
0 < n * ε m for every m; and two arbitrary finite probability
initial states. No time-homogeneity, invariant distribution,
reversibility, or stationarity is assumed.

**Duplicate check:** searched the exact declaration name and
semantically equivalent time-dependent Doeblin/minorization product
bounds for nonhomogeneous finite Markov kernels. No matching
declaration was found. The existing nonautonomous theorem assumes a
single common ε and yields a constant-base power; this theorem allows
stepwise ε m and retains their full product.

**UNVERIFIED:** code and this audit entry are pushed to `main`;
Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending. No local build
or GitHub Actions were run.


## 有限重み付きグラフ resolvent の L¹ 絶対値入力評価 (2026-12-27)

Added `finiteWeightedGraphP123Laplacian_resolvent_l1_absolute_source_bound` to
`CRPCRD/FiniteGraphSchrodingerPropagation.lean`. If x solves
`(c I + L)x = f` and a comparison field z solves
`(c I + L)z = |f|`, the theorem proves
`c * Σᵢ |xᵢ| ≤ Σᵢ |fᵢ|`.
It combines the existing order-preserving resolvent comparison,
positivity for the absolute-source solution, and total-mass balance.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric,
nonnegative weighted-graph structure; c > 0; real fields x, z, f;
and both explicit coordinatewise resolvent equations. This is
conditional on the two candidate solutions; it does not assert
existence or invertibility. No connectedness or positive lower bound
on edge weights is required.

**Duplicate check:** searched the exact declaration name and
semantic variants for finite weighted-graph resolvent L¹ bounds and
absolute-source estimates. No matching theorem was found. Existing
L² stability, L∞ maximum-norm control, monotonicity, and total-mass
balance are distinct statements; none gives this L¹ estimate.

**UNVERIFIED:** code and this audit entry are pushed to `main`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending. No local build
or GitHub Actions were run.


## 有限重み付きグラフ Schrödinger resolvent の正値保存 (2026-12-27)

Added `finiteWeightedGraphP123Schrodinger_resolvent_nonneg` to
`CRPCRD/FiniteGraphSchrodingerPropagation.lean`. It extends the
existing shifted-Laplacian positivity principle to a nonconstant
on-site potential: if `(c + Vᵢ) > 0` at every vertex, the source
is pointwise nonnegative, and a candidate field satisfies
`(c I + V + L)x = f`, then `xᵢ ≥ 0` at every vertex.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric,
nonnegative weighted-graph structure; real `c` and pointwise strict
positivity `0 < c + G.potential i`; real fields `x,f`; a
pointwise nonnegative source; and the explicit coordinatewise
Schrödinger equation. No connectedness or uniform positive lower
edge-weight bound is required. The theorem is conditional on the
displayed solution and makes no existence claim.

**Duplicate check:** searched the exact proposed declaration name and
semantic variants for positivity preservation of a finite
weighted-graph Schrödinger resolvent with nonconstant on-site
potential. The existing resolvent nonnegativity theorem covers only
the constant-shift operator `c I + L`; the existing Schrödinger
quadratic-form and L² bounds do not imply or state this pointwise
order result. No equivalent declaration was found.

**UNVERIFIED:** code commit `e63de30` and this audit entry are
pushed to `main`. Muse's Lean 4.19.0 / Mathlib 4.19.0 build is
pending. No local build or GitHub Actions were run.

---


## 任意の有限完全ペアリング singlet の対角 SU(2) 不変性 (2026-12-27)

Added `finiteQubitDiagonalSU2Matrix_mulVec_siteRelabel` and
`finiteQubitPerfectPairingSinglet_invariant` to
`CRPCRD/FiniteQubitLadderOperators.lean`. The first theorem proves
that the componentwise diagonal action commutes with every finite site
permutation. The second applies this identity to the explicit
site-relabeling equivalence from an arbitrary oriented perfect pairing
to the standard adjacent pairing, proving that every such paired
singlet is fixed by every `FiniteQubitSU2` action.

**Assumptions:** a finite even number `2*k` of qubit sites; an existing
labelled, oriented perfect-pairing equivalence
`Fin k × Fin 2 ≃ Fin (2*k)`; and an arbitrary element of the existing
finite SU(2) matrix model. No noncrossing condition, middle-weight
restriction beyond the singlet's existing definition, or additional
physical premise is imposed.

**Duplicate check:** searched the exact proposed declaration name and
semantic variants for arbitrary perfect-pairing singlet invariance under
the diagonal SU(2) action. The existing
`finiteQubitStandardPairingSinglet_invariant` covers only the standard
adjacent pairing; the existing arbitrary-pairing results establish
E/F/H annihilation and site-relabelled coefficients, but not this
group-action invariance statement. No equivalent arbitrary-pairing
invariance theorem was found.

**Scope:** this proves that the constructed paired singlets belong to
the finite group-fixed subspace. It does not prove the converse that
the full group-fixed subspace equals the E/F/H common kernel, nor does
it claim a continuum or infinite-dimensional representation result.

**UNVERIFIED:** code commit `c40959b` and this audit entry are pushed
to `main`. Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending.
No local build or GitHub Actions were run.


## 有限 Schrödinger resolvent の連結グラフ上の強い正値保存 (2026-12-27)

Added `finiteWeightedGraphP123Schrodinger_resolvent_pos_of_connected`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. It strengthens
the existing nonnegative-solution theorem: if the source is
coordinatewise nonnegative and positive at at least one vertex, then
every candidate solution is strictly positive on the entire
positive-edge connected graph, even with a nonconstant on-site
potential.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric,
nonnegative edge weights; real on-site potential and pointwise
strict positivity `0 < c + G.potential i`; real fields `x,f`;
`f i ≥ 0` at every vertex and `f j > 0` for at least one vertex;
positive-weight connectivity between every pair of vertices; and
the explicit coordinatewise equation
`c*x i + (G.potential i*x i + Lx i) = f i`.
No uniform positive lower bound on positive edge weights is required.
The result is conditional on a candidate solution and makes no
existence or invertibility claim.

**Duplicate check:** before implementation, searched the exact
proposed declaration name and semantic variants for strict positivity
of finite weighted-graph Schrödinger resolvents with nonconstant
potential. No matching theorem was found. The existing
`finiteWeightedGraphP123Laplacian_resolvent_pos_of_connected`
covers only the zero-potential shifted Laplacian; the existing
`finiteWeightedGraphP123Schrodinger_resolvent_nonneg` proves only
nonnegativity and does not propagate strict positivity through
positive-edge connectivity.

**Scope:** finite, discrete, real-valued resolvent only. No
continuum, infinite-dimensional, or analytic Schrödinger claim.

**UNVERIFIED:** code commit `da61142` and this audit entry are
pushed to `main`. Muse's Lean 4.19.0 / Mathlib 4.19.0 build is
pending. No local build or GitHub Actions were run.


## 非定数ポテンシャルを持つ有限 Schrödinger resolvent の解の一意性 (2026-12-27)

Added `finiteWeightedGraphP123Schrodinger_resolvent_unique` to
`CRPCRD/FiniteGraphSchrodingerPropagation.lean`. For a fixed source,
any two candidate real solutions of the same finite Schrödinger
resolvent equation agree when the total diagonal coefficient
`c + G.potential i` is strictly positive at every vertex. The proof
applies the existing pointwise positivity-preservation theorem to the
difference of the two solutions and to its negative.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric,
nonnegative edge weights; real on-site potential and real `c`;
pointwise `0 < c + G.potential i`; two real fields `x,y` and a
common real source `f`; and both explicit coordinatewise equations
`c*x i + (G.potential i*x i + Lx i) = f i` and the corresponding
equation for `y`. No connectedness or uniform positive lower bound
on edge weights is required. The theorem is conditional on candidate
solutions and does not assert existence.

**Duplicate check:** searched the exact declaration name
`finiteWeightedGraphP123Schrodinger_resolvent_unique` and semantic
variants for uniqueness/injectivity of finite weighted-graph
Schrödinger resolvents with on-site potential. No matching theorem was
found. The existing `finiteWeightedGraphP123Laplacian_resolvent_unique`
covers only the constant-shift operator `c I + L`; the existing
Schrödinger result proves positivity preservation, not uniqueness for
the nonconstant-potential operator.

**Scope:** finite, discrete, real-valued resolvent only. No continuum
or infinite-dimensional operator theorem is claimed.

**UNVERIFIED:** code commit `0c75ded` and this audit entry are
pushed to `main`. Muse's Lean 4.19.0 / Mathlib 4.19.0 build is
pending. No local build or GitHub Actions were run.


## 有限 visibility-weighted ray 情報作用素の正定値性と横断被覆の同値 (2026-12-27)

Added `finiteVisibilityRayInformation_positiveDefinite_iff_coverage` to
`CRPCRD/FiniteMultiviewRayReconstruction.lean`. It proves the exact
necessary-and-sufficient finite geometric criterion: the visibility-
weighted information operator is strictly positive on every nonzero
displacement exactly when every nonzero displacement has a nonzero
transverse component in at least one view whose visibility is strictly
positive. This upgrades the existing sufficient implication from
coverage to positive definiteness to an equivalence, identifying the
precise degeneracy condition rather than relying only on the
two-nonparallel-ray sufficient test.

**Assumptions:** a finite index type `Fin n`; unit ray directions;
nonnegative visibility weights; and for each view a self-adjoint
precision map strictly positive on its transverse plane. No uniform
positive lower bound on visibility or precision is assumed. Views with
zero visibility do not contribute. The result is finite-dimensional
and concerns the information operator in Definition 6.3; it does not
claim a continuous-camera or probabilistic marginalization theorem.

**Duplicate check:** before implementation, searched the exact proposed
name `finiteVisibilityRayInformation_positiveDefinite_iff_coverage`
and semantic variants for equivalence between positive definiteness
and transverse coverage of visibility-weighted ray families. No
matching declaration was found. The existing
`finiteVisibilityRayInformation_positiveDefinite` proves only the
forward construction from coverage to positive definiteness, while
`finiteVisibilityRayCoverage_of_two_nonparallel` gives only a
sufficient geometric condition for coverage; neither proves the
converse or the equivalence.

**UNVERIFIED:** code commit `d5e7527` and this audit entry are pushed
to `main`. Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending.
No local build or GitHub Actions were run.


## 有限 Gaussian 情報作用素の逆共分散正定値性 (2026-12-27)

Added `finiteRayGaussianCovariance_positiveDefinite` to
`CRPCRD/FiniteMultiviewRayReconstruction.lean`. The inverse of a
strictly positive finite information operator has a strictly positive
quadratic form on every nonzero displacement. This establishes the
positive-definiteness property of the algebraic covariance operator,
in addition to its already formalized inverse and self-adjointness
identities.

**Assumptions:** the finite real vector space `Vec3`; a linear map
`H : Vec3 →ₗ[ℝ] Vec3`; and strict positivity
`0 < dot3 (H e) e` for every nonzero `e`. No separate
self-adjointness premise is needed for this quadratic-form conclusion.
The result concerns the inverse-information operator only; it does
not derive a Gaussian likelihood, a probability density, or
statistical independence.

**Duplicate check:** searched the exact declaration name and semantic
variants for positive definiteness of the inverse information /
finite Gaussian covariance operator. Existing declarations prove
the inverse identities and self-adjointness, but no equivalent
strictly-positive covariance quadratic-form theorem was found.

**UNVERIFIED:** code and this audit entry are pushed to `main`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending. No local build
or GitHub Actions were run.

## 有限 Schrödinger resolvent のシフト単調性（非定数ポテンシャル） (2026-12-27)

Added `finiteWeightedGraphP123Schrodinger_resolvent_shift_monotone`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. For one fixed
finite weighted graph with a possibly nonconstant on-site potential,
if (c \le d), both total diagonal coefficients are positive, and
the common source is nonnegative, then the solution at shift (d)
is pointwise no larger than the solution at shift (c). This extends
the existing constant-potential-free Laplacian shift comparison to
the finite Schrödinger operator.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric,
nonnegative weighted-graph structure and its fixed real potential;
(c \le d) and (0 < c + G.potential i) at every vertex (which
also implies positivity at shift (d)); a common pointwise
nonnegative source; and candidate fields satisfying both explicit
coordinatewise equations. No connectedness or uniform positive lower
edge-weight bound is required. The theorem is conditional on both
candidate solutions and makes no existence claim.

**Duplicate check:** searched the exact proposed declaration name and
semantic variants for shift monotonicity of a finite Schrödinger
resolvent with a nonconstant on-site potential. The existing
`finiteWeightedGraphP123Laplacian_resolvent_shift_monotone` treats
only the operator (cI+L), while
`finiteWeightedGraphP123Schrodinger_resolvent_nonneg` supplies
positivity preservation but does not compare two shifts. No
equivalent declaration was found in the source.

**UNVERIFIED:** code and this audit entry are pushed to `main`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending. No local build
or GitHub Actions were run.

## 非定数ポテンシャルを持つ有限 Schrödinger resolvent の L¹ 絶対値入力評価 (2026-12-27)

Added `finiteWeightedGraphP123Schrodinger_resolvent_l1_absolute_source_bound` to
`CRPCRD/FiniteGraphSchrodingerPropagation.lean`. If x solves the
finite Schrödinger equation with source f and z solves the same
operator equation with source |f|, positivity preservation applied
to the two comparison differences proves |xᵢ| ≤ zᵢ. Summing the
comparison and using cancellation of the symmetric graph Laplacian
gives the quantitative estimate
`μ * Σᵢ |xᵢ| ≤ Σᵢ |fᵢ|`, where μ is a pointwise lower bound for
the total diagonal coefficient c + G.potential i.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric,
nonnegative weighted-graph structure and real on-site potential;
`μ > 0` and `μ ≤ c + G.potential i` at every vertex; real fields
x,z,f; and both explicit coordinatewise equations, including the
comparison equation with source |f|. The result is conditional on
both candidate solutions and asserts neither existence nor
invertibility. No connectedness or positive lower bound on edge
weights is required.

**Duplicate check:** searched the exact proposed declaration name
and semantic variants for L¹ absolute-source domination of finite
Schrödinger resolvents with nonconstant potential. The existing
`finiteWeightedGraphP123Laplacian_resolvent_l1_absolute_source_bound`
is for the zero-potential operator cI+L; the existing
Schrödinger positivity and uniqueness results do not state an L¹
estimate. No equivalent declaration was found.

**UNVERIFIED:** code and this audit entry are pushed to `main`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending. No local build
or GitHub Actions were run.



## 非定数ポテンシャルを持つ有限 Schrödinger resolvent の L² 摂動安定性 (2026-12-27)

Added `finiteWeightedGraphP123Schrodinger_resolvent_l2_difference_bound` to
`CRPCRD/FiniteGraphSchrodingerPropagation.lean`. For two candidate
solutions of the same finite weighted-graph Schrödinger operator with
a fixed, possibly nonconstant on-site potential, the theorem proves
`μ² Σᵢ (xᵢ-yᵢ)² ≤ Σᵢ (fᵢ-gᵢ)²` whenever the total diagonal
coefficient `c + G.potential i` is bounded below by `μ > 0).
It is a quantitative source-to-solution stability estimate.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric,
nonnegative weighted-graph structure and its fixed real on-site
potential; `μ > 0` and `μ ≤ c + G.potential i` at every vertex;
real fields `x,y,f,g`; and both explicit coordinatewise equations
for the same operator and shift. The result is conditional on both
candidate solutions; it asserts neither existence nor invertibility.
No connectedness or positive lower bound on edge weights is required.

**Duplicate check:** searched the exact proposed declaration name,
the Schrödinger-resolvent L² declarations, and semantic variants for
two-solution/source-difference stability with nonconstant potential.
No matching declaration was found. The existing
`finiteWeightedGraphP123Laplacian_resolvent_l2_difference_bound`
covers only the zero-potential shifted Laplacian, while
`finiteWeightedGraphP123Schrodinger_resolvent_l2_bound` is a
single-solution estimate and does not compare two sources.

**UNVERIFIED:** code commit `e555f5b` and this audit entry are pushed
to `main`. Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending.
No local build or GitHub Actions were run.


## 非定数ポテンシャルを持つ有限 Schrödinger resolvent の最大値ノルム評価 (2026-12-27)

Added `finiteWeightedGraphP123Schrodinger_resolvent_abs_bound` to
`CRPCRD/FiniteGraphSchrodingerPropagation.lean`. If the total
diagonal coefficient `c + G.potential i` is bounded below by
`μ > 0` and the source satisfies `|f i| ≤ M`, then every
coordinate of a candidate solution satisfies `|x i| ≤ M / μ`.
The proof compares the solution and its negative with constant
barriers using the finite Schrödinger positivity principle.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric,
nonnegative weighted-graph structure and fixed real on-site
potential; `μ > 0` and `μ ≤ c + G.potential i` at every vertex;
a real bound `M` and the pointwise source bound `|f i| ≤ M`;
real fields `x,f`; and the explicit coordinatewise Schrödinger
equation. The theorem is conditional on the candidate solution and
asserts neither existence nor invertibility. No connectedness or
positive lower bound on edge weights is required. The empty vertex
case is handled separately.

**Duplicate check:** before implementation, searched the exact name
`finiteWeightedGraphP123Schrodinger_resolvent_abs_bound` and
semantic variants for a maximum-norm / L∞ bound for the finite
Schrödinger resolvent with nonconstant potential. No equivalent
declaration was found. The existing
`finiteWeightedGraphP123Laplacian_resolvent_abs_bound` covers only
the zero-potential shifted Laplacian; the Schrödinger L¹ and L²
bounds control different norms and do not state this coordinatewise
maximum estimate.

**UNVERIFIED:** code and this audit entry are pushed to `main`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending. No local build
or GitHub Actions were run.


## 有限制御相互作用における部門別観測量の保存 (2026-12-27)

Added `finiteControlledInteraction_conservedBlockObservable` to
`CRPCRD/FiniteControlledInteractionExponential.lean`. It proves
that a block-diagonal observable is conserved by the full controlled
interaction propagator when, in every pointer sector, its block is
Hermitian and commutes with the environment Hamiltonian. The
observable may be different in each sector; the result assembles
these sectorwise conditions into one full-space Heisenberg
conservation identity.

**Assumptions:** finite environment and pointer coordinate types as
in `FiniteControlledInteractionData`; nonzero real `D.hbar`;
the existing real coupling and pointer eigenvalues; a family of
finite complex observable matrices `O i`; sectorwise Hermiticity
`(O i)ᴴ = O i`; and sectorwise commutation
`D.environment * O i = O i * D.environment`. The evolution time
is any real `t`, with the physical time scaling `t / D.hbar`.
No spectral nondegeneracy, initial-state restriction, or
infinite-dimensional claim is included.

**Duplicate check:** before implementation, searched the exact name
`finiteControlledInteraction_conservedBlockObservable` and
semantic variants for conservation of sector-dependent block
observables under a finite controlled interaction exponential. No
equivalent declaration was found. The generic
`finiteHermitianHamiltonian_conservedObservable` handles a single
full-space commuting pair but does not assemble the sectorwise
conditions for this controlled block structure.

**UNVERIFIED:** code commit `e7689b4` and this audit entry are
pushed to `main`. Muse's Lean 4.19.0 / Mathlib 4.19.0 build is
pending. No local build or GitHub Actions were run.


## 有限直交射影族の不完全 coarse-graining に対する Born 重み上界 (2026-12-27)

Added `finiteCoordinateProjector_finite_coarse_graining_weight_le_input`
to `CRPCRD/FiniteProjectorRangeOrthogonality.lean`. The sum of the
Born weights of any selected finite family of pairwise orthogonal
projective outcomes is at most the input weight, even when the selected
family is incomplete. For a normalized input this gives an upper bound
of one for every coarse-grained event, without assuming that the
selected outcomes exhaust the space.

**Assumptions:** finite outcome and coordinate types; each outcome is
a self-adjoint idempotent complex-linear projector; distinct outcomes
have zero ordered product; an arbitrary finite selected subset; and
an arbitrary input vector. Completeness and input normalization are
not required for the homogeneous inequality. This is a finite
coordinate projective-measurement result only.

**Duplicate check:** searched the exact proposed declaration name and
semantic variants for an upper bound on the total Born weight of an
incomplete finite orthogonal projector family. The existing
`finiteCoordinateProjector_coarse_graining_weight` gives the exact
sum identity for the merged branch, and
`finiteCoordinateProjector_branch_weight_le_input` bounds one
projector branch; neither states the aggregate bound for an arbitrary
selected family. No equivalent declaration was found.

**UNVERIFIED:** code commit `83f61d4` and this audit entry are pushed
to `main`. Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending.
No local build or GitHub Actions were run.


## 有限混合 spectrum-broadcast の coarse-grained 全 fragment consensus (2026-12-27)

Added `finiteSpectrumBroadcastDensity_coarseGrained_allFragmentConsensus` to
`CRPCRD/FinitePointerSpectrumBroadcast.lean`. For any selected
finite set of pointer branches, every fragment's coarse-grained
support-projector event has the same conditional indicator on each
branch. The product of these fragment readout probabilities therefore
reconstructs the total classical weight of the selected branch set.
This strengthens the existing single-branch all-fragment consensus
and the one-fragment coarse-grained readout to a joint coarse-grained
event statement.

**Assumptions:** finite branch and fragment types, with a nonempty
fragment type; nonnegative normalized branch weights; finite-dimensional
trace-one mixed record states; pairwise orthogonal self-adjoint
idempotent support projectors; and left/right support of each branch
record on its corresponding projector. No purity, rank-one support,
or completeness of the projectors is assumed. This is a finite matrix
statement only.

**Duplicate check:** searched the exact proposed declaration name and
semantic variants for coarse-grained consensus across all fragments.
The existing `finiteSpectrumBroadcastDensity_allFragmentConsensus`
handles one branch label at a time, while
`finiteSpectrumBroadcastDensity_coarseGrained_readout` handles an
arbitrary selected branch set on one fragment only. No theorem combining
arbitrary coarse-graining with the product readout across all fragments
was found.

**UNVERIFIED:** code commit `1e65d7a`
and this audit entry are pushed to `main`. Muse's Lean 4.19.0 /
Mathlib 4.19.0 build is pending. No local build or GitHub Actions
were run.


## coarse-grained all-fragment consensus proof correction (2026-12-27)

Muse reported a type mismatch at line 470 in
`finiteSpectrumBroadcastDensity_coarseGrained_allFragmentConsensus`.
Changed the successful-membership branch from `simpa using` to
`simpa [hk] using`. The theorem statement and assumptions are unchanged.

**UNVERIFIED:** correction code commit `e388a6e`
is pushed to `main`; awaiting Muse rebuild. No local build or GitHub
Actions were run.

## 有限 Kraus 測定の逐次合成に対する Heisenberg 描像の反変合成則 (2026-12-27)

Added `finiteGeneralKrausInstrumentHeisenbergApply_compose` to
`CRPCRD/FiniteGeneralKrausInstrument.lean`. For sequential finite
instruments M then N, the Heisenberg map of the composite equals the
Heisenberg map of M applied to the Heisenberg image under N. This is
the order-reversing adjoint counterpart of the existing
Schrödinger-picture composition theorem.

**Assumptions:** finite outcome and Kraus-index types; two existing
finite Kraus instruments M and N satisfying their completeness
identities; arbitrary complex observable matrix Y. No positivity,
Hermiticity, or normalization assumption is imposed on Y. The result
is finite-dimensional and makes no infinite-dimensional or
continuous-outcome claim.

**Duplicate check:** searched the exact proposed name
`finiteGeneralKrausInstrumentHeisenbergApply_compose` and semantic
variants for the Heisenberg-picture composition law of sequential
finite Kraus instruments. Existing
`finiteGeneralKrausInstrumentApply_compose` proves the
Schrödinger-picture order, and
`finiteGeneralKrausInstrumentApply_trace_pairing` gives
Schrödinger-Heisenberg trace duality, but no theorem states the
Heisenberg composition identity itself.

**UNVERIFIED:** implementation code commit `756999c` and this
audit entry are pushed to `main`. Muse's Lean 4.19.0 /
Mathlib 4.19.0 rebuild is pending. No local build or GitHub Actions
were run.


## 時刻依存 minorization を持つ有限非自律確率発展の指数収縮評価 (2026-12-27)

Added `finiteStochasticEvolutionNonautonomousIterate_l1_exponential_contraction` to
`CRPCRD/FiniteStochasticEvolution.lean`. The existing product-form
finite-time contraction estimate is strengthened to an exponential
bound
`exp(-n * Σ_{r<m} ε_r)`. The minorization parameter may vary at
every step; no uniform positive lower bound across time is assumed.

**Assumptions:** finite state space `Fin n`; a sequence of
column-stochastic kernels; for each time r, every kernel entry is at
least `ε r > 0`, with `n * ε r ≤ 1); two normalized probability
states; and a finite horizon m. This is a finite discrete-time
statement. It makes no infinite-time convergence or continuous-time
claim.

**Duplicate check:** searched the exact declaration name and semantic
variants for exponential L¹ contraction under time-varying finite
minorization. The existing
`finiteStochasticEvolutionNonautonomousIterate_l1_time_dependent_geometric_contraction`
gives the product of stepwise factors, but no exponential-sum bound
was found. The new theorem only packages that product into a sharper
closed-form rate using `1 - x ≤ exp(-x)`; it does not replace the
existing result.

**UNVERIFIED:** code and this audit entry are being pushed to
`main`. Muse's Lean 4.19.0 / Mathlib 4.19.0 build is pending.
No local build or GitHub Actions were run.


### Proof-shape correction — finite nonautonomous exponential mixing (2026-12-27)

Replaced the scalar-factor extraction step in
`finiteStochasticEvolutionNonautonomousIterate_l1_exponential_contraction`
with the finite-sum negation and scalar-sum identities. The theorem
statement and assumptions are unchanged. **VERIFIED:** Muse later
confirmed the target module and full repository build succeeded
(exit 0, zero errors) for descendant commit `237acc5`.


## 有限確率核の detailed balance と重み付き自己共役性の同値 (2026-12-27)

Added `finiteStochasticKernelDetailedBalance_iff_backward_selfAdjoint`
to `CRPCRD/FiniteStochasticEvolution.lean`. It characterizes
reversibility by self-adjointness of the backward observable operator
in the reference-measure-weighted inner product.

**Assumptions:** a finite column-stochastic kernel on `Fin n`; a
strictly positive real reference weight `π`; arbitrary real-valued
observables. The equivalence itself does not assume that `π` is
normalized or stationary. It is a finite-dimensional algebraic
criterion and makes no infinite-state or continuous-time claim.

**Duplicate check:** grep/search checked the exact declaration name
and semantic variants (finite detailed balance iff weighted
self-adjointness of the backward Markov operator). No matching
declaration was found in the repository. Existing stochastic results
cover mass preservation, composition, L¹ contraction, and mixing, but
not this reversibility characterization.

**VERIFIED:** Muse confirmed that the detailed-balance
characterization, including the proof refinement, passed
`CRPCRD.FiniteStochasticEvolution` and the full repository build
with exit 0 and zero errors for commit `f4cf5e7`.


## 有限 detailed balance からの不変確率状態の構成 (2026-12-27)

Added `finiteStochasticKernelDetailedBalance_invariantProbability`
to `CRPCRD/FiniteStochasticEvolution.lean`. It proves that any
normalized nonnegative reference weight satisfying detailed balance
is an invariant probability state of the corresponding finite
column-stochastic kernel. This supplies an existence construction
for a stationary distribution directly from reversibility, without
assuming strictly positive transition entries, irreducibility, or
uniqueness.

**Assumptions:** finite state space `Fin n`; the existing finite
column-stochastic kernel; a pointwise nonnegative reference weight
`π` with `Σᵢ πᵢ = 1`; and the detailed-balance equations
`πⱼ Kᵢⱼ = πᵢ Kⱼᵢ`. No strict positivity of `π`, transition
entries, or irreducibility is assumed. The result is finite and
discrete only.

**Duplicate check:** searched the exact declaration name and
semantic variants for the implication from finite detailed balance
to an invariant probability state. The existing
`finiteStochasticKernel_invariant_probability_unique` proves
uniqueness under a uniform strictly-positive lower bound on every
transition entry; it does not construct an invariant state from
detailed balance. The newly verified
`finiteStochasticKernelDetailedBalance_iff_backward_selfAdjoint`
characterizes reversibility but does not state stationarity.
No equivalent declaration was found.

**VERIFIED:** Muse confirmed commit `67403bb` passed
`CRPCRD.FiniteStochasticEvolution` with exit 0 and zero errors,
and the full repository build succeeded.


## 有限可逆確率核の Dirichlet エネルギー恒等式 (2026-12-27)

Added `finiteStochasticKernelDetailedBalance_dirichletForm_identity`
to `CRPCRD/FiniteStochasticEvolution.lean`. It identifies twice
the weighted quadratic form of identity minus the backward Markov
operator with the finite sum of squared pairwise observable
differences weighted by the reversible transition flow. This is the
finite Dirichlet-form identity underlying spectral-gap and
dissipation estimates.

**Assumptions:** finite state space `Fin n`; the existing
column-stochastic kernel; arbitrary real reference weights `π`;
and detailed balance `πⱼ Kᵢⱼ = πᵢ Kⱼᵢ`. No normalization,
nonnegativity, strict positivity, irreducibility, or aperiodicity
assumption is required for the algebraic identity. The theorem is
finite and discrete only.

**Duplicate check:** searched the exact proposed declaration name,
`finiteWeightedDirichletEnergy`, and semantic variants for the
reversible finite Markov-chain Dirichlet identity. No equivalent
declaration was found. The existing graph Schrödinger energy
identities concern weighted graph Laplacians, not the detailed-
balance observable form of a column-stochastic kernel.

**VERIFIED:** Muse confirmed descendant commit `237acc5` passed
`CRPCRD.FiniteStochasticEvolution` with exit 0 and zero errors,
and the full repository build succeeded. No local build or GitHub
Actions were run.


## 有限可逆確率核の後退作用素に対する厳密な分散散逸恒等式 (2026-12-27)

Added `finiteStochasticKernelDetailedBalance_backward_variance_identity`
to `CRPCRD/FiniteStochasticEvolution.lean`. The decrease in the
weighted squared L² mass under one backward Markov step is exactly
the stationary weighted sum of the one-step conditional variances.
This strengthens the previously established L² contraction by
identifying its exact nonnegative Jensen gap.

**Assumptions:** finite state space `Fin n`; the existing
nonnegative column-stochastic kernel; a pointwise nonnegative real
reference weight `π`; and detailed balance
`πⱼ Kᵢⱼ = πᵢ Kⱼᵢ`. No normalization or strict positivity of `π`,
irreducibility, or aperiodicity is assumed. The result is finite
and discrete only.

**Duplicate check:** searched the exact proposed declaration name
and semantic variants for the exact weighted L² loss / conditional
variance identity of a finite reversible backward Markov operator.
No equivalent declaration was found. The existing
`finiteStochasticKernelDetailedBalance_backward_l2_contraction`
gives only the inequality; the Dirichlet identity concerns
`I-P), not the one-step Jensen variance decomposition.

**UNVERIFIED:** code commit `ed4a0bf`
and this audit entry are pushed to `main`. Lean 4.19.0 /
Mathlib 4.19.0 build is pending. No local build or GitHub Actions
were run.

---


## 強連結な有限確率核の不変状態の狭義正値性 (2026-12-27)

Added `finiteStochasticKernel_invariantProbability_positive_of_stronglyConnected`
to `CRPCRD/FiniteStochasticEvolution.lean`. It proves that every
coordinate of an invariant probability state is strictly positive
when the directed graph of positive transition weights is strongly
connected. The proof first obtains one positive coordinate from
normalization, then propagates positivity along each positive
transition path using the invariance equation.

**Assumptions:** a finite nonnegative column-stochastic kernel on
`Fin n`; an invariant probability state; and directed reachability
between every ordered pair, with an edge from a to b defined by
`K.weight b a > 0`. No detailed balance, reversibility, self-loop,
or a priori strict positivity of the invariant state is assumed.
This is a finite discrete-time result.

**Duplicate check:** checked the exact proposed declaration name and
searched semantic variants for strict positivity of invariant
probability coordinates under strong connectivity / irreducibility.
The existing invariant-state uniqueness and detailed-balance
existence/uniqueness theorems do not establish this general
nonreversible positivity conclusion. No equivalent declaration was
found.

**VERIFIED:** Muse confirmed descendant commit `d9421ae` passed
`CRPCRD.FiniteStochasticEvolution` with exit 0 and zero errors,
and the full repository build succeeded. No local build or GitHub
Actions were run.


## 強連結な有限確率核の不変確率状態の一意性（非可逆版） (2026-12-27)

Added `finiteStochasticKernel_invariantProbability_unique_of_stronglyConnected`
to `CRPCRD/FiniteStochasticEvolution.lean`. It proves uniqueness
of an invariant probability state for a finite strongly connected
directed transition graph without detailed balance or reversibility.
The proof obtains strict positivity of one invariant state from the
previously verified reachability result, then applies a finite
maximum-principle argument to the ratio of two invariant states.

**Assumptions:** a finite nonnegative column-stochastic kernel on
`Fin n`; two invariant probability states; and directed reachability
between every ordered pair, with an edge from a to b defined by
`K.weight b a > 0`. No reversibility, detailed balance, self-loop,
or aperiodicity assumption is made. This is a finite discrete-time
statement.

**Duplicate check:** inspected all invariant-probability uniqueness
declarations in `FiniteStochasticEvolution.lean` and searched the
exact proposed name and semantic variants. The existing uniform
minorization theorem requires every transition entry to have a
positive lower bound; the existing connected-support uniqueness
theorem requires detailed balance. No nonreversible strongly
connected uniqueness theorem was found.

**VERIFIED:** Muse confirmed descendant commit `4ada0bc`
passed `CRPCRD.FiniteStochasticEvolution` with exit 0 and zero
errors, and the full repository build succeeded.


### Maximum-principle proof refinement (2026-12-27)

Refined the finite weighted-sum decomposition and generalized the
path induction so that equality propagates backward along each
directed edge. The theorem statement and assumptions are unchanged.
Code revision: `2d915d3`. **UNVERIFIED** pending Muse's build.


### Maximum-principle proof correction — strongly connected invariant uniqueness (2026-12-27)

Applied Muse's verified proof corrections to
`finiteStochasticKernel_invariantProbability_unique_of_stronglyConnected`:
use a local copy of the normalization equation in the empty-state
contradiction, correct the argument order of `Finset.exists_max_image`,
derive the maximizing-coordinate ratio identity directly from
`hρratio`, and isolate the positive factor in the zero-product
argument. The theorem statement and assumptions are unchanged.

**UNVERIFIED:** correction code commit `b6fb8c8` is pushed to
`main`; awaiting Muse's Lean 4.19.0 rebuild. No local build or
GitHub Actions were run.


## 有限確率発展の Cesàro 平均に対する L¹ ドリフト評価 (2026-12-27)

Added `finiteStochasticEvolutionIterate_cesaro_l1_drift` to
`CRPCRD/FiniteStochasticEvolution.lean`. For any finite
column-stochastic kernel and any initial probability state, the
Cesàro average of the first m iterates has one-step L¹ drift at most
2/m. The proof telescopes the consecutive iterate differences and
uses only that both endpoint iterates are probability states. This
provides an explicit finite-horizon approximate-stationarity bound
without requiring irreducibility, reversibility, or a preselected
stationary state.

**Assumptions:** finite state space `Fin n`; the existing
nonnegative column-stochastic kernel; an arbitrary finite
probability state; and a positive integer horizon `m > 0`. The
statement is finite and discrete-time only. It does not assert
convergence of the Cesàro averages or existence of an exact
invariant state.

**Duplicate check:** grep searched the exact proposed declaration
`finiteStochasticEvolutionIterate_cesaro_l1_drift` and semantic
variants for a finite Cesàro approximate-invariance / L¹ one-step
drift estimate. No matching declaration was found. Existing
geometric contraction theorems require a uniform positive lower
bound on all kernel entries and do not provide this general
finite-horizon Cesàro estimate.

**UNVERIFIED:** code commit `554935d` and this audit entry are
pushed to `main`. Muse's Lean 4.19.0 / Mathlib 4.19.0 build is
pending. No local build or GitHub Actions were run.


### Cesàro drift proof-shape refinement (2026-12-27)

Made the finite-sum equality explicit using `Finset.sum_congr`
and `Finset.mul_sum`, avoiding a rewrite invocation on the
congruence theorem. The theorem statement and assumptions are
unchanged. Code refinement commit: `220dfac`. **UNVERIFIED**
pending Muse's build.


A second proof refinement makes the endpoint L¹ estimate explicitly
use nonnegativity of both probability states when simplifying
`abs_sub_le`. Code refinement commit: `0304b8e`. **UNVERIFIED**
pending Muse's Lean 4.19.0 build.


### Muse-reported Cesàro drift proof correction (2026-12-27)

After Muse reported failures at lines 437 and 453 on code commit
`b7a72c6`, revised the telescoping proof to establish
`htel_all` for every horizon by induction before specializing to
`m`. Also applied the three-argument `abs_sub_le` form with
zero as the middle term, then simplified using endpoint
nonnegativity. The theorem statement and assumptions are unchanged.
Code correction commit: `cbccf91`. **VERIFIED:** Muse confirmed
commit `e283940` passed `CRPCRD.FiniteStochasticEvolution` with
exit 0 and zero errors, and the full repository build succeeded.


## 有限確率発展の入力状態・遷移核に対する L¹ 摂動安定性 (2026-12-27)

Added `finiteStochasticEvolution_l1_perturbation_bound` to
`CRPCRD/FiniteStochasticEvolution.lean`. It bounds the L¹ distance
between outputs generated by two different finite stochastic kernels
and two different input probability states. The bound separates the
input-state discrepancy from the transition-kernel discrepancy:
the latter is the input-probability-weighted sum of the columnwise
kernel L¹ distances. This gives a quantitative one-step robustness
estimate without requiring a common invariant state.

**Assumptions:** two finite nonnegative column-stochastic kernels on
the same `Fin n` state space and two finite probability states. No
irreducibility, reversibility, uniform minorization, or invariant
state is assumed. The theorem is finite and discrete-time only.

**Duplicate check:** searched the exact proposed declaration
`finiteStochasticEvolution_l1_perturbation_bound`, the variant
`finiteStochasticEvolution_l1_kernel_perturbation`, and semantic
variants for finite Markov-kernel L¹ perturbation/stability bounds.
No matching declaration was found. Existing
`finiteStochasticEvolution_l1_contraction` treats a fixed common
kernel, while `finiteStochasticKernel_l1_operator_bound` treats a
single kernel acting on a signed vector; neither bounds simultaneous
changes in both the kernel and input probability state.

**VERIFIED:** Muse confirmed commit `7222ad8` passed
`CRPCRD.FiniteStochasticEvolution` with exit 0 and zero errors,
and the full repository build succeeded.

## 有限重み付きグラフ Schrödinger resolvent の二つの shift に対する Green 恒等式 (2026-12-27)

Added `finiteWeightedGraphP123Schrodinger_resolvent_two_shift_pairing`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. For solutions
of the same finite weighted-graph Schrödinger operator with distinct
real shifts c and d, it gives the exact identity
`⟪y,f⟫ = ⟪x,g⟫ + (c-d)⟪y,x⟫`. This extends the existing
same-shift Green reciprocity to two different shifts and exposes the
precise correction term rather than merely asserting symmetry.

**Assumptions:** finite symmetric nonnegative weighted graph; fixed
real on-site potential; arbitrary real shifts c and d; and arbitrary
real sources and solutions satisfying the two displayed resolvent
equations. No positivity, connectedness, invertibility, or separate
existence assumption is required. The result is finite-dimensional
and algebraic; it makes no continuum or infinite-dimensional claim.

**Duplicate check:** searched the exact declaration name and semantic
variants for a two-shift finite weighted-graph Schrödinger resolvent
pairing / distinct-shift Green identity. No equivalent declaration
was found. The existing
`finiteWeightedGraphP123Schrodinger_resolvent_reciprocity`
covers only a common shift and therefore has no shift-difference
correction term.

**UNVERIFIED:** code commit `0255f6d` and this audit entry are
pushed to `main`. Muse's Lean 4.19.0 / Mathlib 4.19.0 build is
pending. No local build or GitHub Actions were run.

**Proof-structure correction (2026-12-27):** Muse reported
`no goals to be solved` at the final main `calc` block (line 3947)
in code commit `0255f6d`. The preceding `hleft`, `hrec`, and
`hright` facts already establish the three equalities needed by
the conclusion. Replaced the redundant nested final `calc` chain
with the direct closure `rw [hleft, hrec, hright]; ring`.
This is a proof-script restructuring only: the theorem statement,
all hypotheses, and the finite/discrete scope are unchanged.
The file `error/error.md` was not modified.

**UNVERIFIED:** corrected code commit `3ee6b2c` and this audit
record are pushed to `main`. Muse's module and full repository
rebuild are pending. No local build or GitHub Actions were run.


## 有限グラフ Schrödinger resolvent の shift 摂動に対する L² 安定性 (2026-12-27)

Added `finiteWeightedGraphP123Schrodinger_resolvent_shift_stability_bound`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. For solutions
with different real shifts c and d, the estimate controls their
squared L² distance by the squared combined residual
`f - g + (d - c) * y`. Thus it quantifies the effect of changing
both the source and the resolvent shift, rather than only proving
order monotonicity or a same-shift source stability estimate.

**Assumptions:** finite symmetric nonnegative weighted graph with
fixed real on-site potential; reference shift c with a uniform
pointwise coercivity margin μ > 0, namely μ ≤ c + Vᵢ; arbitrary
real shift d; and two candidate solutions satisfying the two
coordinatewise resolvent equations. No connectedness or positive
lower bound on edge weights is required. This is a finite,
discrete, conditional estimate and asserts no existence result.

**Duplicate check:** grep/search checked the exact declaration
`finiteWeightedGraphP123Schrodinger_resolvent_shift_stability_bound`
and semantic variants for L² stability under distinct shifts.
Existing `finiteWeightedGraphP123Schrodinger_resolvent_l2_difference_bound`
covers source changes only at one fixed shift; existing
`finiteWeightedGraphP123Schrodinger_resolvent_two_shift_pairing`
is a scalar Green pairing identity, not a norm estimate for the
difference of solutions. The existing shift-monotonicity results
require ordered shifts and nonnegative sources and do not provide
this quantitative estimate. No equivalent declaration was found.

**UNVERIFIED:** code commit `42b699b` is pushed to `main`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 module and full repository
build are pending. No local build or GitHub Actions were run.

## 有限グラフ Schrödinger resolvent の二つの shift に対する Green 恒等式 — Muse確認 (2026-12-27)

Muse confirmed commit `9647c65`: `CRPCRD.FiniteGraphSchrodingerPropagation`
passed with exit 0 and zero errors, and the full repository build
succeeded. The proof-structure correction removing the redundant
four-line `congr` block is therefore **VERIFIED**; the theorem
statement and assumptions are unchanged.


**Muse correction (2026-12-27):** Muse reported a `no goals`
error at the redundant `ring` immediately after `rw [hx i, hy i]`
in the new shift-stability proof. That line was removed as verified
by the supplied patch. Correction commit: `323eb16`.
The theorem remains **UNVERIFIED** pending a successful Muse build.


## 有限グラフ Schrödinger resolvent の shift 摂動 L² 安定性 — Muse確認 (2026-12-27)

Muse confirmed commit `3da86fc`: `CRPCRD.FiniteGraphSchrodingerPropagation`
passed with exit 0 and zero errors, and the full repository build
succeeded. The theorem
`finiteWeightedGraphP123Schrodinger_resolvent_shift_stability_bound`
is therefore **VERIFIED**. The proof-only correction in code commit
`323eb16` removed the redundant tactic after the rewriting step;
the statement and assumptions are unchanged.

## 有限 projective Lüders channel の Hilbert–Schmidt 自己共役性 (2026-12-27)

Added `finiteProjectiveLudersChannel_hilbertSchmidt_selfAdjoint`
to `CRPCRD/FiniteGeneralMixedInstrument.lean`. It proves that the
finite projective Lüders channel is self-adjoint with respect to the
Hilbert–Schmidt trace pairing:
`Tr(A† Φ(B)) = Tr(Φ(A)† B)`.

**Assumptions:** finite outcome and coordinate types, and
self-adjointness of every outcome operator. Idempotence,
pairwise orthogonality, completeness, and positivity or normalization
of the input matrices are not required. This is a finite-dimensional
matrix identity.

**Duplicate check:** searched the exact declaration name,
`finiteProjectiveLudersChannel` combined with Hilbert–Schmidt /
self-adjoint terminology, and semantic variants for trace-pairing
self-adjointness of the projective Lüders channel. The existing
`finiteProjectiveLudersChannel_idempotent` proves idempotence under
stronger projector assumptions, but no trace-pairing self-adjointness
result was found.

**UNVERIFIED:** code commit `9e926fe` and this audit entry are
pushed to `main`. Muse's Lean 4.19.0 / Mathlib 4.19.0 module and
full repository build are pending. No local build or GitHub Actions
were run.


**Muse correction (2026-12-27):** Muse reported a rewrite failure at
the final calc step in code commit `9e926fe`. Replaced that proof
block with the supplied verified sequence using
`Matrix.conjTranspose_sum`, `Matrix.conjTranspose_mul`, and
`Matrix.conjTranspose_conjTranspose`. The theorem statement and
assumptions are unchanged. Correction commit: `6d2853c`.
The theorem remains **UNVERIFIED** pending Muse's module and full
repository build.


## 有限 projective Lüders channel の Hilbert–Schmidt 残差直交性 (2026-12-27)

Muse confirmed code commit `8874ae7`: `CRPCRD.FiniteGeneralMixedInstrument`
passed with exit 0 and zero errors, and the full repository build
succeeded. Therefore
`finiteProjectiveLudersChannel_hilbertSchmidt_selfAdjoint` is
**VERIFIED**. Its theorem statement and assumptions are unchanged.

Added `finiteProjectiveLudersChannel_hilbertSchmidt_residual_orthogonal`
to `CRPCRD/FiniteGeneralMixedInstrument.lean`. It states that the
difference between an arbitrary matrix and its projective Lüders
dephasing is Hilbert–Schmidt orthogonal to every dephased matrix.
Together with idempotence, this identifies the channel as the
orthogonal projection onto its fixed-point range in the finite
Hilbert–Schmidt pairing.

**Assumptions:** finite outcome and coordinate types; every outcome
operator is self-adjoint and idempotent; and distinct outcomes have
zero ordered product. Completeness is not required. This is a finite
matrix statement only.

**Duplicate check:** searched the exact declaration name and
semantic variants for Hilbert–Schmidt orthogonality of the Lüders
residual to the channel range. No equivalent declaration was found.
The existing
`finiteProjectiveLudersChannel_hilbertSchmidt_selfAdjoint`
establishes trace-pairing self-adjointness, and
`finiteProjectiveLudersChannel_idempotent` establishes idempotence;
neither states the residual orthogonality conclusion.

**UNVERIFIED:** code commits `6b8e53a` and `36459fa` are pushed
to `main`. The new theorem has not yet been checked by Muse's
Lean 4.19.0 / Mathlib 4.19.0 build. No local build or GitHub
Actions were run.


## 有限 projective Lüders channel の固定点可換性判定 (2026-12-27)

Muse confirmed code commit `ff162ff`: module
`CRPCRD.FiniteGeneralMixedInstrument` passed with exit 0 and zero
errors, and the full repository build succeeded. Therefore
`finiteProjectiveLudersChannel_hilbertSchmidt_residual_orthogonal`
is **VERIFIED**; its statement and assumptions are unchanged.

Added `finiteProjectiveLudersChannel_fixed_iff_commutes` to
`CRPCRD/FiniteGeneralMixedInstrument.lean`. For a complete finite
orthogonal projective family, it characterizes fixed points of the
nonselective Lüders channel exactly as matrices commuting with every
projector. This identifies the full fixed-point algebra, not merely
the idempotence of the channel.

**Assumptions:** finite outcome and coordinate types; every
projector is self-adjoint and idempotent; distinct projectors have
zero ordered product; and completeness `∑ k, P k = 1`. The input
matrix is arbitrary: no positivity, Hermiticity, or trace
normalization is assumed. The result is finite-dimensional only.

**Duplicate check:** searched the exact proposed declaration name
and semantic variants for fixed-point characterization of the
finite projective Lüders channel by commutation with each projector.
No equivalent declaration was found. The existing
`finiteProjectiveLudersChannel_idempotent`,
`finiteProjectiveLudersChannel_hilbertSchmidt_selfAdjoint`, and
`finiteProjectiveLudersChannel_hilbertSchmidt_residual_orthogonal`
establish idempotence, trace-pairing self-adjointness, and residual
orthogonality, respectively, but none characterizes all fixed
points as the commutant under completeness.

**VERIFIED:** Muse confirmed commit `a2ffb2b`:
`CRPCRD.FiniteGeneralMixedInstrument` passed with exit 0 and zero
errors, and the full repository build succeeded. The theorem
statement and assumptions are unchanged.


## 有限次元ベクトル値 block memory の厳密な variation-of-constants 恒等式 (2026-12-27)

Added `finiteVectorBlockStep`, `finiteVectorBlockEvolution`,
`finiteVectorResolvedMemory`, `finiteVectorBlockMemory`, and
`finiteVectorBlock_resolved_exact_memory` to
`CRPCRD/FiniteBlockMemory.lean`. This extends the existing scalar
discrete resolved/unresolved model to arbitrary finite-dimensional
resolved and unresolved vector spaces. The resolved trajectory is
exactly the free propagation of its initial vector plus the causal
memory generated by the full unresolved vector history. The coupling
blocks may be rectangular.

**Assumptions:** finite dimensions r and s; arbitrary real square
blocks A and D; arbitrary real rectangular coupling blocks B and C;
and an arbitrary initial pair of vectors. No symmetry, positivity,
contraction, or invertibility assumption is imposed. This is a finite
discrete-time identity and does not claim the continuous-time
operator-valued variation-of-constants theorem.

**Duplicate check:** searched the exact proposed declaration
`finiteVectorBlock_resolved_exact_memory` and semantic variants for
a finite-dimensional vector-valued block-memory / matrix recurrence
variation-of-constants identity. The existing
`finiteBlock_resolved_exact_memory` and
`finiteResolvedMemory_eq_finite_convolution` are scalar-only; no
equivalent vector-valued theorem or definition was found.

**VERIFIED:** Muse confirmed commit `996bb6a`:
`CRPCRD.FiniteBlockMemory` passed with exit 0 and zero errors,
and the full repository build succeeded. The theorem statement
and assumptions are unchanged.


## 有限次元ベクトル値 block memory の閉形式 convolution 恒等式 (2026-12-27)

Added `finiteVectorResolvedMemory_eq_finite_convolution` to
`CRPCRD/FiniteBlockMemory.lean`. It expresses the vector-valued
causal memory exactly as a finite sum of unresolved inputs,
each propagated through the resolved dynamics by the appropriate
matrix power. This upgrades the scalar finite convolution formula
to rectangular block coupling and vector-valued histories.

**Assumptions:** finite coordinate dimensions r and s; arbitrary
real matrices A : Fin r → Fin r and B : Fin s → Fin r in matrix
form; an arbitrary unresolved vector history; and a finite horizon
N. No symmetry, positivity, contraction, or invertibility
assumption is imposed. The result is finite and discrete-time only.

**Duplicate check:** searched the exact declaration name
`finiteVectorResolvedMemory_eq_finite_convolution`, the existing
vector block-memory theorem, and semantic variants for a vector-valued
finite convolution formula. No equivalent declaration was found.
The existing `finiteResolvedMemory_eq_finite_convolution` is
scalar-valued, while `finiteVectorBlock_resolved_exact_memory`
is the vector-valued variation-of-constants identity but leaves the
memory accumulator recursive; neither states this closed matrix
convolution formula.

**UNVERIFIED:** code commit `3bb1343` is pushed to `main`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 module and full repository
build are pending. No local build or GitHub Actions were run.


## 有限 weighted-graph Schrödinger Green 核の対称性 (2026-12-27)

Added `finiteWeightedGraphP123Schrodinger_greenKernel_symmetric`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. For unit
point sources at vertices i and j, the unique finite resolvent
solutions have equal cross-responses: the value at j generated by
the source at i equals the value at i generated by the source at j.
This is the entrywise symmetry of the finite Green kernel, not merely
the bilinear reciprocity identity for arbitrary sources.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric,
nonnegative weighted graph and real on-site potential; and strict
pointwise positivity `0 < c + G.potential k` at every vertex.
The two point-source solutions exist uniquely under this premise.
No connectedness, positive lower bound on edge weights, or
continuum/infinite-dimensional assumption is used.

**Duplicate check:** searched the exact declaration name
`finiteWeightedGraphP123Schrodinger_greenKernel_symmetric` and
semantic variants for symmetry of the finite Schrödinger Green
function/kernel under point-source exchange. No equivalent
point-source entrywise symmetry theorem was found. The existing
`finiteWeightedGraphP123Schrodinger_resolvent_reciprocity`
is a general bilinear pairing identity; it does not state the
Green-kernel entry equality for the unique point-source solutions.

**VERIFIED:** Muse confirmed code commit `7eb7b9e`:
`CRPCRD.FiniteGraphSchrodingerPropagation` passed with exit 0
and zero errors, and the full repository build succeeded. Muse's Lean 4.19.0 / Mathlib 4.19.0 module and
full repository builds are pending. No local build or GitHub
Actions were run.


**Muse confirmation (2026-12-27):** Muse confirmed code commit
`7eb7b9e`: `CRPCRD.FiniteGraphSchrodingerPropagation` passed
with exit 0 and zero errors, and the full repository build
succeeded. Therefore
`finiteWeightedGraphP123Schrodinger_greenKernel_symmetric`
is **VERIFIED**. The theorem statement and assumptions are
unchanged.


## 有限可逆 Markov 核の逆向き L² 等号条件 — 遷移支持による特徴づけ (2026-12-27)

Added
`finiteStochasticKernelDetailedBalance_backward_l2_equality_iff_support_pairwise_constant`
to `CRPCRD/FiniteStochasticEvolution.lean`. It characterizes
zero dissipation of the reversible backward L² contraction
without referring to the conditional mean: for each target state,
all source states with positive transition weight into that target
must carry the same observable value. This gives a direct
incoming-support criterion for the equality case, including
reducible and periodic finite kernels.

**Assumptions:** finite nonnegative column-stochastic kernel on
`Fin n`; strictly positive reference weights `π`; and detailed
balance with respect to `π`. No irreducibility, connectedness,
or aperiodicity is assumed. The result is finite and discrete-time.

**Duplicate check:** grep/search checked the exact proposed
declaration
`finiteStochasticKernelDetailedBalance_backward_l2_equality_iff_support_pairwise_constant`
and semantic variants for the pairwise incoming-support
characterization of backward L² equality. No equivalent theorem
was found. The existing
`finiteStochasticKernelDetailedBalance_backward_l2_equality_iff`
uses equality with the backward conditional mean at each incoming
edge; this addition gives the equivalent pairwise support-only
criterion.

**UNVERIFIED:** code commit `5ba35d0` and this audit entry are
pushed to `main`. Muse's Lean 4.19.0 / Mathlib 4.19.0 module and
full repository builds are pending. No local build or GitHub
Actions were run.


## 有限重み付きグラフ Schrödinger propagator のユニタリ性 (2026-12-27)

Added `finiteWeightedGraphP123Schrodinger_propagator_unitary` to
`CRPCRD/FiniteGraphSchrodingerPropagation.lean`. It establishes both
left and right unitary identities for the graph-specific Schrödinger
propagator with the explicit action scale `hbar). Thus the finite
weighted-graph evolution preserves total squared amplitude at every
real time. This supplies the unitary-evolution consequence for the
actual graph Hamiltonian used in Propositions 12.2–12.4, rather than
leaving its physical propagator as only a norm-tail estimate.

**Assumptions:** finite vertex type `Fin n); the existing symmetric
nonnegative weighted graph and real on-site potential (which make
the graph Hamiltonian Hermitian); arbitrary real time `t`; and
strictly positive real action scale `hbar`. No connectedness,
aperiodicity, lower edge-weight bound, or continuum assumption is
required.

**Duplicate check:** grep checked the exact declaration name
`finiteWeightedGraphP123Schrodinger_propagator_unitary` and searched
for finite weighted-graph propagator unitarity / norm preservation.
No graph-specific theorem with the explicit `hbar)-scaled
propagator was found. The existing generic
`finiteHermitianHamiltonian_schrodinger_propagator_unitary`
covers an arbitrary finite Hermitian matrix with dimensionless
`hbar = 1`; it does not state this weighted-graph Hamiltonian
specialization with the paper's explicit positive action scale.

**UNVERIFIED:** code commit `ec5a3b4` and this audit entry are
pushed to `main`. Muse's Lean 4.19.0 / Mathlib 4.19.0 module and
full repository builds are pending. No local build or GitHub Actions
were run.


## 有限 skew 結合の implicit-midpoint 更新におけるノルム保存 (2026-12-27)

Added `finiteModeCoupling_implicitMidpoint_preserves_norm_sq` to
`CRPCRD/FiniteSpectralSectors.lean`. It proves the exact conservation
law `Σᵢ (xNextᵢ)² = Σᵢ xᵢ²` for one implicit-midpoint step driven by
a skew-symmetric finite mode-coupling matrix. The step size may be any
real number, including zero or a negative value. This is a finite
discrete-time conservation theorem, not a continuous-flow claim.

**Assumptions:** finite real coordinate space `Fin n`; arbitrary real
skew-symmetric coupling matrix `V`; arbitrary real step size `τ`;
and an input/output pair satisfying the coordinatewise implicit-midpoint
update equation. No spectral block decomposition, positivity, or step-size
restriction is assumed.

**Duplicate check:** grep searched the exact declaration name and
semantic variants for norm/squared-energy preservation of the finite
implicit-midpoint update. The existing
`finiteModeCoupling_implicitMidpoint_resolvent_energy_eq` concerns the
resolvent expression `z - (τ/2)V(z/2)`, not conservation between an
input state and an actual implicit-midpoint output. The existing
`finiteModeCoupling_implicitMidpoint_unique` proves uniqueness only;
neither states the one-step norm conservation law. No equivalent
declaration was found.

**VERIFIED:** Muse confirmed full repository build at audit
commit `cc7feb1`, which includes code commit `09825b4`.
The implicit-midpoint norm-conservation theorem therefore compiles
under Lean 4.19.0 / Mathlib 4.19.0. Its statement and assumptions
are unchanged.

## 有限重み付きグラフ Schrödinger propagator のユニタリ性 — Muse確認 (2026-12-27)

Muse confirmed code commit `b0bb744`:
`CRPCRD.FiniteGraphSchrodingerPropagation` passed with exit 0 and
zero errors, and the full repository build succeeded. Therefore
`finiteWeightedGraphP123Schrodinger_propagator_unitary` is
**VERIFIED**. The theorem statement and assumptions are unchanged.


## 有限強圧性を仮定した affine implicit-Euler 更新の定量的エネルギー収縮 (2026-12-27)

Added
`finiteCoupledImplicitEuler_affine_energy_quantitative_contraction_of_coercive`
to `CRPCRD/FiniteVectorConnectionFeedback.lean`. This strengthens
the existing affine nonincrease result to an explicit one-step
contraction margin:
`(1 + 2 τ μ) E(y-e) ≤ E(x-e)`, where e is the forced equilibrium.

**Assumptions:** finite real coordinate space `Fin m`; τ ≥ 0;
μ > 0; a real coupling matrix A whose quadratic form obeys
`μ E(v) ≤ ⟪v, A v⟫` for every v; forcing exactly
`b = A e`; and the implicit update `x = y + τ(Ay-b)`.
Symmetry is not separately assumed. The conclusion is a finite
one-step estimate, not a continuous-time decay theorem.

**Duplicate check:** grep of the complete current
`FiniteVectorConnectionFeedback.lean` found no declaration with
the proposed name. Exact-name GitHub search returned no match.
Semantic searches found the existing affine positive-definite
nonincrease theorem and the unforced coercive quantitative theorem,
but no theorem combining affine equilibrium shifting with the
explicit coercive energy margin.

**VERIFIED:** Muse confirmed code commit `c9fad69`:
`CRPCRD.FiniteVectorConnectionFeedback` passed with exit 0 and
zero errors, and the full repository build succeeded. The namespace
boundary correction is included; the theorem statement and
assumptions are unchanged.


## 有限不変確率状態の任意部分集合に対する質量収支恒等式 (2026-12-27)

Added
`finiteStochasticKernel_invariantProbability_subset_mass_balance`
to `CRPCRD/FiniteStochasticEvolution.lean`. It states that for
every finite subset S, the stationary mass in S equals the sum over
all source states of the source mass multiplied by the probability
of transitioning into S. This is a subset-level stationary flow
identity, not a reversibility or pairwise detailed-balance claim.

**Assumptions:** a finite nonnegative column-stochastic kernel on
Fin n; an invariant finite probability state; and an arbitrary
Finset S of states. No reversibility, irreducibility, connectedness,
or strict positivity of transition weights is assumed. The result
is finite and discrete-time only.

**Duplicate check:** inspected the complete current
`FiniteStochasticEvolution.lean`, grepped its declarations and
searched the exact proposed theorem name. The exact-name GitHub
search returned no matches. Semantic searches for stationary
subset-mass / cut-flow identities also returned no equivalent
declaration. Existing invariant-coordinate equations and global
mass preservation do not state this arbitrary-subset identity.

**VERIFIED:** Muse confirmed corrected code commit `b1e7763`:
`CRPCRD.FiniteStochasticEvolution` passed with exit 0 and zero
errors, and the full repository build succeeded. The theorem
statement and assumptions are unchanged.


## 有限 scalar block evolution の保存線形観測量 (2026-12-27)

Added
`finiteBlockEvolution_conserved_linear_observable` to
`CRPCRD/FiniteBlockMemory.lean`. It proves that a weighted linear
observable of the resolved and unresolved coordinates is exactly
conserved at every discrete time when its coefficient row is a
left eigenvector of the one-step block matrix with eigenvalue one.

**Assumptions:** arbitrary real scalar blocks A, B, C, D; arbitrary
initial pair; and real weights α, β satisfying
`α*A + β*C = α` and `α*B + β*D = β`. No symmetry, positivity,
invertibility, or nonzero-weight assumption is imposed. This is a
finite discrete-time conservation law.

**Duplicate check:** inspected the complete current
`FiniteBlockMemory.lean` and grepped its declarations for block
invariants, conserved observables, weighted sums, and conservation
laws. Exact-name search for
`finiteBlockEvolution_conserved_linear_observable` and semantic
search for a conserved weighted linear functional of the scalar
resolved–unresolved block evolution returned no matches. Existing
trajectory composition and memory identities do not establish this
coefficient-characterized conservation law.

**VERIFIED:** Muse confirmed audit commit `f86c171`:
`CRPCRD.FiniteBlockMemory` passed with exit 0 and zero errors,
and the full repository build succeeded. The included code commit
`2f5bc5a` and theorem statement are unchanged.


## 有限 vector block evolution のベクトル値保存線形観測量 (2026-12-27)

Added
`finiteVectorBlockEvolution_conserved_linear_observable` to
`CRPCRD/FiniteBlockMemory.lean`. It proves conservation of an
arbitrary q-dimensional linear charge of the resolved and unresolved
states. The observation maps P and Q form a left invariant of the
full one-step block operator:
`P*A + Q*C = P` and `P*B + Q*D = Q`.
Unlike the scalar conserved-observable theorem, this permits
multiple coupled conserved quantities and arbitrary finite
coordinate dimensions.

**Assumptions:** finite dimensions r, s, q; arbitrary real block
matrices A, B, C, D and observation matrices P, Q of the displayed
shapes; the two left-invariance identities above; and an arbitrary
initial state. No symmetry, positivity, invertibility, or rank
assumption is imposed. The result is finite and discrete-time only.

**Duplicate check:** inspected the complete current
`FiniteBlockMemory.lean` and grepped every declaration for
conserved observables, invariant linear functionals, block evolution,
and matrix-valued invariants. Exact-name search for
`finiteVectorBlockEvolution_conserved_linear_observable` and
semantic searches for vector-valued conserved linear charges of the
finite resolved–unresolved block recurrence returned no equivalent
declaration. The existing scalar theorem
`finiteBlockEvolution_conserved_linear_observable` treats only
one-dimensional scalar coordinates and scalar weights; it does not
state the matrix-valued multi-charge result.

**VERIFIED:** Muse confirmed audit commit `cc7feb1`:
`CRPCRD.FiniteBlockMemory` passed with exit 0 and zero errors,
and the full repository build succeeded. The included correction
adds `abel` after the first matrix-expansion rewrite; the theorem
statement and assumptions are unchanged.


## 有限 weighted-graph Schrödinger resolvent の Green 核表示公式 (2026-12-27)

Added
`finiteWeightedGraphP123Schrodinger_resolvent_green_representation`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. For any
finite source, the resolvent solution is represented as the sum of
the point-source Green columns weighted by the source coordinates.
The theorem is stated conditionally on a supplied family of columns
satisfying the unit point-source equations; combined with the
existing existence-and-uniqueness theorem, it gives the unique
solution's exact finite Green representation.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric,
nonnegative weighted graph and real potential; arbitrary real shift
`c`; arbitrary real source `f`; and a Green-column family satisfying
the displayed point-source equations. No connectedness, positivity,
or diagonal coercivity is needed for this conditional superposition
identity. To obtain the Green columns from the existing
existence-and-uniqueness theorem, assume pointwise `0 < c + Vᵢ`.

**Duplicate check:** inspected the complete current
`FiniteGraphSchrodingerPropagation.lean` and grepped its theorem
declarations. Exact-name search for
`finiteWeightedGraphP123Schrodinger_resolvent_green_representation`
and semantic search for a finite weighted-graph Schrödinger
Green-kernel representation of an arbitrary source as a weighted
sum of point-source columns returned no matches. Existing
`finiteWeightedGraphP123Schrodinger_greenKernel_symmetric`,
`finiteWeightedGraphP123Schrodinger_green_column_pos`, and
`finiteWeightedGraphP123Schrodinger_resolvent_existsUnique`
establish kernel symmetry, positivity of columns, and unique
solvability, respectively; none states this arbitrary-source
Green representation formula.

**VERIFIED:** Muse confirmed code commit `a7c5a42`:
`CRPCRD.FiniteGraphSchrodingerPropagation` passed with exit 0
and zero errors, and the full repository build succeeded. The
corrected proof is included; the theorem statement and assumptions
are unchanged.


---

## 有限不変確率状態における任意 observable の平均 drift 消失 (2026-12-27)

Added
`finiteStochasticKernel_invariantProbability_observable_drift_zero`
to `CRPCRD/FiniteStochasticEvolution.lean`. It proves that the
stationary edge flow pairs to zero with every discrete observable
gradient: the expected one-step change of any real-valued observable
is exactly zero. This is the general observable balance identity;
the cut-flow law is recovered by choosing an indicator observable.

**Assumptions:** finite state space `Fin n`; a nonnegative
column-stochastic kernel; an invariant finite probability state;
and an arbitrary real-valued observable. No reversibility,
irreducibility, connectedness, or strict positivity of individual
transition weights is assumed. Finite discrete time only.

**Duplicate check:** grepped the complete current
`FiniteStochasticEvolution.lean` source for the exact proposed
name and searched semantic variants for stationary observable
increments, expected drift, and edge-gradient pairing. No equivalent
general-observable identity was found. Existing subset mass balance
and cut-flow balance cover indicator observables / set boundaries,
but do not state the arbitrary real-observable identity.

**VERIFIED:** Muse confirmed audit commit `5299dbe`:
`CRPCRD.FiniteStochasticEvolution` passed with exit 0 and zero errors,
and the full repository build succeeded. The latest proof correction
`5763245` is included in the tested revision; theorem statement and
assumptions are unchanged.


## 有限 weighted-graph Schrödinger resolvent の二つの potential に対する L¹ 安定性 (2026-12-27)

Added `finiteWeightedGraphP123Schrodinger_resolvent_two_potential_l1_stability` to
`CRPCRD/FiniteGraphSchrodingerPropagation.lean`. For two
candidate solutions with the same source and identical edge
couplings but different on-site potentials, the L¹ distance between
the solutions, multiplied by the coercivity margin of the reference
operator, is bounded by the L¹ norm of the potential difference
weighted by the second solution. The proof rewrites the second
solution as a solution for the reference operator with a perturbed
source, then applies the already established source L¹ stability
theorem.

**Assumptions:** finite vertex type `Fin n`; two existing symmetric,
nonnegative weighted graphs with pointwise identical edge-coupling
arrays; a common real shift c; `0 < μ` and
`μ ≤ c + G.potential i` at every vertex; and two candidate fields
satisfying the displayed equations with the same source. No
connectedness or positive lower bound on individual edge weights is
required. Candidate solutions are supplied conditionally; no
existence theorem is asserted.

**Duplicate check:** inspected the complete current
`FiniteGraphSchrodingerPropagation.lean` declaration list and
grepped the exact proposed name; no match existed before this
implementation. GitHub exact-name search returned no results.
Semantic searches found the existing two-potential L² and L∞
stability estimates, but no corresponding L¹ estimate. The new
result is the L¹ stability counterpart and is not a restatement of
the same-potential source L¹ theorem.

**VERIFIED:** Muse confirmed audit commit `f309428`:
`CRPCRD.FiniteGraphSchrodingerPropagation` passed with exit 0 and zero
errors, and the full repository build succeeded. The implementation
is in code commit `66573de`; theorem statement and assumptions are
unchanged.


## 有限 weighted-graph Schrödinger resolvent の source・potential 同時摂動 L¹ 安定性 (2026-12-27)

Added
`finiteWeightedGraphP123Schrodinger_resolvent_joint_l1_stability`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. For two
candidate solutions with identical edge couplings but different
on-site potentials and different sources, the L¹ solution
difference is bounded by the L¹ norm of the combined perturbation:
the source difference plus the potential difference multiplied by
the second solution. This gives a single stability estimate for
simultaneous data and operator perturbations, rather than requiring
the source and potential changes to be treated separately.

**Assumptions:** finite vertex type `Fin n`; two symmetric,
nonnegative weighted graphs with pointwise identical edge-coupling
arrays; a common real shift c; `0 < μ` and
`μ ≤ c + G.potential i` at every vertex for the reference graph;
and candidate fields satisfying the displayed equations for sources
f and g. No connectedness or positive lower bound on individual
edge weights is required. Candidate solutions are supplied
conditionally; no existence claim is made.

**Duplicate check:** inspected the full current
`FiniteGraphSchrodingerPropagation.lean` declaration list and
grepped the exact proposed name before implementation; no match
existed. GitHub exact-name and semantic searches for simultaneous
source/potential L¹ stability also returned no matches. Existing
source-only L¹ stability and same-source two-potential L¹ stability
are separate special cases; neither states the combined perturbation
bound.

**VERIFIED:** Muse confirmed audit commit `f8bbf22`:
`CRPCRD.FiniteGraphSchrodingerPropagation` passed with exit 0 and
zero errors, and the full repository build succeeded. The theorem
in code commit `a04d822` is included in the tested revision; its
statement and assumptions are unchanged.


## 有限不変確率状態の support の正遷移に対する閉性 (2026-12-27)

Added
`finiteStochasticKernel_invariantProbability_support_closed`
to `CRPCRD/FiniteStochasticEvolution.lean`. It proves that if
a source state has positive invariant mass and a transition from
that source to a target has positive weight, then the target also
has positive invariant mass. Thus the support of an invariant
probability state is forward-closed under positive transitions.

**Assumptions:** finite state space `Fin n`; a nonnegative
column-stochastic kernel; an invariant finite probability state;
and one positive-mass source with a positive transition to the
target. No irreducibility, reversibility, aperiodicity, or global
positivity assumption is required. The result is finite and
discrete-time only.

**Duplicate check:** inspected the complete current
`FiniteStochasticEvolution.lean` source and grepped for the exact
proposed declaration; no match existed. Exact-name GitHub search
also returned no match. The existing
`finiteStochasticKernel_invariantProbability_positive_has_positive_predecessor`
proves an incoming positive predecessor exists for each positive
target; it does not prove this forward-closure implication for a
specified positive source and transition.

**VERIFIED:** Muse confirmed code commit `db0a5e6`:
`CRPCRD.FiniteStochasticEvolution` passed with exit 0 and zero
errors, and the full repository build succeeded. The theorem
statement and assumptions are unchanged.


## 有限不変確率状態の support 内の正遷移に対する帰還路 (2026-12-27)

Added
`finiteStochasticKernel_invariantProbability_positive_edge_return_path`
to `CRPCRD/FiniteStochasticEvolution.lean`. It proves that every
positive transition whose source has positive invariant mass lies
on a directed cycle: the target can reach the source by a finite
path of positive transitions. The proof uses the stationary cut-flow
balance on the set reachable from the target; since that set has no
outgoing positive edge, it cannot receive positive stationary flow
from outside.

**Assumptions:** finite state space `Fin n`; a nonnegative
column-stochastic kernel; an invariant finite probability state;
positive invariant mass at the source; and a positive transition
from source to target. No irreducibility, reversibility,
aperiodicity, or global positivity assumption is required. The
conclusion is finite directed reachability only.

**Duplicate check:** inspected and grepped the complete current
`FiniteStochasticEvolution.lean`; the exact declaration name was
absent. GitHub exact-name search returned no results. Existing
support-closure and positive-reachability results only propagate
mass forward; they do not establish a return path for each positive
edge inside the stationary support.

**UNVERIFIED:** code commit `165c24c` is pushed to `main`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 module and full repository
builds are pending. No local build or GitHub Actions were run.


## 有限 projective Lüders channel の異なる sector 間ブロック消失 (2026-12-27)

Added
`finiteProjectiveLudersChannel_offDiagonal_block_zero` to
`CRPCRD/FiniteGeneralMixedInstrument.lean`. The nonselective
Lüders output has zero matrix block between any two distinct
projector sectors, even when the projector family is incomplete.

**Assumptions:** finite outcome and coordinate types; every
projector is self-adjoint and idempotent; distinct projectors have
zero ordered product; and the two selected outcomes are distinct.
The input matrix is arbitrary. Completeness, positivity, and trace
normalization are not assumed.

**Duplicate check:** the complete module source was inspected and
grepped for the exact declaration before implementation; no prior
declaration existed.

**VERIFIED:** Muse confirmed code commit `22bd76d`:
`CRPCRD.FiniteGeneralMixedInstrument` passed with exit 0 and zero
errors, and the full repository build succeeded.


## 有限 weighted-graph Schrödinger resolvent の正辺連結成分上の厳密正値性 (2026-12-27)

Added
`finiteWeightedGraphP123Schrodinger_resolvent_pos_on_positive_component`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. It proves
strict positivity of a resolvent solution at every vertex that is
positive-edge connected to at least one vertex where the
nonnegative source is strictly positive. Unlike the existing
globally connected result, the graph may be disconnected; positivity
is localized to the relevant positive-edge component.

**Assumptions:** finite vertex type `Fin n`; the existing
symmetric nonnegative edge weights and real on-site potential;
pointwise positive total diagonal coefficient
`0 < c + G.potential i`; a pointwise nonnegative source; a
candidate solution satisfying the coordinatewise equation
`(c I + V + L)x = f`; and, for each target vertex, a positive-edge
path from that target to a strictly positive source vertex. No global
connectedness or uniform positive lower bound on edge weights is
required. The conclusion is conditional on the supplied solution.

**Duplicate check:** inspected and grepped the complete current
`FiniteGraphSchrodingerPropagation.lean` source for the exact
proposed name; no declaration existed. GitHub exact-name search
also returned no results. The existing theorem
`finiteWeightedGraphP123Schrodinger_resolvent_pos_of_connected`
requires global positive-edge connectivity and does not provide
this component-local conclusion.

**VERIFIED:** Muse confirmed corrected code commit `95f3fd2`:
`CRPCRD.FiniteGraphSchrodingerPropagation` passed with exit 0
and zero errors, and the full repository build succeeded. This
validates the theorem code from `4b05267` in the corrected source
revision `95f3fd2`; only a redundant documentation-comment
correction was made.


## 時間依存有限 block 発展における時間依存線形観測量の保存 (2026-12-27)

Added
`finiteNonautonomousVectorBlockEvolution_conserved_time_dependent_linear_observable`
and its time-dependent trajectory definition to
`CRPCRD/FiniteBlockMemory.lean`. The block matrices may vary at
every discrete step, and the observation matrices may also vary
with time. The theorem proves that the time-n observable
`P n · xₙ + Q n · yₙ` remains exactly equal to its initial value
when the observation coefficients satisfy the corresponding
backward-adjoint transport identities at each step. This extends
the existing autonomous, fixed-observable conservation theorem to
nonautonomous dynamics and time-dependent conserved charges.

**Assumptions:** finite dimensions r, s, q; arbitrary time-indexed
real matrices Aₙ : r×r, Bₙ : r×s, Cₙ : s×r, Dₙ : s×s,
Pₙ : q×r, and Qₙ : q×s; arbitrary initial resolved and unresolved
vectors; and for every n,
`Pₙ₊₁ Aₙ + Qₙ₊₁ Cₙ = Pₙ` and
`Pₙ₊₁ Bₙ + Qₙ₊₁ Dₙ = Qₙ`.
No symmetry, positivity, invertibility, stationarity, or rank
assumption is imposed. The result is finite and discrete-time.

**Duplicate check:** inspected and grepped the complete current
`FiniteBlockMemory.lean` source; the exact proposed declaration
name and the nonautonomous vector-block evolution definition were
absent. GitHub exact-name and semantic searches for time-dependent
linear-observable conservation in a finite nonautonomous block
recurrence returned no matches. The existing
`finiteVectorBlockEvolution_conserved_linear_observable` treats
autonomous blocks and fixed observation matrices; it does not cover
time-varying block matrices and time-varying observation
coefficients. The new declarations are inside
`namespace CRPCRD.Omnidirectional`, after the vector block
evolution and matrix-vector identities on which the proof relies.

**UNVERIFIED:** code commit `0e9aaf8` is pushed to `main`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 module and full repository
builds are pending. No local build or GitHub Actions were run.


## 有限 POVM の任意イベントへの coarse-graining と正値性 (2026-12-27)

Added `finiteGeneralPOVMEventEffect` and
`finiteGeneralPOVM_eventEffect_positive` to
`CRPCRD/FiniteGeneralQuantumMeasurement.lean`. For any subset
of outcomes, the sum of its effects is again positive semidefinite.
This formalizes the event effect obtained by coarse-graining an
arbitrary finite collection of POVM outcomes; it does not assume
that the effects commute, have rank one, or are simultaneously
diagonalizable. Also added the corresponding event-probability sum
and its nonnegativity theorem.

**Assumptions:** finite outcome type and finite coordinate type;
a POVM consisting of positive-semidefinite effects whose total sum
is the identity; and an arbitrary finite subset of outcomes. The
input vector is arbitrary and need not be normalized.

**Duplicate check:** searched the exact proposed declaration name
`finiteGeneralPOVM_eventEffect_positive` in the repository; no
match was found. Inspected the complete
`FiniteGeneralQuantumMeasurement.lean` source. The existing
`finiteGeneralPOVM_effect_complement_positive` concerns the
complement of one individual outcome, while
`FiniteDiagonalPOVM` has a two-level diagonal coarse-graining
result. Neither establishes positivity of the sum over an arbitrary
event for a general, possibly noncommuting matrix POVM.

**VERIFIED:** Muse confirmed audit commit `0a82cf6`:
`CRPCRD.FiniteGeneralQuantumMeasurement` passed with exit 0 and
zero errors, and the full repository build succeeded.


## 有限 POVM の coarse-grained event probability 上界 (2026-12-27)

Added `finiteGeneralPOVM_eventReadout_le_normSq` to
`CRPCRD/FiniteGeneralQuantumMeasurement.lean`. The probability
assigned to any subset of outcomes is bounded by the input vector's
squared norm. Thus, for a normalized pure input, every coarse-grained
event has probability at most one, extending the individual-outcome
bound to arbitrary unions of outcomes.

**Assumptions:** finite outcome and coordinate types; a finite POVM
with positive-semidefinite effects summing to the identity; an
arbitrary finite event (subset of outcomes); and an arbitrary input
vector. The input need not be normalized. No commutativity, rank,
or spectral assumptions are imposed.

**Duplicate check:** inspected the complete current
`FiniteGeneralQuantumMeasurement.lean`, searched the exact proposed
declaration name, and searched for a general finite-POVM event
probability upper bound. No same-name or equivalent general event
bound was found. The existing theorem
`finiteGeneralPOVMReadout_le_normSq` handles only one outcome;
the newly added event readout is a sum over an arbitrary subset.

**UNVERIFIED:** code commit `31b0771` is pushed to `main`.
Lean 4.19.0 / Mathlib 4.19.0 module and full repository builds are
pending Muse confirmation. No local build or GitHub Actions were run.


---

## 一般有限 POVM の event と補集合の確率保存 (2026-12-27)

Added `finiteGeneralPOVM_eventReadout_compl` to
`CRPCRD/FiniteGeneralQuantumMeasurement.lean`. It proves that
the probabilities of any finite event and its complement sum exactly
to the input vector's squared norm. For normalized pure inputs this
is one. Unlike the existing two-level diagonal POVM result, this
applies to arbitrary finite matrix POVMs, including noncommuting
effects, and arbitrary finite outcome subsets.

**Assumptions:** finite coordinate and outcome types; positive
semidefinite POVM effects whose sum is the identity; an arbitrary
finite event; and an arbitrary input vector. The input need not be
normalized. No commutativity, rank, or spectral assumptions are
imposed.

**Duplicate check:** inspected the complete
`FiniteGeneralQuantumMeasurement.lean` source and confirmed the
exact declaration name was absent. GitHub exact-name search returned
no match. Semantic search found the existing
`finiteDiagonalPOVMEventProbability_compl`, but that theorem is
restricted to the two-level diagonal POVM and mixed-state structure;
no equivalent complement-normalization theorem for a general
possibly noncommuting matrix POVM was found. The new theorem is
inside `namespace CRPCRD`, after the event readout and total
readout-sum results it uses.

**VERIFIED:** Muse confirmed corrected code commit `a9e6f0a`:
`CRPCRD.FiniteGeneralQuantumMeasurement` passed with exit 0 and
zero errors, and the full repository build succeeded.


## 一般有限 POVM の任意イベント補効果の正半定値性 (2026-12-27)

Added `finiteGeneralPOVM_eventEffect_complement_positive` to
`CRPCRD/FiniteGeneralQuantumMeasurement.lean`. It proves that the
complement of the effect obtained by coarse-graining any finite
outcome event is positive semidefinite. Together with the event
effect positivity theorem, every event effect is therefore bounded
between zero and the identity as an operator, not merely at the
level of a selected input vector.

**Assumptions:** finite coordinate and outcome types; positive
semidefinite effects whose total sum is the identity; and an
arbitrary finite event. No commutativity, rank, or spectral
assumption is imposed.

**Duplicate check:** inspected the complete current
`FiniteGeneralQuantumMeasurement.lean` and searched the exact
proposed declaration name in the repository. GitHub exact-name and
semantic searches found no equivalent complement-positivity theorem
for a general, possibly noncommuting matrix POVM. The existing
single-outcome complement theorem does not cover arbitrary event
sums. The theorem is inside `namespace CRPCRD`, after the event
effect and its positivity theorem.

**VERIFIED:** Muse confirmed audit commit `a3620d0`:
`CRPCRD.FiniteGeneralQuantumMeasurement` passed with exit 0 and
zero errors, and the full repository build succeeded.


## 一般有限 POVM の coarse-grained event Kraus readout (2026-12-27)

Added `finiteGeneralPOVMEventEffectAsEffect`,
`finiteGeneralPOVMEventReadout_eq_effectReadout`,
`finiteGeneralPOVMEventKraus`, and
`finiteGeneralPOVMEventKraus_readout` to
`CRPCRD/FiniteGeneralQuantumMeasurement.lean`. An arbitrary
finite event is packaged as one valid effect, and the square-root
Kraus amplitude of that effect has squared norm equal to the sum of
the original outcome probabilities in the event. This formalizes
coarse-graining at the level of a single effective measurement
branch, rather than only establishing positivity and probability
bounds for the event.

**Assumptions:** finite coordinate and outcome types; positive
semidefinite POVM effects whose total sum is the identity; an
arbitrary finite event; and an arbitrary input vector, not
necessarily normalized. No commutativity, rank, or spectral
assumption is imposed.

**Duplicate check:** inspected the complete current
`FiniteGeneralQuantumMeasurement.lean` and grepped for all four
proposed declaration names. GitHub exact-name searches returned no
matches. Semantic searches found general Naimark isometry results
for multi-Kraus instruments, but no result identifying the square-root
Kraus readout of an arbitrary coarse-grained event with the sum of
its original POVM outcome probabilities. The declarations are inside
`namespace CRPCRD`, after the event-effect positivity and
complement-positivity results they use.

**VERIFIED:** Muse confirmed build commit `3aba1cd`:
`CRPCRD.FiniteGeneralQuantumMeasurement` passed with exit 0 and
zero errors, and the full repository build succeeded. This verifies
the code in commit `7e0470d`.


---

## 有限 POVM の任意イベント／補集合に対する二枝 Kraus 完全性 (2026-12-27)

Added `finiteGeneralPOVMEventKraus_effect` and
`finiteGeneralPOVMEventKraus_compl_completeness` to
`CRPCRD/FiniteGeneralQuantumMeasurement.lean`. The first proves
that the square-root Kraus operator of a coarse-grained event
reconstructs its event effect as K†K. The second proves the
operator-level completeness identity for the two branches formed by
an arbitrary event and its complement. Thus the pair is a valid
two-outcome Kraus family on the full finite space, not merely a
pair whose scalar readout probabilities happen to sum correctly.

**Assumptions:** finite coordinate and outcome types; positive
semidefinite POVM effects summing to the identity; and an arbitrary
finite event S. No commutativity, rank, spectral, input-state, or
normalization assumption is imposed. The result is finite and
discrete.

**Duplicate check:** inspected the complete current
`FiniteGeneralQuantumMeasurement.lean` and grepped for both exact
declaration names; neither existed. GitHub exact-name searches for
both names returned no matches. The existing
`finiteGeneralPOVMEventKraus_readout` proves only equality of the
event-branch scalar readout with the sum of outcome probabilities;
the new result identifies the operator K†K and proves completeness
of the event/complement Kraus pair at matrix level. Both declarations
are inside `namespace CRPCRD`, after the event Kraus definition and
the event/complement effect identities they use.

**VERIFIED:** Muse confirmed audit commit `48fd527`:
`CRPCRD.FiniteGeneralQuantumMeasurement` passed with exit 0 and
zero errors, and the full repository build succeeded. This verifies
the code in commit `c1a6c1e`.


---

## 有限 Cramér–Rao 不等式（有限 score 正規化条件下）(2026-12-27)

Added `finiteCramerRao_positionVariance_mul_fisher_ge_one` to
`CRPCRD/FiniteFisherInformation.lean`. It proves the product of
finite position variance and amplitude Fisher information is at least
one when the finite position/log-score covariance is normalized to
`-1`. This supplies a finite discrete Cramér–Rao inequality rather
than asserting the continuum integration-by-parts identity.

**Assumptions:** finite coordinate type `Fin n`; strictly positive
weights `ρ i`; arbitrary real arrays `ρ'` and `x`; arbitrary
center `μ`; and the explicit finite score-normalization condition
`finitePositionScoreCovariance ρ ρ' x μ = -1`. No probability
normalization `∑ ρ = 1` is needed for this algebraic inequality.
The score-normalization condition is essential and is not claimed
to follow automatically for finite-support data.

**Duplicate check:** inspected and grepped the complete current
`FiniteFisherInformation.lean`; the exact declaration name was
absent. GitHub exact-name search returned no match. The existing
`finitePositionScoreCovariance_sq_le_variance_mul_fisher` proves
the covariance-squared bound but does not instantiate the
unit-normalized score case as a finite Cramér–Rao theorem.

**UNVERIFIED:** code commit `06f1078` is pushed to `main`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 module and full repository
builds are pending. No local build or GitHub Actions were run.


## 有限 Fisher 情報のイベント coarse-graining 収縮不等式 (2026-12-27)

Added `finiteAmplitudeFisherInformation_event_coarseGrain_le` to
`CRPCRD/FiniteFisherInformation.lean`. For any nonempty finite
event, the Fisher contribution formed from the aggregated weight
and aggregated derivative is bounded above by the sum of the
coordinatewise Fisher contributions. This is the event-level
finite data-processing inequality for deterministic coarse-graining.

**Assumptions:** a finite coordinate type; a nonempty event
`s : Finset (Fin n)`; strictly positive weights on that event;
and arbitrary real derivative values. No normalization of the
weights or derivatives, and no assumptions outside the event, are
required.

**Duplicate check:** inspected the complete current
`FiniteFisherInformation.lean`; the exact declaration name was
absent. Repository exact-name search returned no match, and
semantic search for finite Fisher-information coarse-graining or
aggregation found no existing theorem. The existing
`finiteAmplitudeFisherInformation` defines the unaggregated sum,
and the covariance/Fisher Cauchy--Schwarz theorem bounds a different
quantity; neither states contraction for an aggregated event.
The theorem is inside `namespace CRPCRD`, after the Fisher
information definition and its existing inequalities.

**VERIFIED:** Muse confirmed audit commit `3a98bbe`:
`CRPCRD.FiniteFisherInformation` passed with exit 0 and zero
errors, and the full repository build succeeded. This verifies
the theorem in code commit `8bb0bd8`. No GitHub Actions were run.


## 有限 Fisher 情報の coarse-graining 損失の厳密な分散表示 (2026-12-27)

Added `finiteAmplitudeFisherInformation_event_coarseGrain_defect`
to `CRPCRD/FiniteFisherInformation.lean`. It identifies the exact
difference between the fine-event Fisher contribution and the
aggregated-event contribution as the within-event weighted variance
of the logarithmic score `ρ'/ρ`. This gives the equality mechanism
behind the Fisher contraction inequality, rather than only another
upper bound.

**Assumptions:** finite coordinate type; a nonempty finite event;
strictly positive weights on that event; arbitrary real derivative
values. No normalization, sign, or assumptions outside the event
are imposed.

**Duplicate check:** inspected the complete current
`FiniteFisherInformation.lean` and searched the exact proposed
declaration name in the repository; no match was found. Semantic
search for the exact finite coarse-graining defect / within-event
score-variance identity returned no existing theorem. The preceding
`finiteAmplitudeFisherInformation_event_coarseGrain_le` proves
only non-increase; it does not identify the exact defect as a
weighted score variance. The new theorem is inside
`namespace CRPCRD`, after the Fisher definitions and the
coarse-graining inequality it refines.

**UNVERIFIED:** corrected proof commit `7bb1deb` is pushed to `main` (superseding initial implementation commit `85c4a65`).
Muse's Lean 4.19.0 / Mathlib 4.19.0 module and full repository
builds are pending. No local build or GitHub Actions were run.

## 有限 Fisher coarse-graining の等号条件 (2026-12-27)

Added
`finiteAmplitudeFisherInformation_event_coarseGrain_eq_iff`
to `CRPCRD/FiniteFisherInformation.lean`. It characterizes
equality in the finite-event Fisher contraction inequality exactly:
equality holds if and only if the logarithmic score `ρ'/ρ` is
constant across the event, with value equal to the aggregate score.
This identifies precisely when deterministic event aggregation
loses no Fisher information.

**Assumptions:** a finite nonempty event
`s : Finset (Fin n)`; strictly positive weights on that event;
and arbitrary real derivative values. No normalization or
assumptions outside the event are required.

**Duplicate check:** GitHub exact-name search for
`finiteAmplitudeFisherInformation_event_coarseGrain_eq_iff`
returned no matches. Semantic searches for Fisher coarse-graining
equality characterized by a constant logarithmic score and for the
weighted-square equality condition also returned no matches. The
existing exact defect identity
`finiteAmplitudeFisherInformation_event_coarseGrain_defect`
expresses the loss as a weighted score variance, but does not state
the iff characterization of equality. The new theorem is inside
`namespace CRPCRD`, after the defect identity it uses.

**UNVERIFIED:** proof corrected in code commit `73e2b4f`; pending Muse build verification.
Muse's Lean 4.19.0 / Mathlib 4.19.0 module and full repository
builds are pending. No local build or GitHub Actions were run.



---

## 有限混合 spectrum-broadcast 状態の一 fragment 部分トレース (2026-12-27)

Added `finiteSpectrumBroadcastGlobalMatrix_fragmentPartialTrace` and
`finiteSpectrumBroadcastGlobalMatrix_fragmentPartialTrace_eq_mixture`
to `CRPCRD/FinitePointerSpectrumBroadcast.lean`. The new theorem
traces out the pointer and all other fragments from the global
pointer–fragment matrix and proves that the retained fragment is
exactly the branch-weighted mixture of its conditional mixed record
states. The sum fixes the retained row coordinate and sums every
discarded coordinate once.

**Assumptions:** finite pointer, fragment, and local coordinate types;
the existing normalized nonnegative branch weights; and finite
trace-one mixed record density matrices. The support-projector
orthogonality fields are not needed for this marginal identity. No
purity or rank-one assumption is made.

**Duplicate check:** inspected the complete current
`FinitePointerSpectrumBroadcast.lean`; the exact declaration name
was absent. Repository exact-name search returned no matches.
Semantic searches found the existing global trace-one, pointer
marginal, and joint-readout consensus results, but no one-fragment
partial-trace identity recovering the weighted mixed-record state.
The declarations are inside `namespace CRPCRD`, after the global
matrix construction they use.

**UNVERIFIED:** initial code commit `6d9b949`; proof corrections commit `0dfba48` is pushed to `main`. Muse's Lean 4.19.0 / Mathlib 4.19.0 module and full repository builds are pending. No local build or GitHub Actions were run.
Muse's Lean 4.19.0 / Mathlib 4.19.0 module and full repository
builds are pending. No local build or GitHub Actions were run.


## 有限 unrestricted mixed branching 全体状態の trace-one 定理 (2026-12-27)

Added
`finiteUnrestrictedMixedBranchingGlobalMatrix_trace_one` to
`CRPCRD/FinitePureBranchingBroadcast.lean`. It proves that the
pre-trace global matrix of an arbitrary finite classical mixture of
pure branching components has trace one, even when the retained
record vectors differ between mixture components. The proof uses
trace preservation of the finite discarded-coordinate partial trace
and the existing trace-one theorem for the reduced unrestricted
mixture.

**Assumptions:** finite pointer, retained, discarded, and classical
mixture index types; nonnegative normalized classical mixture
weights; in every component, normalized branch amplitudes,
normalized retained records, and pairwise orthonormal discarded
records. No common retained-record hypothesis is imposed. No
positivity assumption on the global matrix is needed for this
trace identity. This is a finite-coordinate result only.

**Duplicate check:** grepped the complete current
`FinitePureBranchingBroadcast.lean` source and searched GitHub for
the exact declaration name
`finiteUnrestrictedMixedBranchingGlobalMatrix_trace_one`; no match
existed before implementation. Semantic searches found the trace-one
theorem for the *reduced* unrestricted mixture, but no trace-one
result for the pre-trace global mixture. The proof is placed inside
`namespace CRPCRD`, after the partial-trace mixture identity and
the reduced-state trace-one theorem it uses.

**UNVERIFIED:** code commit `93d3807` is pushed to `main`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 module and full repository
builds are pending. No local build or GitHub Actions were run.


## 有限 unrestricted mixed branching 全体行列の正値性 (2026-12-27)

Muse confirmed audit commit `e353339`: the target module
`CRPCRD.FinitePureBranchingBroadcast` and the full repository build
both succeeded (exit 0, zero errors). The preceding
`finiteUnrestrictedMixedBranchingGlobalMatrix_trace_one` result is
therefore build-verified.

Added
`finiteUnrestrictedMixedBranchingGlobalMatrix_positive` to
`CRPCRD/FinitePureBranchingBroadcast.lean`. It proves positivity of
the *pre-trace global matrix* for an arbitrary finite classical
mixture, not merely positivity of its reduced matrix. Each pure
component is represented as a rank-one outer product of its full
branching amplitude; finite sums with nonnegative real weights
preserve positive semidefiniteness.

**Assumptions:** finite pointer, retained, discarded, and classical
mixture index types; each component supplies the existing finite
branching data; and every classical mixture weight is nonnegative.
Weight normalization, record normalization, and discarded-record
orthogonality are not required for this positivity theorem itself.
This is a finite-coordinate matrix result.

**Duplicate check:** grepped the current complete
`FinitePureBranchingBroadcast.lean` source and searched GitHub for
the exact name
`finiteUnrestrictedMixedBranchingGlobalMatrix_positive`; no
pre-existing declaration was found. Semantic searches found
positivity results for the reduced matrix and common-record mixed
output, but not for the unrestricted pre-trace global matrix. The
new theorem is inside `namespace CRPCRD`, after the global matrix
definition and after the rank-one positivity helper it uses.

**UNVERIFIED:** code commit `9ab258e` is pushed to `main`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 target-module and full-repository
builds are pending. No local build or GitHub Actions were run.


## 二つの異なる fragment の有限 joint diagonal marginal (2026-12-27)

Added `finiteSpectrumBroadcastGlobalMatrix_twoFragmentJointDiagonal`
to `CRPCRD/FinitePointerSpectrumBroadcast.lean`. After tracing out
the pointer and all other fragments, the joint diagonal distribution
of two distinct retained fragments is the classical branch mixture
of the products of their conditional diagonal distributions. This
makes explicit that each branch is a product across fragments while
the shared classical branch label can still induce correlations
between fragments.

**Assumptions:** finite branch, fragment, and local coordinate types;
two distinct retained fragments; nonnegative normalized branch
weights; and trace-one finite mixed record density matrices. No
purity, rank-one support, or completeness of support projectors is
required. The theorem concerns the joint diagonal marginal; it does
not assert that the full off-diagonal two-fragment reduced matrix
factorizes.

**Duplicate check:** fetched and inspected the complete current
`FinitePointerSpectrumBroadcast.lean`, grepped for the exact proposed
declaration name, and found no occurrence. GitHub exact-name search
also returned no results. Semantic search found the existing
all-fragment readout consensus and one-fragment partial-trace mixture,
but no two-distinct-fragment joint diagonal marginal formula. The
declaration is inside `namespace CRPCRD`, after the global matrix
definition and one-fragment partial-trace result it builds on.

**UNVERIFIED:** code commit `c705a01` is pushed to
`main`. Muse's Lean 4.19.0 / Mathlib 4.19.0 module and full
repository builds are pending. No local build or GitHub Actions were run.


## 二つの異なる fragment の有限 full partial trace (2026-12-27)

Added `finiteSpectrumBroadcastGlobalMatrix_twoFragmentPartialTrace`
and
`finiteSpectrumBroadcastGlobalMatrix_twoFragmentPartialTrace_eq_tensor_product`
to `CRPCRD/FinitePointerSpectrumBroadcast.lean`. The reduced matrix
retains both row and column coordinates of two distinct fragments;
the theorem proves every matrix entry, including off-diagonal
coherences, equals the classical branch mixture of the two local
conditional density-matrix entries' products. Thus it strengthens
the earlier joint-diagonal marginal theorem to the full two-fragment
reduced state.

**Assumptions:** finite branch, fragment, and local-coordinate types;
two distinct retained fragments; the existing data structure's
nonnegative normalized branch weights and trace-one finite mixed
record states. The proof uses trace one to sum out every discarded
fragment. It requires neither purity nor rank-one support nor
completeness of support projectors. The result is finite-dimensional
and does not assert an infinite-dimensional partial-trace theorem.

**Duplicate check:** inspected the complete current
`FinitePointerSpectrumBroadcast.lean`, grepped for the exact new
theorem name (zero prior occurrences), and searched GitHub for that
exact name (zero results). The theorem is inside `namespace CRPCRD`,
after the global matrix definition and the existing one-fragment and
two-fragment diagonal marginal results. The proof uses the existing
finite trace-one local-record assumptions and the finite product-sum
factorization.

**UNVERIFIED:** code is pushed to `main` in commit
`f5a0711` (following initial implementation commit `b66f634`).
The audit update is pushed separately. No Lean build was run locally
and no GitHub Actions workflow was invoked; Muse's target-module and
full-repository Lean 4.19.0 / Mathlib 4.19.0 build remain pending.


## 三つの異なる fragment の有限 joint diagonal marginal (2026-12-27)

Added `finiteSpectrumBroadcastGlobalMatrix_threeFragmentJointDiagonal` to `CRPCRD/FinitePointerSpectrumBroadcast.lean`. After tracing out the pointer and all other fragments, the joint diagonal distribution of three pairwise distinct retained fragments is the classical mixture over the common branch label of the product of the three conditional local diagonal probabilities. Thus each branch is conditionally product across all three fragments, while the shared branch label can still induce genuine three-way correlations in the mixture.

**Assumptions:** finite branch, fragment, and local-coordinate types; three pairwise distinct retained fragments; the existing nonnegative normalized branch weights; and trace-one finite mixed record states. No purity, rank-one support, or completeness of support projectors is required. This is a finite-coordinate joint-diagonal marginal result; it does not claim a full three-fragment off-diagonal partial-trace identity.

**Duplicate check:** inspected the complete current `FinitePointerSpectrumBroadcast.lean`, grepped for the exact declaration name (zero occurrences before insertion; one after insertion), and searched GitHub for the exact name (zero results before insertion). The declaration is inside `namespace CRPCRD`, after the global matrix definition and the two-fragment joint-diagonal result it generalizes. Its factorization uses the existing trace-one assumptions for every discarded fragment.

**UNVERIFIED:** code is pushed to `main` in commit `7e7e50f`. No local Lean build or GitHub Actions workflow was run; Muse's Lean 4.19.0 / Mathlib 4.19.0 target-module and full-repository builds are pending.

## 有限複素行列表示における一般 CHSH ノルム上界 (2026-12-27)

Added `finiteMatrixCHSHOperator_norm_le_two_sqrt_two` to
`CRPCRD/FiniteCHSHOperator.lean`. It states the Tsirelson
`2√2` operator-norm bound directly for arbitrary finite complex
matrices, with self-adjoint involution hypotheses and explicit
cross-party commutation equations. Unlike the singlet-specific
Pauli expectation theorem, it places no restriction on the matrix
dimension or observable basis.

**Assumptions:** finite coordinate type `Fin n`; four complex
matrices, each self-adjoint and squaring to identity; and all four
cross-party commutation relations. No state vector, Pauli
parametrization, or fixed dimension is assumed.

**Duplicate check:** inspected the complete `FiniteCHSHOperator.lean`
and searched the exact proposed declaration name before insertion;
there was no match. Repository semantic search found the general
C⋆-algebra bound and the singlet-specific Pauli bound, but no
declaration stated directly for finite complex matrices. A post-write
grep confirms exactly one occurrence. The theorem is inside
`namespace CRPCRD`, after the general CHSH norm theorem it
specializes.

**Proof scope:** this finite-matrix theorem reuses the already
formalized C⋆-algebra estimate through the standard matrix
C⋆-algebra instance; it is not an independent spectral-decomposition
proof of the Tsirelson bound.

**UNVERIFIED:** code commit `6f5b663b3524a07c1a7e6e1dc5436cd1c8ede754`
is pushed to `main`. The Lean 4.19.0 / Mathlib 4.19.0 target-module
and full-repository builds are pending. No local build or GitHub
Actions were run.



## 三つの異なる fragment の有限 full partial trace (2026-12-27)

Added
`finiteSpectrumBroadcastGlobalMatrix_threeFragmentPartialTrace` and
`finiteSpectrumBroadcastGlobalMatrix_threeFragmentPartialTrace_eq_tensor_product`
to `CRPCRD/FinitePointerSpectrumBroadcast.lean`. Tracing out the
pointer and all other fragments now yields the full three-fragment
reduced matrix as the classical branch mixture of the tensor products
of the three local conditional density matrices. The identity holds
for arbitrary row and column coordinates, so it retains all
off-diagonal coherences in each of the three fragments; it is stronger
than the existing three-fragment joint-diagonal marginal theorem.

**Assumptions:** finite branch, fragment, and local-coordinate types;
three pairwise distinct retained fragments; the existing nonnegative
normalized branch weights; and trace-one finite mixed record states.
No purity, rank-one support, or support-projector completeness is
assumed.

**Duplicate check:** inspected the complete current
`FinitePointerSpectrumBroadcast.lean` and grepped its declarations;
the proposed full three-fragment partial-trace definition and theorem
were absent. GitHub exact-name search for
`finiteSpectrumBroadcastGlobalMatrix_threeFragmentPartialTrace_eq_tensor_product`
returned no match. Semantic search found the existing two-fragment
full partial-trace formula and three-fragment joint-diagonal marginal,
but no full three-fragment off-diagonal partial-trace identity. The
new theorem is inside `namespace CRPCRD`, after the existing
two-fragment full partial-trace theorem and the three-fragment
joint-diagonal theorem it extends.

**UNVERIFIED:** code commit `3f42e76b75ab50dc9d62247f54d733da9cbb873c`
is pushed to `main`. Muse's Lean 4.19.0 / Mathlib 4.19.0 target-module
and full-repository builds are pending. No local build or GitHub
Actions were run.

## Section 12: quantitative spectral gap for a complete finite weighted graph (2026-12-27)

Added `finiteWeightedGraphP123Laplacian_complete_spectral_gap` to
`CRPCRD/FiniteGraphSchrodingerPropagation.lean`. For a finite weighted
graph whose every off-diagonal coupling is at least a common positive
constant `c`, the theorem proves the Poincare/spectral-gap estimate
`c * n * Σᵢ xᵢ² ≤ Σᵢ xᵢ (Lx)ᵢ` for every mean-zero real vertex field.
The constant is explicit: `n*c`. The proof combines the existing
Dirichlet-energy identity, the uniform edge lower bound, and the
finite pairwise-difference identity for a mean-zero vector.

**Assumptions:** finite vertex type `Fin n`; symmetric nonnegative
weights from `FiniteWeightedGraphP123`; a constant `c > 0` with
`c ≤ κᵢⱼ` for every distinct pair; and `Σᵢ xᵢ = 0`. The conclusion
includes positivity of `c`. The uniform lower bound is stronger than
mere connectedness; this theorem does not claim a quantitative gap
for arbitrary sparse connected graphs or a continuum Poincare bound.

**Duplicate check:** inspected the complete current
`FiniteGraphSchrodingerPropagation.lean` and checked that the exact
proposed theorem name was absent. GitHub exact-name search also
returned no match. Existing results characterize the Laplacian kernel
on positive-edge components and establish Dirichlet-energy positivity,
but do not give this quantitative `n*c` lower bound. The theorem is
inside `namespace CRPCRD`, after the Laplacian action and the
Dirichlet-energy identity it uses.

**UNVERIFIED:** code is pushed to `main` in commit
`4eb357b016b1160b0e686c7690b63fdfd25335f7`. The Lean 4.19.0 /
Mathlib 4.19.0 target-module and full-repository builds are pending
Muse's verification. No local build or GitHub Actions were run.


---

## 有限 self-adjoint Kraus family の合成則 (2026-12-27)

Added `finiteProjectiveLudersChannel_compose_eq_product_family`
to `CRPCRD/FiniteGeneralMixedInstrument.lean`. It proves that
applying the Q-channel and then the P-channel equals the single
finite channel with the ordered product Kraus family
`(k,l) ↦ P k * Q l`. The operator order is preserved; no
commutation between the two families is assumed. This is the
finite-dimensional composition law for these self-adjoint Kraus
maps, not merely idempotence of one projective channel.

**Assumptions:** finite outcome and coordinate types; both operator
families are self-adjoint. No idempotence, within-family
orthogonality, completeness, positivity, or input-state
normalization is required.

**Duplicate check:** inspected and grepped the current complete
`FiniteGeneralMixedInstrument.lean` source for the exact final
declaration name; it was absent before insertion. GitHub exact-name
search for the final name returned no matches. Semantic searches
for finite channel composition found no equivalent theorem. The
existing `finiteProjectiveLudersChannel_idempotent` concerns
repeating one orthogonal projective family and does not establish
composition of two arbitrary self-adjoint families. The theorem
is inside `namespace CRPCRD`, immediately after the channel
definition it uses.

**UNVERIFIED:** final code commit
`195e8eb792d42e399b61707a2392ffc0c4aa6b89` is pushed to
`main`. Muse's Lean 4.19.0 / Mathlib 4.19.0 module and full
repository builds are pending. No local build or GitHub Actions
were run.


## 有限 multi-Kraus instrument の Heisenberg ancilla amplification の unital 性 (2026-12-27)

Added `finiteGeneralKrausInstrumentHeisenbergAmplification_one` to
`CRPCRD/FiniteGeneralKrausInstrument.lean`. It proves that the
Heisenberg Kraus map remains unital after tensor amplification by
the identity on every finite ancilla. Together with the
ancilla-amplified positive-semidefinite preservation theorem, this
establishes the finite-level unital completely positive structure
of the adjoint instrument map.

**Assumptions:** finite system, outcome, and Kraus-index types;
an arbitrary finite ancilla; and the existing instrument
Kraus-completeness identity. No positivity or normalization
assumption on an input matrix is involved because the theorem
evaluates the map at the identity.

**Duplicate check:** grepped the complete current
`FiniteGeneralKrausInstrument.lean` before insertion; the exact
declaration name was absent. GitHub exact-name search returned no
matches. Semantic search found the unamplified unitality theorem
`finiteGeneralKrausInstrumentHeisenbergApply_one`, but no
ancilla-amplified unitality theorem. The new theorem is inside
`namespace CRPCRD`, immediately after the amplified
positive-semidefinite preservation theorem it complements.

**UNVERIFIED:** code commit
`ceb2c43075eebee18c4b361204f191d14a239372` is pushed to `main`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 target-module and full-repository
builds are pending. No local build or GitHub Actions were run.


## 三 fragment joint diagonal marginal の有限周辺化整合性 (2026-12-27)

Added `finiteSpectrumBroadcastGlobalMatrix_threeFragmentJointDiagonal_marginalize` to `CRPCRD/FinitePointerSpectrumBroadcast.lean`.
Summing the three-fragment joint diagonal marginal over the third
fragment's local coordinate recovers exactly the existing
two-fragment joint diagonal marginal. The proof uses the finite
three-fragment factorization and the trace-one condition of the
third fragment's conditional density matrix.

**Assumptions:** finite branch, fragment, and local-coordinate types;
three pairwise distinct retained fragment labels; and the existing
trace-one conditional finite density matrices. No purity,
rank-one-support, or support-projector completeness assumption is
required. This is a finite discrete marginal-consistency identity.

**Duplicate check:** inspected the complete current
`FinitePointerSpectrumBroadcast.lean`, grepped for the exact
proposed theorem name (no occurrence), and searched GitHub for the
exact name (no results). The existing two- and three-fragment joint
diagonal formulae give the separate marginals but do not state this
explicit marginalization identity. The new theorem is inside
`namespace CRPCRD`, after both formulae it uses.

**UNVERIFIED:** code commit `a9ebeba69684192ae32ed462520e510b72449aa2` is pushed to
`main`. Muse's Lean 4.19.0 / Mathlib 4.19.0 target-module and
full-repository builds are pending. No local build or GitHub Actions
were run.


## fragment ごとに異なる有限 coarse-grained イベントの joint consensus (2026-12-27)

Added
`finiteSpectrumBroadcastDensity_fragmentwiseCoarseGrained_allFragmentConsensus`
to `CRPCRD/FinitePointerSpectrumBroadcast.lean`. Each fragment may
select its own finite set of pointer branches. The product of the
conditional event probabilities is exactly the indicator that the
branch belongs to every selected set; averaging over branches gives
the total weight of the intersection of those fragment-dependent
events. This extends the existing common-event coarse-grained
consensus theorem to heterogeneous event choices.

**Assumptions:** finite branch and fragment types, with a nonempty
fragment type; the existing finite trace-one mixed record states,
orthogonal self-adjoint idempotent support projectors, and support
conditions in `FiniteSpectrumBroadcastDensityData`. The event family
is an arbitrary map `R → Finset K`. No purity, rank-one support, or
completeness of support projectors is assumed.

**Duplicate check:** fetched the complete current
`FinitePointerSpectrumBroadcast.lean` and grepped for the exact
declaration name; there were zero occurrences. GitHub exact-name
search also returned no matches. The existing
`finiteSpectrumBroadcastDensity_coarseGrained_allFragmentConsensus`
requires every fragment to use the same event `A`; the new theorem
allows a different event `A r) at each fragment and characterizes
the intersection. It is placed inside `namespace CRPCRD`, directly
after the common-event coarse-grained consensus theorem it extends
and after the coarse-grained readout theorem it uses.

**UNVERIFIED:** code commit
`40813eb5099dd140196b7ee7d3cfc80035c6942f` is pushed to
`main`. Muse's Lean 4.19.0 / Mathlib 4.19.0 target-module and
full-repository builds are pending. No local build or GitHub Actions
were run.



## 捨てる部分系への有限 trace-preserving Kraus 操作に対する部分トレース不変性 (2026-12-27)

Added
`finiteGeneralPartialTraceRight_discardedKraus_invariant`
to `CRPCRD/FiniteGeneralPartialTrace.lean`. Applying any finite
Kraus channel solely to the discarded subsystem leaves the reduced
operator on the retained subsystem unchanged. The result extends
the existing invariance under a single discarded-subsystem unitary
to general nonunitary trace-preserving operations, including finite
noise and measure-and-forget channels.

**Assumptions:** finite retained and discarded coordinate types,
a finite Kraus-index type, an arbitrary complex matrix on the joint
system, and the Kraus completeness identity
`∑ e, (V e)ᴴ * V e = 1`. No positivity, Hermiticity, or
trace normalization assumption on the joint matrix is required.

**Duplicate check:** fetched the complete current
`FiniteGeneralPartialTrace.lean` and grepped for the exact proposed
declaration name; no occurrence existed. GitHub exact-name search
returned no results. Semantic repository searches found the existing
discarded-unitary invariance theorem
`finiteGeneralPartialTraceRight_discardedUnitary_invariant`,
but no invariance theorem for an arbitrary finite trace-preserving
Kraus family. The new declaration is inside `namespace CRPCRD`,
after the discarded-factor lift, cyclicity, and unitary-invariance
results it uses, and before the retained-factor lift section.

**UNVERIFIED:** implementation and proof-structure correction
commits `74fbd375c50d5c52ae77df8024fe8a4970caf763` and
`cfaa6b69f15812bc8317abc4db30b193bcb74a95` are pushed to
`main`. Muse's Lean 4.19.0 / Mathlib 4.19.0 target-module and
full-repository builds are pending. No local build or GitHub Actions
were run.

## 捨てる部分系の trace-preserving 操作を消去する有限 bipartite Kraus 縮約則 (2026-12-27)

Added
`finiteGeneralPartialTraceRight_bipartiteKraus_tracePreserving_discarded_reduces_to_retainedKraus`
to `CRPCRD/FiniteGeneralPartialTrace.lean`. For independent Kraus
operations on the retained and discarded factors, if the discarded
operation is trace-preserving, taking the partial trace after both
operations is exactly the retained Kraus operation applied to the
original reduced matrix. This is the trace-preserving specialization
of the general bipartite composition identity and explicitly states
that a local trace-preserving operation on a subsystem being discarded
has no effect on the retained description.

**Assumptions:** finite retained and discarded coordinate types;
finite Kraus-index types E and F; arbitrary complex retained Kraus
operators K and discarded Kraus operators V; arbitrary complex joint
input matrix M; and discarded-family completeness
`∑ f, (V f)ᴴ * V f = 1`. No positivity, Hermiticity, or
normalization assumption on M is required.

**Duplicate check:** inspected the complete current
`FiniteGeneralPartialTrace.lean`, checked the exact proposed
declaration name (absent before insertion), and searched GitHub for
that exact name (no matches). The existing
`finiteGeneralPartialTraceRight_bipartiteKraus_compose` retains the
discarded Kraus effect in its formula and does not state this
trace-preserving reduction to the retained-only channel. The theorem
is inside `namespace CRPCRD` and the existing noncomputable section,
after the bipartite composition theorem it specializes.

**UNVERIFIED:** code commit
`8e0715fe627ff8538728584f4ab2008d45337cba` is pushed to `main`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 target-module and full-repository
builds are pending. No local build or GitHub Actions were run.


## 二つの有限 discarded factor の部分トレース順序独立性 (2026-12-27)

Added `finiteGeneralPartialTraceRight_discardedFactors_commute` to
`CRPCRD/FiniteGeneralPartialTrace.lean`. It proves that discarding
the D and E tensor factors in either order gives the same retained
matrix. The second order is expressed using the canonical swap of
coordinates, so the identity compares the two legitimate iterated
partial-trace routes on the same original input.

**Assumptions:** finite coordinate types A, D, and E; an arbitrary
complex matrix on `(A × D) × E`. No positivity, Hermiticity,
trace-one, or nonemptiness assumption is required.

**Duplicate check:** inspected the current complete
`FiniteGeneralPartialTrace.lean` and its declarations. The existing
`finiteGeneralPartialTraceRight_associative` combines successive
discarding into one trace over a product factor, but does not compare
the two different orders after swapping the tensor coordinates.
GitHub exact-name search for `finiteGeneralPartialTraceRight_discardedFactors_commute` returned no matches. The new
theorem is inside `namespace CRPCRD` and the existing noncomputable
section, immediately after the associativity theorem it complements.

**UNVERIFIED:** implementation is pushed to `main` in commit
`29cb4bac11fc51a8e43a78260d1e509017554976`. Muse's Lean 4.19.0 / Mathlib 4.19.0
target-module and full-repository builds are pending. No local build
or GitHub Actions were run.


## 保持部分系への二段階有限 Kraus 操作の合成則 (2026-12-27)

Added `finiteGeneralPartialTraceRight_retainedKraus_sequential_compose` to
`CRPCRD/FiniteGeneralPartialTrace.lean`. Two successive Kraus
operations on the retained subsystem, with V acting before W, are
equivalent to the flattened product family `(j,i) ↦ W j * V i`.
The same identity shows that the sequential retained operation may
be performed directly on the reduced matrix after discarding D.

**Assumptions:** finite coordinate types A and D; finite Kraus-index
types E and F; arbitrary complex matrices V and W; and an arbitrary
complex joint input M. No Kraus completeness, positivity,
Hermiticity, or trace normalization is assumed.

**Duplicate check:** inspected the current declarations in
`FiniteGeneralPartialTrace.lean` and searched GitHub for the exact
proposed name; no match was found. The existing
`finiteGeneralPartialTraceRight_retainedKraus_intertwines` handles
one retained Kraus family, while the existing sequential composition
laws concern the discarded factor. This theorem adds the missing
two-stage retained-side composition and its compatibility with
partial trace. It is inside `namespace CRPCRD` and the existing
noncomputable section, immediately after the retained-Kraus
intertwining theorem it extends.

**UNVERIFIED:** code commit `c90045e6c338c0abbc15618719db39cb30b76e2c` is pushed to
`main`. Muse's Lean 4.19.0 / Mathlib 4.19.0 target-module and
full-repository builds are pending. No local build or GitHub Actions
were run.


## 異なる有限結果型を持つ三段階 Lüders channel の合成・平坦化則 (2026-12-27)

Added
`finiteProjectiveLudersChannel_three_stage_compose_eq_product_family`
to `CRPCRD/FiniteGeneralMixedInstrument.lean`. The composition
of three arbitrary finite Kraus-form channels is represented by one
channel indexed by the right-associated product outcome type
`κ × (lam × nu)`, with ordered Kraus operators
`P k * (Q l * R m)`. The rightmost channel acts first.

**Assumptions:** finite outcome types `κ`, `lam`, and `nu`, and
the finite coordinate type `ι` already declared in the surrounding
section; arbitrary complex operator families `P`, `Q`, and `R`;
and an arbitrary complex input matrix `A`. No self-adjointness,
projection, orthogonality, completeness, positivity, or
trace-normalization assumption is required.

**Duplicate check:** inspected the complete current
`FiniteGeneralMixedInstrument.lean`, confirmed the exact proposed
declaration name was absent, and searched GitHub for that exact name
with no results. Existing two-stage composition laws do not state
this three-stage flattening identity with three independently typed
outcome spaces. The theorem is inside `namespace CRPCRD` and the
existing `noncomputable section`, after the two-stage composition
law it uses.

**UNVERIFIED:** implementation is pushed to `main` in commit
`4ee76163f62cd29541c7fa44284a38c0aa6b4a76`. Muse's Lean 4.19.0 /
Mathlib 4.19.0 target-module and full-repository builds are pending.
No local build or GitHub Actions were run.


## 三段階有限 Kraus instrument の最終結果周辺化則 (2026-12-27)

Added
`finiteGeneralKrausInstrumentCompose_threeStage_effect_third_marginal` to
`CRPCRD/FiniteGeneralKrausInstrument.lean`. Summing the
three-stage joint effects over all final-stage outcomes recovers
the joint effect of the first two stages. This is an operator-level
marginal identity and therefore holds independently of any selected
input state or outcome probability.

**Assumptions:** three finite Kraus instruments on the same finite
system, with finite outcome and Kraus-index types and their built-in
Kraus completeness identities. No input state or nonzero-probability
assumption is needed.

**Duplicate check:** inspected the current declarations in
`FiniteGeneralKrausInstrument.lean` and confirmed the exact proposed
name was absent; GitHub exact-name search returned no matches. The
existing two-stage `finiteGeneralKrausInstrumentCompose_effect_second_marginal`
does not explicitly state this three-stage joint-effect marginal.
The new theorem specializes that marginal law to the composite of
the first two instruments and is placed after the three-stage
composition and probability-chain declarations it extends.

**UNVERIFIED:** code commit
`9ac184cff411822b9da81e244f31e331e997c31c` is pushed to `main`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 target-module and full-repository
builds are pending. No local build or GitHub Actions were run.


## 有限 weighted graph の complete spectral-gap excess-energy 厳密分解 (2026-12-28)

Added `finiteWeightedGraphP123Laplacian_complete_spectral_gap_defect_identity`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. For every
mean-zero real field and every real comparison level (c), the
Dirichlet energy minus (c n\sum_i x_i^2) is exactly one half of
the sum of edge differences weighted by ((\kappa_{ij}-c)).
Thus the usual complete-graph lower bound is refined to an exact
defect formula; this identity itself needs no positivity or uniform
lower-bound assumption on the couplings.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric
weighted-graph structure (whose couplings are nonnegative); arbitrary
real (c); and a real field with zero mean. No connectedness,
strict positivity, or pointwise lower bound on the couplings is
required for the identity.

**Duplicate check:** exact-name search returned no matches.
Semantic inspection found the existing complete-graph spectral-gap
inequality and the general half-edge Dirichlet-energy identity, but
no exact excess-energy decomposition relative to an arbitrary
comparison level (c). The declaration is appended inside
`namespace CRPCRD`, after the complete-graph spectral-gap theorem
and all referenced energy identities, outside existing proof blocks.

**UNVERIFIED:** code commits
`116117324365d8311a5f5693d547654b7a176271` and
`961e4c9be76a66d15181457983bbb8fade4a963b` are pushed to
`main`. Muse's Lean 4.19.0 target-module and full-repository builds
are pending. No GitHub Actions were run.

## 有限 weighted graph の edgewise threshold に対する Dirichlet energy 厳密欠損分解 (2026-12-28)

Added `finiteWeightedGraphP123Laplacian_edgewise_defect_identity`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. It generalizes
the scalar comparison-level defect identity to an arbitrary
edge-dependent threshold function: subtracting the threshold-weighted
edge energy from the graph Dirichlet energy gives exactly the
edgewise excess-coupling sum. The threshold need not be symmetric,
and no mean-zero condition is needed.

**Assumptions:** finite vertex type `Fin n`, the existing symmetric
finite weighted graph, an arbitrary real function
`c : Fin n → Fin n → ℝ`, and an arbitrary real field
`x : Fin n → ℝ`. No positivity or lower-bound relation between
`c` and the graph couplings is assumed for this exact identity.

**Duplicate check:** the exact declaration name was absent from the
complete source and GitHub exact-name search returned no matches.
The existing `finiteWeightedGraphP123Laplacian_complete_spectral_gap_defect_identity`
only treats one scalar threshold and additionally assumes zero mean;
this theorem permits independent thresholds on every ordered edge.
It is placed inside `namespace CRPCRD`, after the energy identity
and the scalar-threshold defect identity it generalizes, outside all
existing proof blocks. All type parameters and instances are explicit
or inferred from the finite graph structure.

**UNVERIFIED:** code commit
`71dcf45d4447196371ad2a6a660253757741040d` is pushed to
`main`. Muse's Lean 4.19.0 target-module and full-repository builds
are pending. No local build or GitHub Actions were run.

## 有限 tensor product の異なる局所因子に作用する持ち上げ演算子の可換性 (2026-12-28)

Added `finiteGeneralPartialTraceRight_local_lifts_commute` to
`CRPCRD/FiniteGeneralPartialTrace.lean`. It proves that arbitrary
operators lifted from the retained and discarded finite tensor
factors commute on the joint space. This is the algebraic locality
law supporting the interchange of independent local operations.

**Assumptions:** finite retained and discarded coordinate types and
arbitrary complex matrices on each factor. No self-adjointness,
unitarity, positivity, trace preservation, or normalization assumption
is required.

**Duplicate check:** the exact theorem name was absent from the
source, and GitHub exact-name search returned no matches. The source
defines the two local lifts separately and contains partial-trace
bimodule and Kraus-intertwining results, but no explicit operator
commutation theorem for the two lifted tensor factors. The theorem
is inside `namespace CRPCRD` and the existing noncomputable section,
after both lift definitions and before the partial-trace bimodule
theorem; it is outside all existing proof blocks.

**UNVERIFIED:** code commit
`728251e7e66ab289cbf837bc817f43be4382c6ff` is pushed to
`main`. Muse's Lean 4.19.0 target-module and full-repository builds
are pending. No local build or GitHub Actions were run.


## 有限 tensor locality theorem の Muse 指摘に基づく証明修正 (2026-12-28)

Muse の commit `9d50bff` ビルドで報告された
`finiteGeneralPartialTraceRight_local_lifts_commute` の証明失敗を修正。
添字を `⟨a, u⟩` と `⟨b, v⟩` に分解し、
`Fintype.sum_prod_type` による有限直積和の展開後、
`simp` と `ring` で等式を閉じる証明構造に置き換えた。
定理文・仮定・数学的主張は変更していない。

**UNVERIFIED:** 修正コード commit
`36376beb47948e65925942be95aec06ccda902fa` と本監査記録は
`main` に push 済み。Muse の Lean 4.19.0 対象モジュールおよび
全体ビルドの再確認待ち。GitHub Actions は使用していない。


## 有限 weighted graph の異なるシフトに対する Green kernel 合成恒等式 (2026-12-28)

Added `finiteWeightedGraphP123Schrodinger_greenKernel_two_shift_composition`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. For Green-column
families at shifts c and d of the same finite weighted-graph
Schrödinger operator, the c-kernel applied to a d-Green column is
the exact finite convolution appearing in the two-shift resolvent
identity. In particular, the kernel difference is represented by
the product of the two Green kernels and the shift gap; the formula
is written without division and also covers c = d.

**Assumptions:** finite vertex type; one fixed symmetric
nonnegative weighted graph and real on-site potential; pointwise
strict positivity of c + Vᵢ, ensuring uniqueness at shift c; and
two arbitrary Green-column families satisfying their respective
point-source equations at shifts c and d. No connectedness,
positivity at shift d, or independent invertibility premise at d
is required beyond the supplied Green equations.

**Duplicate check:** the exact proposed declaration name was
searched in the repository and returned no matches. Semantic
inspection found the existing conditional two-shift solution
identity and Green-column representation, but no theorem expressing
the resulting identity as an explicit finite convolution of two
Green kernels. The theorem is inside `namespace CRPCRD` and the
existing noncomputable section, immediately after the two-shift
resolvent identity and after the Green representation theorem it
uses; it is outside all existing proof blocks.

**UNVERIFIED:** code commit
`f42abd7c1d723a6ff6250988647bdd7493064a81` and this audit update
are pushed to `main`. Muse's Lean 4.19.0 target-module and
full-repository builds are pending. No local build or GitHub Actions
were run.


## 四段階有限 Kraus instrument の第4 outcome 周辺化則 (2026-12-28)

Added `finiteGeneralKrausInstrumentCompose_fourStage_effect_fourth_marginal`
to `CRPCRD/FiniteGeneralKrausInstrument.lean`. Summing the four-stage
joint effects over every fourth-stage outcome, while retaining
arbitrary selected event subsets in the first three stages, recovers
the three-stage joint-event effect exactly at the operator level.

**Assumptions:** four finite Kraus instruments on the same finite
system, finite outcome and Kraus-index types, and the completeness
identities packaged in their structures; arbitrary finite event
subsets at the first three stages. The fourth-stage outcome is summed
over its full finite type. No input state or nonzero-probability
assumption is required.

**Duplicate check:** exact-name and semantic GitHub searches returned
no matches. The proof applies the existing two-stage fourth-outcome
marginal identity to the composite of the first three instruments.
The declaration is appended after all referenced results, inside
`namespace CRPCRD` and the existing noncomputable section, outside
all existing proofs.

**VERIFIED:** Muse confirmed that code commit
`916deaaa749b826e3fb7ba72b5842cbe861dfd5d` builds successfully:
target module `CRPCRD.FiniteGeneralKrausInstrument` exited 0 with
zero errors, and the full repository build also succeeded. No
GitHub Actions were run.

---


## 五段階 Kraus instrument joint-effect proof の冗長 rewrite 修正 (2026-12-28)

Muse reported that the four-stage expansion in
`finiteGeneralKrausInstrumentCompose_fiveStage_effect_joint_coarse_graining`
failed at the fourth repeated
`finiteGeneralKrausInstrumentSelectiveHeisenbergApply_compose` rewrite
with `no goals`. Removed that redundant fourth rewrite at the reported
line (2288 in the tested revision). The remaining three rewrites are
unchanged.

**VERIFIED:** Muse confirmed that the repair at commit
`6c0b12c70a4ddd150b75fa0c7e23d20f2d763717` was included in tested
commit `b98441f`; target module `CRPCRD.FiniteGeneralKrausInstrument`
exited 0 with zero errors, and the full repository build succeeded.
No GitHub Actions were run.


## 六段階有限 Kraus instrument の条件付き確率 chain rule (2026-12-28)

Added `finiteGeneralKrausInstrumentSequentialOutcomeProbability_sixStage_chain`
to `CRPCRD/FiniteGeneralKrausInstrument.lean`. It extends the
five-stage sequential conditional-probability factorization to six
chronological selective outcomes.

**Assumptions:** six finite Kraus instruments on the same finite
system, finite outcome and Kraus-index types, each instrument's
built-in completeness identity, and a finite density input. The first
five selected outcomes must have strictly positive conditional
probability to define the five intermediate normalized conditional
states. The sixth outcome needs no positivity assumption. No
invertibility assumption is used.

**Duplicate check:** exact-name search returned no matches. A semantic
search found no six-stage conditional chain theorem. The proof composes
the existing one-stage chain identity with the verified five-stage
chain theorem. The declaration is appended after both dependencies,
inside `namespace CRPCRD` and the existing noncomputable section,
outside all existing proof blocks.

**VERIFIED:** Muse confirmed that `main` at commit
`a949904d975ab1761fbecc20b056f71a7b0747d2` builds successfully:
target module `CRPCRD.FiniteGeneralKrausInstrument` exited 0 with
zero errors, and the full-repository build also succeeded. The theorem
code is from commit
`857414994c8f0f64f94143f79e5cae19074c2c1a`. No GitHub Actions
were run.

## 六段階有限 Kraus instrument joint-effect 定理の instance 修正確認 (2026-12-28)

Muse confirmed that the repaired code at commit
`d2e9373ce7a9b8dd3cd10a8115b68b888ecc9087` is included in tested
commit `3868776`: target module
`CRPCRD.FiniteGeneralKrausInstrument` exited 0 with zero errors,
and the full-repository build succeeded. The missing
`[Fintype η] [DecidableEq η]` instances are now present. The
six-stage joint-event coarse-graining theorem is therefore VERIFIED.
No GitHub Actions were run.


## 七段階有限 Kraus instrument の joint-effect coarse-graining (2026-12-28)

Added
`finiteGeneralKrausInstrumentCompose_sevenStage_effect_joint_coarse_graining`
to `CRPCRD/FiniteGeneralKrausInstrument.lean`. For arbitrary finite
event subsets at all seven stages, the joint effect of the
left-associated seven-instrument composite equals the chronological
composition of the seven selective Heisenberg pullbacks applied to
the seventh-stage coarse-grained effect.

**Assumptions:** seven finite Kraus instruments on the same finite
system; finite outcome and Kraus-index types; the completeness
identities packaged in each instrument; and arbitrary finite event
subsets at all seven stages. No input state, invertibility, or
nonzero-probability assumption is required.

**Duplicate check:** exact-name and semantic GitHub searches returned
no matches. The existing six-stage joint-event theorem covers only
six instruments. The new theorem uses the generic two-instrument
joint coarse-graining identity followed by five selective-Heisenberg
composition rewrites. It is appended after all referenced declarations,
inside `namespace CRPCRD` and the existing noncomputable section,
outside all existing proof blocks. All added outcome/Kraus types have
explicit finite and decidable-equality instances.

**VERIFIED:** Muse confirmed that code commit
`5530138541d24f159c7553da0666993cfef37b17` is included in tested
commit `b6071ba`: target module
`CRPCRD.FiniteGeneralKrausInstrument` exited 0 with zero errors,
and the full-repository build succeeded. No GitHub Actions were run.

## 七段階有限 Kraus instrument の最終 outcome 周辺化則 (2026-12-28)

Added
`finiteGeneralKrausInstrumentCompose_sevenStage_effect_seventh_marginal`
to `CRPCRD/FiniteGeneralKrausInstrument.lean`. Summing the seventh
stage's effect over its entire finite outcome type, while retaining
arbitrary selected finite event subsets at each of the first six
stages, recovers exactly the six-stage joint-event effect.

**Assumptions:** seven finite Kraus instruments on the same finite
system; finite outcome and Kraus-index types; each instrument's
built-in Kraus completeness identity; arbitrary finite event subsets
at the first six stages; and full marginalization of the seventh
outcome. No input state, positivity, invertibility, or
nonzero-probability assumption is required.

**Duplicate check:** exact-name and semantic GitHub searches returned
no matches. Existing marginal laws cover two stages and the
four-stage final-outcome case; no seven-stage final-outcome marginal
was present. The proof applies the existing two-instrument
second-outcome marginal theorem pointwise to the composite of the
first six instruments, then sums over the retained six-stage event
tuples. The declaration is placed after the seven-stage joint-effect
theorem and all referenced declarations, inside `namespace CRPCRD`
and the existing noncomputable section, outside all existing proofs.
All additional outcome and Kraus type instances are explicit.

**VERIFIED:** Muse confirmed that commit
`834c356` builds successfully: target module
`CRPCRD.FiniteGeneralKrausInstrument` exited 0 with zero errors,
and the full-repository build succeeded. The theorem code is from
commit `6ec949baf769ed263a7722cbdd82cd97e163464e`.
No GitHub Actions were run.


## 有限 weighted graph の edgewise Dirichlet energy 比較定理 (2026-12-28)

Added `finiteWeightedGraphP123Laplacian_edgewise_energy_comparison` to
`CRPCRD/FiniteGraphSchrodingerPropagation.lean`. It proves a
two-sided energy comparison for an arbitrary nonnegative,
edge-dependent threshold profile dominated pointwise by the graph
couplings: the threshold-weighted edge energy is nonnegative and
is bounded above by the graph Dirichlet energy. This gives a usable
nonuniform edgewise comparison estimate from the exact defect law.

**Assumptions:** finite vertex type `Fin n`; the existing finite
symmetric weighted graph; arbitrary real field `x`; a threshold
`c : Fin n → Fin n → ℝ` with `0 ≤ c i j` and
`c i j ≤ G.kappa i j` for every ordered edge. No mean-zero,
connectedness, or strict-positivity assumption is required.

**Duplicate check:** exact-name GitHub search returned no matches.
Semantic inspection found the exact edgewise defect identity and
scalar-threshold comparison results, but no two-sided energy
comparison for an arbitrary nonnegative edge-dependent lower profile.
The theorem is appended after
`finiteWeightedGraphP123Laplacian_edgewise_defect_identity`, inside
`namespace CRPCRD`, outside all existing proof blocks.

**VERIFIED:** Muse confirmed that commit
`1bad960` builds successfully: target module
`CRPCRD.FiniteGraphSchrodingerPropagation` exited 0 with zero
errors, and the full-repository build succeeded. The theorem code
is from commit `fe67b51347726cd4d5e39a701751b3b736d426bf`.
No GitHub Actions were run.


## 有限 weighted graph の三シフト Green kernel 合成則 (2026-12-28)

Added `finiteWeightedGraphP123Schrodinger_greenKernel_three_shift_composition`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. It composes
the two-shift Green-kernel resolvent difference on the left with a
third Green kernel and identifies the result with the corresponding
finite triple convolution. The identity is stated after multiplying
out the shift difference, so it remains valid when shifts coincide.

**Assumptions:** finite vertex type; one fixed symmetric
nonnegative weighted graph and real on-site potential; pointwise
`0 < c + G.potential i`; and three Green-column families satisfying
their point-source equations at shifts c, d, and e. No positivity
condition at d or e, connectedness, or nonzero shift-gap assumption
is required.

**Duplicate check:** exact-name GitHub search returned no matches.
The existing two-shift theorem gives a single resolvent difference,
but no theorem composing that difference with a third Green kernel
as a finite triple convolution. The new theorem is placed directly
after the two-shift theorem it uses, inside `namespace CRPCRD`, and
outside all existing proof blocks. All assumptions are explicit.

**VERIFIED:** Muse confirmed that tested commit
`b56c851` builds successfully: target module
`CRPCRD.FiniteGraphSchrodingerPropagation` exited 0 with zero
errors, and the full-repository build also succeeded. The two
requested `Finset.mul_sum` repairs are included in that tested
commit. No GitHub Actions were run.


---

## 有限 weighted-graph Schrödinger の四層 Green kernel 合成則 (2026-12-28)

Added `finiteWeightedGraphP123Schrodinger_greenKernel_four_layer_composition`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. It extends the
three-shift resolvent-difference convolution by an arbitrary finite
outer kernel, yielding an explicit four-factor chronological
convolution. The outer kernel need not itself satisfy a Green equation;
the identity is a genuine finite left-composition law and involves no
division by shift differences.

**Assumptions:** finite vertex type; one fixed symmetric nonnegative
weighted graph and real potential; pointwise `0 < c + Vᵢ`; Green
columns at shifts c, d, and e satisfying their point-source equations;
and an arbitrary real outer kernel. No positivity at d or e,
connectedness, outer-kernel equation, or nonzero shift-gap assumption
is required.

**Duplicate check:** exact-name GitHub search returned no matches;
semantic search for four-shift Green-kernel composition also returned
no matches. The theorem is placed immediately after the verified
three-shift theorem it invokes, inside `namespace CRPCRD`, outside
all existing proof blocks. Its finite outer summation and all
assumptions are explicit.

**VERIFIED:** Muse confirmed that the corrected code at commit
`21c5dfe3a2e82fb78138c6f28849bb33b0492013` builds successfully:
target module `CRPCRD.FiniteGraphSchrodingerPropagation` exited 0
with zero errors, and the full-repository build also succeeded.
The proof's final two `calc` steps were replaced with the verified
nested finite-sum rearrangements. No GitHub Actions were run.

---

## 八段階有限 Kraus instrument の joint-event 効果 coarse-graining (2026-12-28)

Added
`finiteGeneralKrausInstrumentCompose_eightStage_effect_joint_coarse_graining`
to `CRPCRD/FiniteGeneralKrausInstrument.lean`. For arbitrary finite
selected event subsets at all eight stages, the joint effect of the
left-associated eight-instrument composite equals the chronological
composition of all eight selective Heisenberg pullbacks applied to
the eighth-stage coarse-grained effect. Every stage remains
outcome-resolved; no intermediate outcome is marginalized.

**Assumptions:** eight finite Kraus instruments on the same finite
system; finite outcome and Kraus-index types (including the explicitly
declared eighth-stage types); the completeness identities built into
the instruments; and arbitrary finite event subsets at all eight
stages. No input state, invertibility, or nonzero-probability
assumption is required.

**Duplicate check:** the exact-name GitHub search returned no
matches, and semantic search for an eight-stage finite Kraus
joint-event coarse-graining law returned no matching declaration.
The theorem extends the existing seven-stage joint-event law by
applying the generic two-instrument joint coarse-graining identity
to the seven-stage composite and then expanding its six selective
Heisenberg composition layers. It is placed after the seven-stage
joint-effect and marginal theorems, inside `namespace CRPCRD` and
the existing noncomputable section, outside all existing proof
blocks. All newly introduced finite outcome and Kraus instances are
explicit.

**UNVERIFIED:** implementation commit
`05bdb9536e990a6bb0259ce971b3621f9c6d108a` and this audit record
are pushed to `main`. Muse's Lean 4.19.0 target-module and
full-repository builds are pending. No local build or GitHub
Actions were run.



---

## 八段階有限 Kraus instrument の最終 outcome marginal consistency (2026-12-28)

Added `finiteGeneralKrausInstrumentCompose_eightStage_effect_eighth_marginal`
to `CRPCRD/FiniteGeneralKrausInstrument.lean`. Summing the eighth
instrument's outcome over its complete finite outcome type, while
retaining arbitrary selected event subsets at the first seven stages,
recovers the seven-stage joint-event effect exactly.

**Assumptions:** eight finite Kraus instruments on the same finite
system; finite outcome and Kraus-index types; each instrument's
built-in Kraus completeness identity; and arbitrary finite event
subsets for the first seven stages. The eighth outcome is summed over
its full finite type. No input state, positivity, invertibility, or
nonzero-probability assumption is required.

**Duplicate check:** exact-name GitHub search for the eight-stage
marginal declaration returned no matches. Semantic search for an
eight-stage final-outcome marginal identity found no matching
declaration. The proof applies the existing two-instrument
second-marginal theorem to the seven-stage composite and the eighth
instrument. The declaration is appended after the eight-stage
joint-event theorem and all referenced dependencies, inside
`namespace CRPCRD` and the noncomputable section, outside existing
proofs.

**VERIFIED:** Muse confirmed that the corrected proof at commit
`d7bc458` builds successfully: target module
`CRPCRD.FiniteGeneralKrausInstrument` exited 0 with zero errors,
and the full-repository build succeeded. The correction replaces
the final marginal proof with the second-marginal theorem applied
to the seven-stage composite and eighth instrument. No GitHub
Actions were run.


---

## 九段階有限 Kraus instrument の最終 outcome marginal consistency (2026-12-28)

Added
`finiteGeneralKrausInstrumentCompose_nineStage_effect_ninth_marginal`
to `CRPCRD/FiniteGeneralKrausInstrument.lean`. Summing the ninth
instrument's outcome over its complete finite outcome type, while
retaining arbitrary selected event subsets at the first eight stages,
recovers exactly the eight-stage joint-event effect.

**Assumptions:** nine finite Kraus instruments on the same finite
system; finite outcome and Kraus-index types (including the ninth
instrument's explicitly declared finite types); each instrument's
built-in Kraus completeness identity; arbitrary finite event subsets
at the first eight stages; and full marginalization of the ninth
outcome. No input state, positivity, invertibility, or
nonzero-probability assumption is required.

**Duplicate check:** exact-name and semantic GitHub searches for a
nine-stage final-outcome marginal returned no matches. The existing
eight-stage marginal theorem stops at eight instruments. The new
theorem applies the generic two-instrument second-marginal identity
pointwise to the left-associated eight-stage composite and ninth
instrument, then sums over the retained eight-stage event tuples.
It is appended after all referenced declarations, inside
`namespace CRPCRD` and the existing noncomputable section, outside
all existing proof blocks. The new outcome and Kraus-index types
have explicit finite and decidable-equality instances.

**UNVERIFIED:** implementation commit
`1d5616a7a6fe4258cdc78c4ce83c1bd424369106` is pushed to `main`.
Muse's Lean 4.19.0 target-module and full-repository builds are
pending. No local build or GitHub Actions were run.


---

## 有限 weighted graph の edgewise energy comparison 等号条件 (2026-12-28)

Added
`finiteWeightedGraphP123Laplacian_edgewise_energy_equality_iff_vanishing_defects`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. It characterizes
equality in the edge-dependent Dirichlet-energy upper comparison:
the threshold-weighted energy equals the graph energy if and only if
every excess-coupling contribution
`(G.kappa i j - c i j) * (x i - x j)^2` vanishes. Equivalently,
the field is constant across every ordered pair whose coupling
strictly exceeds its threshold.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric
finite weighted graph; an arbitrary real edge-threshold profile
`c`; an arbitrary real field `x`; and pointwise domination
`c i j ≤ G.kappa i j`. No strict positivity, connectedness,
mean-zero, or symmetry of the threshold profile is required.

**Duplicate check:** exact-name GitHub search returned no matches.
Semantic search found the edgewise defect identity and the one-sided
energy comparison, but no necessary-and-sufficient equality
characterization. The theorem is placed immediately after
`finiteWeightedGraphP123Laplacian_edgewise_energy_comparison`,
inside `namespace CRPCRD`, outside all existing proof blocks. Its
proof derives termwise vanishing from the nonnegative finite double
sum and conversely substitutes the vanishing terms into the exact
defect identity.

**VERIFIED:** Muse confirmed that tested commit
`0bf8006` includes implementation commit
`b3ac2492672b717b33429652bd7152037022e192`; target module
`CRPCRD.FiniteGraphSchrodingerPropagation` exited 0 with zero
errors, and the full-repository build succeeded. No GitHub Actions
were run.


---

## 捨てる部分系への四段階有限 Kraus 操作の weighted 合成則 (2026-12-28)

Added
`finiteGeneralPartialTraceRight_discardedKraus_four_stage_weighted_compose`
to `CRPCRD/FiniteGeneralPartialTrace.lean`. Four successive finite
Kraus operations on the discarded subsystem flatten to the
left-to-right chronological product family, with an arbitrary
intermediate observable pulled back through all four stages. The
identity retains the full weighted effect, not only the trace or
the unweighted completeness effect.

**Assumptions:** finite discarded coordinate type; finite Kraus-index
types E, F, G, and H; arbitrary complex Kraus families V, W, U, X;
and an arbitrary complex observable T. No completeness, positivity,
Hermiticity, invertibility, or normalization assumption is imposed.

**Duplicate check:** exact-name and semantic GitHub searches returned
no matches. The existing weighted sequential-composition law covers
two stages and the weighted pullback law covers three stages; no
four-stage weighted composition identity was present. The theorem is
appended after both referenced declarations, inside
`namespace CRPCRD` and the existing noncomputable section, outside
all existing proof blocks. Its proof composes the generic two-stage
weighted law with the existing three-stage weighted law.

**UNVERIFIED:** implementation commit
`b48367b5bb864b6ce0c14c0296c4e7eb612183f8` and this audit update
are pushed to `main`. Muse's Lean 4.19.0 target-module and
full-repository builds are pending. No local build or GitHub
Actions were run.


## 七段階有限 Kraus instrument の条件付き outcome 確率 chain rule (2026-12-28)

Added `finiteGeneralKrausInstrumentSequentialOutcomeProbability_sevenStage_chain`
to `CRPCRD/FiniteGeneralKrausInstrument.lean`. The joint probability
of seven selected sequential outcomes factors into the seven
chronological conditional outcome probabilities. Each conditional
state is normalized after the preceding selected outcome; the
seventh outcome itself need not have positive probability.

**Assumptions:** seven finite Kraus instruments on the same finite
system, finite outcome and Kraus-index types, the completeness
identities built into the instrument structures, and a finite density
input. The first six selected outcomes must have strictly positive
conditional probabilities to define the six intermediate conditional
states. No positivity assumption is imposed on the seventh outcome.

**Duplicate check:** exact-name and semantic searches found the
existing six-stage conditional chain rule but no seven-stage
factorization. The proof composes the one-stage conditional chain
rule with the existing six-stage theorem. The declaration is appended
after its dependencies, inside the existing namespace and section,
outside all existing proof blocks.

**UNVERIFIED:** source commit
`6ed87eebf87ba50b4635f4c865666c73ca2e736f` is pushed to `main`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 target-module and full-repository
builds are pending. No GitHub Actions were run.


## 六段階有限 Kraus instrument の joint-event 確率と Born trace pairing (2026-12-28)

Added `finiteGeneralKrausInstrumentCompose_sixStage_joint_event_probability_eq_effectTrace`
to `CRPCRD/FiniteGeneralKrausInstrument.lean`. For arbitrary finite
event subsets at all six stages, the joint-event probability equals
the Born trace pairing of the input density matrix with the
chronological selective Heisenberg pullbacks of the sixth-stage
coarse-grained effect. This connects the six-stage operator
coarse-graining identity to the corresponding state-level event
probability, retaining arbitrary event sets at every stage.

**Assumptions:** six finite Kraus instruments on the same finite
system, finite outcome and Kraus-index types, their built-in
completeness identities, a finite density input, and arbitrary
finite event subsets at all six stages. No invertibility,
nonzero-probability, or additional normalization assumption is
required.

**Duplicate check:** exact-name search found no six-stage probability
/ effect-trace theorem. Semantic search found the four-stage
probability pairing and the six-stage operator-level coarse-graining
law, but no six-stage state-level Born pairing. The new theorem
combines the one-outcome Born rule, finite linearity of trace, and
the six-stage coarse-graining theorem. It is appended after all
referenced declarations, inside the existing namespace and section,
outside all existing proof blocks.

**UNVERIFIED:** source commit
`f984b8ef3e450ac324515aa3eea2fd2dee66399b` is pushed to `main`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 target-module and full-repository
builds are pending. No GitHub Actions were run.


---

## 七段階有限 Kraus instrument の joint-event 確率と Born trace pairing (2026-12-28)

Added `finiteGeneralKrausInstrumentCompose_sevenStage_joint_event_probability_eq_effectTrace`
to `CRPCRD/FiniteGeneralKrausInstrument.lean`. For arbitrary finite
event subsets at all seven stages, the joint-event probability equals
the Born trace pairing of the input density matrix with the seven
chronological selective Heisenberg pullbacks of the seventh-stage
coarse-grained effect. This is the state-level counterpart of the
existing seven-stage operator-level coarse-graining law.

**Assumptions:** seven finite Kraus instruments on the same finite
system, finite outcome and Kraus-index types, their built-in
completeness identities, a finite density input, and arbitrary finite
event subsets at all seven stages. No invertibility,
nonzero-probability, or additional normalization assumption is
required.

**Duplicate check:** exact-name search returned no match. Semantic
search found the six-stage state-level Born pairing and seven-stage
operator-level coarse-graining theorem, but no seven-stage
state-level joint-event probability pairing. The theorem applies the
one-outcome Born rule, finite linearity of trace, and the seven-stage
effect coarse-graining law. It is appended after all dependencies,
inside the existing namespace and section, outside existing proofs.

**UNVERIFIED:** source commit
`3e93426c9fe7a609eed0ae8423ac8bb6dd89677b` is pushed to `main`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 target-module and
full-repository builds are pending. No GitHub Actions were run.


---

## 有限部分トレースにおける五段階 discarded-Kraus 操作の不可視性 (2026-12-28)

Added `finiteGeneralPartialTraceRight_tracePreserving_fiveStage_discardedKraus_commutes_with_retainedKraus`
to `CRPCRD/FiniteGeneralPartialTrace.lean`. Five chronological
trace-preserving Kraus operations V, W, U, X, Y on the discarded
factor disappear under partial trace, while an arbitrary independent
Kraus operation K on the retained factor remains as the reduced
Kraus operation. The result is an equality of full reduced matrices.

**Assumptions:** finite retained and discarded coordinate types;
finite index types E, F, G, H, I, J; arbitrary complex matrices
V, W, U, X, Y, K and arbitrary complex joint input M; and five
separate completeness identities `∑ V†V = 1`, `∑ W†W = 1`,
`∑ U†U = 1`, `∑ X†X = 1`, and `∑ Y†Y = 1`. No positivity,
Hermiticity, or trace normalization of M is assumed.

**Duplicate check:** exact-name search and semantic search returned
no matching five-stage theorem. The proof composes the last two
discarded stages into the finite family indexed by I × H, derives
its completeness from the weighted sequential-composition identity,
and applies the verified four-stage retained/discarded compatibility
law. The declaration is appended after that dependency, inside
`namespace CRPCRD` and the existing noncomputable section, outside
all existing proof blocks.

**VERIFIED:** Muse confirmed that audit commit `e7313d0` builds successfully: target module `CRPCRD.FiniteGeneralPartialTrace` exited 0 with zero errors, and the full-repository build succeeded. The tested source includes implementation commit `c5d0fd109996256daa7a240140dfb89fa4a33c9b`. No GitHub Actions were run.


---

## 有限 discarded-Kraus 効果の六段階重み付き合成則 (2026-12-28)

Added `finiteGeneralPartialTraceRight_discardedKraus_six_stage_weighted_compose`
to `CRPCRD/FiniteGeneralPartialTrace.lean`. Six chronological
finite Kraus families V, W, U, X, Y, Z flatten to the composite
operator Z * (Y * (X * (U * (W * V)))); the theorem gives the
corresponding nested Heisenberg pullback for an arbitrary observable
T. This is an observable-level composition identity for arbitrary,
potentially non-trace-preserving Kraus families.

**Assumptions:** finite discarded coordinate type and finite index
types E, F, G, H, I, J; arbitrary complex Kraus matrices V, W, U,
X, Y, Z; and arbitrary complex observable T. No completeness,
positivity, Hermiticity, invertibility, or normalization assumptions
are imposed.

**Duplicate check:** exact-name searches for the six-stage theorem
returned no matches. Semantic search did not find a six-stage
weighted discarded-Kraus composition identity. The proof groups
the final three stages into one finite composite family, applies the
existing four-stage weighted composition theorem, and expands the
three-stage weighted composition using its existing theorem. The
declaration is appended inside `namespace CRPCRD` and the existing
noncomputable section, after all referenced dependencies and outside
all existing proof blocks.

**UNVERIFIED:** source commit `6bb459c83abd20bdbdbcaa3a90e4dcc34a113362`
is pushed to `main`. Muse's Lean 4.19.0 target-module and
full-repository builds are pending. No GitHub Actions were run.


**Correction (Muse failure report, 2026-12-28):** Muse reported that
the six-stage weighted-composition proof at tested audit commit
`008beb6` failed around line 1812 due to a missing parenthesis
and product association. The theorem body from the final
`(T : Matrix D D ℂ) :` onward was replaced with the requested
parenthesized grouping
`(Z j * (Y i * X h)) * (U g * (W f * V e))`, and the
corresponding nested weighted-effect expression and two-step
`calc` proof. The theorem statement's assumptions and mathematical
claim were retained.

**UNVERIFIED:** corrected source commit
`815c5546f733ae54346ec52cb2a1e1b7569cbb52` is pushed to
`main`. The complete source file was restored from the preceding
source commit before applying the targeted replacement. Muse's
Lean 4.19.0 target-module and full-repository builds are pending.
No GitHub Actions were run.


**VERIFIED (Muse result, 2026-12-28):** Muse confirmed that audit
commit `b7b2a70` builds successfully: target module
`CRPCRD.FiniteGeneralPartialTrace` exited 0 with zero errors, and
the full-repository build succeeded. This verifies the corrected
six-stage weighted-composition theorem from source commit
`815c5546f733ae54346ec52cb2a1e1b7569cbb52`. No GitHub Actions
were run.


---

## 捨てる部分系への七段階有限 Kraus weighted 効果合成則 (2026-12-28)

Added
`finiteGeneralPartialTraceRight_discardedKraus_seven_stage_weighted_compose`
to `CRPCRD/FiniteGeneralPartialTrace.lean`. Seven successive
finite Kraus families V, W, U, X, Y, Z, Q flatten into the
chronological product family whose final two stages are grouped as
`Q k * Z j`. The theorem equates the full weighted effect sum for
an arbitrary observable T with the seven nested Heisenberg
pullbacks. It therefore extends the arbitrary-observable weighted
composition law from six stages to seven.

**Assumptions:** finite discarded coordinate type D and finite
index types E, F, G, H, I, J, K; arbitrary complex Kraus matrices
V, W, U, X, Y, Z, Q; and an arbitrary complex observable T.
No completeness, positivity, Hermiticity, invertibility, or
normalization assumption is imposed.

**Duplicate check:** exact-name GitHub search for the seven-stage
declaration returned no matches. Semantic search for a seven-stage
weighted Kraus composition law on a discarded finite subsystem
with arbitrary observable also returned no matches. The proof
applies the existing six-stage weighted composition theorem to the
composite final family `fun r : K × J => Q r.1 * Z r.2`, then
expands that family with the existing two-stage weighted
sequential-composition identity. The theorem is appended after both
dependencies, inside `namespace CRPCRD` and the existing
noncomputable section, outside all existing proof blocks. All
finite index instances are explicit.

**VERIFIED (Muse result, 2026-12-28):** Muse confirmed that corrected source commit
`f7e63eac964610b24ad779536e9dadf3f0014a87` builds successfully:
target module `CRPCRD.FiniteGeneralPartialTrace` exited 0 with zero
errors, and the full-repository build succeeded. The correction
adds the missing closing parenthesis in the first `calc` step.
No GitHub Actions were run.

---

## 任意の有限確率核に対する不変確率状態の存在（Cesàro 平均とコンパクト性、2026-12-28）

Added `finiteStochasticKernel_exists_invariantProbability` to
`CRPCRD/FiniteStochasticEvolution.lean`. This is a finite/discrete
existence theorem only: it does not assert an invariant probability
measure for continuous or general state spaces. Starting from a
point-mass probability state, the proof forms Cesàro averages of its
iterates. Each average lies in the compact standard probability
simplex. The existing
`finiteStochasticEvolutionIterate_cesaro_l1_drift` estimate bounds
the one-step defect by (2/(m+1)). A convergent subsequence therefore
has zero limiting defect. Coordinatewise continuity of the finite
stochastic evolution identifies the limit as an invariant state.

**Assumptions:** exactly a finite column-stochastic kernel
`K : FiniteStochasticKernel n` and `0 < n`. Nonnegativity and
column sums equal to one are part of the existing kernel definition;
they are not additional hypotheses hidden in auxiliary lemmas.
No irreducibility, reversibility, detailed balance, aperiodicity,
or positive lower bound on transition weights is assumed. The theorem
is inside `namespace CRPCRD.Omnidirectional`, after the Cesàro drift
and boundary-identity dependencies, and before the namespace closes.

**Duplicate check:** exact-name search for
`finiteStochasticKernel_exists_invariantProbability` returned no
declaration. The earlier unverified draft of this same result in this
file was renamed to the requested canonical name; no second theorem
with the same conclusion was added. The telescoping helper proof was
simplified to match the already established drift proof and avoid an
unnecessary simplifier followed by a potentially redundant tactic.
Source commit: `eace3b2003fd7d18a43f280d1867705076295671`.

**UNVERIFIED:** no Lean build was run for this source change. Muse's
Lean 4.19.0 target-module build and full-repository build are pending.
No GitHub Actions were run.



**Correction (Muse failure report, 2026-12-28):** Muse reported
seven errors in the first implementation at source commit
`eace3b2`. The correction addresses the common API/type causes
rather than applying isolated tactic substitutions: the compact
simplex is now instantiated with its index type only
(`stdSimplex (Fin n)`), convergence statements use the fully
qualified `Filter.Tendsto`, and the coordinatewise estimate now
supplies `Finset.single_le_sum` with its explicit finite set and
coordinate-indexed nonnegative summand. The point-mass state's
nonnegativity proof now splits on equality with its support and
simplifies `Pi.single_apply` explicitly; its total-mass proof also
uses the explicit single-function simplification. The invariant
probability theorem's statement and sole nonemptiness hypothesis
`0 < n` are unchanged. The theorem remains a finite/discrete result.

**UNVERIFIED:** corrected source is pushed to `main`; Muse's
Lean 4.19.0 target-module and full-repository builds are pending.
No `error/error.md` changes and no GitHub Actions were used.


**Follow-up API correction:** final inspection of the pushed source
showed that the compactness invocation still carried the obsolete
scalar argument even though the membership type had been corrected.
It is now consistently written as
`isCompact_stdSimplex (Fin n)`, matching the index-type-only
standard-simplex API. This is part of the same unverified correction
round; the theorem statement and assumptions remain unchanged.


**Correction (Muse failure report, 2026-12-28; source commit `af17362ce36df516ff33d60f53146bf64b8dbd97`):** applied the requested Lean 4.19 API and elaboration corrections to `finiteStochasticKernel_exists_invariantProbability`: the initial point mass is defined by an explicit coordinatewise conditional; the standard simplex uses its index-type-only argument; convergence types and filters are explicitly qualified; the coordinatewise `single_le_sum` arguments remain explicit; the missing absolute-value delimiter in the telescoping calc step is restored; and the bound-limit proof uses `Filter.tendsto_add_atTop_nat` with composition. The theorem statement and sole hypothesis `0 < n` are unchanged. `error/error.md` was not modified.

**UNVERIFIED:** corrected source is pushed to `main`; Muse's target-module and full-repository builds are pending. No GitHub Actions were used.


**Simplex scalar-type correction (Muse report):** the probability
simplex is now introduced as an explicitly typed set
`Set (Fin n → ℝ)`, defined by
`(stdSimplex ℝ (Fin n) : Set (Fin n → ℝ))`. Cesàro membership is
checked against that typed alias. Compactness is separately named
as `IsCompact probabilitySimplex`, discharged using
`isCompact_stdSimplex (Fin n)` and the same alias. This separates
the scalar parameter of `stdSimplex` from the index parameter of
`isCompact_stdSimplex`, preventing `Fin n` from being elaborated as
the scalar type. The theorem statement and sole hypothesis `0 < n`
are unchanged; this remains a finite/discrete theorem.

**VERIFIED (Muse result, 2026-12-28):** Muse confirmed that the corrected source commit `912fe9e3c1efce61b037ef0957c8d81a488a555d` builds successfully: target module `CRPCRD.FiniteStochasticEvolution` exited 0 with zero errors, and the full-repository build succeeded. This verifies `finiteStochasticKernel_exists_invariantProbability`, including the explicitly typed `stdSimplex ℝ (Fin n)` membership set and the index-only compactness invocation `isCompact_stdSimplex (Fin n)`. The theorem statement and sole hypothesis `0 < n` are unchanged. No GitHub Actions were run.


---

## 有限確率核における不変確率状態の凸結合閉性 (2026-12-28)

Added `finiteStochasticEvolution_invariant_convexCombination` to
`CRPCRD/FiniteStochasticEvolution.lean`. For one fixed finite
column-stochastic kernel, any convex combination of two invariant
probability states is again invariant. Thus the invariant probability
states form a convex subset of the finite probability simplex.

**Assumptions:** a finite nonnegative column-stochastic kernel K;
two finite probability states ρ and σ satisfying
`finiteStochasticEvolution K ρ = ρ` and
`finiteStochasticEvolution K σ = σ`; and a real mixing coefficient
t with `0 ≤ t` and `t ≤ 1`. No irreducibility, uniqueness,
reversibility, or strictly positive transition weights are assumed.

**Duplicate check:** exact-name and semantic GitHub searches did not
find this convex-closure theorem. The proof constructs the mixed
probability state, verifies nonnegativity and unit total mass, and
uses finite-sum linearity together with the two invariance equations.
It is appended after all referenced declarations, inside
`namespace CRPCRD.Omnidirectional`, outside existing proofs.

**UNVERIFIED:** implementation source commit
`646df3a705fac39deba800c7b1facfe8fb17db39` is pushed to `main`. Muse's
Lean 4.19.0 target-module and full-repository builds are pending.
No GitHub Actions were run.


---

## 有限確率核の凸混合に対する共通不変状態の保存 (2026-12-28)

Added `finiteStochasticKernelConvexCombination` and
`finiteStochasticEvolution_invariant_under_kernelConvexCombination`
to `CRPCRD/FiniteStochasticEvolution.lean`. If one finite
probability state is invariant under each of two finite stochastic
kernels, it remains invariant under every convex mixture of those
kernels. The kernel mixture is itself proved to be column-stochastic.

**Assumptions:** finite nonnegative column-stochastic kernels K and L;
a finite probability state ρ with
`finiteStochasticEvolution K ρ = ρ` and
`finiteStochasticEvolution L ρ = ρ`; and a real coefficient t
satisfying `0 ≤ t` and `t ≤ 1`. No irreducibility, uniqueness,
reversibility, or strictly positive transition weights are assumed.

**Duplicate check:** exact-name and semantic GitHub searches found
no existing common-invariant-state theorem for convex mixtures of
finite stochastic kernels. The definition verifies nonnegativity and
unit column sums; the theorem expands the finite evolution sum,
uses linearity, and applies both invariance hypotheses. Both
declarations are appended inside `namespace CRPCRD.Omnidirectional`,
after all referenced declarations and outside existing proofs.

**VERIFIED (Muse result, 2026-12-28):** Muse confirmed that audit
commit `795043c` builds successfully: target module
`CRPCRD.FiniteStochasticEvolution` exited 0 with zero errors, and
the full-repository build succeeded. This verifies the theorem in
source commit `301d79d0da201dd87d587fe60cdf8d553ed6c9fb`.
No GitHub Actions were run.


---

## 有限個の確率核の凸混合に対する共通不変状態の保存 (2026-12-28)

Added `finiteStochasticKernelFiniteConvexCombination` and
`finiteStochasticEvolution_invariant_under_finiteKernelConvexCombination`
to `CRPCRD/FiniteStochasticEvolution.lean`. A finite family of
column-stochastic kernels is mixed using arbitrary nonnegative
weights summing to one. The resulting kernel is proved
column-stochastic, and any probability state invariant under every
member of the family remains invariant under the mixture.

**Assumptions:** a finite kernel-index type `α`; kernels
`K : α → FiniteStochasticKernel n`; a finite probability state ρ;
pointwise invariance under every kernel; and weights
`w : α → ℝ` with `0 ≤ w a` for all a and `∑ a, w a = 1`.
No irreducibility, uniqueness, reversibility, or strict positivity
of transition weights is assumed. This strictly generalizes the
two-kernel convex-mixture result.

**Duplicate check:** exact-name search found no declarations for
the new definition or theorem. Semantic search found no finite-family
weighted-mixture invariance result. The declarations are appended
inside `namespace CRPCRD.Omnidirectional`, after the existing
two-kernel mixture theorem and outside all existing proof blocks.
The proof explicitly exchanges the two finite sums and factors the
common invariant-state equation.

**VERIFIED (Muse result, 2026-12-28):** Muse confirmed that
source commit `8bfc669` builds successfully for the target module
`CRPCRD.FiniteStochasticEvolution`. This verifies
`finiteStochasticEvolution_invariant_under_finiteKernelConvexCombination`.
The separate full-repository build failed in
`CRPCRD.FiniteMultiviewRayReconstruction` at the ray-coverage
documentation-comment issue; that failure is unrelated to this
module. The implementation source history is
`bdcfdfe1941d988628580d5b9d63499a3cafc1f4`,
`447472968916a5157036d276bcef46c8ca5b7e84`,
`7262dc47eee4e70dc172fbd97b954d2102b80294`, and
`8bfc6696b0a41692dbd70879a1827bb13a126ed2`.
No GitHub Actions were run.

---

## 有限 visibility-weighted ray objective の任意スケール中心二階差分恒等式 (2026-12-28)

Added `finiteVisibilityRayObjective_scaled_centered_second_difference`
to `CRPCRD/FiniteMultiviewRayReconstruction.lean`. For every real
scale `t), the sum of the objective at `x + t • v` and
`x - t • v`, minus twice its value at `x`, equals
`2 * t^2` times the information quadratic energy of `v`.
This strictly generalizes the already verified unit-scale centered
second-difference identity and exposes the exact scale dependence
of the finite quadratic objective.

**Assumptions:** `FiniteVisibilityWeightedRayData n`, arbitrary
`x v : Vec3`, arbitrary `t : ℝ`, and self-adjointness of the
assembled information operator. No positive definiteness, transverse
coverage, nonzero displacement, or positive lower bound on visibility
is assumed. The result remains within the finite calibrated-ray model.

**Duplicate check:** exact-name searches for
`finiteVisibilityRayObjective_scaled_centered_second_difference`
and `finiteVisibilityRayObjective_centered_second_difference_scaled`
returned no matches. The existing exact increment theorem gives the
two signed increments; their linear terms cancel and their quadratic
terms both scale as `t^2`. The declaration is appended immediately
after the unit-scale centered identity, inside
`namespace CRPCRD.Omnidirectional`, after all dependencies and
outside existing proofs. Existing definitions and theorem statements
are unchanged.

**VERIFIED (Muse result, 2026-12-28):** Muse confirmed that audit
commit `0052a57` builds successfully: target module
`CRPCRD.FiniteMultiviewRayReconstruction` exited 0 with zero errors,
and the full-repository build succeeded. This verifies the scaled
centered second-difference theorem in source commit
`38c1f382aa74d81e3775218d9d91aa00c3188ee8`. No GitHub Actions were
run.



---

## 有限 visibility-weighted ray objective の混合二階差分・交差曲率恒等式 (2026-12-28)

Added `finiteVisibilityRayObjective_mixed_second_difference` to
`CRPCRD/FiniteMultiviewRayReconstruction.lean`. For arbitrary
displacements u and v, the mixed finite difference
F(x+u+v) - F(x+u) - F(x+v) + F(x) equals
2⟨H_occ u,v⟩. This identifies the exact bilinear cross-curvature
of the finite visibility-weighted objective and gives the
two-direction polarization form of its quadratic structure.

**Assumptions:** finite `FiniteVisibilityWeightedRayData n`,
arbitrary `x u v : Vec3`, and self-adjointness of the assembled
information operator. No positive definiteness, transverse
coverage, nonzero displacement, or positive visibility lower bound
is assumed.

**Duplicate check:** exact-name search returned no match.
Semantic searches for a visibility-ray mixed finite-difference
identity and a finite multiview objective cross-difference found
no matching declaration. The proof subtracts the existing exact
increment identity at base points x+u and x; self-adjointness
identifies the remaining cross term with ⟨H_occ u,v⟩. The theorem
is appended after the scaled centered second-difference theorem,
inside `namespace CRPCRD.Omnidirectional`, after all dependencies
and outside existing proofs. Existing definitions and theorem
statements are unchanged.

**UNVERIFIED:** source commit
`ea5e636fb0352f23fe7db3627e8175d3ed262b99` is pushed to `main`.
Muse's Lean 4.19.0 target-module and full-repository builds are
pending. No local build or GitHub Actions were run.


**Correction (Muse Lean 4.19.0 failure report, 2026-12-28):** the
initial shear-witness source used the reserved token `λ` as an
ordinary identifier in the phase-update definition and theorem
parameter. All occurrences in the new shear-witness section have
been renamed to the ordinary identifier `lam`, including the
corresponding documentation references. This is a lexical/parser
correction only: both theorem statements, assumptions, definitions
of the update, and proof claims are unchanged.

**UNVERIFIED:** corrected source commit
`d057e453d80eb099014f1307d2ff4284639c8a02` is pushed to `main`.
Muse's target-module and full-repository rebuilds are pending.
No `error/error.md` changes and no GitHub Actions were used.


---

## 有限 Boolean 格子の transverse shear 点ごとの応答公式 (2026-12-28)

Added `finiteShearPotentialPhaseUpdate_thirdComponent_pointwise` to
`CRPCRD/FiniteTheorem24_1DiscreteShear.lean`. For every vertex,
the third component of the density/phase shear generated by the
explicit transverse potential-gradient update is exactly
`-lam * (if x then -1 else 1) * (if y then -1 else 1)`.
Thus the response magnitude is the absolute value of the update
coefficient, and its sign alternates independently across the first
and second Boolean coordinates.

**Assumptions:** the finite periodic grid
`Bool × Bool × Bool`; the existing seed density depending only on
the first coordinate; the existing transverse potential depending
only on the second coordinate; an arbitrary real update coefficient
`lam`; and an arbitrary grid vertex. No nonzero-coefficient,
positivity, or field-equation assumption is required. The update
remains the explicitly defined finite kinematic rule, not a
discretized Schrödinger evolution.

**Duplicate check:** exact-name search for
`finiteShearPotentialPhaseUpdate_thirdComponent_pointwise` and
semantic searches for the pointwise third-component profile of this
finite shear update returned no matches. The existing theorem only
establishes nonvanishing at the single vertex
`(false,false,false)` for nonzero `lam`; it does not give the
all-vertex signed response formula. The new theorem is placed inside
`namespace CRPCRD`, after the existing shear-update definitions
and witness theorem, outside all proof blocks. Existing definitions
and theorem statements are unchanged.

**VERIFIED (Muse result, 2026-12-28):** Muse confirmed that
corrected source commit
`d1f6f8221670471bbbd377694bb8f46db43066e4` builds successfully:
target module `CRPCRD.FiniteTheorem24_1DiscreteShear` exited 0
with zero errors, and the full-repository build succeeded. The
verified correction performs explicit Boolean-coordinate case
splits in the final pointwise algebraic proof; the theorem statement
and assumptions are unchanged. No `error/error.md` changes and no
GitHub Actions were used.


---

## 有限 Boolean 格子の transverse shear 全ベクトル点ごとの特徴付け (2026-12-28)

Added `finiteShearPotentialPhaseUpdate_fullVector_pointwise` to
`CRPCRD/FiniteTheorem24_1DiscreteShear.lean`. For every update
coefficient, the complete density/phase shear vector is exactly
`(0, 0, p ↦ -lam * sign(x) * sign(y))): the first two components
vanish at every vertex, while the third has the signed profile
proved by the preceding pointwise component theorem. This identifies
the full vector response, not merely one component or a nonzero
witness.

**Assumptions:** the finite periodic grid
`Bool × Bool × Bool`; the existing seed density depending only on
the first coordinate; the existing transverse potential depending
only on the second coordinate; and an arbitrary real update
coefficient `lam`. No nonzero-coefficient, positivity,
normalization, or field-equation assumption is required. The update
is the explicit finite kinematic potential-gradient rule.

**Duplicate check:** exact-name search for
`finiteShearPotentialPhaseUpdate_fullVector_pointwise` and semantic
searches for the full-vector pointwise shear response returned no
matches. The existing theorem
`finiteShearPotentialPhaseUpdate_thirdComponent_pointwise` gives
only the third component; the earlier zero-shear and nonzero-witness
theorems do not establish the vanishing of the first two components
at every vertex. The new theorem is placed inside `namespace CRPCRD`,
after its component theorem and all referenced definitions, outside
all proof blocks. Existing declarations and theorem statements are
unchanged.

**UNVERIFIED:** source commit
`ffbcd2b9a5185a3d292265a59167fb9557d846d6` is pushed to `main`.
Muse's Lean 4.19.0 target-module and full-repository builds are
pending. No `error/error.md` changes and no GitHub Actions were used.


---

## 有限確率核の共通 minorization による定常分布の摂動安定性 (2026-12-28)

Added `finiteStochasticKernel_invariantProbability_l1_perturbation_bound`
to `CRPCRD/FiniteStochasticEvolution.lean`. For invariant
probability states of two different finite stochastic kernels, the
L¹ distance is bounded by the stationary-state-weighted columnwise
kernel discrepancy divided by the mass of a common minorizing measure
for the reference kernel. This is a quantitative stationary-state
sensitivity estimate, not merely uniqueness under a fixed kernel.

**Assumptions:** finite column-stochastic kernels K and L; a common
minorizing vector ν with νᵢ ≥ 0, νᵢ ≤ Kᵢⱼ for every i,j, and
0 < ∑ᵢ νᵢ ≤ 1; and invariant probability states ρ and σ for K and L,
respectively. No irreducibility, reversibility, or entrywise
positivity of L is required.

**Duplicate check:** exact-name search and semantic inspection of
`FiniteStochasticEvolution.lean` found no stationary-distribution
perturbation estimate. Existing results prove contraction for a
single kernel, uniqueness under minorization, and one-step evolution
stability under simultaneous input/kernel perturbations; none bounds
the distance between stationary states of two different kernels.
The proof combines the zero-mass Doeblin contraction for K with the
existing one-step kernel perturbation estimate at σ and the triangle
inequality. The theorem is appended after all dependencies, inside
`namespace CRPCRD.Omnidirectional`, outside all proof blocks.
No existing declaration was changed.

**Proof normalization correction:** source commit `b7afe73796372c740d2c6b5a044720ac4ab0e57c` removes an over-eager simplification of the evolved-state terms and makes the triangle-decomposition coordinates explicit. The theorem statement and assumptions are unchanged.\n\n**VERIFIED (Muse result, 2026-12-28):** Muse confirmed source commit
`e5e43b692507c7e6cf20e3727252cd7c569054ee` builds successfully:
`CRPCRD.FiniteStochasticEvolution` exited 0 with zero errors, and the
full-repository build succeeded. The tested source includes the
namespace-placement and proof-rewrite corrections. No `error/error.md`
changes and no GitHub Actions were used.


---

## 有限列確率核の任意有限逐次合成に対する共通不変状態の保存 (2026-12-28)

Added
`finiteStochasticEvolution_invariant_under_finiteKernelComposition`
to `CRPCRD/FiniteStochasticEvolution.lean`. It proves closure of a
common invariant probability state under an arbitrary finite ordered
sequence of stochastic kernels: if the state is invariant under a
seed kernel and every kernel in a finite list, it remains invariant
under the list-folded composition. This extends the existing
one-step composition identity to finite sequences of varying kernels.

**Assumptions:** one finite state space; a seed finite nonnegative
column-stochastic kernel; a finite list of finite nonnegative
column-stochastic kernels on that same space; and one probability
state invariant under every kernel in the seed-plus-list family. No
irreducibility, uniqueness, reversibility, positive lower bound, or
stationarity of intermediate states beyond the common invariance
premise is assumed.

**Duplicate check:** exact-name and semantic searches for finite-list
kernel-composition invariance returned no match. The module already
contains binary kernel composition, its associativity, and the
identity that evolution by a binary composition equals two successive
steps. It did not state closure for an arbitrary finite list. The new
induction uses that binary identity at each fold step and preserves the
same invariant state throughout. It is placed immediately after the
binary evolution-composition theorem, inside
`namespace CRPCRD.Omnidirectional`, after all referenced declarations
and outside all proof blocks. No existing definition or theorem
statement was changed.

**VERIFIED (Muse result, 2026-12-28):** Muse confirmed audit commit
`0860ebf029cb48e3f6c31a3dc5bc79b4563e0e53`: target module
`CRPCRD.FiniteStochasticEvolution` exited 0 with zero errors, and
the full-repository build succeeded. This verifies source commit
`b7f07113d6ae55fafb9afc48743886205c7d28c6`. No `error/error.md`
changes and no GitHub Actions were used.


## 有限凸混合 kernel の非自律有限時間 L¹ 収縮積則 (2026-12-28)

Added
`finiteStochasticEvolutionNonautonomousIterate_finiteKernelConvexCombination_l1_contraction_bound`
to `CRPCRD/FiniteStochasticEvolution.lean`. At every time step,
the transition kernel may be a different finite convex mixture.
The L¹ distance after m steps is bounded by the initial distance
multiplied by the product of the stepwise mixture-weighted averages
of the component contraction factors.

**Assumptions:** a finite component index type; at every time,
finite nonnegative column-stochastic component kernels; nonnegative
mixture weights summing to one; nonnegative component contraction
factors; and a pairwise L¹ contraction estimate for every component
kernel and every pair of finite probability states. No common
invariant state, time-homogeneity, irreducibility, or reversibility
is assumed.

**Duplicate check:** exact-name search returned no match. A semantic
search found no nonautonomous finite-horizon theorem combining
time-varying convex mixtures with the product of their weighted
component contraction factors. The module already proves the
one-step finite-mixture weighted contraction bound and separate
nonautonomous minorization contraction results, but not this
time-varying mixture composition law. The theorem is appended inside
`namespace CRPCRD.Omnidirectional`, after the mixture contraction
theorem and all referenced definitions. The finite component type,
its instances, and all hypotheses are explicit. No existing
definition or theorem statement was changed.

**VERIFIED (Muse result, 2026-12-28):** Muse reported audit
commit `6cb413f`: source commit
`ddc001cb4ecc64a483b1f77bfe309c117b7da875` builds successfully;
`CRPCRD.FiniteStochasticEvolution` exited 0 with zero errors, and
the full-repository build succeeded. No `error/error.md` changes
and no GitHub Actions were used.


## 任意の一段収縮係数を用いた非自律有限確率発展の摂動安定性 (2026-12-28)

Added
`finiteStochasticEvolutionNonautonomousIterate_l1_general_contraction_perturbation_bound`
to `CRPCRD/FiniteStochasticEvolution.lean`. This generalizes the
minorization-specific finite-horizon perturbation theorem: any
time-dependent pairwise L¹ contraction factors q r in [0,1] may be
used. The initial-state discrepancy is damped by their product,
while the uniform per-step kernel perturbation bounds accumulate
additively.

**Assumptions:** fixed finite state space; two sequences of finite
nonnegative column-stochastic kernels K and L; q r in [0,1];
for every r, a pairwise L¹ contraction estimate with coefficient
q r for K r on all finite probability states; and a nonnegative
uniform columnwise L¹ discrepancy bound δ r between K r and L r.
No common minorizing measure, irreducibility, invariant state,
reversibility, or time-homogeneity is required.

**Duplicate check:** exact-name and semantic searches found no
matching general finite-horizon theorem. The existing
`finiteStochasticEvolutionNonautonomousIterate_l1_contraction_perturbation_bound`
requires a common-minorization vector at every step. This result
replaces that structural premise with the more general, explicit
one-step pairwise contraction estimate, so it applies to contraction
mechanisms not derived from minorization. It is appended inside
`namespace CRPCRD.Omnidirectional`, after the relevant evolution
and perturbation declarations; all finite types and hypotheses are
explicit. No existing definition or theorem statement was changed.

**UNVERIFIED:** corrected source commit
`fd4473ca7c05001ec8e7747332b9d21f51998ffe` is pushed to `main`.
Muse's Lean 4.19.0 target-module and full-repository builds are
pending. No `error/error.md` changes and no GitHub Actions were used.


---

## 有限 weighted-graph Schrödinger resolvent の正値 support と source component の完全一致 (2026-12-28)

Added
`finiteWeightedGraphP123Schrodinger_resolvent_positive_support_iff_source_component`
to `CRPCRD/FiniteGraphSchrodingerPropagation.lean`. It proves an
exact support theorem: a candidate resolvent solution is strictly
positive at vertex i if and only if the nonnegative source is
strictly positive at some vertex in the same positive-coupling
connected component. Equivalently, the positive support of the
solution is exactly the union of positive-edge components that meet
the positive support of the source.

**Assumptions:** finite vertex type `Fin n`; the existing symmetric
nonnegative edge couplings and real on-site potential; strictly
positive diagonal coefficient `c + G.potential i` at every vertex;
a pointwise nonnegative source; and the displayed coordinatewise
resolvent equation for a candidate solution. No global connectedness,
uniform positive lower bound on edge weights, or additional existence,
invertibility, irreducibility, or continuum premise is added. The
claim is solely for the finite weighted-graph model.

**Duplicate check:** exact-name search for
`finiteWeightedGraphP123Schrodinger_resolvent_positive_support_iff_source_component`
returned no match. Semantic inspection found
`finiteWeightedGraphP123Schrodinger_resolvent_pos_on_positive_component`,
which proves that a positive source in the target component implies
strict positivity at the target, but not the converse support
localization. The converse is proved by maximizing the candidate
solution over the target's finite positive-edge component: at a
positive component maximum, every Laplacian summand is nonnegative,
so the resolvent equation forces a strictly positive source value
in that same component. The theorem is appended inside
`namespace CRPCRD` and the existing noncomputable section, after all
referenced declarations and outside proof blocks. No existing
definition or theorem statement was changed.

**Proof cleanup:** corrected source commit
`d2cbe4fa505807524febba5a5ef454df61cf8509` removes an unused local proof binding; the theorem statement and proof argument are unchanged.

**UNVERIFIED:** corrected source commit
`d2cbe4fa505807524febba5a5ef454df61cf8509` is pushed to `main`.
Muse's Lean 4.19.0 / Mathlib 4.19.0 target-module and full-repository
builds are pending. No `error/error.md` changes and no GitHub Actions
were used.
