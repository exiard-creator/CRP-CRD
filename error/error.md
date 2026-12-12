⚠ [6655/6767] Replayed CRPCRD.FiniteObservationFiberClosure
warning: .\.\.\.\CRPCRD\FiniteObservationFiberClosure.lean:96:50: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
✖ [6656/6767] Building CRPCRD.FiniteDimensionalOrthogonalUnit
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteDimensionalOrthogonalUnit.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteDimensionalOrthogonalUnit.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteDimensionalOrthogonalUnit.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteDimensionalOrthogonalUnit.c --json
error: .\.\.\.\CRPCRD\FiniteDimensionalOrthogonalUnit.lean:20:28: expected token
error: Lean exited with code 1
✖ [6659/6767] Building CRPCRD.AbstractBranchWeightEquation
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\AbstractBranchWeightEquation.olean -i .\.\.lake\build\lib\lean\CRPCRD\AbstractBranchWeightEquation.ilean -c .\.\.lake\build\ir\CRPCRD\AbstractBranchWeightEquation.c --json
warning: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:68:13: unused variable `hx`
note: this linter can be disabled with `set_option linter.unusedVariables false`
error: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:147:6: linarith failed to find a contradiction
case zero.h1.h
f : ℝ → ℝ
hadd :
  ∀ (x y : ℝ),
    0 ≤ x →
      0 ≤ y → squaredRadiusBranchProfile f (x + y) = squaredRadiusBranchProfile f x + squaredRadiusBranchProfile f y
hone : squaredRadiusBranchProfile f 1 = 1
hzero : squaredRadiusBranchProfile f 0 = squaredRadiusBranchProfile f 0 + squaredRadiusBranchProfile f 0
hp : squaredRadiusBranchProfile f 0 = 0
a✝ : squaredRadiusBranchProfile f ↑0 < ↑0
⊢ False failed
error: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:287:40: unknown constant 'Filter.nhds'
error: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:304:11: unknown constant 'Filter.nhds'
error: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:337:40: unknown constant 'Filter.nhds'
error: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:368:40: unknown constant 'Filter.nhds'
error: Lean exited with code 1
⚠ [6660/6767] Replayed CRPCRD.FiniteNonlinearMemory
warning: .\.\.\.\CRPCRD\FiniteNonlinearMemory.lean:194:25: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
warning: .\.\.\.\CRPCRD\FiniteNonlinearMemory.lean:208:5: unused variable `hδ`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\FiniteNonlinearMemory.lean:208:18: unused variable `hD₀`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\FiniteNonlinearMemory.lean:364:25: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
✖ [6662/6767] Building CRPCRD.FiniteGeneralDimensionalStabilizer
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteGeneralDimensionalStabilizer.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteGeneralDimensionalStabilizer.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteGeneralDimensionalStabilizer.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteGeneralDimensionalStabilizer.c --json
error: .\.\.\.\CRPCRD\FiniteGeneralDimensionalStabilizer.lean:141:4: unsolved goals
case pos
n : ℕ
i j : Fin n
hij : i ≠ j
hki : ¬j = i
⊢ (if j = i then -1 else 0) = -if j = i then 1 else 0
error: .\.\.\.\CRPCRD\FiniteGeneralDimensionalStabilizer.lean:140:2: unsolved goals
case neg
n : ℕ
i j : Fin n
hij : i ≠ j
k : Fin n
hki : ¬k = i
hkj : ¬k = j
⊢ coordinatePlaneQuarterTurn i j (coordinateBasisN j) k = (-coordinateBasisN i) k
error: .\.\.\.\CRPCRD\FiniteGeneralDimensionalStabilizer.lean:143:2: no goals to be solved
info: .\.\.\.\CRPCRD\FiniteGeneralDimensionalStabilizer.lean:209:76: Try this: ring_nf
error: .\.\.\.\CRPCRD\FiniteGeneralDimensionalStabilizer.lean:173:41: unsolved goals
n : ℕ
hn : 4 ≤ n
k : Fin n
hk : 3 ≤ ↑k
u v : VecN n
i0 : Fin n := ⟨0, ⋯⟩
i1 : Fin n := ⟨1, ⋯⟩
i2 : Fin n := ⟨2, ⋯⟩
h0i : i0 ≠ i2
h0k : i0 ≠ k
h1i : i1 ≠ i2
h1k : i1 ≠ k
hcoord0 : coordinatePlaneQuarterTurn i2 k u i0 = u i0
hcoord1 : coordinatePlaneQuarterTurn i2 k u i1 = u i1
hvcoord0 : coordinatePlaneQuarterTurn i2 k v i0 = v i0
hvcoord1 : coordinatePlaneQuarterTurn i2 k v i1 = v i1
⊢ coordinatePlaneQuarterTurn ⟨2, ⋯⟩ k u ⟨0, ⋯⟩ * coordinatePlaneQuarterTurn ⟨2, ⋯⟩ k v ⟨1, ⋯⟩ -
      coordinatePlaneQuarterTurn ⟨2, ⋯⟩ k u ⟨1, ⋯⟩ * coordinatePlaneQuarterTurn ⟨2, ⋯⟩ k v ⟨0, ⋯⟩ =
    u ⟨0, ⋯⟩ * v ⟨1, ⋯⟩ - u ⟨1, ⋯⟩ * v ⟨0, ⋯⟩
error: .\.\.\.\CRPCRD\FiniteGeneralDimensionalStabilizer.lean:254:19: unsolved goals
n : ℕ
hn : 4 ≤ n
T : VecN n →ₗ[ℝ] VecN n →ₗ[ℝ] VecN n
halt : ∀ (u v : VecN n), (T u) v = -(T v) u
hequiv01 :
  ∀ (u v : VecN n),
    (T (coordinatePlaneQuarterTurn ⟨0, ⋯⟩ ⟨1, ⋯⟩ u)) (coordinatePlaneQuarterTurn ⟨0, ⋯⟩ ⟨1, ⋯⟩ v) =
      coordinatePlaneQuarterTurn ⟨0, ⋯⟩ ⟨1, ⋯⟩ ((T u) v)
hequiv2k :
  ∀ (k : Fin n),
    3 ≤ ↑k →
      ∀ (u v : VecN n),
        (T (coordinatePlaneQuarterTurn ⟨2, ⋯⟩ k u)) (coordinatePlaneQuarterTurn ⟨2, ⋯⟩ k v) =
          coordinatePlaneQuarterTurn ⟨2, ⋯⟩ k ((T u) v)
e0 : VecN n := coordinateBasisN ⟨0, ⋯⟩
e1 : VecN n := coordinateBasisN ⟨1, ⋯⟩
h01ne : ⟨0, ⋯⟩ ≠ ⟨1, ⋯⟩
hR0 : coordinatePlaneQuarterTurn ⟨0, ⋯⟩ ⟨1, ⋯⟩ (coordinateBasisN ⟨0, ⋯⟩) = coordinateBasisN ⟨1, ⋯⟩
hR1 : coordinatePlaneQuarterTurn ⟨0, ⋯⟩ ⟨1, ⋯⟩ (coordinateBasisN ⟨1, ⋯⟩) = -coordinateBasisN ⟨0, ⋯⟩
⊢ (T (coordinateBasisN ⟨0, ⋯⟩)) (coordinateBasisN ⟨1, ⋯⟩) = (T e0) e1
error: .\.\.\.\CRPCRD\FiniteGeneralDimensionalStabilizer.lean:273:62: no goals to be solved
error: .\.\.\.\CRPCRD\FiniteGeneralDimensionalStabilizer.lean:278:62: no goals to be solved
error: Lean exited with code 1
✖ [6663/6767] Building CRPCRD.FiniteAlternatingPairFactorizationGeneral
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteAlternatingPairFactorizationGeneral.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteAlternatingPairFactorizationGeneral.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteAlternatingPairFactorizationGeneral.c --json
info: .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean:75:2: Try this: ring_nf
error: .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean:70:63: unsolved goals
case a.h.h
n : ℕ
b : ↥(PairBivectorN n)
k l : Fin n
⊢ ↑b k l = ↑b k l * (1 / 2) + ↑b l k * (-1 / 2)
error: .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean:89:19: unsolved goals
n : ℕ
W : Type u_1
inst✝¹ : AddCommGroup W
inst✝ : Module ℝ W
R : PairVecN n →ₗ[ℝ] PairVecN n →ₗ[ℝ] W
a : ℝ
b : ↥(PairBivectorN n)
⊢ 2⁻¹ • ∑ x, ∑ x_1, a • ↑b x x_1 • (R (pairCoordinateBasisN x)) (pairCoordinateBasisN x_1) =
    a • 2⁻¹ • ∑ i, ∑ j, ↑b i j • (R (pairCoordinateBasisN i)) (pairCoordinateBasisN j)
error: .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean:103:2: simp made no progress
error: .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean:154:2: simp made no progress
error: .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean:181:36: unsolved goals
case h
n : ℕ
W : Type u_1
inst✝¹ : AddCommGroup W
inst✝ : Module ℝ W
R : PairVecN n →ₗ[ℝ] PairVecN n →ₗ[ℝ] W
L : ↥(PairBivectorN n) →ₗ[ℝ] W
hL : ∀ (u v : PairVecN n), L (pairWedgeN u v) = (R u) v
b : ↥(PairBivectorN n)
⊢ 2⁻¹ • ∑ x, ∑ x_1, ↑b x x_1 • (R (pairCoordinateBasisN x)) (pairCoordinateBasisN x_1) =
    2⁻¹ •
      ∑ x,
        ∑ x_1,
          ↑b x x_1 •
            { toFun := fun b => 2⁻¹ • ∑ i, ∑ j, ↑b i j • (R (pairCoordinateBasisN i)) (pairCoordinateBasisN j),
                map_add' := ⋯, map_smul' := ⋯ }
              (pairWedgeN (pairCoordinateBasisN x) (pairCoordinateBasisN x_1))
error: Lean exited with code 1
✖ [6664/6767] Building CRPCRD.FiniteFactorialPhaseContrast
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteFactorialPhaseContrast.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteFactorialPhaseContrast.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteFactorialPhaseContrast.c --json
warning: .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean:29:5: unused variable `k₀`
note: this linter can be disabled with `set_option linter.unusedVariables false`
error: .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean:74:2: dsimp made no progress
error: .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean:85:2: dsimp made no progress
info: .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean:209:2: Try this: ring_nf
info: .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean:216:2: Try this: ring_nf
info: .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean:224:2: Try this: ring_nf
info: .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean:232:2: Try this: ring_nf
info: .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean:251:2: Try this: ring_nf
info: .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean:279:2: Try this: ring_nf
info: .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean:288:2: Try this: ring_nf
info: .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean:297:2: Try this: ring_nf
error: Lean exited with code 1
✖ [6666/6767] Building CRPCRD.GeneralSymmetricImplicitConnection
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\GeneralSymmetricImplicitConnection.olean -i .\.\.lake\build\lib\lean\CRPCRD\GeneralSymmetricImplicitConnection.ilean -c .\.\.lake\build\ir\CRPCRD\GeneralSymmetricImplicitConnection.c --json
error: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:224:4: linarith failed to find a contradiction
case a
E : Type u_1
inst✝¹ : NormedAddCommGroup E
inst✝ : InnerProductSpace ℝ E
K : E →ₗ[ℝ] E
κ₀ τ : ℝ
hκ : 0 < κ₀
hτ : 0 ≤ τ
hcoercive : ∀ (z : E), κ₀ * ‖z‖ ^ 2 ≤ inner (K z) z
dx dy : E
hrel : dx = dy + τ • K dy
hself : inner dy dy = ‖dy‖ ^ 2
hk : κ₀ * ‖dy‖ ^ 2 ≤ inner (K dy) dy
hτk : 0 ≤ τ * κ₀
a✝ : (1 + τ * κ₀) * ‖dy‖ ^ 2 > inner dy dy + (starRingEnd ℝ) τ * inner (K dy) dy
⊢ False failed
warning: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:420:15: unused variable `hn`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:425:15: unused variable `hn`
note: this linter can be disabled with `set_option linter.unusedVariables false`
error: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:478:14: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
  ?r • (?x - ?y)
E : Type u_1
inst✝¹ : NormedAddCommGroup E
inst✝ : InnerProductSpace ℝ E
K : E →ₗ[ℝ] E
κ₀ τ : ℝ
hκ : 0 < κ₀
hτ : 0 ≤ τ
hcoercive : ∀ (z : E), κ₀ * ‖z‖ ^ 2 ≤ inner (K z) z
u : ℕ → E
q : E
hstep : ∀ (n : ℕ), u n = u (n + 1) + τ • K (u (n + 1) - q)
n : ℕ
⊢ u (n + 1) + τ • K (u (n + 1) - q) - q = u (n + 1) - q + τ • K (u (n + 1) - q)
warning: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:549:17: unused variable `hn`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:598:17: unused variable `hn`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:708:17: unused variable `hn`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:801:17: unused variable `hn`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:872:17: unused variable `hn`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:879:17: unused variable `hn`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:958:17: unused variable `hn`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:965:17: unused variable `hn`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:1094:16: unused variable `hκ`
note: this linter can be disabled with `set_option linter.unusedVariables false`
error: Lean exited with code 1
⚠ [6667/6767] Replayed CRPCRD.FinitePullbackConnection
warning: .\.\.\.\CRPCRD\FinitePullbackConnection.lean:253:5: unused variable `hclosed`
note: this linter can be disabled with `set_option linter.unusedVariables false`
✖ [6669/6767] Building CRPCRD.PhaseContrast
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\PhaseContrast.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\PhaseContrast.olean -i .\.\.lake\build\lib\lean\CRPCRD\PhaseContrast.ilean -c .\.\.lake\build\ir\CRPCRD\PhaseContrast.c --json
error: .\.\.\.\CRPCRD\PhaseContrast.lean:39:41: unsolved goals
k₀ A : ℝ
G P : ℝ → ℝ
E : ℝ → ℝ → ℝ
⊢ (k₀ * A + G 1 + P k₀ + E k₀ 1 - (-(k₀ * A) + G 1 + P (-k₀) + E (-k₀) 1) - (-(k₀ * A) + G (-1) + P k₀ + E k₀ (-1)) +
        (k₀ * A + G (-1) + P (-k₀) + E (-k₀) (-1))) /
      4 =
    k₀ * A + (E k₀ 1 - E (-k₀) 1 - E k₀ (-1) + E (-k₀) (-1)) / 4
error: Lean exited with code 1
✖ [6670/6767] Building CRPCRD.FiniteSpectralSectors
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteSpectralSectors.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteSpectralSectors.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteSpectralSectors.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteSpectralSectors.c --json
error: .\.\.\.\CRPCRD\FiniteSpectralSectors.lean:154:8: failed to synthesize
  DecidablePred P

Additional diagnostic information may be available using the `set_option diagnostics true` command.
error: .\.\.\.\CRPCRD\FiniteSpectralSectors.lean:172:6: failed to synthesize
  DecidablePred ?P

Additional diagnostic information may be available using the `set_option diagnostics true` command.
error: .\.\.\.\CRPCRD\FiniteSpectralSectors.lean:195:10: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
  ?a ^ 2
n : ℕ
κ s t : ℝ
eigenvalue f : Fin n → ℝ
i : Fin n
⊢ Real.exp (-κ * s * eigenvalue i) * Real.exp (-κ * t * eigenvalue i) * f i =
    Real.exp (-κ * s * eigenvalue i + -κ * t * eigenvalue i) * f i
info: .\.\.\.\CRPCRD\FiniteSpectralSectors.lean:198:6: Try this: ring_nf
error: .\.\.\.\CRPCRD\FiniteSpectralSectors.lean:338:6: linarith failed to find a contradiction
case a
n : ℕ
κ t₁ t₂ : ℝ
eigenvalue f : Fin n → ℝ
P : Fin n → Prop
inst✝ : DecidablePred P
hκ : 0 ≤ κ
heigenvalue : ∀ (i : Fin n), 0 ≤ eigenvalue i
ht : t₁ ≤ t₂
i : Fin n
hi : i ∈ Finset.univ
hP : P i
hprod : κ * eigenvalue i * t₁ ≤ κ * eigenvalue i * t₂
hexp : Real.exp (-κ * t₂ * eigenvalue i) ≤ Real.exp (-κ * t₁ * eigenvalue i)
a✝ : Real.exp (-κ * t₂ * eigenvalue i) ^ 2 > Real.exp (-κ * t₁ * eigenvalue i) ^ 2
⊢ False failed
error: .\.\.\.\CRPCRD\FiniteSpectralSectors.lean:416:0: invalid 'end', name mismatch (expected nothing)
error: Lean exited with code 1
✖ [6671/6767] Building CRPCRD.FiniteDimensionalIsometryExtension
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteDimensionalIsometryExtension.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteDimensionalIsometryExtension.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteDimensionalIsometryExtension.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteDimensionalIsometryExtension.c --json
error: .\.\.\.\CRPCRD\FiniteDimensionalIsometryExtension.lean:68:49: expected token
error: Lean exited with code 1
✖ [6674/6767] Building CRPCRD.FiniteStochasticEvolution
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteStochasticEvolution.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteStochasticEvolution.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteStochasticEvolution.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteStochasticEvolution.c --json
error: .\.\.\.\CRPCRD\FiniteStochasticEvolution.lean:176:48: type mismatch
  1
has type
  ℕ : Type
but is expected to have type
  ∑ i, (finiteStochasticEvolution K ρ).population i = 1 : Prop
error: Lean exited with code 1
✖ [6676/6767] Building CRPCRD.FiniteCurvatureEnergy
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteCurvatureEnergy.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteCurvatureEnergy.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteCurvatureEnergy.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteCurvatureEnergy.c --json
error: .\.\.\.\CRPCRD\FiniteCurvatureEnergy.lean:32:11: expected token
error: .\.\.\.\CRPCRD\FiniteCurvatureEnergy.lean:39:9: function expected at
  FiniteCurvatureAdjunction
term has type
  ?m.18928
error: .\.\.\.\CRPCRD\FiniteCurvatureEnergy.lean:52:76: expected token
error: .\.\.\.\CRPCRD\FiniteCurvatureEnergy.lean:70:76: expected token
error: Lean exited with code 1
⚠ [6678/6767] Built CRPCRD.FiniteBlockMemory
warning: .\.\.\.\CRPCRD\FiniteBlockMemory.lean:56:18: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
⚠ [6679/6767] Replayed CRPCRD.FiniteRepeatableRecords
warning: .\.\.\.\CRPCRD\FiniteRepeatableRecords.lean:60:15: `Complex.abs` has been deprecated: use the norm instead
warning: .\.\.\.\CRPCRD\FiniteRepeatableRecords.lean:70:16: `Complex.abs` has been deprecated: use the norm instead
warning: .\.\.\.\CRPCRD\FiniteRepeatableRecords.lean:81:15: `Complex.abs` has been deprecated: use the norm instead
⚠ [6680/6767] Built CRPCRD.FiniteReturnEnergyLedger
warning: .\.\.\.\CRPCRD\FiniteReturnEnergyLedger.lean:79:8: unused variable `y₀`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\FiniteReturnEnergyLedger.lean:80:8: unused variable `y₁`
note: this linter can be disabled with `set_option linter.unusedVariables false`
✖ [6681/6767] Building CRPCRD.GaugeTransport
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\GaugeTransport.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\GaugeTransport.olean -i .\.\.lake\build\lib\lean\CRPCRD\GaugeTransport.ilean -c .\.\.lake\build\ir\CRPCRD\GaugeTransport.c --json
error: .\.\.\.\CRPCRD\GaugeTransport.lean:176:10: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
  pathTransport g (pathTransport g next rest).2 (reversePathVertices next rest)
case cons
V : Type u_1
G : Type u_2
inst✝ : Group G
g : V → V → G
hinv : ∀ (i j : V), g j i = (g i j)⁻¹
next : V
rest : List V
ih :
  ∀ (start : V),
    pathTransport g (pathTransport g start rest).2 (reversePathVertices start rest) =
      ((pathTransport g start rest).1⁻¹, start)
start : V
⊢ (let p := pathTransport g (pathTransport g start (next :: rest)).2 (reversePathVertices next rest);
    let q := pathTransport g p.2 [start];
    (q.1 * p.1, q.2)) =
    ((pathTransport g start (next :: rest)).1⁻¹, start)
error: .\.\.\.\CRPCRD\GaugeTransport.lean:200:2: no goals to be solved
error: .\.\.\.\CRPCRD\GaugeTransport.lean:228:2: tactic 'simp' failed, nested error:
maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
error: .\.\.\.\CRPCRD\GaugeTransport.lean:238:2: tactic 'simp' failed, nested error:
maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
error: .\.\.\.\CRPCRD\GaugeTransport.lean:285:44: unsolved goals
V : Type u_1
G : Type u_2
inst✝¹ : Group G
inst✝ : CommGroup G
h : V → G
g : V → V → G
start : V
vertices : List V
hclosed : (pathTransport g start vertices).2 = start
⊢ h start * (pathTransport g start vertices).1 * h start ^ (-1) = (pathTransport g start vertices).1
error: .\.\.\.\CRPCRD\GaugeTransport.lean:300:2: tactic 'simp' failed, nested error:
maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
error: Lean exited with code 1
✖ [6682/6767] Building CRPCRD.FiniteDiagonalDensity
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteDiagonalDensity.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteDiagonalDensity.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteDiagonalDensity.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteDiagonalDensity.c --json
info: .\.\.\.\CRPCRD\FiniteDiagonalDensity.lean:225:12: Try this: ring_nf
error: .\.\.\.\CRPCRD\FiniteDiagonalDensity.lean:223:38: unsolved goals
α β γ : ℝ
hab : α = β
hbc : β = γ
ρ₁ ρ₂ : FiniteDiagonalDensity3
hαβγ : α = β ∧ α = γ
⊢ β * ρ₁.a + β * ρ₁.b + γ * ρ₁.c = β * ρ₁.a + β * ρ₁.b + β * ρ₁.c
info: .\.\.\.\CRPCRD\FiniteDiagonalDensity.lean:232:12: Try this: ring_nf
error: .\.\.\.\CRPCRD\FiniteDiagonalDensity.lean:230:46: unsolved goals
α β γ : ℝ
hab : α = β
hbc : β = γ
ρ₁ ρ₂ : FiniteDiagonalDensity3
hαβγ : α = β ∧ α = γ
⊢ β * ρ₂.a + β * ρ₂.b + β * ρ₂.c = β * ρ₂.a + β * ρ₂.b + ρ₂.c * γ
error: Lean exited with code 1
⚠ [6683/6767] Replayed CRPCRD.FiniteDecoherence
warning: .\.\.\.\CRPCRD\FiniteDecoherence.lean:73:13: unused variable `hε`
note: this linter can be disabled with `set_option linter.unusedVariables false`
✖ [6684/6767] Building CRPCRD.FiniteComplexPositiveKernel
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteComplexPositiveKernel.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteComplexPositiveKernel.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteComplexPositiveKernel.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteComplexPositiveKernel.c --json
error: .\.\.\.\CRPCRD\FiniteComplexPositiveKernel.lean:141:2: tactic 'simp' failed, nested error:
maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
error: .\.\.\.\CRPCRD\FiniteComplexPositiveKernel.lean:210:2: tactic 'simp' failed, nested error:
maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
info: .\.\.\.\CRPCRD\FiniteComplexPositiveKernel.lean:231:2: Try this: ring_nf
error: .\.\.\.\CRPCRD\FiniteComplexPositiveKernel.lean:224:56: unsolved goals
N : ℕ
K : FiniteComplexPositiveKernel N
w : FiniteNonnegativeWeights N
c : Fin N → ℂ
i : Fin N
hi : i ∈ Finset.univ
j : Fin N
hj : j ∈ Finset.univ
⊢ star (c i) * ↑√(w.value i) * K.kernel i j * ↑√(w.value j) * c j =
    star (c i) * K.kernel i j * ↑√(w.value j) * c j * star ↑√(w.value i)
error: Lean exited with code 1
✖ [6685/6767] Building CRPCRD.FinitePointerCommutant
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FinitePointerCommutant.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FinitePointerCommutant.olean -i .\.\.lake\build\lib\lean\CRPCRD\FinitePointerCommutant.ilean -c .\.\.lake\build\ir\CRPCRD\FinitePointerCommutant.c --json
error: .\.\.\.\CRPCRD\FinitePointerCommutant.lean:34:6: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
  (P.map ∘ₗ H) v
V : Type u_1
inst✝¹ : AddCommGroup V
inst✝ : Module ℂ V
P : FinitePointerProjector V
H : V →ₗ[ℂ] V
hcomm : P.map ∘ₗ H = H ∘ₗ P.map
v : V
hv : P.map v = v
hc : (P.map ∘ₗ H) v = (H ∘ₗ P.map) v
⊢ P.map (H v) = H v
error: .\.\.\.\CRPCRD\FinitePointerCommutant.lean:45:6: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
  (P.map ∘ₗ H) v
V : Type u_1
inst✝¹ : AddCommGroup V
inst✝ : Module ℂ V
P : FinitePointerProjector V
H : V →ₗ[ℂ] V
hcomm : P.map ∘ₗ H = H ∘ₗ P.map
v : V
hv : P.map v = 0
hc : (P.map ∘ₗ H) v = (H ∘ₗ P.map) v
⊢ P.map (H v) = 0
error: .\.\.\.\CRPCRD\FinitePointerCommutant.lean:65:47: unsolved goals
V : Type u_1
inst✝¹ : AddCommGroup V
inst✝ : Module ℂ V
P : FinitePointerProjector V
H : V →ₗ[ℂ] V
hrange : ∀ (v : V), P.map v = v → P.map (H v) = H v
hkernel : ∀ (v : V), P.map v = 0 → P.map (H v) = 0
v : V
hidem : P.map (P.map v) = P.map v
hdecomp : v = P.map v + (v - P.map v)
hker : P.map (v - P.map v) = 0
⊢ P.map (H (P.map v + (v - P.map v))) =
    P.map (H (P.map (P.map v + (v - P.map v)) + (P.map v + (v - P.map v) - P.map (P.map v + (v - P.map v)))))
error: Lean exited with code 1
✖ [6688/6767] Building CRPCRD.AbstractRepeatableRecords
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\AbstractRepeatableRecords.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\AbstractRepeatableRecords.olean -i .\.\.lake\build\lib\lean\CRPCRD\AbstractRepeatableRecords.ilean -c .\.\.lake\build\ir\CRPCRD\AbstractRepeatableRecords.c --json
warning: .\.\.\.\CRPCRD\AbstractRepeatableRecords.lean:57:36: `Complex.abs` has been deprecated: use the norm instead
error: .\.\.\.\CRPCRD\AbstractRepeatableRecords.lean:65:28: linarith failed to find a contradiction
s a : ℂ
h : s = s * a
ha : a.abs < 1
hprod : s * (1 - a) = 0
haone : 1 - a = 0
⊢ False failed
warning: .\.\.\.\CRPCRD\AbstractRepeatableRecords.lean:66:16: `Complex.abs` has been deprecated: use the norm instead
warning: .\.\.\.\CRPCRD\AbstractRepeatableRecords.lean:80:15: `Complex.abs` has been deprecated: use the norm instead
error: Lean exited with code 1
⚠ [6689/6767] Built CRPCRD.FiniteFisherInformation
warning: .\.\.\.\CRPCRD\FiniteFisherInformation.lean:90:12: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
warning: .\.\.\.\CRPCRD\FiniteFisherInformation.lean:137:58: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteFisherInformation.lean:137:58: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
⚠ [6690/6767] Replayed CRPCRD.FiniteStereoDisparity
warning: .\.\.\.\CRPCRD\FiniteStereoDisparity.lean:45:2: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
warning: .\.\.\.\CRPCRD\FiniteStereoDisparity.lean:67:2: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
warning: .\.\.\.\CRPCRD\FiniteStereoDisparity.lean:127:6: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteStereoDisparity.lean:127:6: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
✖ [6691/6767] Building CRPCRD.FiniteBroadcastRecords
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteBroadcastRecords.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteBroadcastRecords.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteBroadcastRecords.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteBroadcastRecords.c --json
warning: .\.\.\.\CRPCRD\FiniteBroadcastRecords.lean:94:15: unused variable `r`
note: this linter can be disabled with `set_option linter.unusedVariables false`
error: .\.\.\.\CRPCRD\FiniteBroadcastRecords.lean:110:2: unsolved goals
case pos
K R : ℕ
r : Fin R
j l k : Fin K
hjl : j ≠ l
hj : k = j
hl : k ≠ l
⊢ 1 * 0 = 0
error: Lean exited with code 1
✖ [6692/6767] Building CRPCRD.FiniteDensityReadout
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteDensityReadout.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteDensityReadout.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteDensityReadout.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteDensityReadout.c --json
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:79:52: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:79:52: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:89:52: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:89:52: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:126:52: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:126:52: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:174:52: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:174:52: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:256:52: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:256:61: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:256:52: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:256:61: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:273:52: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:273:61: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:273:52: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:273:61: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:353:52: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:353:61: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:353:52: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:353:61: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:416:6: linarith failed to find a contradiction
case a
α β γ : ℝ
hinj : Function.Injective (realEntryLinearDetector α β γ)
A : ℝ := α - γ
hconstant : ¬(β = 0 ∧ A = 0)
scale : ℝ := 1 / (4 * (1 + |β| + |A|))
hden : 0 < 4 * (1 + |β| + |A|)
hscale : 0 < scale
hβ : |β| ≤ 1 + |β| + |A|
hAabs : |A| ≤ 1 + |β| + |A|
hsAbs : |scale * β| ≤ 1 / 4
htAbs : |scale * A| ≤ 1 / 4
a✝ : (scale * β) ^ 2 > 1 / 16
⊢ False failed
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:418:6: linarith failed to find a contradiction
case a
α β γ : ℝ
hinj : Function.Injective (realEntryLinearDetector α β γ)
A : ℝ := α - γ
hconstant : ¬(β = 0 ∧ A = 0)
scale : ℝ := 1 / (4 * (1 + |β| + |A|))
hden : 0 < 4 * (1 + |β| + |A|)
hscale : 0 < scale
hβ : |β| ≤ 1 + |β| + |A|
hAabs : |A| ≤ 1 + |β| + |A|
hsAbs : |scale * β| ≤ 1 / 4
htAbs : |scale * A| ≤ 1 / 4
hsSq : (scale * β) ^ 2 ≤ 1 / 16
a✝ : (scale * A) ^ 2 > 1 / 16
⊢ False failed
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:423:18: unexpected term '@hnot'; expected single reference to variable
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:558:6: linarith failed to find a contradiction
case a
α β γ : ℝ
hinj : Function.Injective (blochBallLinearDetector α β γ)
hconstant : ¬(α = 0 ∧ β = 0)
scale : ℝ := 1 / (4 * (1 + |α| + |β| + |γ|))
hden : 0 < 4 * (1 + |α| + |β| + |γ|)
hscale : 0 < scale
hα : |α| ≤ 1 + |α| + |β| + |γ|
hβ' : |β| ≤ 1 + |α| + |β| + |γ|
hαAbs : |scale * α| ≤ 1 / 4
hβAbs : |scale * β| ≤ 1 / 4
a✝ : (scale * α) ^ 2 > 1 / 16
⊢ False failed
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:560:6: linarith failed to find a contradiction
case a
α β γ : ℝ
hinj : Function.Injective (blochBallLinearDetector α β γ)
hconstant : ¬(α = 0 ∧ β = 0)
scale : ℝ := 1 / (4 * (1 + |α| + |β| + |γ|))
hden : 0 < 4 * (1 + |α| + |β| + |γ|)
hscale : 0 < scale
hα : |α| ≤ 1 + |α| + |β| + |γ|
hβ' : |β| ≤ 1 + |α| + |β| + |γ|
hαAbs : |scale * α| ≤ 1 / 4
hβAbs : |scale * β| ≤ 1 / 4
hαSq : (scale * α) ^ 2 ≤ 1 / 16
a✝ : (scale * β) ^ 2 > 1 / 16
⊢ False failed
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:565:18: unexpected term '@hnot'; expected single reference to variable
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:789:64: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:841:8: linarith failed to find a contradiction
case mk
a d re im : ℝ
trace_one : a + d = 1
positive : re ^ 2 + im ^ 2 ≤ a * d
⊢ False failed
info: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:850:8: Try this: ring_nf
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:848:19: unsolved goals
case mk
x y z : ℝ
valid : x ^ 2 + y ^ 2 + z ^ 2 ≤ 1
⊢ True ∧ True ∧ True
error: Lean exited with code 1
✖ [6693/6767] Building CRPCRD.FiniteCHSHOperator
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteCHSHOperator.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteCHSHOperator.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteCHSHOperator.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteCHSHOperator.c --json
error: .\.\.\.\CRPCRD\FiniteCHSHOperator.lean:49:11: simp made no progress
error: Lean exited with code 1
⚠ [6696/6767] Built CRPCRD.SingletUniqueness
warning: .\.\.\.\CRPCRD\SingletUniqueness.lean:83:67: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\SingletUniqueness.lean:83:67: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
⚠ [6697/6767] Built CRPCRD.FinitePureKernel
warning: .\.\.\.\CRPCRD\FinitePureKernel.lean:362:3: `Complex.abs` has been deprecated: use the norm instead
✖ [6698/6767] Building CRPCRD.FiniteWinding
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteWinding.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteWinding.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteWinding.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteWinding.c --json
error: .\.\.\.\CRPCRD\FiniteWinding.lean:36:33: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
  finitePhaseIncrementSum θ n
case succ
θ : ℕ → ℝ
n : ℕ
ih : finitePhaseIncrementSum θ n = θ n - θ 0
⊢ ∑ x ∈ Finset.range n, (θ (x + 1) - θ x) + (θ (n + 1) - θ n) = θ (n + 1) - θ 0
error: Lean exited with code 1
✖ [6700/6767] Building CRPCRD.FiniteVectorCalculus
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteVectorCalculus.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteVectorCalculus.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteVectorCalculus.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteVectorCalculus.c --json
info: .\.\.\.\CRPCRD\FiniteVectorCalculus.lean:79:42: Try this: abel_nf
info: .\.\.\.\CRPCRD\FiniteVectorCalculus.lean:79:42: Try this: abel_nf
info: .\.\.\.\CRPCRD\FiniteVectorCalculus.lean:79:42: Try this: abel_nf
error: .\.\.\.\CRPCRD\FiniteVectorCalculus.lean:78:49: unsolved goals
case fst
V : Type u_1
inst✝¹ : AddCommGroup V
inst✝ : Module ℝ V
D : CommutingLinearDifferences V
r : ℝ
F : V × V × V
⊢ r • D.dy F.2.2 + -1 • r • D.dz F.2.1 = r • (D.dy F.2.2 + -1 • D.dz F.2.1)

case snd.fst
V : Type u_1
inst✝¹ : AddCommGroup V
inst✝ : Module ℝ V
D : CommutingLinearDifferences V
r : ℝ
F : V × V × V
⊢ r • D.dz F.1 + -1 • r • D.dx F.2.2 = r • (D.dz F.1 + -1 • D.dx F.2.2)

case snd.snd
V : Type u_1
inst✝¹ : AddCommGroup V
inst✝ : Module ℝ V
D : CommutingLinearDifferences V
r : ℝ
F : V × V × V
⊢ r • D.dx F.2.1 + -1 • r • D.dy F.1 = r • (D.dx F.2.1 + -1 • D.dy F.1)
error: Lean exited with code 1
✖ [6703/6767] Building CRPCRD.FiniteTwoPathInterference
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteTwoPathInterference.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteTwoPathInterference.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteTwoPathInterference.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteTwoPathInterference.c --json
warning: .\.\.\.\CRPCRD\FiniteTwoPathInterference.lean:238:2: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
error: .\.\.\.\CRPCRD\FiniteTwoPathInterference.lean:371:2: unsolved goals
case mpr.intro.calc.step
A δ : ℝ
hA : 0 < A
hturns : ¬∃ n, δ = 2 * ↑n * Real.pi
hsin : Real.sin (δ / 2) = 0
n : ℤ
hn : ↑n * Real.pi = δ / 2
⊢ 2 * (↑n * Real.pi) = 2 * ↑n * Real.pi
error: .\.\.\.\CRPCRD\FiniteTwoPathInterference.lean:422:4: type mismatch, term
  darkFringeState_shifted_readout_ne_zero hA u hu
after simplification has type
  ¬(twoPathPhaseShift u (darkFringeState A)).1 + (twoPathPhaseShift u (darkFringeState A)).2 = 0 : Prop
but is expected to have type
  ¬(twoPathPhaseShift u (darkFringeState A)).1 + (twoPathPhaseShift u (darkFringeState A)).2 =
      (twoPathPhaseShift u 0).1 + (twoPathPhaseShift u 0).2 : Prop
error: Lean exited with code 1
⚠ [6706/6767] Replayed CRPCRD.FinitePairwiseCocycleCounterexample
warning: .\.\.\.\CRPCRD\FinitePairwiseCocycleCounterexample.lean:64:2: try 'simp' instead of 'simpa'
note: this linter can be disabled with `set_option linter.unnecessarySimpa false`
warning: .\.\.\.\CRPCRD\FinitePairwiseCocycleCounterexample.lean:65:8: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FinitePairwiseCocycleCounterexample.lean:65:8: 'decide' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
✖ [6708/6767] Building CRPCRD.FiniteNodalCreation
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteNodalCreation.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteNodalCreation.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteNodalCreation.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteNodalCreation.c --json
error: .\.\.\.\CRPCRD\FiniteNodalCreation.lean:165:63: unknown identifier 'hxroot'
error: .\.\.\.\CRPCRD\FiniteNodalCreation.lean:166:11: application type mismatch
  And.intro rfl
argument
  rfl
has type
  ?m.6576 = ?m.6576 : Prop
but is expected to have type
  x ^ 2 = 0 : Prop
warning: .\.\.\.\CRPCRD\FiniteNodalCreation.lean:191:37: unused variable `z`
note: this linter can be disabled with `set_option linter.unusedVariables false`
error: Lean exited with code 1
✖ [6709/6767] Building CRPCRD.FiniteContinuity
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteContinuity.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteContinuity.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteContinuity.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteContinuity.c --json
error: .\.\.\.\CRPCRD\FiniteContinuity.lean:166:13: unknown constant 'Finset.compl_compl'
error: .\.\.\.\CRPCRD\FiniteContinuity.lean:166:2: simp made no progress
error: Lean exited with code 1
✖ [6728/6767] Building CRPCRD.ObservationKernel
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\ObservationKernel.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\ObservationKernel.olean -i .\.\.lake\build\lib\lean\CRPCRD\ObservationKernel.ilean -c .\.\.lake\build\ir\CRPCRD\ObservationKernel.c --json
error: .\.\.\.\CRPCRD\ObservationKernel.lean:113:8: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
  ?m.64525 (?x - ?y)
case left
R : Type u_1
V : Type u_2
W : Type u_3
T : Type u_4
inst✝⁷ : Semiring R
inst✝⁶ : AddCommMonoid V
inst✝⁵ : Module R V
inst✝⁴ : AddCommMonoid W
inst✝³ : Module R W
inst✝² : Ring R
inst✝¹ : AddCommGroup V
inst✝ : AddCommGroup W
U : T → V →ₗ[R] V
B : V →ₗ[R] W
σ₁ σ₂ : V
tstar : T
hinitial : B σ₁ = B σ₂
hfuture : B ((U tstar) σ₁) ≠ B ((U tstar) σ₂)
⊢ B (σ₁ - σ₂) = 0
error: .\.\.\.\CRPCRD\ObservationKernel.lean:115:6: type mismatch
  sub_ne_zero.mpr hfuture
has type
  B ((U tstar) σ₁) - B ((U tstar) σ₂) ≠ 0 : Prop
but is expected to have type
  B ((U tstar) σ₁ - (U tstar) σ₂) ≠ 0 : Prop
error: .\.\.\.\CRPCRD\ObservationKernel.lean:113:8: application type mismatch
  LinearMap.map_sub B
argument
  B
has type
  @LinearMap R R inst✝⁷ inst✝⁷ (RingHom.id R) V W inst✝⁶ inst✝⁴ inst✝⁵ inst✝³ : Type (max u_2 u_3)
but is expected to have type
  @LinearMap ?m.64492 ?m.64493 ?m.64496 ?m.64497 ?m.64502 ?m.64494 ?m.64495 AddCommGroup.toAddCommMonoid
    AddCommGroup.toAddCommMonoid ?m.64500 ?m.64501 : Type (max ?u.64475 ?u.64474)
error: .\.\.\.\CRPCRD\ObservationKernel.lean:138:51: application type mismatch
  LinearMap.mem_ker.mpr hzero
argument
  hzero
has type
  B (σ₁ - σ₂) = @OfNat.ofNat W 0 (@Zero.toOfNat0 W NegZeroClass.toZero) : Prop
but is expected to have type
  B (σ₁ - σ₂) = @OfNat.ofNat W 0 (@Zero.toOfNat0 W AddZeroClass.toZero) : Prop
error: .\.\.\.\CRPCRD\ObservationKernel.lean:153:8: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
  ?m.87090 (?x - ?y)
case mp
R : Type u_1
V : Type u_2
W : Type u_3
inst✝⁷ : Semiring R
inst✝⁶ : AddCommMonoid V
inst✝⁵ : Module R V
inst✝⁴ : AddCommMonoid W
inst✝³ : Module R W
inst✝² : Ring R
inst✝¹ : AddCommGroup V
inst✝ : AddCommGroup W
B : V →ₗ[R] W
σ₁ σ₂ : V
h : B σ₁ = B σ₂
⊢ B (σ₁ - σ₂) = 0
error: .\.\.\.\CRPCRD\ObservationKernel.lean:156:6: type mismatch
  LinearMap.mem_ker.mp h
has type
  B (σ₁ - σ₂) = @OfNat.ofNat W 0 (@Zero.toOfNat0 W AddZeroClass.toZero) : Prop
but is expected to have type
  B (σ₁ - σ₂) = @OfNat.ofNat W 0 (@Zero.toOfNat0 W NegZeroClass.toZero) : Prop
error: .\.\.\.\CRPCRD\ObservationKernel.lean:153:8: application type mismatch
  LinearMap.map_sub B
argument
  B
has type
  @LinearMap R R inst✝⁷ inst✝⁷ (RingHom.id R) V W inst✝⁶ inst✝⁴ inst✝⁵ inst✝³ : Type (max u_2 u_3)
but is expected to have type
  @LinearMap ?m.87057 ?m.87058 ?m.87061 ?m.87062 ?m.87067 ?m.87059 ?m.87060 AddCommGroup.toAddCommMonoid
    AddCommGroup.toAddCommMonoid ?m.87065 ?m.87066 : Type (max ?u.87040 ?u.87039)
error: .\.\.\.\CRPCRD\ObservationKernel.lean:240:51: unsolved goals
S : Type u_5
Y : Type u_6
Z : Type u_7
inst✝ : PseudoMetricSpace Z
B : S → Y
target : S → Z
predictor : Y → Z
s₁ s₂ : S
hsame : B s₁ = B s₂
hpredictor : predictor (B s₁) = predictor (B s₂)
⊢ dist (predictor (B s₂)) (target s₁) + dist (predictor (B s₂)) (target s₂) =
    dist (predictor (B s₂)) (target s₁) + dist (target s₂) (predictor (B s₂))
error: Lean exited with code 1
✖ [6734/6767] Building CRPCRD.CrossProduct
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\CrossProduct.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\CrossProduct.olean -i .\.\.lake\build\lib\lean\CRPCRD\CrossProduct.ilean -c .\.\.lake\build\ir\CRPCRD\CrossProduct.c --json
error: .\.\.\.\CRPCRD\CrossProduct.lean:199:4: application type mismatch
  add_nonneg (add_nonneg ?m.9629 ?m.10662) (sq_nonneg ?m.10938)
argument
  sq_nonneg ?m.10938
has type
  0 ≤ ?m.10938 ^ 2 : Prop
but is expected to have type
  0 ≤ a 2 * a 2 : Prop
error: Lean exited with code 1
✖ [6755/6767] Building CRPCRD.GeneralTwoFormPullback
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\GeneralTwoFormPullback.olean -i .\.\.lake\build\lib\lean\CRPCRD\GeneralTwoFormPullback.ilean -c .\.\.lake\build\ir\CRPCRD\GeneralTwoFormPullback.c --json
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:144:23: unknown identifier 'hk'
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:145:15: unknown identifier 'c'
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:145:41: unknown identifier 'F'
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:146:17: unknown identifier 'c'
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:147:29: unknown identifier 'F'
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:147:48: unknown identifier 'F'
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:257:37: unsolved goals
case H
E : Type u_1
F : Type u_2
G : Type u_3
inst✝⁵ : NormedAddCommGroup E
inst✝⁴ : NormedSpace ℝ E
inst✝³ : NormedAddCommGroup F
inst✝² : NormedSpace ℝ F
inst✝¹ : NormedAddCommGroup G
inst✝ : NormedSpace ℝ G
q : F → G
r : E → F
Ω : RealTwoForm G
x : E
hq : DifferentiableAt ℝ q (r x)
hr : DifferentiableAt ℝ r x
v : Fin 2 → E
⊢ (Ω (q (r x))) (⇑(fderiv ℝ q (r x)) ∘ ⇑(fderiv ℝ r x) ∘ v) =
    (Ω ((q ∘ r) x)) (⇑((fderiv ℝ q (r x)).comp (fderiv ℝ r x)) ∘ v)
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:384:42: unsolved goals
case H
E : Type u_1
F : Type u_2
inst✝³ : NormedAddCommGroup E
inst✝² : NormedSpace ℝ E
inst✝¹ : NormedAddCommGroup F
inst✝ : NormedSpace ℝ F
c : F
k : ℕ
hk : 0 < k
ω : RealDifferentialForm F k
x : E
hq : ∀ (y : E), (fun x => c) y = c
v : Fin k → E
i : Fin k := ⟨0, hk⟩
hω : ((ω c) fun x => 0) = 0
⊢ (ω c) (⇑0 ∘ v) = 0
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:415:46: application type mismatch
  pullbackDifferentialForm_const q c hq ω
argument
  ω
has type
  RealDifferentialForm F k : Type u_2
but is expected to have type
  0 < ?m.59718 : Prop
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:433:46: application type mismatch
  pullbackDifferentialForm_const q c hq Ω
argument
  Ω
has type
  RealTwoForm F : Type u_2
but is expected to have type
  0 < ?m.60548 : Prop
error: Lean exited with code 1
✖ [6756/6767] Building CRPCRD.FiniteSimplicialCurvature
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteSimplicialCurvature.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteSimplicialCurvature.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteSimplicialCurvature.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteSimplicialCurvature.c --json
info: .\.\.\.\CRPCRD\FiniteSimplicialCurvature.lean:53:2: Try this: ring_nf
error: .\.\.\.\CRPCRD\FiniteSimplicialCurvature.lean:50:54: unsolved goals
V : Type u_1
A : DiscreteConnection V
hA : ∀ (x y : V), A y x = -A x y
i j k l : V
⊢ -A i l + A i j + A k l + A j k = A i j + A k l + A j k + A l i
error: Lean exited with code 1
✖ [6757/6767] Building CRPCRD.FiniteHolonomyFeedback
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteHolonomyFeedback.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteHolonomyFeedback.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteHolonomyFeedback.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteHolonomyFeedback.c --json
info: .\.\.\.\CRPCRD\FiniteHolonomyFeedback.lean:142:11: Try this: ring_nf
error: .\.\.\.\CRPCRD\FiniteHolonomyFeedback.lean:130:58: unsolved goals
V : Type u_1
A₀ velocity : DiscreteConnection V
start : V
vertices : List V
τ : ℝ
⊢ discretePathIntegral (fun i j => 0) start vertices = 0
error: .\.\.\.\CRPCRD\FiniteHolonomyFeedback.lean:173:8: type mismatch, term
  hinc
after simplification has type
  discretePathIntegral (finiteAffineConnection A₀ (finiteHolonomyFeedbackVelocity η coupling damping returned Φ) τ)
        start vertices -
      discretePathIntegral (finiteAffineConnection A₀ (finiteHolonomyFeedbackVelocity η coupling damping returned Φ) 0)
        start vertices =
    τ * discretePathIntegral (finiteHolonomyFeedbackVelocity η coupling damping returned Φ) start vertices : Prop
but is expected to have type
  discretePathIntegral (finiteAffineConnection A₀ (finiteHolonomyFeedbackVelocity η coupling damping returned Φ) τ)
        start vertices -
      discretePathIntegral A₀ start vertices =
    τ * discretePathIntegral (finiteHolonomyFeedbackVelocity η coupling damping returned Φ) start vertices : Prop
error: Lean exited with code 1
✖ [6758/6767] Building CRPCRD.GeneralTransportedRelationalComparison
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\GeneralTransportedRelationalComparison.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\GeneralTransportedRelationalComparison.olean -i .\.\.lake\build\lib\lean\CRPCRD\GeneralTransportedRelationalComparison.ilean -c .\.\.lake\build\ir\CRPCRD\GeneralTransportedRelationalComparison.c --json
error: .\.\.\.\CRPCRD\GeneralTransportedRelationalComparison.lean:67:6: simp made no progress
error: Lean exited with code 1
✖ [6763/6767] Building CRPCRD.FiniteBranchWeight
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteBranchWeight.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteBranchWeight.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteBranchWeight.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteBranchWeight.c --json
error: .\.\.\.\CRPCRD\FiniteBranchWeight.lean:51:2: no goals to be solved
error: .\.\.\.\CRPCRD\FiniteBranchWeight.lean:106:6: linarith failed to find a contradiction
case mp.fst.h1.h
x : RealPair
h : pairNormSq x = 0
h₁ : x.1 ^ 2 = 0
h₂ : x.2 ^ 2 = 0
a✝ : x.1 < (0, 0).1
⊢ False failed
error: .\.\.\.\CRPCRD\FiniteBranchWeight.lean:107:6: linarith failed to find a contradiction
case mp.snd.h1.h
x : RealPair
h : pairNormSq x = 0
h₁ : x.1 ^ 2 = 0
h₂ : x.2 ^ 2 = 0
a✝ : x.2 < (0, 0).2
⊢ False failed
error: .\.\.\.\CRPCRD\FiniteBranchWeight.lean:132:42: unsolved goals
x : RealPair
⊢ x.1 * x.1 + x.2 * x.2 = x.1 ^ 2 + x.2 ^ 2
error: Lean exited with code 1
✖ [6764/6767] Building CRPCRD.CoordinateExteriorDerivative
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\CoordinateExteriorDerivative.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\CoordinateExteriorDerivative.olean -i .\.\.lake\build\lib\lean\CRPCRD\CoordinateExteriorDerivative.ilean -c .\.\.lake\build\ir\CRPCRD\CoordinateExteriorDerivative.c --json
error: .\.\.\.\CRPCRD\CoordinateExteriorDerivative.lean:111:41: application type mismatch
  (((ContinuousLinearMap.precompL ℝ ?m.21357) ?m.61223) ℝ) q
argument
  q
has type
  E →L[ℝ] F : Type (max u_1 u_2)
but is expected to have type
  ℝ : Type
error: .\.\.\.\CRPCRD\CoordinateExteriorDerivative.lean:111:4: failed to synthesize
  SeminormedAddCommGroup Type

Additional diagnostic information may be available using the `set_option diagnostics true` command.
error: .\.\.\.\CRPCRD\CoordinateExteriorDerivative.lean:111:37: application type mismatch
  (ContinuousLinearMap.precompL ℝ ?m.21357) F
argument
  F
has type
  Type u_2 : Type (u_2 + 1)
but is expected to have type
  ℝ →L[?m.20772] ?m.20773 : Type ?u.20770
error: .\.\.\.\CRPCRD\CoordinateExteriorDerivative.lean:147:41: application type mismatch
  (((ContinuousLinearMap.precompL ℝ ?m.27264) ?m.67130) ℝ) L
argument
  L
has type
  E →L[ℝ] F : Type (max u_1 u_2)
but is expected to have type
  ℝ : Type
error: .\.\.\.\CRPCRD\CoordinateExteriorDerivative.lean:147:4: failed to synthesize
  SeminormedAddCommGroup Type

Additional diagnostic information may be available using the `set_option diagnostics true` command.
error: .\.\.\.\CRPCRD\CoordinateExteriorDerivative.lean:147:37: application type mismatch
  (ContinuousLinearMap.precompL ℝ ?m.27264) F
argument
  F
has type
  Type u_2 : Type (u_2 + 1)
but is expected to have type
  ℝ →L[?m.26679] ?m.26680 : Type ?u.26677
error: .\.\.\.\CRPCRD\CoordinateExteriorDerivative.lean:188:67: unsolved goals
E : Type u_1
inst✝¹ : NormedAddCommGroup E
inst✝ : NormedSpace ℝ E
χ : E → ℝ
x u v : E
hχ : ContDiffAt ℝ 2 χ x
hs : IsSymmSndFDerivAt ℝ χ x
⊢ ((fderiv ℝ (exactRealOneForm χ) x) u) v - ((fderiv ℝ (exactRealOneForm χ) x) v) u = 0
error: .\.\.\.\CRPCRD\CoordinateExteriorDerivative.lean:226:6: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
  ((fderiv ℝ (fderiv ℝ χ) x) u) v
E : Type u_1
inst✝¹ : NormedAddCommGroup E
inst✝ : NormedSpace ℝ E
A : CoordinateRealOneForm E
χ : E → ℝ
x u v : E
hA : DifferentiableAt ℝ A x
hExact : DifferentiableAt ℝ (exactRealOneForm χ) x
hχ : ContDiffAt ℝ 2 χ x
hs : IsSymmSndFDerivAt ℝ χ x
⊢ ((fderiv ℝ (fun y => A y + fderiv ℝ χ y) x) u) v - ((fderiv ℝ (fun y => A y + fderiv ℝ χ y) x) v) u =
    ((fderiv ℝ A x) u) v - ((fderiv ℝ A x) v) u
error: Lean exited with code 1
Some required builds logged failures:
- CRPCRD.FiniteDimensionalOrthogonalUnit
- CRPCRD.AbstractBranchWeightEquation
- CRPCRD.FiniteGeneralDimensionalStabilizer
- CRPCRD.FiniteAlternatingPairFactorizationGeneral
- CRPCRD.FiniteFactorialPhaseContrast
- CRPCRD.GeneralSymmetricImplicitConnection
- CRPCRD.PhaseContrast
- CRPCRD.FiniteSpectralSectors
- CRPCRD.FiniteDimensionalIsometryExtension
- CRPCRD.FiniteStochasticEvolution
- CRPCRD.FiniteCurvatureEnergy
- CRPCRD.GaugeTransport
- CRPCRD.FiniteDiagonalDensity
- CRPCRD.FiniteComplexPositiveKernel
- CRPCRD.FinitePointerCommutant
- CRPCRD.AbstractRepeatableRecords
- CRPCRD.FiniteBroadcastRecords
- CRPCRD.FiniteDensityReadout
- CRPCRD.FiniteCHSHOperator
- CRPCRD.FiniteWinding
- CRPCRD.FiniteVectorCalculus
- CRPCRD.FiniteTwoPathInterference
- CRPCRD.FiniteNodalCreation
- CRPCRD.FiniteContinuity
- CRPCRD.ObservationKernel
- CRPCRD.CrossProduct
- CRPCRD.GeneralTwoFormPullback
- CRPCRD.FiniteSimplicialCurvature
- CRPCRD.FiniteHolonomyFeedback
- CRPCRD.GeneralTransportedRelationalComparison
- CRPCRD.FiniteBranchWeight
- CRPCRD.CoordinateExteriorDerivative
error: build failed