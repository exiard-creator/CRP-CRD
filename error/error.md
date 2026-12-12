⚠ [6657/6767] Replayed CRPCRD.FinitePairwiseCocycleCounterexample
warning: .\.\.\.\CRPCRD\FinitePairwiseCocycleCounterexample.lean:64:2: try 'simp' instead of 'simpa'
note: this linter can be disabled with `set_option linter.unnecessarySimpa false`
warning: .\.\.\.\CRPCRD\FinitePairwiseCocycleCounterexample.lean:65:8: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FinitePairwiseCocycleCounterexample.lean:65:8: 'decide' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
✖ [6661/6767] Building CRPCRD.FiniteDimensionalBranchWeightOneDimCounterexample
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteDimensionalBranchWeightOneDimCounterexample.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteDimensionalBranchWeightOneDimCounterexample.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteDimensionalBranchWeightOneDimCounterexample.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteDimensionalBranchWeightOneDimCounterexample.c --json
error: .\.\.\.\CRPCRD\FiniteDimensionalBranchWeightOneDimCounterexample.lean:92:4: function expected at
  finrank
term has type
  ?m.3320
error: .\.\.\.\CRPCRD\FiniteDimensionalBranchWeightOneDimCounterexample.lean:92:23: unsolved goals
x✝ : Sort u_1
finrank : x✝
⊢ sorry () = 1
error: Lean exited with code 1
✖ [6662/6767] Building CRPCRD.FiniteGeneralDimensionalStabilizer
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteGeneralDimensionalStabilizer.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteGeneralDimensionalStabilizer.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteGeneralDimensionalStabilizer.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteGeneralDimensionalStabilizer.c --json
error: .\.\.\.\CRPCRD\FiniteGeneralDimensionalStabilizer.lean:49:46: expected type must not contain free variables
  ⟨0, ⋯⟩ ≠ ⟨1, ⋯⟩
Use the '+revert' option to automatically cleanup and revert free variables.
error: .\.\.\.\CRPCRD\FiniteGeneralDimensionalStabilizer.lean:51:46: expected type must not contain free variables
  ⟨2, ⋯⟩ ≠ ⟨3, ⋯⟩
Use the '+revert' option to automatically cleanup and revert free variables.
error: .\.\.\.\CRPCRD\FiniteGeneralDimensionalStabilizer.lean:56:4: tactic 'subst' failed, did not find equation for eliminating 'k'
case pos
n : ℕ
hn : 4 ≤ n
v : VecN n
h01 : coordinatePlaneQuarterTurn ⟨0, ⋯⟩ ⟨1, ⋯⟩ v = v
h2k : ∀ (k : Fin n), 3 ≤ ↑k → coordinatePlaneQuarterTurn ⟨2, ⋯⟩ k v = v
h01c : v ⟨0, ⋯⟩ = 0 ∧ v ⟨1, ⋯⟩ = 0
h23c : v ⟨2, ⋯⟩ = 0 ∧ v ⟨3, ⋯⟩ = 0
k : Fin n
hk0 : ↑k = 0
hk : k = ⟨0, ⋯⟩
⊢ v k = 0 k
error: .\.\.\.\CRPCRD\FiniteGeneralDimensionalStabilizer.lean:60:6: tactic 'subst' failed, did not find equation for eliminating 'k'
case pos
n : ℕ
hn : 4 ≤ n
v : VecN n
h01 : coordinatePlaneQuarterTurn ⟨0, ⋯⟩ ⟨1, ⋯⟩ v = v
h2k : ∀ (k : Fin n), 3 ≤ ↑k → coordinatePlaneQuarterTurn ⟨2, ⋯⟩ k v = v
h01c : v ⟨0, ⋯⟩ = 0 ∧ v ⟨1, ⋯⟩ = 0
h23c : v ⟨2, ⋯⟩ = 0 ∧ v ⟨3, ⋯⟩ = 0
k : Fin n
hk0 : ¬↑k = 0
hk1 : ↑k = 1
hk : k = ⟨1, ⋯⟩
⊢ v k = 0 k
error: .\.\.\.\CRPCRD\FiniteGeneralDimensionalStabilizer.lean:64:8: tactic 'subst' failed, did not find equation for eliminating 'k'
case pos
n : ℕ
hn : 4 ≤ n
v : VecN n
h01 : coordinatePlaneQuarterTurn ⟨0, ⋯⟩ ⟨1, ⋯⟩ v = v
h2k : ∀ (k : Fin n), 3 ≤ ↑k → coordinatePlaneQuarterTurn ⟨2, ⋯⟩ k v = v
h01c : v ⟨0, ⋯⟩ = 0 ∧ v ⟨1, ⋯⟩ = 0
h23c : v ⟨2, ⋯⟩ = 0 ∧ v ⟨3, ⋯⟩ = 0
k : Fin n
hk0 : ¬↑k = 0
hk1 : ¬↑k = 1
hk2 : ↑k = 2
hk : k = ⟨2, ⋯⟩
⊢ v k = 0 k
error: .\.\.\.\CRPCRD\FiniteGeneralDimensionalStabilizer.lean:107:4: unsolved goals
case pos
n : ℕ
i j k : Fin n
hki : k ≠ i
hkj : k ≠ j
hli : ¬j = i
⊢ (if j = i then -if j = k then 1 else 0 else if i = k then 1 else 0) = if j = k then 1 else 0
error: .\.\.\.\CRPCRD\FiniteGeneralDimensionalStabilizer.lean:122:4: unsolved goals
case pos
n : ℕ
i j : Fin n
hij : i ≠ j
hki : ¬j = i
⊢ j = i → (-if j = i then 1 else 0) = 1
error: .\.\.\.\CRPCRD\FiniteGeneralDimensionalStabilizer.lean:135:4: unsolved goals
case pos
n : ℕ
i j : Fin n
hij : i ≠ j
hki : ¬j = i
⊢ (if j = i then -1 else 0) = -if j = i then 1 else 0
error: .\.\.\.\CRPCRD\FiniteGeneralDimensionalStabilizer.lean:134:2: unsolved goals
case neg
n : ℕ
i j : Fin n
hij : i ≠ j
k : Fin n
hki : ¬k = i
hkj : ¬k = j
⊢ coordinatePlaneQuarterTurn i j (coordinateBasisN j) k = (-coordinateBasisN i) k
error: .\.\.\.\CRPCRD\FiniteGeneralDimensionalStabilizer.lean:137:2: no goals to be solved
error: .\.\.\.\CRPCRD\FiniteGeneralDimensionalStabilizer.lean:175:4: no goals to be solved
error: .\.\.\.\CRPCRD\FiniteGeneralDimensionalStabilizer.lean:180:4: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  c ≥ 0
  b ≥ 3
  b - c ≤ -1
  a ≥ 4
  a - b ≥ 1
  a - c ≥ 1
where
 a := ↑n
 b := ↑↑⟨0, ⋯⟩
 c := ↑↑⟨2, ⋯⟩
error: .\.\.\.\CRPCRD\FiniteGeneralDimensionalStabilizer.lean:185:4: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  d ≥ 0
  c ≥ 0
  c - d ≥ 1
  b ≥ 3
  b - d ≥ 1
  a ≥ 4
  a - b ≥ 1
  a - c ≥ 1
  a - d ≥ 1
where
 a := ↑n
 b := ↑↑k
 c := ↑↑⟨2, ⋯⟩
 d := ↑↑⟨0, ⋯⟩
error: .\.\.\.\CRPCRD\FiniteGeneralDimensionalStabilizer.lean:190:4: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  d ≥ 0
  c ≥ 0
  c - d ≥ 1
  b ≥ 3
  b - c ≤ -1
  b - d ≥ 1
  a ≥ 4
  a - b ≥ 1
  a - c ≥ 1
  a - d ≥ 1
where
 a := ↑n
 b := ↑↑⟨1, ⋯⟩
 c := ↑↑⟨2, ⋯⟩
 d := ↑↑⟨0, ⋯⟩
error: .\.\.\.\CRPCRD\FiniteGeneralDimensionalStabilizer.lean:167:41: unsolved goals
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
error: .\.\.\.\CRPCRD\FiniteGeneralDimensionalStabilizer.lean:234:61: expected type must not contain free variables
  ⟨0, ⋯⟩ ≠ ⟨1, ⋯⟩
Use the '+revert' option to automatically cleanup and revert free variables.
error: .\.\.\.\CRPCRD\FiniteGeneralDimensionalStabilizer.lean:245:19: unsolved goals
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
error: .\.\.\.\CRPCRD\FiniteGeneralDimensionalStabilizer.lean:264:62: no goals to be solved
error: .\.\.\.\CRPCRD\FiniteGeneralDimensionalStabilizer.lean:269:62: no goals to be solved
error: Lean exited with code 1
✖ [6663/6767] Building CRPCRD.FiniteAlternatingPairFactorizationGeneral
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteAlternatingPairFactorizationGeneral.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteAlternatingPairFactorizationGeneral.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteAlternatingPairFactorizationGeneral.c --json
error: .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean:28:14: unsolved goals
n : ℕ
b c : Fin n → Fin n → ℝ
hb : b ∈ {b | ∀ (i j : Fin n), b i j = -b j i}
hc : c ∈ {b | ∀ (i j : Fin n), b i j = -b j i}
i j : Fin n
⊢ -b j i + -c j i = -c j i + -b j i
info: .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean:74:2: Try this: ring_nf
error: .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean:69:63: unsolved goals
case a.h.h
n : ℕ
b : ↥(PairBivectorN n)
k l : Fin n
⊢ -↑b l k =
    (∑ x,
        ∑ x_1,
          ((↑b x x_1 * if l = x_1 then if k = x then 1 else 0 else 0) -
            ↑b x x_1 * if k = x_1 then if l = x then 1 else 0 else 0)) *
      (1 / 2)
error: .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean:88:19: unsolved goals
n : ℕ
W : Type u_1
inst✝¹ : AddCommGroup W
inst✝ : Module ℝ W
R : PairVecN n →ₗ[ℝ] PairVecN n →ₗ[ℝ] W
a : ℝ
b : ↥(PairBivectorN n)
⊢ 2⁻¹ • ∑ x, ∑ x_1, a • ↑b x x_1 • (R (pairCoordinateBasisN x)) (pairCoordinateBasisN x_1) =
    a • 2⁻¹ • ∑ i, ∑ j, ↑b i j • (R (pairCoordinateBasisN i)) (pairCoordinateBasisN j)
error: .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean:99:45: unsolved goals
n : ℕ
W : Type u_1
inst✝¹ : AddCommGroup W
inst✝ : Module ℝ W
R : PairVecN n →ₗ[ℝ] PairVecN n →ₗ[ℝ] W
u v : PairVecN n
⊢ ∑ x,
      ∑ x_1,
        ((∑ x_2, u x_2 * pairCoordinateBasisN x_2 x) * ∑ x, v x * pairCoordinateBasisN x x_1) •
          (R (pairCoordinateBasisN x)) (pairCoordinateBasisN x_1) =
    ∑ x, v x • ∑ x_1, u x_1 • (R (pairCoordinateBasisN x_1)) (pairCoordinateBasisN x)
error: .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean:152:2: simp made no progress
error: .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean:179:36: unsolved goals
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
            2⁻¹ •
              ∑ i,
                ∑ j,
                  ↑(pairWedgeN (pairCoordinateBasisN x) (pairCoordinateBasisN x_1)) i j •
                    (R (pairCoordinateBasisN i)) (pairCoordinateBasisN j)
error: .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean:200:4: type mismatch
  Eq.symm (alternatingPairFactorN_unique R L hL)
has type
  alternatingPairFactorN R = L : Prop
but is expected to have type
  L = alternatingPairFactorN R : Prop
error: Lean exited with code 1
✖ [6664/6767] Building CRPCRD.FiniteFactorialPhaseContrast
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteFactorialPhaseContrast.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteFactorialPhaseContrast.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteFactorialPhaseContrast.c --json
warning: .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean:29:5: unused variable `k₀`
note: this linter can be disabled with `set_option linter.unusedVariables false`
info: .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean:207:2: Try this: ring_nf
info: .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean:214:2: Try this: ring_nf
info: .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean:222:2: Try this: ring_nf
info: .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean:230:2: Try this: ring_nf
info: .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean:249:2: Try this: ring_nf
info: .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean:277:2: Try this: ring_nf
info: .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean:286:2: Try this: ring_nf
info: .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean:295:2: Try this: ring_nf
error: .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean:323:6: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
  G k₀ 1
F G : ℝ → ℝ → ℝ
k₀ : ℝ
heven : ∀ (s : ℝ), G k₀ s = G (-k₀) s
⊢ ((fun k s => F k s + G k s) k₀ 1 - (fun k s => F k s + G k s) (-k₀) 1 - (fun k s => F k s + G k s) k₀ (-1) +
        (fun k s => F k s + G k s) (-k₀) (-1)) /
      4 =
    (F k₀ 1 - F (-k₀) 1 - F k₀ (-1) + F (-k₀) (-1)) / 4
error: .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean:334:6: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
  G k₀ 1
F G : ℝ → ℝ → ℝ
k₀ : ℝ
heven : ∀ (k : ℝ), G k 1 = G k (-1)
⊢ ((fun k s => F k s + G k s) k₀ 1 - (fun k s => F k s + G k s) (-k₀) 1 - (fun k s => F k s + G k s) k₀ (-1) +
        (fun k s => F k s + G k s) (-k₀) (-1)) /
      4 =
    (F k₀ 1 - F (-k₀) 1 - F k₀ (-1) + F (-k₀) (-1)) / 4
error: Lean exited with code 1
⚠ [6665/6767] Built CRPCRD.FiniteObservationFiberClosure
warning: .\.\.\.\CRPCRD\FiniteObservationFiberClosure.lean:96:50: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
✖ [6666/6767] Building CRPCRD.GeneralCocycleGluing
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\GeneralCocycleGluing.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\GeneralCocycleGluing.olean -i .\.\.lake\build\lib\lean\CRPCRD\GeneralCocycleGluing.ilean -c .\.\.lake\build\ir\CRPCRD\GeneralCocycleGluing.c --json
error: .\.\.\.\CRPCRD\GeneralCocycleGluing.lean:147:2: type mismatch, term
  hcomp i r s
after simplification has type
  g i r * g r s = g i s : Prop
but is expected to have type
  g i s = g i r * g r s : Prop
error: Lean exited with code 1
✖ [6667/6767] Building CRPCRD.GeneralTwoFormPullback
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\GeneralTwoFormPullback.olean -i .\.\.lake\build\lib\lean\CRPCRD\GeneralTwoFormPullback.ilean -c .\.\.lake\build\ir\CRPCRD\GeneralTwoFormPullback.c --json
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:66:46: unsolved goals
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
k : ℕ
ω : RealDifferentialForm G k
x : E
hq : DifferentiableAt ℝ q (r x)
hr : DifferentiableAt ℝ r x
v : Fin k → E
⊢ (ω (q (r x))) (⇑(fderiv ℝ q (r x)) ∘ ⇑(fderiv ℝ r x) ∘ v) =
    (ω ((q ∘ r) x)) (⇑((fderiv ℝ q (r x)).comp (fderiv ℝ r x)) ∘ v)
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:250:37: unsolved goals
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
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:377:42: unsolved goals
case H
E : Type u_1
F : Type u_2
inst✝³ : NormedAddCommGroup E
inst✝² : NormedSpace ℝ E
inst✝¹ : NormedAddCommGroup F
inst✝ : NormedSpace ℝ F
c : F
k : ℕ
ω : RealDifferentialForm F k
x : E
hq : ∀ (y : E), (fun x => c) y = c
v : Fin k → E
⊢ (ω c) (⇑0 ∘ v) = 0
error: Lean exited with code 1
✖ [6668/6767] Building CRPCRD.GeneralSymmetricImplicitConnection
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\GeneralSymmetricImplicitConnection.olean -i .\.\.lake\build\lib\lean\CRPCRD\GeneralSymmetricImplicitConnection.ilean -c .\.\.lake\build\ir\CRPCRD\GeneralSymmetricImplicitConnection.c --json
error: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:113:2: linarith failed to find a contradiction
case a
E : Type u_1
inst✝¹ : NormedAddCommGroup E
inst✝ : InnerProductSpace ℝ E
K : E →ₗ[ℝ] E
hpos : ∀ (z : E), 0 ≤ inner (K z) z
τ : ℝ
hτ : 0 ≤ τ
dx dy : E
hrel : dx = dy + τ • K dy
hterm : 0 ≤ τ * inner (K dy) dy
a✝ : inner dy dy > inner dy dy + (starRingEnd ℝ) τ * inner (K dy) dy
⊢ False failed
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
error: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:477:51: unsolved goals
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
⊢ u (n + 1) + τ • (K (u (n + 1)) - K q) - q = u (n + 1) - (q - τ • (K (u (n + 1)) - K q))
warning: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:548:17: unused variable `hn`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:597:17: unused variable `hn`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:707:17: unused variable `hn`
note: this linter can be disabled with `set_option linter.unusedVariables false`
error: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:848:10: type mismatch
  add_le_add_right (mul_le_mul_of_nonneg_right hρle (norm_nonneg ?m.169420)) ?m.169470
has type
  ρ * ‖?m.169420‖ + ?m.169470 ≤ 1 * ‖?m.169420‖ + ?m.169470 : Prop
but is expected to have type
  ρ * ‖u 0‖ + C / κ₀ ≤ ‖u 0‖ + C / κ₀ : Prop
warning: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:868:17: unused variable `hn`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:875:17: unused variable `hn`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:954:17: unused variable `hn`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:961:17: unused variable `hn`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:1090:16: unused variable `hκ`
note: this linter can be disabled with `set_option linter.unusedVariables false`
error: Lean exited with code 1
✖ [6669/6767] Building CRPCRD.FiniteStochasticEvolution
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteStochasticEvolution.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteStochasticEvolution.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteStochasticEvolution.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteStochasticEvolution.c --json
error: .\.\.\.\CRPCRD\FiniteStochasticEvolution.lean:59:8: unknown constant 'CRPCRD.Omnidirectional.FiniteStochasticKernel.ext'
error: .\.\.\.\CRPCRD\FiniteStochasticEvolution.lean:60:2: no goals to be solved
error: .\.\.\.\CRPCRD\FiniteStochasticEvolution.lean:115:8: unknown constant 'CRPCRD.Omnidirectional.FiniteProbabilityState.ext'
error: .\.\.\.\CRPCRD\FiniteStochasticEvolution.lean:116:2: no goals to be solved
error: .\.\.\.\CRPCRD\FiniteStochasticEvolution.lean:147:48: type mismatch
  1
has type
  ℕ : Type
but is expected to have type
  ∑ i, (finiteStochasticEvolution K ρ).population i = 1 : Prop
error: Lean exited with code 1
✖ [6670/6767] Building CRPCRD.AnisotropicMemoryEstimate
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\AnisotropicMemoryEstimate.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\AnisotropicMemoryEstimate.olean -i .\.\.lake\build\lib\lean\CRPCRD\AnisotropicMemoryEstimate.ilean -c .\.\.lake\build\ir\CRPCRD\AnisotropicMemoryEstimate.c --json
error: .\.\.\.\CRPCRD\AnisotropicMemoryEstimate.lean:40:6: type mismatch
  mul_le_mul_of_nonneg_right (norm_mul_le L V) (norm_nonneg R)
has type
  ‖L * V‖ * ‖R‖ ≤ ‖L‖ * ‖V‖ * ‖R‖ : Prop
but is expected to have type
  ‖L * V * R‖ ≤ ‖L‖ * ‖V‖ * ‖R‖ : Prop
error: .\.\.\.\CRPCRD\AnisotropicMemoryEstimate.lean:60:6: type mismatch
  mul_le_mul_of_nonneg_right (norm_mul_le L V) (norm_nonneg y)
has type
  ‖L * V‖ * ‖y‖ ≤ ‖L‖ * ‖V‖ * ‖y‖ : Prop
but is expected to have type
  ‖L * V * y‖ ≤ ‖L‖ * ‖V‖ * ‖y‖ : Prop
error: Lean exited with code 1
✖ [6671/6767] Building CRPCRD.AbstractBranchWeightEquation
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\AbstractBranchWeightEquation.olean -i .\.\.lake\build\lib\lean\CRPCRD\AbstractBranchWeightEquation.ilean -c .\.\.lake\build\ir\CRPCRD\AbstractBranchWeightEquation.c --json
warning: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:68:13: unused variable `hx`
note: this linter can be disabled with `set_option linter.unusedVariables false`
error: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:145:6: linarith failed to find a contradiction
case zero.h1.h
f : ℝ → ℝ
hadd :
  ∀ (x y : ℝ),
    0 ≤ x →
      0 ≤ y → squaredRadiusBranchProfile f (x + y) = squaredRadiusBranchProfile f x + squaredRadiusBranchProfile f y
hone : squaredRadiusBranchProfile f 1 = 1
hzero : squaredRadiusBranchProfile f 0 = squaredRadiusBranchProfile f 0 + squaredRadiusBranchProfile f 0
a✝ : squaredRadiusBranchProfile f ↑0 < ↑0
⊢ False failed
error: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:285:40: function expected at
  𝓝
term has type
  ?m.5790
error: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:302:11: function expected at
  𝓝
term has type
  x✝
error: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:335:40: function expected at
  𝓝
term has type
  ?m.9615
error: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:336:42: unsolved goals
atTop : Filter ℕ
x✝ : Sort u_1
𝓝 : x✝
f : ℝ → ℝ
hf : Continuous f
hadd :
  ∀ (x y : ℝ),
    0 ≤ x →
      0 ≤ y → squaredRadiusBranchProfile f (x + y) = squaredRadiusBranchProfile f x + squaredRadiusBranchProfile f y
hone : squaredRadiusBranchProfile f 1 = 1
x : ℝ
q : ℕ → ℝ
hq_rational : ∀ (n : ℕ), ∃ m k, 0 < k ∧ q n = ↑m / ↑k
hq_limit : Filter.Tendsto q atTop sorry
⊢ squaredRadiusBranchProfile f x = x
error: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:366:40: function expected at
  𝓝
term has type
  ?m.12421
error: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:368:42: unsolved goals
atTop : Filter ℕ
x✝ : Sort u_1
𝓝 : x✝
f : ℝ → ℝ
hadd :
  ∀ (x y : ℝ),
    0 ≤ x →
      0 ≤ y → squaredRadiusBranchProfile f (x + y) = squaredRadiusBranchProfile f x + squaredRadiusBranchProfile f y
hone : squaredRadiusBranchProfile f 1 = 1
x : ℝ
q : ℕ → ℝ
hq_rational : ∀ (n : ℕ), ∃ m k, 0 < k ∧ q n = ↑m / ↑k
hq_limit : Filter.Tendsto q atTop sorry
hf : ContinuousAt f √x
⊢ squaredRadiusBranchProfile f x = x
error: Lean exited with code 1
⚠ [6672/6767] Replayed CRPCRD.FinitePullbackConnection
warning: .\.\.\.\CRPCRD\FinitePullbackConnection.lean:253:5: unused variable `hclosed`
note: this linter can be disabled with `set_option linter.unusedVariables false`
✖ [6674/6767] Building CRPCRD.PhaseContrast
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\PhaseContrast.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\PhaseContrast.olean -i .\.\.lake\build\lib\lean\CRPCRD\PhaseContrast.ilean -c .\.\.lake\build\ir\CRPCRD\PhaseContrast.c --json
error: .\.\.\.\CRPCRD\PhaseContrast.lean:48:2: no goals to be solved
error: .\.\.\.\CRPCRD\PhaseContrast.lean:55:2: no goals to be solved
error: Lean exited with code 1
✖ [6675/6767] Building CRPCRD.FiniteSpectralSectors
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteSpectralSectors.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteSpectralSectors.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteSpectralSectors.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteSpectralSectors.c --json
error: .\.\.\.\CRPCRD\FiniteSpectralSectors.lean:170:6: failed to synthesize
  DecidablePred ?P

Additional diagnostic information may be available using the `set_option diagnostics true` command.
info: .\.\.\.\CRPCRD\FiniteSpectralSectors.lean:196:6: Try this: ring_nf
error: .\.\.\.\CRPCRD\FiniteSpectralSectors.lean:288:4: linarith failed to find a contradiction
case a
n : ℕ
κ t₁ t₂ : ℝ
eigenvalue f : Fin n → ℝ
hκ : 0 ≤ κ
heigenvalue : ∀ (i : Fin n), 0 ≤ eigenvalue i
ht : t₁ ≤ t₂
i : Fin n
hi : i ∈ Finset.univ
hprod : κ * eigenvalue i * t₁ ≤ κ * eigenvalue i * t₂
hexp : Real.exp (-κ * t₂ * eigenvalue i) ≤ Real.exp (-κ * t₁ * eigenvalue i)
hexp₁_nonneg : 0 ≤ Real.exp (-κ * t₁ * eigenvalue i)
a✝ : Real.exp (-κ * t₂ * eigenvalue i) ^ 2 > Real.exp (-κ * t₁ * eigenvalue i) ^ 2
⊢ False failed
error: .\.\.\.\CRPCRD\FiniteSpectralSectors.lean:322:6: linarith failed to find a contradiction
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
error: .\.\.\.\CRPCRD\FiniteSpectralSectors.lean:351:8: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
  Real.exp ?x * Real.exp ?y
n : ℕ
κ t μ : ℝ
eigenvalue f : Fin n → ℝ
P : Fin n → Prop
inst✝ : DecidablePred P
hκ : 0 ≤ κ
ht : 0 ≤ t
heigenvalue : ∀ (i : Fin n), 0 ≤ eigenvalue i
hgap : ∀ (i : Fin n), ¬P i → μ ≤ eigenvalue i
⊢ Real.exp (-κ * t * μ) ^ 2 = Real.exp (-2 * κ * t * μ)
error: .\.\.\.\CRPCRD\FiniteSpectralSectors.lean:354:6: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
  ∑ i ∈ ?s, ?a * ?f i
n : ℕ
κ t μ : ℝ
eigenvalue f : Fin n → ℝ
P : Fin n → Prop
inst✝ : DecidablePred P
hκ : 0 ≤ κ
ht : 0 ≤ t
heigenvalue : ∀ (i : Fin n), 0 ≤ eigenvalue i
hgap : ∀ (i : Fin n), ¬P i → μ ≤ eigenvalue i
hfactor : Real.exp (-κ * t * μ) ^ 2 = Real.exp (-2 * κ * t * μ)
⊢ (∑ i, if P i then 0 else eigenvalue i * finiteModeHeatEvolution κ t eigenvalue f i ^ 2) ≤
    Real.exp (-2 * κ * t * μ) * ∑ i, if P i then 0 else eigenvalue i * f i ^ 2
error: Lean exited with code 1
⚠ [6676/6767] Built CRPCRD.FiniteNonlinearMemory
warning: .\.\.\.\CRPCRD\FiniteNonlinearMemory.lean:194:25: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
warning: .\.\.\.\CRPCRD\FiniteNonlinearMemory.lean:208:5: unused variable `hδ`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\FiniteNonlinearMemory.lean:208:18: unused variable `hD₀`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\FiniteNonlinearMemory.lean:364:25: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
✖ [6677/6767] Building CRPCRD.FiniteDimensionalOrthogonalUnit
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteDimensionalOrthogonalUnit.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteDimensionalOrthogonalUnit.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteDimensionalOrthogonalUnit.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteDimensionalOrthogonalUnit.c --json
error: .\.\.\.\CRPCRD\FiniteDimensionalOrthogonalUnit.lean:44:24: expected token
error: .\.\.\.\CRPCRD\FiniteDimensionalOrthogonalUnit.lean:20:23: failed to synthesize
  Inner ℕ E

Additional diagnostic information may be available using the `set_option diagnostics true` command.
error: Lean exited with code 1
✖ [6679/6767] Building CRPCRD.FiniteDimensionalIsometryExtension
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteDimensionalIsometryExtension.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteDimensionalIsometryExtension.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteDimensionalIsometryExtension.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteDimensionalIsometryExtension.c --json
error: .\.\.\.\CRPCRD\FiniteDimensionalIsometryExtension.lean:68:54: typeclass instance problem is stuck, it is often due to metavariables
  Inner ?m.15802 E
error: Lean exited with code 1
✖ [6680/6767] Building CRPCRD.FiniteBlockMemory
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteBlockMemory.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteBlockMemory.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteBlockMemory.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteBlockMemory.c --json
warning: .\.\.\.\CRPCRD\FiniteBlockMemory.lean:56:18: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
error: .\.\.\.\CRPCRD\FiniteBlockMemory.lean:72:16: unsolved goals
case succ
A B C D : ℝ
z₀ : ℝ × ℝ
hy : ∀ (n : ℕ), (finiteBlockEvolution A B C D z₀ n).2 = 0
n : ℕ
ih : finiteBlockMemory A B C D z₀ n = 0
⊢ A = 0 ∨ finiteResolvedMemory A B (fun k => 0) n = 0
error: Lean exited with code 1
✖ [6681/6767] Building CRPCRD.FiniteReturnEnergyLedger
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteReturnEnergyLedger.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteReturnEnergyLedger.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteReturnEnergyLedger.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteReturnEnergyLedger.c --json
warning: .\.\.\.\CRPCRD\FiniteReturnEnergyLedger.lean:79:8: unused variable `y₀`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\FiniteReturnEnergyLedger.lean:80:8: unused variable `y₁`
note: this linter can be disabled with `set_option linter.unusedVariables false`
error: .\.\.\.\CRPCRD\FiniteReturnEnergyLedger.lean:120:2: type mismatch
  neg_nonpos.mpr
    (add_nonneg
      (mul_nonneg
        (Mathlib.Meta.NormNum.isRat_le_true
          (Mathlib.Meta.NormNum.IsNat.to_isRat (Mathlib.Meta.NormNum.isNat_ofNat ℝ Nat.cast_zero))
          (Mathlib.Meta.NormNum.isRat_div
            (Mathlib.Meta.NormNum.isRat_mul (Eq.refl HMul.hMul)
              (Mathlib.Meta.NormNum.IsNat.to_isRat (Mathlib.Meta.NormNum.isNat_ofNat ℝ Nat.cast_one))
              (Mathlib.Meta.NormNum.isRat_inv_pos
                (Mathlib.Meta.NormNum.IsNat.to_isRat (Mathlib.Meta.NormNum.isNat_ofNat ℝ (Eq.refl 2))))
              (Eq.refl ((Int.ofNat 1).mul (Int.ofNat 1))) (Eq.refl 2)))
          (Eq.refl true))
        hnorm)
      (mul_nonneg hν hDᵧ))
has type
  -(1 / 2 * finiteLedgerNormSq y₁ + ν * Dᵧ) ≤ 0 : Prop
but is expected to have type
  -(1 / 2) * finiteLedgerNormSq y₁ - ν * Dᵧ ≤ 0 : Prop
error: .\.\.\.\CRPCRD\FiniteReturnEnergyLedger.lean:136:19: application type mismatch
  finiteResolvedReturnWork_eq_negative_unresolved_ledger x₀ x₁ y₁ 0 0 0 hfull
argument
  hfull
has type
  1 / 2 * (finiteLedgerNormSq x₁ + finiteLedgerNormSq y₁ - finiteLedgerNormSq x₀) = 0 : Prop
but is expected to have type
  1 / 2 * (finiteLedgerNormSq x₁ + finiteLedgerNormSq y₁ - finiteLedgerNormSq x₀) = -0 * (0 + 0) : Prop
error: Lean exited with code 1
✖ [6682/6767] Building CRPCRD.FiniteCurvatureEnergy
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteCurvatureEnergy.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteCurvatureEnergy.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteCurvatureEnergy.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteCurvatureEnergy.c --json
error: .\.\.\.\CRPCRD\FiniteCurvatureEnergy.lean:32:11: expected token
error: .\.\.\.\CRPCRD\FiniteCurvatureEnergy.lean:39:9: function expected at
  FiniteCurvatureAdjunction
term has type
  ?m.18928
error: .\.\.\.\CRPCRD\FiniteCurvatureEnergy.lean:52:76: expected token
error: .\.\.\.\CRPCRD\FiniteCurvatureEnergy.lean:70:76: expected token
error: Lean exited with code 1
⚠ [6683/6767] Replayed CRPCRD.FiniteRepeatableRecords
warning: .\.\.\.\CRPCRD\FiniteRepeatableRecords.lean:60:15: `Complex.abs` has been deprecated: use the norm instead
warning: .\.\.\.\CRPCRD\FiniteRepeatableRecords.lean:70:16: `Complex.abs` has been deprecated: use the norm instead
warning: .\.\.\.\CRPCRD\FiniteRepeatableRecords.lean:81:15: `Complex.abs` has been deprecated: use the norm instead
✖ [6684/6767] Building CRPCRD.GaugeTransport
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\GaugeTransport.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\GaugeTransport.olean -i .\.\.lake\build\lib\lean\CRPCRD\GaugeTransport.ilean -c .\.\.lake\build\ir\CRPCRD\GaugeTransport.c --json
error: .\.\.\.\CRPCRD\GaugeTransport.lean:40:32: unsolved goals
V : Type u_1
G : Type u_2
inst✝ : Group G
h : V → G
g : V → V → G
hcocycle : ∀ (i j k : V), g j k * g i j = g i k
i j k : V
⊢ g j k * (g i j * (h i)⁻¹) = g i k * (h i)⁻¹
error: .\.\.\.\CRPCRD\GaugeTransport.lean:170:6: tactic 'simp' failed, nested error:
maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
error: .\.\.\.\CRPCRD\GaugeTransport.lean:194:2: no goals to be solved
error: .\.\.\.\CRPCRD\GaugeTransport.lean:222:2: tactic 'simp' failed, nested error:
maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
error: .\.\.\.\CRPCRD\GaugeTransport.lean:232:2: tactic 'simp' failed, nested error:
maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
error: .\.\.\.\CRPCRD\GaugeTransport.lean:279:44: unsolved goals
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
error: .\.\.\.\CRPCRD\GaugeTransport.lean:294:2: tactic 'simp' failed, nested error:
maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
error: Lean exited with code 1
✖ [6686/6767] Building CRPCRD.FiniteComplexPositiveKernel
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteComplexPositiveKernel.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteComplexPositiveKernel.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteComplexPositiveKernel.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteComplexPositiveKernel.c --json
error: .\.\.\.\CRPCRD\FiniteComplexPositiveKernel.lean:141:2: tactic 'simp' failed, nested error:
maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
error: .\.\.\.\CRPCRD\FiniteComplexPositiveKernel.lean:210:2: tactic 'simp' failed, nested error:
maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
info: .\.\.\.\CRPCRD\FiniteComplexPositiveKernel.lean:230:2: Try this: ring_nf
error: .\.\.\.\CRPCRD\FiniteComplexPositiveKernel.lean:223:56: unsolved goals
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
⚠ [6687/6767] Replayed CRPCRD.FiniteDecoherence
warning: .\.\.\.\CRPCRD\FiniteDecoherence.lean:73:13: unused variable `hε`
note: this linter can be disabled with `set_option linter.unusedVariables false`
✖ [6688/6767] Building CRPCRD.FiniteDiagonalDensity
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteDiagonalDensity.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteDiagonalDensity.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteDiagonalDensity.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteDiagonalDensity.c --json
error: .\.\.\.\CRPCRD\FiniteDiagonalDensity.lean:56:2: failed to prove positivity/nonnegativity/nonzeroness
error: .\.\.\.\CRPCRD\FiniteDiagonalDensity.lean:178:8: linarith failed to find a contradiction
case h1.h
α β γ : ℝ
hinj : Function.Injective (diagonalDensityDetector α β γ)
hconstant : ¬(α = β ∧ β = γ)
hread :
  diagonalDensityDetector α β γ (diagonalDensityPerturbation α β γ) =
    diagonalDensityDetector α β γ diagonalDensityCenter
hstates : diagonalDensityPerturbation α β γ = diagonalDensityCenter
ha : diagonalDensityScale α β γ = 0 ∨ β - γ = 0
hb : diagonalDensityScale α β γ = 0 ∨ γ - α = 0
hβγ : β = γ
hγα : γ ≠ α
hscalePos : 0 < diagonalDensityScale α β γ
a✝ : diagonalDensityScale α β γ * (γ - α) < 0
⊢ False failed
error: .\.\.\.\CRPCRD\FiniteDiagonalDensity.lean:186:8: linarith failed to find a contradiction
case h1.h
α β γ : ℝ
hinj : Function.Injective (diagonalDensityDetector α β γ)
hconstant : ¬(α = β ∧ β = γ)
hread :
  diagonalDensityDetector α β γ (diagonalDensityPerturbation α β γ) =
    diagonalDensityDetector α β γ diagonalDensityCenter
hstates : diagonalDensityPerturbation α β γ = diagonalDensityCenter
ha : diagonalDensityScale α β γ = 0 ∨ β - γ = 0
hb : diagonalDensityScale α β γ = 0 ∨ γ - α = 0
hβγ : ¬β = γ
hscalePos : 0 < diagonalDensityScale α β γ
a✝ : diagonalDensityScale α β γ * (β - γ) < 0
⊢ False failed
info: .\.\.\.\CRPCRD\FiniteDiagonalDensity.lean:217:12: Try this: ring_nf
error: .\.\.\.\CRPCRD\FiniteDiagonalDensity.lean:215:38: unsolved goals
α β γ : ℝ
hab : α = β
hbc : β = γ
ρ₁ ρ₂ : FiniteDiagonalDensity3
hαβγ : α = β ∧ α = γ
⊢ β * ρ₁.a + β * ρ₁.b + γ * ρ₁.c = β * ρ₁.a + β * ρ₁.b + β * ρ₁.c
info: .\.\.\.\CRPCRD\FiniteDiagonalDensity.lean:224:12: Try this: ring_nf
error: .\.\.\.\CRPCRD\FiniteDiagonalDensity.lean:222:46: unsolved goals
α β γ : ℝ
hab : α = β
hbc : β = γ
ρ₁ ρ₂ : FiniteDiagonalDensity3
hαβγ : α = β ∧ α = γ
⊢ β * ρ₂.a + β * ρ₂.b + β * ρ₂.c = β * ρ₂.a + β * ρ₂.b + ρ₂.c * γ
error: Lean exited with code 1
✖ [6689/6767] Building CRPCRD.FiniteGramKernel
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteGramKernel.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteGramKernel.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteGramKernel.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteGramKernel.c --json
error: .\.\.\.\CRPCRD\FiniteGramKernel.lean:144:2: type mismatch
  sq_nonneg (φ i k)
has type
  0 ≤ φ i k ^ 2 : Prop
but is expected to have type
  0 ≤ φ i k * φ i k : Prop
error: Lean exited with code 1
✖ [6690/6767] Building CRPCRD.AbstractRepeatableRecords
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\AbstractRepeatableRecords.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\AbstractRepeatableRecords.olean -i .\.\.lake\build\lib\lean\CRPCRD\AbstractRepeatableRecords.ilean -c .\.\.lake\build\ir\CRPCRD\AbstractRepeatableRecords.c --json
warning: .\.\.\.\CRPCRD\AbstractRepeatableRecords.lean:57:36: `Complex.abs` has been deprecated: use the norm instead
error: .\.\.\.\CRPCRD\AbstractRepeatableRecords.lean:65:40: application type mismatch
  sub_eq_zero.mp haone
argument
  haone
has type
  1 - a = 0 : Prop
but is expected to have type
  a - 1 = 0 : Prop
warning: .\.\.\.\CRPCRD\AbstractRepeatableRecords.lean:66:16: `Complex.abs` has been deprecated: use the norm instead
warning: .\.\.\.\CRPCRD\AbstractRepeatableRecords.lean:80:15: `Complex.abs` has been deprecated: use the norm instead
error: Lean exited with code 1
✖ [6691/6767] Building CRPCRD.FinitePointerCommutant
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FinitePointerCommutant.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FinitePointerCommutant.olean -i .\.\.lake\build\lib\lean\CRPCRD\FinitePointerCommutant.ilean -c .\.\.lake\build\ir\CRPCRD\FinitePointerCommutant.c --json
error: .\.\.\.\CRPCRD\FinitePointerCommutant.lean:33:22: application type mismatch
  congrFun hcomm
argument
  hcomm
has type
  P.map ∘ₗ H = H ∘ₗ P.map : Prop
but is expected to have type
  ?m.5480 = ?m.5481 : Prop
error: .\.\.\.\CRPCRD\FinitePointerCommutant.lean:44:22: application type mismatch
  congrFun hcomm
argument
  hcomm
has type
  P.map ∘ₗ H = H ∘ₗ P.map : Prop
but is expected to have type
  ?m.7892 = ?m.7893 : Prop
error: .\.\.\.\CRPCRD\FinitePointerCommutant.lean:58:4: type mismatch
  congrFun ?m.11606 v
has type
  ?m.11578 v = ?m.11579 v : Prop
but is expected to have type
  P.map (P.map v) = P.map v : Prop
error: Lean exited with code 1
✖ [6692/6767] Building CRPCRD.FiniteBroadcastRecords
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
⊢ ¬j = l
error: Lean exited with code 1
⚠ [6693/6767] Replayed CRPCRD.FiniteStereoDisparity
warning: .\.\.\.\CRPCRD\FiniteStereoDisparity.lean:45:2: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
warning: .\.\.\.\CRPCRD\FiniteStereoDisparity.lean:67:2: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
warning: .\.\.\.\CRPCRD\FiniteStereoDisparity.lean:127:6: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteStereoDisparity.lean:127:6: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
✖ [6694/6767] Building CRPCRD.FiniteFisherInformation
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteFisherInformation.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteFisherInformation.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteFisherInformation.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteFisherInformation.c --json
warning: .\.\.\.\CRPCRD\FiniteFisherInformation.lean:90:12: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
error: .\.\.\.\CRPCRD\FiniteFisherInformation.lean:138:14: no goals to be solved
error: Lean exited with code 1
✖ [6695/6767] Building CRPCRD.FiniteDensityReadout
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteDensityReadout.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteDensityReadout.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteDensityReadout.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteDensityReadout.c --json
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:130:4: type mismatch, term
  hb
after simplification has type
  t = 0 : Prop
but is expected to have type
  False : Prop
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:155:33: application type mismatch
  mul_nonneg ha
argument
  ha
has type
  0 ≤ 1 / 2 + s : Prop
but is expected to have type
  0 ≤ 2⁻¹ + s : Prop
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:156:18: application type mismatch
  mul_nonneg hc
argument
  hc
has type
  0 ≤ 1 / 2 - s : Prop
but is expected to have type
  0 ≤ 2⁻¹ - s : Prop
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:159:4: no goals to be solved
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:175:42: unsolved goals
hinj : Function.Injective secondCoordinateDetector
⊢ |1 / 4| ≤ 1 / 2
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:198:44: unsolved goals
hinj : Function.Injective offDiagonalDetector
⊢ |1 / 4| ≤ 1 / 2
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:213:36: unsolved goals
⊢ |1 / 4| ≤ 1 / 2
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:215:38: unsolved goals
⊢ |1 / 4| ≤ 1 / 2
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:216:38: unsolved goals
⊢ |1 / 4| ≤ 1 / 2
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:242:4: no goals to be solved
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:260:4: no goals to be solved
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:341:4: no goals to be solved
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:369:46: unsolved goals
α β γ : ℝ
hinj : Function.Injective (realEntryLinearDetector α β γ)
A : ℝ := α - γ
hβzero : β = 0
hAzero : A = 0
hαγ : α = γ
ρ₀ : FiniteRealDensity2 := densityStateA
ρ₁ : FiniteRealDensity2 := densityStateDisk (1 / 4) 0 ⋯
⊢ γ * 2⁻¹ + γ * 2⁻¹ = γ * (2⁻¹ + 4⁻¹) + γ * (2⁻¹ - 4⁻¹)
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:404:6: linarith failed to find a contradiction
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
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:406:6: linarith failed to find a contradiction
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
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:411:18: unknown identifier 'h'
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:434:33: linarith failed to find a contradiction
case h1.h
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
htSq : (scale * A) ^ 2 ≤ 1 / 16
hdisk : (scale * β) ^ 2 + (scale * A) ^ 2 ≤ 1 / 4
ρ₀ : FiniteRealDensity2 := densityStateA
ρ₁ : FiniteRealDensity2 := densityStateDisk (scale * β) (-scale * A) ⋯
hread : realEntryLinearDetector α β γ ρ₀ = realEntryLinearDetector α β γ ρ₁
hstates : ρ₀ = ρ₁
ha : scale = 0 ∨ β = 0
hb : scale = 0 ∨ A = 0
hs : scale * β ≠ 0
a✝ : scale * β < 0
⊢ False failed
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:436:33: linarith failed to find a contradiction
case h1.h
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
htSq : (scale * A) ^ 2 ≤ 1 / 16
hdisk : (scale * β) ^ 2 + (scale * A) ^ 2 ≤ 1 / 4
ρ₀ : FiniteRealDensity2 := densityStateA
ρ₁ : FiniteRealDensity2 := densityStateDisk (scale * β) (-scale * A) ⋯
hread : realEntryLinearDetector α β γ ρ₀ = realEntryLinearDetector α β γ ρ₁
hstates : ρ₀ = ρ₁
ha : scale = 0 ∨ β = 0
hb : scale = 0 ∨ A = 0
ht : scale * A ≠ 0
a✝ : scale * A < 0
⊢ False failed
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:453:42: unsolved goals
α β γ : ℝ
h : ∀ (ρ₁ ρ₂ : FiniteRealDensity2), realEntryLinearDetector α β γ ρ₁ = realEntryLinearDetector α β γ ρ₂
⊢ |1 / 4| ≤ 1 / 2
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:455:40: unsolved goals
α β γ : ℝ
h : ∀ (ρ₁ ρ₂ : FiniteRealDensity2), realEntryLinearDetector α β γ ρ₁ = realEntryLinearDetector α β γ ρ₂
hdiag :
  realEntryLinearDetector α β γ densityStateA = realEntryLinearDetector α β γ (densityStateDiagonalShift (1 / 4) ⋯)
⊢ |1 / 4| ≤ 1 / 2
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:547:6: linarith failed to find a contradiction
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
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:549:6: linarith failed to find a contradiction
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
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:554:18: unknown identifier 'h'
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:572:21: linarith failed to find a contradiction
case h1.h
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
hβSq : (scale * β) ^ 2 ≤ 1 / 16
hball : (scale * β) ^ 2 + (-scale * α) ^ 2 + 0 ^ 2 ≤ 1
ρ₁ : FiniteBlochBallState := { x := scale * β, y := -scale * α, z := 0, valid := hball }
hread : blochBallLinearDetector α β γ blochBallCenter = blochBallLinearDetector α β γ ρ₁
hstates : blochBallCenter = ρ₁
hx : scale = 0 ∨ β = 0
hy : scale = 0 ∨ α = 0
hβnz : scale * β ≠ 0
a✝ : scale * β < 0
⊢ False failed
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:573:21: linarith failed to find a contradiction
case h1.h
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
hβSq : (scale * β) ^ 2 ≤ 1 / 16
hball : (scale * β) ^ 2 + (-scale * α) ^ 2 + 0 ^ 2 ≤ 1
ρ₁ : FiniteBlochBallState := { x := scale * β, y := -scale * α, z := 0, valid := hball }
hread : blochBallLinearDetector α β γ blochBallCenter = blochBallLinearDetector α β γ ρ₁
hstates : blochBallCenter = ρ₁
hx : scale = 0 ∨ β = 0
hy : scale = 0 ∨ α = 0
hαnz : scale * α ≠ 0
a✝ : scale * α < 0
⊢ False failed
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:648:4: type mismatch, term
  congrArg (fun x => (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) / 2 + x) hread
after simplification has type
  (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) / 2 +
      blochBallLinearDetector (p * r + q * s) (p * s - q * r) ((p ^ 2 + q ^ 2 - r ^ 2 - s ^ 2) / 2) ρ₁ =
    (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) / 2 +
      blochBallLinearDetector (p * r + q * s) (p * s - q * r) ((p ^ 2 + q ^ 2 - r ^ 2 - s ^ 2) / 2) ρ₂ : Prop
but is expected to have type
  blochBallLinearDetector (p * r + q * s) (p * s - q * r) ((p ^ 2 + q ^ 2 - r ^ 2 - s ^ 2) / 2) ρ₁ =
    blochBallLinearDetector (p * r + q * s) (p * s - q * r) ((p ^ 2 + q ^ 2 - r ^ 2 - s ^ 2) / 2) ρ₂ : Prop
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:763:64: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:814:4: no applicable extensionality theorem found for
  FiniteHermitianDensity2
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:823:4: no applicable extensionality theorem found for
  FiniteBlochBallState
error: Lean exited with code 1
✖ [6696/6767] Building CRPCRD.FinitePureKernel
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FinitePureKernel.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FinitePureKernel.olean -i .\.\.lake\build\lib\lean\CRPCRD\FinitePureKernel.ilean -c .\.\.lake\build\ir\CRPCRD\FinitePureKernel.c --json
error: .\.\.\.\CRPCRD\FinitePureKernel.lean:297:6: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
  ∑ x ∈ ?m.19393, (?m.19394 x - ?m.19395 x)
n : ℕ
ψ f : Fin n → ℝ
hunit : ∑ i, ψ i ^ 2 = 1
⊢ ∑ i, ψ i * (f i - pureKernelOperator ψ f i) = 0
warning: .\.\.\.\CRPCRD\FinitePureKernel.lean:353:3: `Complex.abs` has been deprecated: use the norm instead
error: Lean exited with code 1
✖ [6699/6767] Building CRPCRD.FiniteCCRObstruction
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteCCRObstruction.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteCCRObstruction.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteCCRObstruction.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteCCRObstruction.c --json
error: .\.\.\.\CRPCRD\FiniteCCRObstruction.lean:31:2: tactic 'simp' failed, nested error:
maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
error: Lean exited with code 1
✖ [6700/6767] Building CRPCRD.FiniteCHSHOperator
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteCHSHOperator.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteCHSHOperator.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteCHSHOperator.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteCHSHOperator.c --json
error: .\.\.\.\CRPCRD\FiniteCHSHOperator.lean:48:46: unsolved goals
R : Type u_1
inst✝ : Ring R
A₀ A₁ B₀ B₁ : R
hA₀ : A₀ * A₀ = 1
hA₁ : A₁ * A₁ = 1
hB₀ : B₀ * B₀ = 1
hB₁ : B₁ * B₁ = 1
hA₀B₀ : A₀ * B₀ = B₀ * A₀
hA₀B₁ : A₀ * B₁ = B₁ * A₀
hA₁B₀ : A₁ * B₀ = B₀ * A₁
hA₁B₁ : A₁ * B₁ = B₁ * A₁
⊢ B₀ * (A₀ * (B₀ * A₀)) +
      (B₁ * (A₀ * (B₀ * A₀)) +
        (B₀ * (A₁ * (B₀ * A₀)) +
          (-1 • (B₁ * (A₁ * (B₀ * A₀))) +
            (B₀ * (A₀ * (B₁ * A₀)) +
              (B₁ * (A₀ * (B₁ * A₀)) +
                (B₀ * (A₁ * (B₁ * A₀)) +
                  (-1 • (B₁ * (A₁ * (B₁ * A₀))) +
                    (B₀ * (A₀ * (B₀ * A₁)) +
                      (B₁ * (A₀ * (B₀ * A₁)) +
                        (B₀ * (A₁ * (B₀ * A₁)) +
                          (-1 • (B₁ * (A₁ * (B₀ * A₁))) +
                            (-1 • (B₀ * (A₀ * (B₁ * A₁))) +
                              (-1 • (B₁ * (A₀ * (B₁ * A₁))) +
                                (-1 • (B₀ * (A₁ * (B₁ * A₁))) + B₁ * (A₁ * (B₁ * A₁)))))))))))))))) =
    4 • 1 +
      (-1 • (A₀ * (A₁ * (B₀ * B₁))) + (A₁ * (A₀ * (B₀ * B₁)) + (A₀ * (A₁ * (B₁ * B₀)) + -1 • (A₁ * (A₀ * (B₁ * B₀))))))
error: .\.\.\.\CRPCRD\FiniteCHSHOperator.lean:72:2: no goals to be solved
error: .\.\.\.\CRPCRD\FiniteCHSHOperator.lean:89:2: no goals to be solved
error: Lean exited with code 1
✖ [6701/6767] Building CRPCRD.SingletUniqueness
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\SingletUniqueness.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\SingletUniqueness.olean -i .\.\.lake\build\lib\lean\CRPCRD\SingletUniqueness.ilean -c .\.\.lake\build\ir\CRPCRD\SingletUniqueness.c --json
error: .\.\.\.\CRPCRD\SingletUniqueness.lean:61:45: unsolved goals
ψ : TwoQubitState
hz : totalZGenerator ψ = 0
hx : totalXGenerator ψ = 0
h : ψ 0 = 0
⊢ ¬?m.2739 = 0
error: .\.\.\.\CRPCRD\SingletUniqueness.lean:61:28: application type mismatch
  mul_eq_zero.mp h
argument
  h
has type
  ψ 0 = 0 : Prop
but is expected to have type
  ?m.2739 * ψ 0 = 0 : Prop
error: .\.\.\.\CRPCRD\SingletUniqueness.lean:65:45: unsolved goals
ψ : TwoQubitState
hz : totalZGenerator ψ = 0
hx : totalXGenerator ψ = 0
h₀ : ψ 0 = 0
h : ψ 3 = 0
⊢ ¬?m.4085 = 0
error: .\.\.\.\CRPCRD\SingletUniqueness.lean:65:28: application type mismatch
  mul_eq_zero.mp h
argument
  h
has type
  ψ 3 = 0 : Prop
but is expected to have type
  ?m.4085 * ψ 3 = 0 : Prop
warning: .\.\.\.\CRPCRD\SingletUniqueness.lean:83:67: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\SingletUniqueness.lean:83:67: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
error: Lean exited with code 1
✖ [6702/6767] Building CRPCRD.FiniteVectorCalculus
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteVectorCalculus.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteVectorCalculus.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteVectorCalculus.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteVectorCalculus.c --json
error: .\.\.\.\CRPCRD\FiniteVectorCalculus.lean:70:62: unsolved goals
V : Type u_1
inst✝¹ : AddCommGroup V
inst✝ : Module ℝ V
D : CommutingLinearDifferences V
F G : V × V × V
⊢ D.dy F.2.2 + D.dy G.2.2 - (D.dz F.2.1 + D.dz G.2.1) = D.dy F.2.2 - D.dz F.2.1 + (D.dy G.2.2 - D.dz G.2.1) ∧
    D.dz F.1 + D.dz G.1 - (D.dx F.2.2 + D.dx G.2.2) = D.dz F.1 - D.dx F.2.2 + (D.dz G.1 - D.dx G.2.2) ∧
      D.dx F.2.1 + D.dx G.2.1 - (D.dy F.1 + D.dy G.1) = D.dx F.2.1 - D.dy F.1 + (D.dx G.2.1 - D.dy G.1)
error: .\.\.\.\CRPCRD\FiniteVectorCalculus.lean:78:49: unsolved goals
V : Type u_1
inst✝¹ : AddCommGroup V
inst✝ : Module ℝ V
D : CommutingLinearDifferences V
r : ℝ
F : V × V × V
⊢ r • D.dy F.2.2 - r • D.dz F.2.1 = r • (D.dy F.2.2 - D.dz F.2.1) ∧
    r • D.dz F.1 - r • D.dx F.2.2 = r • (D.dz F.1 - D.dx F.2.2) ∧
      r • D.dx F.2.1 - r • D.dy F.1 = r • (D.dx F.2.1 - D.dy F.1)
error: Lean exited with code 1
✖ [6704/6767] Building CRPCRD.FiniteWinding
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteWinding.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteWinding.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteWinding.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteWinding.c --json
info: .\.\.\.\CRPCRD\FiniteWinding.lean:35:6: Try this: ring_nf
error: .\.\.\.\CRPCRD\FiniteWinding.lean:33:14: unsolved goals
case succ
θ : ℕ → ℝ
n : ℕ
ih : finitePhaseIncrementSum θ n = θ n - θ 0
⊢ ∑ x ∈ Finset.range n, θ (1 + x) + θ (1 + n) + (-∑ x ∈ Finset.range n, θ x - θ n) = θ (1 + n) - θ 0
error: .\.\.\.\CRPCRD\FiniteWinding.lean:156:6: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
  ∑ x ∈ ?m.2259, (?m.2261 x + ?m.2262 x)
θ φ : ℕ → ℝ
n : ℕ
⊢ ∑ i ∈ Finset.range n, ((fun i => θ i + φ i) (i + 1) - (fun i => θ i + φ i) i) =
    ∑ i ∈ Finset.range n, (θ (i + 1) - θ i) + ∑ i ∈ Finset.range n, (φ (i + 1) - φ i)
error: .\.\.\.\CRPCRD\FiniteWinding.lean:176:6: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
  θ n - θ 0
θ : ℕ → ℝ
n : ℕ
m : ℤ
hθ : θ n - θ 0 = 2 * Real.pi * ↑m
⊢ -θ n - -θ 0 = 2 * Real.pi * ↑(-m)
error: .\.\.\.\CRPCRD\FiniteWinding.lean:221:2: type mismatch, term
  finitePhaseIncrementSum_eq_endpoint_difference (fun i => θ (start + i)) length
after simplification has type
  finitePhaseIncrementSum (fun i => θ (start + i)) length = θ (start + length) - θ start : Prop
but is expected to have type
  ∑ x ∈ Finset.range length, θ (start + (x + 1)) - ∑ x ∈ Finset.range length, θ (start + x) =
    θ (start + length) - θ start : Prop
error: .\.\.\.\CRPCRD\FiniteWinding.lean:281:4: type mismatch
  Eq.symm hsum
has type
  2 * Real.pi * ↑(m + k) = 2 * Real.pi * ↑total : Prop
but is expected to have type
  2 * Real.pi * ↑total = 2 * Real.pi * ↑(m + k) : Prop
error: Lean exited with code 1
✖ [6705/6767] Building CRPCRD.FiniteContinuity
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteContinuity.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteContinuity.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteContinuity.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteContinuity.c --json
error: .\.\.\.\CRPCRD\FiniteContinuity.lean:118:36: unsolved goals
n : ℕ
J : Fin n → Fin n → ℝ
hanti : ∀ (i j : Fin n), J j i = -J i j
S : Finset (Fin n)
a : Fin n
ha : a ∈ S
⊢ a ∈ S
error: .\.\.\.\CRPCRD\FiniteContinuity.lean:115:57: unsolved goals
case calc.step
n : ℕ
J : Fin n → Fin n → ℝ
hanti : ∀ (i j : Fin n), J j i = -J i j
S : Finset (Fin n)
hdisj : Disjoint S Sᶜ
hsplit : ∀ (i : Fin n), ∑ j, J i j = ∑ j ∈ S, J i j + ∑ j ∈ Sᶜ, J i j
⊢ 0 + ∑ i ∈ S, ∑ j ∈ Sᶜ, J i j = ∑ i ∈ S, ∑ j ∈ Sᶜ, J i j
error: .\.\.\.\CRPCRD\FiniteContinuity.lean:166:4: invalid 'calc' step, left-hand side is
  ∑ i ∈ Sᶜ, ∑ j ∈ S, J i j : ℝ
but is expected to be
  ∑ i ∈ Sᶜ, ∑ j ∈ Sᶜᶜ, J i j : ℝ
error: Lean exited with code 1
✖ [6709/6767] Building CRPCRD.FiniteNodalCreation
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteNodalCreation.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteNodalCreation.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteNodalCreation.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteNodalCreation.c --json
error: .\.\.\.\CRPCRD\FiniteNodalCreation.lean:133:4: unsolved goals
case mpr.inl
t : ℝ
ht : 0 ≤ t
hzero : 0 = t
⊢ t ^ 2 - t = t
error: .\.\.\.\CRPCRD\FiniteNodalCreation.lean:163:63: unknown identifier 'hxroot'
error: .\.\.\.\CRPCRD\FiniteNodalCreation.lean:164:11: application type mismatch
  And.intro rfl
argument
  rfl
has type
  ?m.6576 = ?m.6576 : Prop
but is expected to have type
  x ^ 2 = 0 : Prop
warning: .\.\.\.\CRPCRD\FiniteNodalCreation.lean:189:37: unused variable `z`
note: this linter can be disabled with `set_option linter.unusedVariables false`
error: .\.\.\.\CRPCRD\FiniteNodalCreation.lean:260:23: not a positivity goal
error: .\.\.\.\CRPCRD\FiniteNodalCreation.lean:300:4: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
  (√t - √s) / (t - s)
s t : ℝ
hs : 0 < s
ht : 0 < t
hst : s ≠ t
⊢ -(√t - √s) / (t - s) = -(1 / (√t + √s))
error: Lean exited with code 1
✖ [6710/6767] Building CRPCRD.FiniteTwoPathInterference
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteTwoPathInterference.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteTwoPathInterference.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteTwoPathInterference.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteTwoPathInterference.c --json
error: .\.\.\.\CRPCRD\FiniteTwoPathInterference.lean:172:40: unsolved goals
A : ℝ
u : ℂ
⊢ A * A * Complex.normSq (1 - u) = A ^ 2 * Complex.normSq (1 - u)
error: .\.\.\.\CRPCRD\FiniteTwoPathInterference.lean:186:26: application type mismatch
  sub_ne_zero.mpr hu
argument
  hu
has type
  u ≠ 1 : Prop
but is expected to have type
  1 ≠ u : Prop
error: .\.\.\.\CRPCRD\FiniteTwoPathInterference.lean:224:37: unsolved goals
a b u : ℂ
hu : Complex.normSq u = 1
⊢ Complex.normSq a + Complex.normSq b + 2 * (a * (starRingEnd ℂ) (u * b)).re =
    Complex.normSq a + Complex.normSq b + 2 * (a * star (u * b)).re
warning: .\.\.\.\CRPCRD\FiniteTwoPathInterference.lean:236:2: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
error: .\.\.\.\CRPCRD\FiniteTwoPathInterference.lean:304:2: unsolved goals
case mp.intro.calc.step
δ : ℝ
n : ℤ
hn : ↑n * Real.pi = δ / 2
⊢ 2 * (↑n * Real.pi) = 2 * ↑n * Real.pi
error: .\.\.\.\CRPCRD\FiniteTwoPathInterference.lean:368:2: unsolved goals
case mpr.intro.calc.step
A δ : ℝ
hA : 0 < A
hturns : ¬∃ n, δ = 2 * ↑n * Real.pi
hsin : Real.sin (δ / 2) = 0
n : ℤ
hn : ↑n * Real.pi = δ / 2
⊢ 2 * (↑n * Real.pi) = 2 * ↑n * Real.pi
error: .\.\.\.\CRPCRD\FiniteTwoPathInterference.lean:383:44: application type mismatch
  sub_ne_zero.mpr hune
argument
  hune
has type
  u ≠ 1 : Prop
but is expected to have type
  1 ≠ u : Prop
error: .\.\.\.\CRPCRD\FiniteTwoPathInterference.lean:418:2: unsolved goals
case left
A : ℝ
hA : 0 < A
u : ℂ
hu : u ≠ 1
⊢ (darkFringeState A).1 + (darkFringeState A).2 = 0
error: .\.\.\.\CRPCRD\FiniteTwoPathInterference.lean:420:4: type mismatch
  darkFringeState_shifted_readout_ne_zero hA u hu
has type
  twoPathReadout (twoPathPhaseShift u (darkFringeState A)) ≠ 0 : Prop
but is expected to have type
  (twoPathPhaseShift u (darkFringeState A)).1 + (twoPathPhaseShift u (darkFringeState A)).2 ≠
    twoPathReadout (0, 0) : Prop
error: Lean exited with code 1
✖ [6711/6767] Building CRPCRD.FiniteGeneratorFactorization
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteGeneratorFactorization.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteGeneratorFactorization.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteGeneratorFactorization.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteGeneratorFactorization.c --json
error: .\.\.\.\CRPCRD\FiniteGeneratorFactorization.lean:91:10: unexpected token '_'; expected ':='
error: .\.\.\.\CRPCRD\FiniteGeneratorFactorization.lean:91:6: unknown identifier 'ring'
error: .\.\.\.\CRPCRD\FiniteGeneratorFactorization.lean:91:6: invalid 'calc' step, left-hand side is
  true : Bool
but previous right-hand side is
  -(-1 * Ω) : Matrix (Fin n) (Fin n) ℝ
error: .\.\.\.\CRPCRD\FiniteGeneratorFactorization.lean:90:25: unsolved goals
n : ℕ
J K Ω : RealOperator n
hsquare : J * J = -1
hfactor : K = -J * Ω
⊢ - -1 * Ω = -(-1 * Ω)
error: .\.\.\.\CRPCRD\FiniteGeneratorFactorization.lean:83:38: unsolved goals
n : ℕ
J K Ω : RealOperator n
hsquare : J * J = -1
hfactor : K = -J * Ω
h : J * K = Ω
⊢ Ω = J * K
error: Lean exited with code 1
✖ [6732/6767] Building CRPCRD.ObservationKernel
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\ObservationKernel.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\ObservationKernel.olean -i .\.\.lake\build\lib\lean\CRPCRD\ObservationKernel.ilean -c .\.\.lake\build\ir\CRPCRD\ObservationKernel.c --json
error: .\.\.\.\CRPCRD\ObservationKernel.lean:113:8: failed to synthesize
  AddMonoidHomClass (V →ₗ[R] W) V W

Additional diagnostic information may be available using the `set_option diagnostics true` command.
error: .\.\.\.\CRPCRD\ObservationKernel.lean:113:2: unsolved goals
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
⊢ AddMonoidHomClass (V →ₗ[R] W) V W
error: .\.\.\.\CRPCRD\ObservationKernel.lean:115:6: type mismatch
  sub_ne_zero.mpr hfuture
has type
  B ((U tstar) σ₁) - B ((U tstar) σ₂) ≠ 0 : Prop
but is expected to have type
  B ((U tstar) σ₁ - (U tstar) σ₂) ≠ 0 : Prop
error: .\.\.\.\CRPCRD\ObservationKernel.lean:116:4: type mismatch, term
  hdiff
after simplification has type
  B ((U tstar) σ₁ - (U tstar) σ₂) ≠ 0 : Prop
but is expected to have type
  B ((U tstar) (σ₁ - σ₂)) ≠ 0 : Prop
error: .\.\.\.\CRPCRD\ObservationKernel.lean:137:51: application type mismatch
  LinearMap.mem_ker.mpr hzero
argument
  hzero
has type
  B (σ₁ - σ₂) = @OfNat.ofNat W 0 (@Zero.toOfNat0 W NegZeroClass.toZero) : Prop
but is expected to have type
  B (σ₁ - σ₂) = @OfNat.ofNat W 0 (@Zero.toOfNat0 W AddZeroClass.toZero) : Prop
error: .\.\.\.\CRPCRD\ObservationKernel.lean:152:8: failed to synthesize
  AddMonoidHomClass (V →ₗ[R] W) V W

Additional diagnostic information may be available using the `set_option diagnostics true` command.
error: .\.\.\.\CRPCRD\ObservationKernel.lean:150:2: unsolved goals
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
⊢ 0 = 0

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
⊢ AddMonoidHomClass (V →ₗ[R] W) V W
error: .\.\.\.\CRPCRD\ObservationKernel.lean:155:6: type mismatch
  LinearMap.mem_ker.mp h
has type
  B (σ₁ - σ₂) = @OfNat.ofNat W 0 (@Zero.toOfNat0 W AddZeroClass.toZero) : Prop
but is expected to have type
  B (σ₁ - σ₂) = @OfNat.ofNat W 0 (@Zero.toOfNat0 W NegZeroClass.toZero) : Prop
error: .\.\.\.\CRPCRD\ObservationKernel.lean:157:6: type mismatch, term
  hzero
after simplification has type
  B (σ₁ - σ₂) = 0 : Prop
but is expected to have type
  B σ₁ - B σ₂ = 0 : Prop
error: .\.\.\.\CRPCRD\ObservationKernel.lean:239:51: unsolved goals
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
✖ [6733/6767] Building CRPCRD.CrossProduct
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\CrossProduct.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\CrossProduct.olean -i .\.\.lake\build\lib\lean\CRPCRD\CrossProduct.ilean -c .\.\.lake\build\ir\CRPCRD\CrossProduct.c --json
error: .\.\.\.\CRPCRD\CrossProduct.lean:198:2: failed to prove positivity/nonnegativity/nonzeroness
error: .\.\.\.\CRPCRD\CrossProduct.lean:271:8: linarith failed to find a contradiction
case h1.h
a b : Vec3
hcross : cross3 a b = 0
ha : ¬a = 0
hnorm : normSq3 a ≠ 0
htriple : ![0, 0, 0] = smul3 (dot3 a b) a - smul3 (normSq3 a) b
i : Fin 3
hi : ![0, 0, 0] i = dot3 a b * a i - normSq3 a * b i
a✝ : normSq3 a * b i < dot3 a b * a i
⊢ False failed
error: Lean exited with code 1
✖ [6754/6767] Building CRPCRD.PairExchange
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\PairExchange.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\PairExchange.olean -i .\.\.lake\build\lib\lean\CRPCRD\PairExchange.ilean -c .\.\.lake\build\ir\CRPCRD\PairExchange.c --json
error: .\.\.\.\CRPCRD\PairExchange.lean:33:42: unsolved goals
x : RealPair
⊢ (-x.1, -x.2) = -x
error: .\.\.\.\CRPCRD\PairExchange.lean:111:2: no applicable extensionality theorem found for
  ℂ
error: Lean exited with code 1
✖ [6757/6767] Building CRPCRD.FiniteHolonomyFeedback
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteHolonomyFeedback.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteHolonomyFeedback.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteHolonomyFeedback.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteHolonomyFeedback.c --json
info: .\.\.\.\CRPCRD\FiniteHolonomyFeedback.lean:48:6: Try this: ring_nf
error: .\.\.\.\CRPCRD\FiniteHolonomyFeedback.lean:45:22: unsolved goals
case cons
V : Type u_1
Φ : DiscreteGaugeParameter V
next : V
rest : List V
ih :
  ∀ (start : V),
    discretePathIntegral (fun i j => discreteGaugeDifferential Φ i j) start rest =
      Φ (discretePathEndpoint start rest) - Φ start
start : V
⊢ Φ next - Φ start + discretePathIntegral (fun i j => Φ j - Φ i) next rest =
    -Φ start + Φ (discretePathEndpoint next rest)
error: .\.\.\.\CRPCRD\FiniteHolonomyFeedback.lean:58:11: tactic 'rfl' failed, the left-hand side
  discretePathIntegral (fun i j => A i j + B i j) start []
is not definitionally equal to the right-hand side
  discretePathIntegral A start [] + discretePathIntegral B start []
case nil
V : Type u_1
A B : DiscreteConnection V
start : V
⊢ discretePathIntegral (fun i j => A i j + B i j) start [] =
    discretePathIntegral A start [] + discretePathIntegral B start []
error: .\.\.\.\CRPCRD\FiniteHolonomyFeedback.lean:100:6: failed to rewrite using equation theorems for 'CRPCRD.Omnidirectional.finiteHolonomyFeedbackVelocity'.
error: .\.\.\.\CRPCRD\FiniteHolonomyFeedback.lean:121:2: simp made no progress
error: .\.\.\.\CRPCRD\FiniteHolonomyFeedback.lean:142:6: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
  discretePathIntegral (finiteAffineConnection ?A₀ ?velocity ?τ) ?start ?vertices -
    discretePathIntegral (finiteAffineConnection ?A₀ ?velocity 0) ?start ?vertices
V : Type u_1
A₀ damping returned : DiscreteConnection V
Φ : DiscreteGaugeParameter V
start : V
vertices : List V
τ η coupling : ℝ
hclosed : discretePathEndpoint start vertices = start
hdamping : discretePathIntegral damping start vertices = 0
⊢ discretePathIntegral (finiteAffineConnection A₀ (finiteHolonomyFeedbackVelocity η coupling damping returned Φ) τ)
        start vertices -
      discretePathIntegral A₀ start vertices =
    coupling * τ * discretePathIntegral returned start vertices
error: Lean exited with code 1
✖ [6758/6767] Building CRPCRD.FiniteSimplicialCurvature
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteSimplicialCurvature.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteSimplicialCurvature.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteSimplicialCurvature.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteSimplicialCurvature.c --json
info: .\.\.\.\CRPCRD\FiniteSimplicialCurvature.lean:41:2: Try this: ring_nf
error: .\.\.\.\CRPCRD\FiniteSimplicialCurvature.lean:38:54: unsolved goals
V : Type u_1
A : DiscreteConnection V
hA : ∀ (x y : V), A y x = -A x y
i j k l : V
⊢ A j k + A i j + (A k l - A i l) = A j k + A i j + A k l + A l i
info: .\.\.\.\CRPCRD\FiniteSimplicialCurvature.lean:53:2: Try this: ring_nf
error: .\.\.\.\CRPCRD\FiniteSimplicialCurvature.lean:50:54: unsolved goals
V : Type u_1
A : DiscreteConnection V
hA : ∀ (x y : V), A y x = -A x y
i j k l : V
⊢ -A i l + A i j + A k l + A j k = A i j + A k l + A j k + A l i
error: Lean exited with code 1
✖ [6759/6767] Building CRPCRD.GeneralTransportedRelationalComparison
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\GeneralTransportedRelationalComparison.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\GeneralTransportedRelationalComparison.olean -i .\.\.lake\build\lib\lean\CRPCRD\GeneralTransportedRelationalComparison.ilean -c .\.\.lake\build\ir\CRPCRD\GeneralTransportedRelationalComparison.c --json
error: .\.\.\.\CRPCRD\GeneralTransportedRelationalComparison.lean:100:22: unsolved goals
case cons
V : Type u_1
G : Type u_2
inst✝ : Group G
A : GroupEdgeTransport V G
second : List V
next : V
rest : List V
ih :
  ∀ (start : V),
    groupPathTransport A start (rest ++ second) =
      groupPathTransport A (discretePathEndpoint start rest) second * groupPathTransport A start rest
start : V
⊢ groupPathTransport A (discretePathEndpoint next rest) second * groupPathTransport A next rest * A start next =
    groupPathTransport A (discretePathEndpoint start (next :: rest)) second * groupPathTransport A next rest *
      A start next
error: Lean exited with code 1
✖ [6764/6767] Building CRPCRD.CoordinateExteriorDerivative
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\CoordinateExteriorDerivative.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\CoordinateExteriorDerivative.olean -i .\.\.lake\build\lib\lean\CRPCRD\CoordinateExteriorDerivative.ilean -c .\.\.lake\build\ir\CRPCRD\CoordinateExteriorDerivative.c --json
error: .\.\.\.\CRPCRD\CoordinateExteriorDerivative.lean:111:38: application type mismatch
  (ContinuousLinearMap.compL ℝ E F ℝ) q
argument
  q
has type
  E →L[ℝ] F : Type (max u_1 u_2)
but is expected to have type
  F →L[ℝ] ℝ : Type u_2
error: .\.\.\.\CRPCRD\CoordinateExteriorDerivative.lean:114:4: type mismatch
  DifferentiableAt.comp ?m.70530 ?m.70699
has type
  DifferentiableAt ?m.70507 ?m.70518 ?m.70530 → DifferentiableAt ?m.70507 (?m.70531 ∘ ?m.70518) ?m.70530 : Prop
but is expected to have type
  DifferentiableAt ℝ (fun z => C (A z)) (q x) : Prop
error: .\.\.\.\CRPCRD\CoordinateExteriorDerivative.lean:114:4: application type mismatch
  DifferentiableAt.comp ?m.70530 hC
argument
  hC
has type
  DifferentiableAt ℝ (⇑C) (A (q x)) : Prop
but is expected to have type
  DifferentiableAt ?m.70507 ?m.70531 (?m.70518 ?m.70530) : Prop
error: .\.\.\.\CRPCRD\CoordinateExteriorDerivative.lean:147:38: application type mismatch
  (ContinuousLinearMap.compL ℝ E F ℝ) L
argument
  L
has type
  E →L[ℝ] F : Type (max u_1 u_2)
but is expected to have type
  F →L[ℝ] ℝ : Type u_2
error: .\.\.\.\CRPCRD\CoordinateExteriorDerivative.lean:151:4: fun_prop bug: function expected, got `A : CoordinateRealOneForm F, type ctor app
error: .\.\.\.\CRPCRD\CoordinateExteriorDerivative.lean:155:59: unsolved goals
case h
E : Type u_1
F : Type u_2
inst✝³ : NormedAddCommGroup E
inst✝² : NormedSpace ℝ E
inst✝¹ : NormedAddCommGroup F
inst✝ : NormedSpace ℝ F
q : E → F
L : E →L[ℝ] F
b : F
hq : ∀ (y : E), q y = L y + b
A : CoordinateRealOneForm F
x u v : E
hA : DifferentiableAt ℝ A (q x)
C : (F →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ := sorry
hqEq : q = fun y => L y + b
hqdiff : DifferentiableAt ℝ q x
hqderiv : ∀ (y : E), fderiv ℝ q y = L
y : E
⊢ (A (q y)).comp L = (sorry ()) (A (q y))
error: .\.\.\.\CRPCRD\CoordinateExteriorDerivative.lean:161:4: type mismatch
  DifferentiableAt.comp ?m.79397 ?m.79566
has type
  DifferentiableAt ?m.79374 ?m.79385 ?m.79397 → DifferentiableAt ?m.79374 (?m.79398 ∘ ?m.79385) ?m.79397 : Prop
but is expected to have type
  DifferentiableAt ℝ (fun z => C (A z)) (q x) : Prop
error: .\.\.\.\CRPCRD\CoordinateExteriorDerivative.lean:161:4: application type mismatch
  DifferentiableAt.comp ?m.79397 hC
argument
  hC
has type
  DifferentiableAt ℝ (⇑C) (A (q x)) : Prop
but is expected to have type
  DifferentiableAt ?m.79374 ?m.79398 (?m.79385 ?m.79397) : Prop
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
- CRPCRD.FiniteDimensionalBranchWeightOneDimCounterexample
- CRPCRD.FiniteGeneralDimensionalStabilizer
- CRPCRD.FiniteAlternatingPairFactorizationGeneral
- CRPCRD.FiniteFactorialPhaseContrast
- CRPCRD.GeneralCocycleGluing
- CRPCRD.GeneralTwoFormPullback
- CRPCRD.GeneralSymmetricImplicitConnection
- CRPCRD.FiniteStochasticEvolution
- CRPCRD.AnisotropicMemoryEstimate
- CRPCRD.AbstractBranchWeightEquation
- CRPCRD.PhaseContrast
- CRPCRD.FiniteSpectralSectors
- CRPCRD.FiniteDimensionalOrthogonalUnit
- CRPCRD.FiniteDimensionalIsometryExtension
- CRPCRD.FiniteBlockMemory
- CRPCRD.FiniteReturnEnergyLedger
- CRPCRD.FiniteCurvatureEnergy
- CRPCRD.GaugeTransport
- CRPCRD.FiniteComplexPositiveKernel
- CRPCRD.FiniteDiagonalDensity
- CRPCRD.FiniteGramKernel
- CRPCRD.AbstractRepeatableRecords
- CRPCRD.FinitePointerCommutant
- CRPCRD.FiniteBroadcastRecords
- CRPCRD.FiniteFisherInformation
- CRPCRD.FiniteDensityReadout
- CRPCRD.FinitePureKernel
- CRPCRD.FiniteCCRObstruction
- CRPCRD.FiniteCHSHOperator
- CRPCRD.SingletUniqueness
- CRPCRD.FiniteVectorCalculus
- CRPCRD.FiniteWinding
- CRPCRD.FiniteContinuity
- CRPCRD.FiniteNodalCreation
- CRPCRD.FiniteTwoPathInterference
- CRPCRD.FiniteGeneratorFactorization
- CRPCRD.ObservationKernel
- CRPCRD.CrossProduct
- CRPCRD.PairExchange
- CRPCRD.FiniteHolonomyFeedback
- CRPCRD.FiniteSimplicialCurvature
- CRPCRD.GeneralTransportedRelationalComparison
- CRPCRD.CoordinateExteriorDerivative
error: build failed