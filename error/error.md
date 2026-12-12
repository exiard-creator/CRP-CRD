✖ [6653/6767] Building CRPCRD.FiniteObservationFiberClosure
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteObservationFiberClosure.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteObservationFiberClosure.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteObservationFiberClosure.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteObservationFiberClosure.c --json
error: .\.\.\.\CRPCRD\FiniteObservationFiberClosure.lean:48:25: application type mismatch
  Exists.intro s₂ (Eq.symm hobs)
argument
  Eq.symm hobs
has type
  B s₂ = B s₁ : Prop
but is expected to have type
  B s₂ = B s₂ : Prop
error: .\.\.\.\CRPCRD\FiniteObservationFiberClosure.lean:93:31: unsolved goals
E : Type u_1
inst✝ : NormedAddCommGroup E
x y z : E
⊢ ‖z - x‖ + ‖z - y‖ = ‖z - x‖ + ‖y - z‖
error: Lean exited with code 1
✖ [6654/6767] Building CRPCRD.GeneralCocycleGluing
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\GeneralCocycleGluing.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\GeneralCocycleGluing.olean -i .\.\.lake\build\lib\lean\CRPCRD\GeneralCocycleGluing.ilean -c .\.\.lake\build\ir\CRPCRD\GeneralCocycleGluing.c --json
error: .\.\.\.\CRPCRD\GeneralCocycleGluing.lean:147:2: type mismatch
  hcomp i r s
has type
  g i r * g r s = g i s : Prop
but is expected to have type
  generalTransitionReferencePotential g s i = generalTransitionReferencePotential g r i * g r s : Prop
error: Lean exited with code 1
✖ [6656/6767] Building CRPCRD.GeneralOneFormPullback
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\GeneralOneFormPullback.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\GeneralOneFormPullback.olean -i .\.\.lake\build\lib\lean\CRPCRD\GeneralOneFormPullback.ilean -c .\.\.lake\build\ir\CRPCRD\GeneralOneFormPullback.c --json
error: .\.\.\.\CRPCRD\GeneralOneFormPullback.lean:93:36: unsolved goals
case h
E : Type u_1
F : Type u_2
inst✝³ : NormedAddCommGroup E
inst✝² : NormedSpace ℝ E
inst✝¹ : NormedAddCommGroup F
inst✝ : NormedSpace ℝ F
q : E → F
χ : F → ℝ
x : E
hχ : DifferentiableAt ℝ χ (q x)
hq : DifferentiableAt ℝ q x
v : E
⊢ (fderiv ℝ χ (q x)) ((fderiv ℝ q x) v) = ((fderiv ℝ χ (q x)).comp (fderiv ℝ q x)) v
error: .\.\.\.\CRPCRD\GeneralOneFormPullback.lean:130:37: unsolved goals
case h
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
A : RealOneForm G
x : E
hq : DifferentiableAt ℝ q (r x)
hr : DifferentiableAt ℝ r x
v : E
⊢ (A (q (r x))) ((fderiv ℝ q (r x)) ((fderiv ℝ r x) v)) = (A ((q ∘ r) x)) (((fderiv ℝ q (r x)).comp (fderiv ℝ r x)) v)
error: Lean exited with code 1
✖ [6657/6767] Building CRPCRD.GeneralTwoFormPullback
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\GeneralTwoFormPullback.olean -i .\.\.lake\build\lib\lean\CRPCRD\GeneralTwoFormPullback.ilean -c .\.\.lake\build\ir\CRPCRD\GeneralTwoFormPullback.c --json
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:41:2: type mismatch
  fun x => ContinuousAlternatingMap.compContinuousLinearMap ω (fderiv ℝ q x)
has type
  E → E [⋀^Fin k]→L[ℝ] ℝ : Type (max u_1 0)
but is expected to have type
  RealDifferentialForm E k : Type u_1
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:50:33: application type mismatch
  (pullbackDifferentialForm q ω) x
argument
  x
has type
  E : Type u_1
but is expected to have type
  Fin k → E : Type u_1
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:65:62: application type mismatch
  (pullbackDifferentialForm r (pullbackDifferentialForm q ω)) x
argument
  x
has type
  E : Type u_1
but is expected to have type
  Fin k → E : Type u_1
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:66:41: application type mismatch
  (pullbackDifferentialForm (q ∘ r) ω) x
argument
  x
has type
  E : Type u_1
but is expected to have type
  Fin k → E : Type u_1
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:67:2: no applicable extensionality theorem found for
  ℝ
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:79:39: application type mismatch
  (pullbackDifferentialForm q (ω + η)) x
argument
  x
has type
  E : Type u_1
but is expected to have type
  Fin k → E : Type u_1
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:80:35: application type mismatch
  (pullbackDifferentialForm q ω) x
argument
  x
has type
  E : Type u_1
but is expected to have type
  Fin k → E : Type u_1
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:80:68: application type mismatch
  (pullbackDifferentialForm q η) x
argument
  x
has type
  E : Type u_1
but is expected to have type
  Fin k → E : Type u_1
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:81:2: no applicable extensionality theorem found for
  ℝ
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:94:39: application type mismatch
  (pullbackDifferentialForm q (r • ω)) x
argument
  x
has type
  E : Type u_1
but is expected to have type
  Fin k → E : Type u_1
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:95:39: application type mismatch
  (pullbackDifferentialForm q ω) x
argument
  x
has type
  E : Type u_1
but is expected to have type
  Fin k → E : Type u_1
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:96:2: no applicable extensionality theorem found for
  ℝ
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:106:62: application type mismatch
  (pullbackDifferentialForm q 0) x
argument
  x
has type
  E : Type u_1
but is expected to have type
  Fin k → E : Type u_1
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:107:2: no applicable extensionality theorem found for
  ℝ
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:123:33: application type mismatch
  (pullbackDifferentialForm q ω) x
argument
  x
has type
  E : Type u_1
but is expected to have type
  Fin k → E : Type u_1
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:124:6: type mismatch
  ContinuousAlternatingMap.compContinuousLinearMap ω L
has type
  E [⋀^Fin k]→L[ℝ] ℝ : Type (max u_1 0)
but is expected to have type
  ℝ : Type
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:140:48: application type mismatch
  (pullbackDifferentialForm (fun y => y) ω) x
argument
  x
has type
  E : Type u_1
but is expected to have type
  Fin k → E : Type u_1
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:140:54: application type mismatch
  ω x
argument
  x
has type
  E : Type u_1
but is expected to have type
  Fin k → E : Type u_1
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:141:2: no applicable extensionality theorem found for
  ℝ
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:157:2: tactic 'apply' failed, failed to unify
  ?f = ?g
with
  pullbackDifferentialForm r (pullbackDifferentialForm q ω) = pullbackDifferentialForm (q ∘ r) ω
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
hq : Differentiable ℝ q
hr : Differentiable ℝ r
⊢ pullbackDifferentialForm r (pullbackDifferentialForm q ω) = pullbackDifferentialForm (q ∘ r) ω
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:171:6: type mismatch
  fun x => ContinuousAlternatingMap.compContinuousLinearMap ω L
has type
  ?m.62460 → E [⋀^Fin k]→L[ℝ] ℝ : Sort (max (max ?u.62459 1) (u_1 + 1))
but is expected to have type
  RealDifferentialForm E k : Type u_1
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:187:43: application type mismatch
  pullbackDifferentialForm_add q ω η x
argument
  x
has type
  Fin k → E : Type u_1
but is expected to have type
  E : Type u_1
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:199:44: application type mismatch
  pullbackDifferentialForm_smul q r ω x
argument
  x
has type
  Fin k → E : Type u_1
but is expected to have type
  E : Type u_1
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:208:6: type mismatch
  fun x => 0
has type
  (x : ?m.100100) → ?m.100116 x : Sort (max ?u.100099 (?u.100104 + 1))
but is expected to have type
  RealDifferentialForm E k : Type u_1
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:225:2: type mismatch
  fun x => ContinuousAlternatingMap.compContinuousLinearMap Fcurv (fderiv ℝ q x)
has type
  E → E [⋀^Fin 2]→L[ℝ] ℝ : Type (max u_1 0)
but is expected to have type
  RealTwoForm E : Type u_1
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:234:28: application type mismatch
  (pullbackTwoForm q Fcurv) x
argument
  x
has type
  E : Type u_1
but is expected to have type
  Fin 2 → E : Type u_1
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:249:44: application type mismatch
  (pullbackTwoForm r (pullbackTwoForm q Ω)) x
argument
  x
has type
  E : Type u_1
but is expected to have type
  Fin 2 → E : Type u_1
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:250:32: application type mismatch
  (pullbackTwoForm (q ∘ r) Ω) x
argument
  x
has type
  E : Type u_1
but is expected to have type
  Fin 2 → E : Type u_1
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:251:2: no applicable extensionality theorem found for
  ℝ
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:262:30: application type mismatch
  (pullbackTwoForm q (Ω + Ψ)) x
argument
  x
has type
  E : Type u_1
but is expected to have type
  Fin 2 → E : Type u_1
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:263:26: application type mismatch
  (pullbackTwoForm q Ω) x
argument
  x
has type
  E : Type u_1
but is expected to have type
  Fin 2 → E : Type u_1
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:263:50: application type mismatch
  (pullbackTwoForm q Ψ) x
argument
  x
has type
  E : Type u_1
but is expected to have type
  Fin 2 → E : Type u_1
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:264:2: no applicable extensionality theorem found for
  ℝ
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:277:24: application type mismatch
  (pullbackTwoForm q Ω) x
argument
  x
has type
  E : Type u_1
but is expected to have type
  Fin 2 → E : Type u_1
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:277:28: type mismatch
  ContinuousAlternatingMap.compContinuousLinearMap Ω L
has type
  E [⋀^Fin 2]→L[ℝ] ℝ : Type (max u_1 0)
but is expected to have type
  ℝ : Type
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:286:30: application type mismatch
  (pullbackTwoForm q (r • Ω)) x
argument
  x
has type
  E : Type u_1
but is expected to have type
  Fin 2 → E : Type u_1
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:287:30: application type mismatch
  (pullbackTwoForm q Ω) x
argument
  x
has type
  E : Type u_1
but is expected to have type
  Fin 2 → E : Type u_1
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:296:42: application type mismatch
  (pullbackTwoForm q 0) x
argument
  x
has type
  E : Type u_1
but is expected to have type
  Fin 2 → E : Type u_1
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:311:2: tactic 'apply' failed, failed to unify
  ?f = ?g
with
  pullbackTwoForm r (pullbackTwoForm q Ω) = pullbackTwoForm (q ∘ r) Ω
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
hq : Differentiable ℝ q
hr : Differentiable ℝ r
⊢ pullbackTwoForm r (pullbackTwoForm q Ω) = pullbackTwoForm (q ∘ r) Ω
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:323:34: application type mismatch
  pullbackTwoForm_add q Ω Ψ x
argument
  x
has type
  Fin 2 → E : Type u_1
but is expected to have type
  E : Type u_1
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:335:35: application type mismatch
  pullbackTwoForm_smul q r Ω x
argument
  x
has type
  Fin 2 → E : Type u_1
but is expected to have type
  E : Type u_1
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:343:44: type mismatch
  fun x => 0
has type
  (x : ?m.194662) → ?m.194678 x : Sort (max ?u.194661 (?u.194666 + 1))
but is expected to have type
  RealTwoForm E : Type u_1
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:352:2: tactic 'apply' failed, failed to unify
  ?f = ?g
with
  pullbackTwoForm (fun y => y) Ω = Ω
E : Type u_1
inst✝¹ : NormedAddCommGroup E
inst✝ : NormedSpace ℝ E
Ω : RealTwoForm E
⊢ pullbackTwoForm (fun y => y) Ω = Ω
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:364:26: type mismatch
  fun x => ContinuousAlternatingMap.compContinuousLinearMap Ω L
has type
  ?m.210600 → E [⋀^Fin 2]→L[ℝ] ℝ : Sort (max (max ?u.210599 1) (u_1 + 1))
but is expected to have type
  RealTwoForm E : Type u_1
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:377:33: application type mismatch
  (pullbackDifferentialForm q ω) x
argument
  x
has type
  E : Type u_1
but is expected to have type
  Fin k → E : Type u_1
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:380:2: no applicable extensionality theorem found for
  ℝ
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:389:2: tactic 'apply' failed, failed to unify
  ?f = ?g
with
  pullbackDifferentialForm (fun y => y) ω = ω
E : Type u_1
inst✝¹ : NormedAddCommGroup E
inst✝ : NormedSpace ℝ E
k : ℕ
ω : RealDifferentialForm E k
⊢ pullbackDifferentialForm (fun y => y) ω = ω
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:400:35: type mismatch
  fun x => 0
has type
  (x : ?m.227182) → ?m.227198 x : Sort (max ?u.227181 (?u.227186 + 1))
but is expected to have type
  RealDifferentialForm E k : Type u_1
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:409:39: application type mismatch
  (pullbackTwoForm (fun y => y) Ω) x
argument
  x
has type
  E : Type u_1
but is expected to have type
  Fin 2 → E : Type u_1
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:409:45: application type mismatch
  Ω x
argument
  x
has type
  E : Type u_1
but is expected to have type
  Fin 2 → E : Type u_1
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:419:24: application type mismatch
  (pullbackTwoForm q Ω) x
argument
  x
has type
  E : Type u_1
but is expected to have type
  Fin 2 → E : Type u_1
error: .\.\.\.\CRPCRD\GeneralTwoFormPullback.lean:429:26: type mismatch
  fun x => 0
has type
  (x : ?m.246225) → ?m.246241 x : Sort (max ?u.246224 (?u.246229 + 1))
but is expected to have type
  RealTwoForm E : Type u_1
error: Lean exited with code 1
✖ [6658/6767] Building CRPCRD.FinitePairwiseCocycleCounterexample
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FinitePairwiseCocycleCounterexample.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FinitePairwiseCocycleCounterexample.olean -i .\.\.lake\build\lib\lean\CRPCRD\FinitePairwiseCocycleCounterexample.ilean -c .\.\.lake\build\ir\CRPCRD\FinitePairwiseCocycleCounterexample.c --json
error: .\.\.\.\CRPCRD\FinitePairwiseCocycleCounterexample.lean:36:4: type mismatch, term
  h012
after simplification has type
  (1 : Equiv.Perm (Fin 3)) = Equiv.swap 0 1 : Prop
but is expected to have type
  (1 : Equiv.Perm ℕ) = Equiv.swap 0 1 : Prop
error: .\.\.\.\CRPCRD\FinitePairwiseCocycleCounterexample.lean:38:12: failed to synthesize
  Decidable (Equiv.swap 0 1 ≠ 1)

Additional diagnostic information may be available using the `set_option diagnostics true` command.
warning: .\.\.\.\CRPCRD\FinitePairwiseCocycleCounterexample.lean:61:2: try 'simp' instead of 'simpa'
note: this linter can be disabled with `set_option linter.unnecessarySimpa false`
warning: .\.\.\.\CRPCRD\FinitePairwiseCocycleCounterexample.lean:62:8: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FinitePairwiseCocycleCounterexample.lean:62:8: 'decide' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
error: Lean exited with code 1
✖ [6659/6767] Building CRPCRD.TypedLocalToGlobalClosure
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\TypedLocalToGlobalClosure.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\TypedLocalToGlobalClosure.olean -i .\.\.lake\build\lib\lean\CRPCRD\TypedLocalToGlobalClosure.ilean -c .\.\.lake\build\ir\CRPCRD\TypedLocalToGlobalClosure.c --json
error: .\.\.\.\CRPCRD\TypedLocalToGlobalClosure.lean:38:47: typeclass instance problem is stuck, it is often due to metavariables
  HSMul ?m.1396 K K
error: .\.\.\.\CRPCRD\TypedLocalToGlobalClosure.lean:51:14: function expected at
  TypedClosedCRD
term has type
  ?m.4674
error: .\.\.\.\CRPCRD\TypedLocalToGlobalClosure.lean:56:26: function expected at
  TypedClosedCRD
term has type
  ?m.6281
error: .\.\.\.\CRPCRD\TypedLocalToGlobalClosure.lean:62:28: function expected at
  TypedClosedCRD
term has type
  ?m.7958
error: .\.\.\.\CRPCRD\TypedLocalToGlobalClosure.lean:65:2: simp made no progress
warning: .\.\.\.\CRPCRD\TypedLocalToGlobalClosure.lean:65:2: declaration uses 'sorry'
error: .\.\.\.\CRPCRD\TypedLocalToGlobalClosure.lean:74:4: function expected at
  TypedClosedCRD
term has type
  ?m.15160
error: Lean exited with code 1
✖ [6660/6767] Building CRPCRD.GeneralSymmetricImplicitConnection
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\GeneralSymmetricImplicitConnection.olean -i .\.\.lake\build\lib\lean\CRPCRD\GeneralSymmetricImplicitConnection.ilean -c .\.\.lake\build\ir\CRPCRD\GeneralSymmetricImplicitConnection.c --json
error: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:53:4: type mismatch
  inner_self_nonneg
has type
  0 ≤ RCLike.re (inner ?m.10071 ?m.10071) : Prop
but is expected to have type
  0 ≤ inner (K y) (K y) : Prop
error: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:92:29: application type mismatch
  mul_nonneg (sq_nonneg τ) inner_self_nonneg
argument
  inner_self_nonneg
has type
  0 ≤ RCLike.re (inner ?m.20702 ?m.20702) : Prop
but is expected to have type
  0 ≤ inner (K y) (K y) : Prop
error: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:110:2: linarith failed to find a contradiction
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
error: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:128:41: unsolved goals
E : Type u_1
inst✝¹ : NormedAddCommGroup E
inst✝ : InnerProductSpace ℝ E
K : E →ₗ[ℝ] E
hpos : ∀ (z : E), 0 ≤ inner (K z) z
τ : ℝ
hτ : 0 ≤ τ
x y₁ y₂ : E
h₁ : x = y₁ + τ • K y₁
h₂ : x = y₂ + τ • K y₂
hx : y₁ + τ • K y₁ = y₂ + τ • K y₂
⊢ y₁ + τ • K y₁ - (y₂ + τ • K y₂) = y₁ - (y₂ - τ • (K y₁ - K y₂))
error: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:134:6: type mismatch
  inner_self_nonneg
has type
  0 ≤ RCLike.re (inner ?m.41228 ?m.41228) : Prop
but is expected to have type
  0 ≤ inner (y₁ - y₂) (y₁ - y₂) : Prop
error: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:191:39: unsolved goals
E : Type u_1
inst✝¹ : NormedAddCommGroup E
inst✝ : InnerProductSpace ℝ E
K : E →ₗ[ℝ] E
hpos : ∀ (z : E), 0 ≤ inner (K z) z
τ : ℝ
hτ : 0 ≤ τ
x₁ x₂ y₁ y₂ : E
h₁ : x₁ = y₁ + τ • K y₁
h₂ : x₂ = y₂ + τ • K y₂
⊢ y₁ + τ • K y₁ - (y₂ + τ • K y₂) = y₁ - (y₂ - τ • (K y₁ - K y₂))
error: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:216:4: linarith failed to find a contradiction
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
error: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:251:12: application type mismatch
  symmetricImplicitConnection_resolvent_coercive_bound K hK
argument
  hK
has type
  ∀ (u v : E), inner (K u) v = inner u (K v) : Prop
but is expected to have type
  ℝ : Type
error: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:323:2: type mismatch
  symmetricImplicitConnection_resolvent_unique K hpos τ hτ x y z hy hz
has type
  y = z : Prop
but is expected to have type
  z = y : Prop
error: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:374:2: type mismatch, term
  Eq.symm h
after simplification has type
  True : Prop
but is expected to have type
  x =
    (symmetricImplicitConnectionResolventEquiv K hpos τ hτ).symm x +
      τ • K ((symmetricImplicitConnectionResolventEquiv K hpos τ hτ).symm x) : Prop
error: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:435:41: unsolved goals
E : Type u_1
inst✝² : NormedAddCommGroup E
inst✝¹ : InnerProductSpace ℝ E
inst✝ : FiniteDimensional ℝ E
K : E →ₗ[ℝ] E
κ₀ τ : ℝ
hκ : 0 < κ₀
hτ : 0 ≤ τ
hcoercive : ∀ (z : E), κ₀ * ‖z‖ ^ 2 ≤ inner (K z) z
x₁ x₂ : E
hpos : ∀ (z : E), 0 ≤ inner (K z) z :=
  fun z =>
    let_fun h := hcoercive z;
    let_fun hn := sq_nonneg ‖z‖;
    le_of_not_gt fun a =>
      Linarith.lt_irrefl
        (Eq.mp
          (congrArg (fun _a => _a < 0)
            (Mathlib.Tactic.Ring.of_eq
              (Mathlib.Tactic.Ring.add_congr
                (Mathlib.Tactic.Ring.add_congr
                  (Mathlib.Tactic.Ring.sub_congr
                    (Mathlib.Tactic.Ring.mul_congr (Mathlib.Tactic.Ring.atom_pf κ₀)
                      (Mathlib.Tactic.Ring.pow_congr (Mathlib.Tactic.Ring.atom_pf ‖z‖)
                        (Mathlib.Tactic.Ring.cast_pos (Mathlib.Meta.NormNum.isNat_ofNat ℕ (Eq.refl 2)))
                        (Mathlib.Tactic.Ring.pow_add
                          (Mathlib.Tactic.Ring.single_pow
                            (Mathlib.Tactic.Ring.mul_pow (Mathlib.Tactic.Ring.one_mul (Nat.rawCast 2))
                              (Mathlib.Tactic.Ring.one_pow (Nat.rawCast 2))))
                          (Mathlib.Tactic.Ring.pow_zero (‖z‖ ^ Nat.rawCast 1 * Nat.rawCast 1 + 0))
                          (Mathlib.Tactic.Ring.add_mul
                            (Mathlib.Tactic.Ring.mul_add
                              (Mathlib.Tactic.Ring.mul_pf_left ‖z‖ (Nat.rawCast 2)
                                (Mathlib.Tactic.Ring.one_mul (Nat.rawCast 1)))
                              (Mathlib.Tactic.Ring.mul_zero (‖z‖ ^ Nat.rawCast 2 * Nat.rawCast 1))
                              (Mathlib.Tactic.Ring.add_pf_add_zero (‖z‖ ^ Nat.rawCast 2 * Nat.rawCast 1 + 0)))
                            (Mathlib.Tactic.Ring.zero_mul (Nat.rawCast 1 + 0))
                            (Mathlib.Tactic.Ring.add_pf_add_zero (‖z‖ ^ Nat.rawCast 2 * Nat.rawCast 1 + 0)))))
                      (Mathlib.Tactic.Ring.add_mul
                        (Mathlib.Tactic.Ring.mul_add
                          (Mathlib.Tactic.Ring.mul_pf_left κ₀ (Nat.rawCast 1)
                            (Mathlib.Tactic.Ring.mul_pf_right ‖z‖ (Nat.rawCast 2)
                              (Mathlib.Tactic.Ring.one_mul (Nat.rawCast 1))))
                          (Mathlib.Tactic.Ring.mul_zero (κ₀ ^ Nat.rawCast 1 * Nat.rawCast 1))
                          (Mathlib.Tactic.Ring.add_pf_add_zero
                            (κ₀ ^ Nat.rawCast 1 * (‖z‖ ^ Nat.rawCast 2 * Nat.rawCast 1) + 0)))
                        (Mathlib.Tactic.Ring.zero_mul (‖z‖ ^ Nat.rawCast 2 * Nat.rawCast 1 + 0))
                        (Mathlib.Tactic.Ring.add_pf_add_zero
                          (κ₀ ^ Nat.rawCast 1 * (‖z‖ ^ Nat.rawCast 2 * Nat.rawCast 1) + 0))))
                    (Mathlib.Tactic.Ring.atom_pf (inner (K z) z))
                    (Mathlib.Tactic.Ring.sub_pf
                      (Mathlib.Tactic.Ring.neg_add
                        (Mathlib.Tactic.Ring.neg_mul (inner (K z) z) (Nat.rawCast 1)
                          (Mathlib.Tactic.Ring.neg_one_mul
                            (Mathlib.Meta.NormNum.IsInt.to_raw_eq
                              (Mathlib.Meta.NormNum.isInt_mul (Eq.refl HMul.hMul)
                                (Mathlib.Meta.NormNum.IsInt.of_raw ℝ (Int.negOfNat 1))
                                (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                                (Eq.refl (Int.negOfNat 1))))))
                        Mathlib.Tactic.Ring.neg_zero)
                      (Mathlib.Tactic.Ring.add_pf_add_lt (κ₀ ^ Nat.rawCast 1 * (‖z‖ ^ Nat.rawCast 2 * Nat.rawCast 1))
                        (Mathlib.Tactic.Ring.add_pf_zero_add
                          (inner (K z) z ^ Nat.rawCast 1 * (Int.negOfNat 1).rawCast + 0)))))
                  (Mathlib.Tactic.Ring.sub_congr (Mathlib.Tactic.Ring.atom_pf (inner (K z) z))
                    (Mathlib.Tactic.Ring.cast_zero (Mathlib.Meta.NormNum.isNat_ofNat ℝ Nat.cast_zero))
                    (Mathlib.Tactic.Ring.sub_pf Mathlib.Tactic.Ring.neg_zero
                      (Mathlib.Tactic.Ring.add_pf_add_zero (inner (K z) z ^ Nat.rawCast 1 * Nat.rawCast 1 + 0))))
                  (Mathlib.Tactic.Ring.add_pf_add_lt (κ₀ ^ Nat.rawCast 1 * (‖z‖ ^ Nat.rawCast 2 * Nat.rawCast 1))
                    (Mathlib.Tactic.Ring.add_pf_add_overlap_zero
                      (Mathlib.Tactic.Ring.add_overlap_pf_zero (inner (K z) z) (Nat.rawCast 1)
                        (Mathlib.Meta.NormNum.IsInt.to_isNat
                          (Mathlib.Meta.NormNum.isInt_add (Eq.refl HAdd.hAdd)
                            (Mathlib.Meta.NormNum.IsInt.of_raw ℝ (Int.negOfNat 1))
                            (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                            (Eq.refl (Int.ofNat 0)))))
                      (Mathlib.Tactic.Ring.add_pf_zero_add 0))))
                (Mathlib.Tactic.Ring.sub_congr
                  (Mathlib.Tactic.Ring.cast_zero (Mathlib.Meta.NormNum.isNat_ofNat ℝ Nat.cast_zero))
                  (Mathlib.Tactic.Ring.mul_congr
                    (Mathlib.Tactic.Ring.sub_congr
                      (Mathlib.Tactic.Ring.cast_zero (Mathlib.Meta.NormNum.isNat_ofNat ℝ Nat.cast_zero))
                      (Mathlib.Tactic.Ring.pow_congr (Mathlib.Tactic.Ring.atom_pf ‖z‖)
                        (Mathlib.Tactic.Ring.cast_pos (Mathlib.Meta.NormNum.isNat_ofNat ℕ (Eq.refl 2)))
                        (Mathlib.Tactic.Ring.pow_add
                          (Mathlib.Tactic.Ring.single_pow
                            (Mathlib.Tactic.Ring.mul_pow (Mathlib.Tactic.Ring.one_mul (Nat.rawCast 2))
                              (Mathlib.Tactic.Ring.one_pow (Nat.rawCast 2))))
                          (Mathlib.Tactic.Ring.pow_zero (‖z‖ ^ Nat.rawCast 1 * Nat.rawCast 1 + 0))
                          (Mathlib.Tactic.Ring.add_mul
                            (Mathlib.Tactic.Ring.mul_add
                              (Mathlib.Tactic.Ring.mul_pf_left ‖z‖ (Nat.rawCast 2)
                                (Mathlib.Tactic.Ring.one_mul (Nat.rawCast 1)))
                              (Mathlib.Tactic.Ring.mul_zero (‖z‖ ^ Nat.rawCast 2 * Nat.rawCast 1))
                              (Mathlib.Tactic.Ring.add_pf_add_zero (‖z‖ ^ Nat.rawCast 2 * Nat.rawCast 1 + 0)))
                            (Mathlib.Tactic.Ring.zero_mul (Nat.rawCast 1 + 0))
                            (Mathlib.Tactic.Ring.add_pf_add_zero (‖z‖ ^ Nat.rawCast 2 * Nat.rawCast 1 + 0)))))
                      (Mathlib.Tactic.Ring.sub_pf
                        (Mathlib.Tactic.Ring.neg_add
                          (Mathlib.Tactic.Ring.neg_mul ‖z‖ (Nat.rawCast 2)
                            (Mathlib.Tactic.Ring.neg_one_mul
                              (Mathlib.Meta.NormNum.IsInt.to_raw_eq
                                (Mathlib.Meta.NormNum.isInt_mul (Eq.refl HMul.hMul)
                                  (Mathlib.Meta.NormNum.IsInt.of_raw ℝ (Int.negOfNat 1))
                                  (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                                  (Eq.refl (Int.negOfNat 1))))))
                          Mathlib.Tactic.Ring.neg_zero)
                        (Mathlib.Tactic.Ring.add_pf_zero_add (‖z‖ ^ Nat.rawCast 2 * (Int.negOfNat 1).rawCast + 0))))
                    (Mathlib.Tactic.Ring.sub_congr
                      (Mathlib.Tactic.Ring.cast_zero (Mathlib.Meta.NormNum.isNat_ofNat ℝ Nat.cast_zero))
                      (Mathlib.Tactic.Ring.atom_pf κ₀)
                      (Mathlib.Tactic.Ring.sub_pf
                        (Mathlib.Tactic.Ring.neg_add
                          (Mathlib.Tactic.Ring.neg_mul κ₀ (Nat.rawCast 1)
                            (Mathlib.Tactic.Ring.neg_one_mul
                              (Mathlib.Meta.NormNum.IsInt.to_raw_eq
                                (Mathlib.Meta.NormNum.isInt_mul (Eq.refl HMul.hMul)
                                  (Mathlib.Meta.NormNum.IsInt.of_raw ℝ (Int.negOfNat 1))
                                  (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                                  (Eq.refl (Int.negOfNat 1))))))
                          Mathlib.Tactic.Ring.neg_zero)
                        (Mathlib.Tactic.Ring.add_pf_zero_add (κ₀ ^ Nat.rawCast 1 * (Int.negOfNat 1).rawCast + 0))))
                    (Mathlib.Tactic.Ring.add_mul
                      (Mathlib.Tactic.Ring.mul_add
                        (Mathlib.Tactic.Ring.mul_pf_right κ₀ (Nat.rawCast 1)
                          (Mathlib.Tactic.Ring.mul_pf_left ‖z‖ (Nat.rawCast 2)
                            (Mathlib.Meta.NormNum.IsNat.to_raw_eq
                              (Mathlib.Meta.NormNum.IsInt.to_isNat
                                (Mathlib.Meta.NormNum.isInt_mul (Eq.refl HMul.hMul)
                                  (Mathlib.Meta.NormNum.IsInt.of_raw ℝ (Int.negOfNat 1))
                                  (Mathlib.Meta.NormNum.IsInt.of_raw ℝ (Int.negOfNat 1)) (Eq.refl (Int.ofNat 1)))))))
                        (Mathlib.Tactic.Ring.mul_zero (‖z‖ ^ Nat.rawCast 2 * (Int.negOfNat 1).rawCast))
                        (Mathlib.Tactic.Ring.add_pf_add_zero
                          (κ₀ ^ Nat.rawCast 1 * (‖z‖ ^ Nat.rawCast 2 * Nat.rawCast 1) + 0)))
                      (Mathlib.Tactic.Ring.zero_mul (κ₀ ^ Nat.rawCast 1 * (Int.negOfNat 1).rawCast + 0))
                      (Mathlib.Tactic.Ring.add_pf_add_zero
                        (κ₀ ^ Nat.rawCast 1 * (‖z‖ ^ Nat.rawCast 2 * Nat.rawCast 1) + 0))))
                  (Mathlib.Tactic.Ring.sub_pf
                    (Mathlib.Tactic.Ring.neg_add
                      (Mathlib.Tactic.Ring.neg_mul κ₀ (Nat.rawCast 1)
                        (Mathlib.Tactic.Ring.neg_mul ‖z‖ (Nat.rawCast 2)
                          (Mathlib.Tactic.Ring.neg_one_mul
                            (Mathlib.Meta.NormNum.IsInt.to_raw_eq
                              (Mathlib.Meta.NormNum.isInt_mul (Eq.refl HMul.hMul)
                                (Mathlib.Meta.NormNum.IsInt.of_raw ℝ (Int.negOfNat 1))
                                (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                                (Eq.refl (Int.negOfNat 1)))))))
                      Mathlib.Tactic.Ring.neg_zero)
                    (Mathlib.Tactic.Ring.add_pf_zero_add
                      (κ₀ ^ Nat.rawCast 1 * (‖z‖ ^ Nat.rawCast 2 * (Int.negOfNat 1).rawCast) + 0))))
                (Mathlib.Tactic.Ring.add_pf_add_overlap_zero
                  (Mathlib.Tactic.Ring.add_overlap_pf_zero κ₀ (Nat.rawCast 1)
                    (Mathlib.Tactic.Ring.add_overlap_pf_zero ‖z‖ (Nat.rawCast 2)
                      (Mathlib.Meta.NormNum.IsInt.to_isNat
                        (Mathlib.Meta.NormNum.isInt_add (Eq.refl HAdd.hAdd)
                          (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                          (Mathlib.Meta.NormNum.IsInt.of_raw ℝ (Int.negOfNat 1)) (Eq.refl (Int.ofNat 0))))))
                  (Mathlib.Tactic.Ring.add_pf_zero_add 0)))
              (Mathlib.Tactic.Ring.cast_zero (Mathlib.Meta.NormNum.isNat_ofNat ℝ Nat.cast_zero))))
          (Linarith.add_lt_of_neg_of_le
            (Linarith.add_lt_of_le_of_neg (Linarith.sub_nonpos_of_le h) (Linarith.sub_neg_of_lt a))
            (Linarith.sub_nonpos_of_le
              (mul_nonneg_of_nonpos_of_nonpos (Linarith.sub_nonpos_of_le (sq_nonneg ‖z‖))
                (le_of_lt (Linarith.sub_neg_of_lt hκ))))))
y₁ : E := (symmetricImplicitConnectionResolventEquiv K hpos τ hτ).symm x₁
y₂ : E := (symmetricImplicitConnectionResolventEquiv K hpos τ hτ).symm x₂
h₁ : x₁ = y₁ + τ • K y₁
h₂ : x₂ = y₂ + τ • K y₂
⊢ y₁ + τ • K y₁ - (y₂ + τ • K y₂) = y₁ - (y₂ - τ • (K y₁ - K y₂))
error: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:460:6: application type mismatch
  symmetricImplicitConnection_resolvent_iterated_bound K κ₀
argument
  κ₀
has type
  ℝ : Type
but is expected to have type
  ∀ (u v : E), inner (K u) v = inner u (K v) : Prop
error: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:460:39: application type mismatch
  u n
argument
  n
has type
  E : Type u_1
but is expected to have type
  ℕ : Type
error: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:531:10: unexpected token '₊'; expected ')'
error: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:605:14: unknown identifier 'symmetricImplicitConnection_forced_coercive_one_step'
error: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:711:14: unknown identifier 'symmetricImplicitConnection_forced_coercive_one_step'
error: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:807:9: unsolved goals
case zero
E : Type u_1
inst✝² : NormedAddCommGroup E
inst✝¹ : InnerProductSpace ℝ E
inst✝ : FiniteDimensional ℝ E
K : E →ₗ[ℝ] E
κ₀ τ C : ℝ
hκ : 0 < κ₀
hτ : 0 ≤ τ
hcoercive : ∀ (z : E), κ₀ * ‖z‖ ^ 2 ≤ inner (K z) z
f u : ℕ → E
hforce : ∀ (n : ℕ), ‖f n‖ ≤ C
hstep : ∀ (n : ℕ), u (n + 1) = (symmetricImplicitConnectionResolventEquiv K ⋯ τ hτ).symm (u n + τ • f (n + 1))
ρ : ℝ := 1 / (1 + τ * κ₀)
hden : 0 < 1 + τ * κ₀
hρnonneg : 0 ≤ ρ
hρle : ρ ≤ 1
hbalance : ρ * (C / κ₀ + τ * C) = C / κ₀
⊢ 0 ≤ C / κ₀
error: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:811:8: unknown identifier 'symmetricImplicitConnection_forced_coercive_one_step'
warning: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:856:17: unused variable `hn`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:863:17: unused variable `hn`
note: this linter can be disabled with `set_option linter.unusedVariables false`
error: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:987:53: unsolved goals
E : Type u_1
inst✝² : NormedAddCommGroup E
inst✝¹ : InnerProductSpace ℝ E
inst✝ : FiniteDimensional ℝ E
K : E →ₗ[ℝ] E
κ₀ τ : ℝ
hκ : 0 < κ₀
hτ : 0 ≤ τ
hcoercive : ∀ (z : E), κ₀ * ‖z‖ ^ 2 ≤ inner (K z) z
f g u v : ℕ → E
hstepU : ∀ (n : ℕ), u (n + 1) = (symmetricImplicitConnectionResolventEquiv K ⋯ τ hτ).symm (u n + τ • f (n + 1))
hstepV : ∀ (n : ℕ), v (n + 1) = (symmetricImplicitConnectionResolventEquiv K ⋯ τ hτ).symm (v n + τ • g (n + 1))
hpos : ∀ (z : E), 0 ≤ inner (K z) z :=
  fun z =>
    let_fun h := hcoercive z;
    let_fun hn := sq_nonneg ‖z‖;
    le_of_not_gt fun a =>
      Linarith.lt_irrefl
        (Eq.mp
          (congrArg (fun _a => _a < 0)
            (Mathlib.Tactic.Ring.of_eq
              (Mathlib.Tactic.Ring.add_congr
                (Mathlib.Tactic.Ring.add_congr
                  (Mathlib.Tactic.Ring.sub_congr
                    (Mathlib.Tactic.Ring.mul_congr (Mathlib.Tactic.Ring.atom_pf κ₀)
                      (Mathlib.Tactic.Ring.pow_congr (Mathlib.Tactic.Ring.atom_pf ‖z‖)
                        (Mathlib.Tactic.Ring.cast_pos (Mathlib.Meta.NormNum.isNat_ofNat ℕ (Eq.refl 2)))
                        (Mathlib.Tactic.Ring.pow_add
                          (Mathlib.Tactic.Ring.single_pow
                            (Mathlib.Tactic.Ring.mul_pow (Mathlib.Tactic.Ring.one_mul (Nat.rawCast 2))
                              (Mathlib.Tactic.Ring.one_pow (Nat.rawCast 2))))
                          (Mathlib.Tactic.Ring.pow_zero (‖z‖ ^ Nat.rawCast 1 * Nat.rawCast 1 + 0))
                          (Mathlib.Tactic.Ring.add_mul
                            (Mathlib.Tactic.Ring.mul_add
                              (Mathlib.Tactic.Ring.mul_pf_left ‖z‖ (Nat.rawCast 2)
                                (Mathlib.Tactic.Ring.one_mul (Nat.rawCast 1)))
                              (Mathlib.Tactic.Ring.mul_zero (‖z‖ ^ Nat.rawCast 2 * Nat.rawCast 1))
                              (Mathlib.Tactic.Ring.add_pf_add_zero (‖z‖ ^ Nat.rawCast 2 * Nat.rawCast 1 + 0)))
                            (Mathlib.Tactic.Ring.zero_mul (Nat.rawCast 1 + 0))
                            (Mathlib.Tactic.Ring.add_pf_add_zero (‖z‖ ^ Nat.rawCast 2 * Nat.rawCast 1 + 0)))))
                      (Mathlib.Tactic.Ring.add_mul
                        (Mathlib.Tactic.Ring.mul_add
                          (Mathlib.Tactic.Ring.mul_pf_left κ₀ (Nat.rawCast 1)
                            (Mathlib.Tactic.Ring.mul_pf_right ‖z‖ (Nat.rawCast 2)
                              (Mathlib.Tactic.Ring.one_mul (Nat.rawCast 1))))
                          (Mathlib.Tactic.Ring.mul_zero (κ₀ ^ Nat.rawCast 1 * Nat.rawCast 1))
                          (Mathlib.Tactic.Ring.add_pf_add_zero
                            (κ₀ ^ Nat.rawCast 1 * (‖z‖ ^ Nat.rawCast 2 * Nat.rawCast 1) + 0)))
                        (Mathlib.Tactic.Ring.zero_mul (‖z‖ ^ Nat.rawCast 2 * Nat.rawCast 1 + 0))
                        (Mathlib.Tactic.Ring.add_pf_add_zero
                          (κ₀ ^ Nat.rawCast 1 * (‖z‖ ^ Nat.rawCast 2 * Nat.rawCast 1) + 0))))
                    (Mathlib.Tactic.Ring.atom_pf (inner (K z) z))
                    (Mathlib.Tactic.Ring.sub_pf
                      (Mathlib.Tactic.Ring.neg_add
                        (Mathlib.Tactic.Ring.neg_mul (inner (K z) z) (Nat.rawCast 1)
                          (Mathlib.Tactic.Ring.neg_one_mul
                            (Mathlib.Meta.NormNum.IsInt.to_raw_eq
                              (Mathlib.Meta.NormNum.isInt_mul (Eq.refl HMul.hMul)
                                (Mathlib.Meta.NormNum.IsInt.of_raw ℝ (Int.negOfNat 1))
                                (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                                (Eq.refl (Int.negOfNat 1))))))
                        Mathlib.Tactic.Ring.neg_zero)
                      (Mathlib.Tactic.Ring.add_pf_add_lt (κ₀ ^ Nat.rawCast 1 * (‖z‖ ^ Nat.rawCast 2 * Nat.rawCast 1))
                        (Mathlib.Tactic.Ring.add_pf_zero_add
                          (inner (K z) z ^ Nat.rawCast 1 * (Int.negOfNat 1).rawCast + 0)))))
                  (Mathlib.Tactic.Ring.sub_congr (Mathlib.Tactic.Ring.atom_pf (inner (K z) z))
                    (Mathlib.Tactic.Ring.cast_zero (Mathlib.Meta.NormNum.isNat_ofNat ℝ Nat.cast_zero))
                    (Mathlib.Tactic.Ring.sub_pf Mathlib.Tactic.Ring.neg_zero
                      (Mathlib.Tactic.Ring.add_pf_add_zero (inner (K z) z ^ Nat.rawCast 1 * Nat.rawCast 1 + 0))))
                  (Mathlib.Tactic.Ring.add_pf_add_lt (κ₀ ^ Nat.rawCast 1 * (‖z‖ ^ Nat.rawCast 2 * Nat.rawCast 1))
                    (Mathlib.Tactic.Ring.add_pf_add_overlap_zero
                      (Mathlib.Tactic.Ring.add_overlap_pf_zero (inner (K z) z) (Nat.rawCast 1)
                        (Mathlib.Meta.NormNum.IsInt.to_isNat
                          (Mathlib.Meta.NormNum.isInt_add (Eq.refl HAdd.hAdd)
                            (Mathlib.Meta.NormNum.IsInt.of_raw ℝ (Int.negOfNat 1))
                            (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                            (Eq.refl (Int.ofNat 0)))))
                      (Mathlib.Tactic.Ring.add_pf_zero_add 0))))
                (Mathlib.Tactic.Ring.sub_congr
                  (Mathlib.Tactic.Ring.cast_zero (Mathlib.Meta.NormNum.isNat_ofNat ℝ Nat.cast_zero))
                  (Mathlib.Tactic.Ring.mul_congr
                    (Mathlib.Tactic.Ring.sub_congr
                      (Mathlib.Tactic.Ring.cast_zero (Mathlib.Meta.NormNum.isNat_ofNat ℝ Nat.cast_zero))
                      (Mathlib.Tactic.Ring.pow_congr (Mathlib.Tactic.Ring.atom_pf ‖z‖)
                        (Mathlib.Tactic.Ring.cast_pos (Mathlib.Meta.NormNum.isNat_ofNat ℕ (Eq.refl 2)))
                        (Mathlib.Tactic.Ring.pow_add
                          (Mathlib.Tactic.Ring.single_pow
                            (Mathlib.Tactic.Ring.mul_pow (Mathlib.Tactic.Ring.one_mul (Nat.rawCast 2))
                              (Mathlib.Tactic.Ring.one_pow (Nat.rawCast 2))))
                          (Mathlib.Tactic.Ring.pow_zero (‖z‖ ^ Nat.rawCast 1 * Nat.rawCast 1 + 0))
                          (Mathlib.Tactic.Ring.add_mul
                            (Mathlib.Tactic.Ring.mul_add
                              (Mathlib.Tactic.Ring.mul_pf_left ‖z‖ (Nat.rawCast 2)
                                (Mathlib.Tactic.Ring.one_mul (Nat.rawCast 1)))
                              (Mathlib.Tactic.Ring.mul_zero (‖z‖ ^ Nat.rawCast 2 * Nat.rawCast 1))
                              (Mathlib.Tactic.Ring.add_pf_add_zero (‖z‖ ^ Nat.rawCast 2 * Nat.rawCast 1 + 0)))
                            (Mathlib.Tactic.Ring.zero_mul (Nat.rawCast 1 + 0))
                            (Mathlib.Tactic.Ring.add_pf_add_zero (‖z‖ ^ Nat.rawCast 2 * Nat.rawCast 1 + 0)))))
                      (Mathlib.Tactic.Ring.sub_pf
                        (Mathlib.Tactic.Ring.neg_add
                          (Mathlib.Tactic.Ring.neg_mul ‖z‖ (Nat.rawCast 2)
                            (Mathlib.Tactic.Ring.neg_one_mul
                              (Mathlib.Meta.NormNum.IsInt.to_raw_eq
                                (Mathlib.Meta.NormNum.isInt_mul (Eq.refl HMul.hMul)
                                  (Mathlib.Meta.NormNum.IsInt.of_raw ℝ (Int.negOfNat 1))
                                  (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                                  (Eq.refl (Int.negOfNat 1))))))
                          Mathlib.Tactic.Ring.neg_zero)
                        (Mathlib.Tactic.Ring.add_pf_zero_add (‖z‖ ^ Nat.rawCast 2 * (Int.negOfNat 1).rawCast + 0))))
                    (Mathlib.Tactic.Ring.sub_congr
                      (Mathlib.Tactic.Ring.cast_zero (Mathlib.Meta.NormNum.isNat_ofNat ℝ Nat.cast_zero))
                      (Mathlib.Tactic.Ring.atom_pf κ₀)
                      (Mathlib.Tactic.Ring.sub_pf
                        (Mathlib.Tactic.Ring.neg_add
                          (Mathlib.Tactic.Ring.neg_mul κ₀ (Nat.rawCast 1)
                            (Mathlib.Tactic.Ring.neg_one_mul
                              (Mathlib.Meta.NormNum.IsInt.to_raw_eq
                                (Mathlib.Meta.NormNum.isInt_mul (Eq.refl HMul.hMul)
                                  (Mathlib.Meta.NormNum.IsInt.of_raw ℝ (Int.negOfNat 1))
                                  (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                                  (Eq.refl (Int.negOfNat 1))))))
                          Mathlib.Tactic.Ring.neg_zero)
                        (Mathlib.Tactic.Ring.add_pf_zero_add (κ₀ ^ Nat.rawCast 1 * (Int.negOfNat 1).rawCast + 0))))
                    (Mathlib.Tactic.Ring.add_mul
                      (Mathlib.Tactic.Ring.mul_add
                        (Mathlib.Tactic.Ring.mul_pf_right κ₀ (Nat.rawCast 1)
                          (Mathlib.Tactic.Ring.mul_pf_left ‖z‖ (Nat.rawCast 2)
                            (Mathlib.Meta.NormNum.IsNat.to_raw_eq
                              (Mathlib.Meta.NormNum.IsInt.to_isNat
                                (Mathlib.Meta.NormNum.isInt_mul (Eq.refl HMul.hMul)
                                  (Mathlib.Meta.NormNum.IsInt.of_raw ℝ (Int.negOfNat 1))
                                  (Mathlib.Meta.NormNum.IsInt.of_raw ℝ (Int.negOfNat 1)) (Eq.refl (Int.ofNat 1)))))))
                        (Mathlib.Tactic.Ring.mul_zero (‖z‖ ^ Nat.rawCast 2 * (Int.negOfNat 1).rawCast))
                        (Mathlib.Tactic.Ring.add_pf_add_zero
                          (κ₀ ^ Nat.rawCast 1 * (‖z‖ ^ Nat.rawCast 2 * Nat.rawCast 1) + 0)))
                      (Mathlib.Tactic.Ring.zero_mul (κ₀ ^ Nat.rawCast 1 * (Int.negOfNat 1).rawCast + 0))
                      (Mathlib.Tactic.Ring.add_pf_add_zero
                        (κ₀ ^ Nat.rawCast 1 * (‖z‖ ^ Nat.rawCast 2 * Nat.rawCast 1) + 0))))
                  (Mathlib.Tactic.Ring.sub_pf
                    (Mathlib.Tactic.Ring.neg_add
                      (Mathlib.Tactic.Ring.neg_mul κ₀ (Nat.rawCast 1)
                        (Mathlib.Tactic.Ring.neg_mul ‖z‖ (Nat.rawCast 2)
                          (Mathlib.Tactic.Ring.neg_one_mul
                            (Mathlib.Meta.NormNum.IsInt.to_raw_eq
                              (Mathlib.Meta.NormNum.isInt_mul (Eq.refl HMul.hMul)
                                (Mathlib.Meta.NormNum.IsInt.of_raw ℝ (Int.negOfNat 1))
                                (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                                (Eq.refl (Int.negOfNat 1)))))))
                      Mathlib.Tactic.Ring.neg_zero)
                    (Mathlib.Tactic.Ring.add_pf_zero_add
                      (κ₀ ^ Nat.rawCast 1 * (‖z‖ ^ Nat.rawCast 2 * (Int.negOfNat 1).rawCast) + 0))))
                (Mathlib.Tactic.Ring.add_pf_add_overlap_zero
                  (Mathlib.Tactic.Ring.add_overlap_pf_zero κ₀ (Nat.rawCast 1)
                    (Mathlib.Tactic.Ring.add_overlap_pf_zero ‖z‖ (Nat.rawCast 2)
                      (Mathlib.Meta.NormNum.IsInt.to_isNat
                        (Mathlib.Meta.NormNum.isInt_add (Eq.refl HAdd.hAdd)
                          (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw ℝ 1))
                          (Mathlib.Meta.NormNum.IsInt.of_raw ℝ (Int.negOfNat 1)) (Eq.refl (Int.ofNat 0))))))
                  (Mathlib.Tactic.Ring.add_pf_zero_add 0)))
              (Mathlib.Tactic.Ring.cast_zero (Mathlib.Meta.NormNum.isNat_ofNat ℝ Nat.cast_zero))))
          (Linarith.add_lt_of_neg_of_le
            (Linarith.add_lt_of_le_of_neg (Linarith.sub_nonpos_of_le h) (Linarith.sub_neg_of_lt a))
            (Linarith.sub_nonpos_of_le
              (mul_nonneg_of_nonpos_of_nonpos (Linarith.sub_nonpos_of_le (sq_nonneg ‖z‖))
                (le_of_lt (Linarith.sub_neg_of_lt hκ))))))
ρ : ℝ := 1 / (1 + τ * κ₀)
hden : 0 < 1 + τ * κ₀
hρnonneg : 0 ≤ ρ
n : ℕ
hcontract :
  ‖(symmetricImplicitConnectionResolventEquiv K ⋯ τ hτ).symm (u n + τ • f (n + 1)) -
        (symmetricImplicitConnectionResolventEquiv K ⋯ τ hτ).symm (v n + τ • g (n + 1))‖ ≤
    ‖u n + τ • f (n + 1) - (v n + τ • g (n + 1))‖ / (1 + τ * κ₀)
hcontract' :
  ‖(symmetricImplicitConnectionResolventEquiv K hpos τ hτ).symm (u n + τ • f (n + 1)) -
        (symmetricImplicitConnectionResolventEquiv K hpos τ hτ).symm (v n + τ • g (n + 1))‖ ≤
    ‖u n + τ • f (n + 1) - (v n + τ • g (n + 1))‖ / (1 + τ * κ₀)
⊢ u n + τ • f (n + 1) - (v n + τ • g (n + 1)) = u n - (v n - τ • f (n + 1)) - τ • g (n + 1)
warning: .\.\.\.\CRPCRD\GeneralSymmetricImplicitConnection.lean:1077:16: unused variable `hκ`
note: this linter can be disabled with `set_option linter.unusedVariables false`
error: Lean exited with code 1
✖ [6661/6767] Building CRPCRD.FiniteDimensionalOrthogonalUnit
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteDimensionalOrthogonalUnit.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteDimensionalOrthogonalUnit.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteDimensionalOrthogonalUnit.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteDimensionalOrthogonalUnit.c --json
error: .\.\.\.\CRPCRD\FiniteDimensionalOrthogonalUnit.lean:20:28: expected token
error: Lean exited with code 1
✖ [6662/6767] Building CRPCRD.FiniteDimensionalBranchWeightOneDimCounterexample
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteDimensionalBranchWeightOneDimCounterexample.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteDimensionalBranchWeightOneDimCounterexample.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteDimensionalBranchWeightOneDimCounterexample.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteDimensionalBranchWeightOneDimCounterexample.c --json
error: .\.\.\.\CRPCRD\FiniteDimensionalBranchWeightOneDimCounterexample.lean:20:4: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Complex.instNorm', and it does not have executable code
error: .\.\.\.\CRPCRD\FiniteDimensionalBranchWeightOneDimCounterexample.lean:44:21: unknown constant 'Complex.conj'
error: .\.\.\.\CRPCRD\FiniteDimensionalBranchWeightOneDimCounterexample.lean:48:23: unknown constant 'Complex.conj'
error: .\.\.\.\CRPCRD\FiniteDimensionalBranchWeightOneDimCounterexample.lean:55:21: unknown constant 'Complex.conj'
error: .\.\.\.\CRPCRD\FiniteDimensionalBranchWeightOneDimCounterexample.lean:77:14: unknown constant 'Complex.conj'
error: .\.\.\.\CRPCRD\FiniteDimensionalBranchWeightOneDimCounterexample.lean:90:4: function expected at
  finrank
term has type
  ?m.2890
error: .\.\.\.\CRPCRD\FiniteDimensionalBranchWeightOneDimCounterexample.lean:90:23: unsolved goals
x✝ : Sort u_1
finrank : x✝
⊢ sorry () = 1
error: Lean exited with code 1
✖ [6663/6767] Building CRPCRD.AbstractBranchWeightEquation
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\AbstractBranchWeightEquation.olean -i .\.\.lake\build\lib\lean\CRPCRD\AbstractBranchWeightEquation.ilean -c .\.\.lake\build\ir\CRPCRD\AbstractBranchWeightEquation.c --json
error: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:26:4: failed to compile definition, compiler IR check failed at 'CRPCRD.squaredRadiusBranchProfile'. Error: depends on declaration 'Real.sqrt', which has no executable code; consider marking definition as 'noncomputable'
warning: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:66:13: unused variable `hx`
note: this linter can be disabled with `set_option linter.unusedVariables false`
error: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:123:42: type mismatch
  Eq.symm h
has type
  squaredRadiusBranchProfile f x + squaredRadiusBranchProfile f (y - x) =
    squaredRadiusBranchProfile f (x + (y - x)) : Prop
but is expected to have type
  squaredRadiusBranchProfile f x + squaredRadiusBranchProfile f (y - x) = squaredRadiusBranchProfile f y : Prop
error: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:140:6: linarith failed to find a contradiction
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
error: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:224:4: type mismatch, term
  Eq.symm hmul
after simplification has type
  ↑n * squaredRadiusBranchProfile f (↑n)⁻¹ = 1 : Prop
but is expected to have type
  squaredRadiusBranchProfile f (↑n)⁻¹ = (↑n)⁻¹ ∨ n = 0 : Prop
error: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:277:16: function expected at
  Tendsto
term has type
  ?m.5458
error: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:292:6: function expected at
  Tendsto
term has type
  x✝
error: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:297:6: function expected at
  Tendsto
term has type
  x✝
error: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:280:42: unsolved goals
x✝ : Sort u_1
Tendsto : x✝
f : ℝ → ℝ
hadd :
  ∀ (x y : ℝ),
    0 ≤ x →
      0 ≤ y → squaredRadiusBranchProfile f (x + y) = squaredRadiusBranchProfile f x + squaredRadiusBranchProfile f y
hone : squaredRadiusBranchProfile f 1 = 1
x : ℝ
q : ℕ → ℝ
hq_rational : ∀ (n : ℕ), ∃ m k, 0 < k ∧ q n = ↑m / ↑k
hq_limit : sorry
hcontinuous : ContinuousAt (squaredRadiusBranchProfile f) x
hq_values : ∀ (n : ℕ), squaredRadiusBranchProfile f (q n) = q n
hsequence : (fun n => squaredRadiusBranchProfile f (q n)) = q
hprofile_limit : sorry
hidentity_limit : sorry
⊢ squaredRadiusBranchProfile f x = x
error: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:327:16: function expected at
  Tendsto
term has type
  ?m.8543
error: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:328:42: unsolved goals
x✝ : Sort u_1
Tendsto : x✝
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
hq_limit : sorry
⊢ squaredRadiusBranchProfile f x = x
error: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:358:16: function expected at
  Tendsto
term has type
  ?m.11010
error: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:360:42: unsolved goals
x✝ : Sort u_1
Tendsto : x✝
f : ℝ → ℝ
hadd :
  ∀ (x y : ℝ),
    0 ≤ x →
      0 ≤ y → squaredRadiusBranchProfile f (x + y) = squaredRadiusBranchProfile f x + squaredRadiusBranchProfile f y
hone : squaredRadiusBranchProfile f 1 = 1
x : ℝ
q : ℕ → ℝ
hq_rational : ∀ (n : ℕ), ∃ m k, 0 < k ∧ q n = ↑m / ↑k
hq_limit : sorry
hf : ContinuousAt f √x
⊢ squaredRadiusBranchProfile f x = x
error: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:390:16: don't know how to synthesize implicit argument 'y'
  @squaredRadiusBranchProfile_monotone f hadd hnonneg ?m.12875 ?m.12876
context:
f : ℝ → ℝ
hadd :
  ∀ (x y : ℝ),
    0 ≤ x →
      0 ≤ y → squaredRadiusBranchProfile f (x + y) = squaredRadiusBranchProfile f x + squaredRadiusBranchProfile f y
hone : squaredRadiusBranchProfile f 1 = 1
hnonneg : ∀ (x : ℝ), 0 ≤ x → 0 ≤ squaredRadiusBranchProfile f x
hdense : ∀ (a b : ℝ), 0 ≤ a → a < b → ∃ m n, 0 < n ∧ a < ↑m / ↑n ∧ ↑m / ↑n < b
x : ℝ
hx : 0 ≤ x
⊢ ℝ
error: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:390:16: don't know how to synthesize implicit argument 'x'
  @squaredRadiusBranchProfile_monotone f hadd hnonneg ?m.12875 ?m.12876
context:
f : ℝ → ℝ
hadd :
  ∀ (x y : ℝ),
    0 ≤ x →
      0 ≤ y → squaredRadiusBranchProfile f (x + y) = squaredRadiusBranchProfile f x + squaredRadiusBranchProfile f y
hone : squaredRadiusBranchProfile f 1 = 1
hnonneg : ∀ (x : ℝ), 0 ≤ x → 0 ≤ squaredRadiusBranchProfile f x
hdense : ∀ (a b : ℝ), 0 ≤ a → a < b → ∃ m n, 0 < n ∧ a < ↑m / ↑n ∧ ↑m / ↑n < b
x : ℝ
hx : 0 ≤ x
⊢ ℝ
error: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:390:7: failed to infer 'have' declaration type
error: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:389:42: unsolved goals
f : ℝ → ℝ
hadd :
  ∀ (x y : ℝ),
    0 ≤ x →
      0 ≤ y → squaredRadiusBranchProfile f (x + y) = squaredRadiusBranchProfile f x + squaredRadiusBranchProfile f y
hone : squaredRadiusBranchProfile f 1 = 1
hnonneg : ∀ (x : ℝ), 0 ≤ x → 0 ≤ squaredRadiusBranchProfile f x
hdense : ∀ (a b : ℝ), 0 ≤ a → a < b → ∃ m n, 0 < n ∧ a < ↑m / ↑n ∧ ↑m / ↑n < b
x : ℝ
hx : 0 ≤ x
⊢ squaredRadiusBranchProfile f x = x
error: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:440:56: application type mismatch
  squaredRadiusBranchProfile_eq_id_gives_square f hid
argument
  hid
has type
  squaredRadiusBranchProfile f (r ^ 2) = r ^ 2 : Prop
but is expected to have type
  ∀ (x : ℝ), 0 ≤ x → squaredRadiusBranchProfile f x = x : Prop
error: .\.\.\.\CRPCRD\AbstractBranchWeightEquation.lean:456:42: application type mismatch
  lt_of_le_of_lt ?m.15405 haq
argument
  haq
has type
  a < ↑q : Prop
but is expected to have type
  ?m.15290 < q : Prop
error: Lean exited with code 1
✖ [6665/6767] Building CRPCRD.FiniteGeneralDimensionalStabilizer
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
✖ [6666/6767] Building CRPCRD.FiniteFactorialPhaseContrast
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteFactorialPhaseContrast.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteFactorialPhaseContrast.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteFactorialPhaseContrast.c --json
error: .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean:21:4: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Real.instDivInvMonoid', and it does not have executable code
warning: .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean:27:5: unused variable `k₀`
note: this linter can be disabled with `set_option linter.unusedVariables false`
error: .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean:115:4: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Real.instDivInvMonoid', and it does not have executable code
error: .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean:119:4: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Real.instDivInvMonoid', and it does not have executable code
error: .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean:123:4: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Real.instDivInvMonoid', and it does not have executable code
error: .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean:177:6: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
  G k s
F G : ℝ → ℝ → ℝ
k s : ℝ
heven : ∀ (y : ℝ), G k y = G (-k) y
⊢ ((fun x y => F x y + G x y) k s - (fun x y => F x y + G x y) (-k) s - (fun x y => F x y + G x y) k (-s) +
        (fun x y => F x y + G x y) (-k) (-s)) /
      4 =
    (F k s - F (-k) s - F k (-s) + F (-k) (-s)) / 4
error: .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean:188:6: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
  G k s
F G : ℝ → ℝ → ℝ
k s : ℝ
heven : ∀ (x : ℝ), G x s = G x (-s)
⊢ ((fun x y => F x y + G x y) k s - (fun x y => F x y + G x y) (-k) s - (fun x y => F x y + G x y) k (-s) +
        (fun x y => F x y + G x y) (-k) (-s)) /
      4 =
    (F k s - F (-k) s - F k (-s) + F (-k) (-s)) / 4
info: .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean:203:2: Try this: ring_nf
info: .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean:210:2: Try this: ring_nf
info: .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean:218:2: Try this: ring_nf
info: .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean:226:2: Try this: ring_nf
info: .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean:245:2: Try this: ring_nf
info: .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean:273:2: Try this: ring_nf
info: .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean:282:2: Try this: ring_nf
info: .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean:291:2: Try this: ring_nf
error: .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean:319:6: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
  G k₀ 1
F G : ℝ → ℝ → ℝ
k₀ : ℝ
heven : ∀ (s : ℝ), G k₀ s = G (-k₀) s
⊢ ((fun k s => F k s + G k s) k₀ 1 - (fun k s => F k s + G k s) (-k₀) 1 - (fun k s => F k s + G k s) k₀ (-1) +
        (fun k s => F k s + G k s) (-k₀) (-1)) /
      4 =
    (F k₀ 1 - F (-k₀) 1 - F k₀ (-1) + F (-k₀) (-1)) / 4
error: .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean:330:6: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
  G k₀ 1
F G : ℝ → ℝ → ℝ
k₀ : ℝ
heven : ∀ (k : ℝ), G k 1 = G k (-1)
⊢ ((fun k s => F k s + G k s) k₀ 1 - (fun k s => F k s + G k s) (-k₀) 1 - (fun k s => F k s + G k s) k₀ (-1) +
        (fun k s => F k s + G k s) (-k₀) (-1)) /
      4 =
    (F k₀ 1 - F (-k₀) 1 - F k₀ (-1) + F (-k₀) (-1)) / 4
error: .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean:336:4: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Real.instDivInvMonoid', and it does not have executable code
error: .\.\.\.\CRPCRD\FiniteFactorialPhaseContrast.lean:340:4: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Real.instDivInvMonoid', and it does not have executable code
error: Lean exited with code 1
✖ [6668/6767] Building CRPCRD.FiniteAlternatingPairFactorizationGeneral
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteAlternatingPairFactorizationGeneral.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteAlternatingPairFactorizationGeneral.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteAlternatingPairFactorizationGeneral.c --json
error: .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean:26:14: unsolved goals
n : ℕ
b c : Fin n → Fin n → ℝ
hb : b ∈ {b | ∀ (i j : Fin n), b i j = -b j i}
hc : c ∈ {b | ∀ (i j : Fin n), b i j = -b j i}
i j : Fin n
⊢ -b j i + -c j i = -c j i + -b j i
info: .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean:72:2: Try this: ring_nf
error: .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean:67:63: unsolved goals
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
error: .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean:86:19: unsolved goals
n : ℕ
W : Type u_1
inst✝¹ : AddCommGroup W
inst✝ : Module ℝ W
R : PairVecN n →ₗ[ℝ] PairVecN n →ₗ[ℝ] W
a : ℝ
b : ↥(PairBivectorN n)
⊢ 2⁻¹ • ∑ x, ∑ x_1, a • ↑b x x_1 • (R (pairCoordinateBasisN x)) (pairCoordinateBasisN x_1) =
    a • 2⁻¹ • ∑ i, ∑ j, ↑b i j • (R (pairCoordinateBasisN i)) (pairCoordinateBasisN j)
error: .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean:75:4: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Real.instInv', and it does not have executable code
error: .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean:97:45: unsolved goals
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
error: .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean:150:2: simp made no progress
error: .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean:177:36: unsolved goals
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
error: .\.\.\.\CRPCRD\FiniteAlternatingPairFactorizationGeneral.lean:198:4: type mismatch
  Eq.symm (alternatingPairFactorN_unique R L hL)
has type
  alternatingPairFactorN R = L : Prop
but is expected to have type
  L = alternatingPairFactorN R : Prop
error: Lean exited with code 1
✖ [6670/6767] Building CRPCRD.PhaseContrast
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\PhaseContrast.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\PhaseContrast.olean -i .\.\.lake\build\lib\lean\CRPCRD\PhaseContrast.ilean -c .\.\.lake\build\ir\CRPCRD\PhaseContrast.c --json
error: .\.\.\.\CRPCRD\PhaseContrast.lean:17:4: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Real.instDivInvMonoid', and it does not have executable code
error: .\.\.\.\CRPCRD\PhaseContrast.lean:46:2: no goals to be solved
error: .\.\.\.\CRPCRD\PhaseContrast.lean:53:2: no goals to be solved
error: Lean exited with code 1
✖ [6671/6767] Building CRPCRD.FiniteDimensionalIsometryExtension
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteDimensionalIsometryExtension.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteDimensionalIsometryExtension.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteDimensionalIsometryExtension.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteDimensionalIsometryExtension.c --json
error: .\.\.\.\CRPCRD\FiniteDimensionalIsometryExtension.lean:68:49: expected token
error: .\.\.\.\CRPCRD\FiniteDimensionalIsometryExtension.lean:154:8: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
  ↑z
E : Type u_1
inst✝¹ : NormedAddCommGroup E
inst✝ : NormedSpace ℂ E
x y : E
hx : x ≠ 0
hxy : ‖x‖ = ‖y‖
z : ↥(Submodule.span ℂ {x})
⊢ ‖{ toFun := fun z => spanSingletonCoefficient x z • y, map_add' := ⋯, map_smul' := ⋯ } z‖ = ‖z‖
error: Lean exited with code 1
✖ [6673/6767] Building CRPCRD.FiniteStochasticEvolution
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteStochasticEvolution.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteStochasticEvolution.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteStochasticEvolution.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteStochasticEvolution.c --json
error: .\.\.\.\CRPCRD\FiniteStochasticEvolution.lean:59:2: no applicable extensionality theorem found for
  FiniteStochasticKernel n
error: .\.\.\.\CRPCRD\FiniteStochasticEvolution.lean:114:2: no applicable extensionality theorem found for
  FiniteProbabilityState n
error: .\.\.\.\CRPCRD\FiniteStochasticEvolution.lean:145:48: type mismatch
  1
has type
  ℕ : Type
but is expected to have type
  ∑ i, (finiteStochasticEvolution K ρ).population i = 1 : Prop
error: Lean exited with code 1
✖ [6674/6767] Building CRPCRD.AnisotropicMemoryEstimate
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
✖ [6675/6767] Building CRPCRD.FiniteSpectralSectors
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteSpectralSectors.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteSpectralSectors.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteSpectralSectors.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteSpectralSectors.c --json
error: .\.\.\.\CRPCRD\FiniteSpectralSectors.lean:29:2: failed to prove positivity/nonnegativity/nonzeroness
error: .\.\.\.\CRPCRD\FiniteSpectralSectors.lean:52:24: application type mismatch
  mul_pos hcast
argument
  hcast
has type
  ↑ℓ < ↑m : Prop
but is expected to have type
  0 < ?m.5495 : Prop
error: .\.\.\.\CRPCRD\FiniteSpectralSectors.lean:63:5: unexpected token 'λ'; expected '_' or identifier
error: .\.\.\.\CRPCRD\FiniteSpectralSectors.lean:71:13: unexpected token 'λ'; expected '_' or identifier
error: .\.\.\.\CRPCRD\FiniteSpectralSectors.lean:94:13: unexpected token 'λ'; expected '_' or identifier
error: .\.\.\.\CRPCRD\FiniteSpectralSectors.lean:113:5: unexpected token 'λ'; expected '_' or identifier
error: .\.\.\.\CRPCRD\FiniteSpectralSectors.lean:118:5: unexpected token 'λ'; expected '_' or identifier
error: .\.\.\.\CRPCRD\FiniteSpectralSectors.lean:124:5: unexpected token 'λ'; expected '_' or identifier
error: .\.\.\.\CRPCRD\FiniteSpectralSectors.lean:131:13: unexpected token 'λ'; expected '_' or identifier
error: .\.\.\.\CRPCRD\FiniteSpectralSectors.lean:147:13: unexpected token 'λ'; expected '_' or identifier
error: .\.\.\.\CRPCRD\FiniteSpectralSectors.lean:160:13: unexpected token 'λ'; expected '_' or identifier
error: .\.\.\.\CRPCRD\FiniteSpectralSectors.lean:171:15: unexpected token 'λ'; expected '_' or identifier
error: .\.\.\.\CRPCRD\FiniteSpectralSectors.lean:176:25: unexpected token 'λ'; expected '_' or identifier
error: .\.\.\.\CRPCRD\FiniteSpectralSectors.lean:203:23: unexpected token 'λ'; expected '_' or identifier
error: .\.\.\.\CRPCRD\FiniteSpectralSectors.lean:213:23: unexpected token 'λ'; expected '_' or identifier
error: .\.\.\.\CRPCRD\FiniteSpectralSectors.lean:226:27: unexpected token 'λ'; expected '_' or identifier
error: .\.\.\.\CRPCRD\FiniteSpectralSectors.lean:261:27: unexpected token 'λ'; expected '_' or identifier
error: .\.\.\.\CRPCRD\FiniteSpectralSectors.lean:291:27: unexpected token 'λ'; expected '_' or identifier
error: .\.\.\.\CRPCRD\FiniteSpectralSectors.lean:328:25: unexpected token 'λ'; expected '_' or identifier
error: Lean exited with code 1
✖ [6676/6767] Building CRPCRD.FiniteNonlinearMemory
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteNonlinearMemory.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteNonlinearMemory.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteNonlinearMemory.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteNonlinearMemory.c --json
error: .\.\.\.\CRPCRD\FiniteNonlinearMemory.lean:93:52: application type mismatch
  IsFiniteNonlinearUnresolvedTrajectory A B N
argument
  N
has type
  ℕ → ℝ → ℝ : Type
but is expected to have type
  ℕ → ℝ → ℝ → ℝ : Type
error: .\.\.\.\CRPCRD\FiniteNonlinearMemory.lean:94:53: application type mismatch
  IsFiniteNonlinearUnresolvedTrajectory A B N
argument
  N
has type
  ℕ → ℝ → ℝ : Type
but is expected to have type
  ℕ → ℝ → ℝ → ℝ : Type
error: .\.\.\.\CRPCRD\FiniteNonlinearMemory.lean:96:7: function expected at
  N n u
term has type
  ℝ
error: .\.\.\.\CRPCRD\FiniteNonlinearMemory.lean:96:17: function expected at
  N n u'
term has type
  ℝ
error: .\.\.\.\CRPCRD\FiniteNonlinearMemory.lean:103:26: function expected at
  N n (x n)
term has type
  ℝ
error: .\.\.\.\CRPCRD\FiniteNonlinearMemory.lean:104:31: function expected at
  N n (x' n)
term has type
  ℝ
error: .\.\.\.\CRPCRD\FiniteNonlinearMemory.lean:106:9: function expected at
  N n (x n)
term has type
  ℝ
error: .\.\.\.\CRPCRD\FiniteNonlinearMemory.lean:106:27: function expected at
  N n (x' n)
term has type
  ℝ
error: .\.\.\.\CRPCRD\FiniteNonlinearMemory.lean:175:22: application type mismatch
  finiteNonlinearUnresolved_step_difference A B Lx Ly N
argument
  N
has type
  ℕ → ℝ → ℝ → ℝ : Type
but is expected to have type
  ℕ → ℝ → ℝ : Type
error: .\.\.\.\CRPCRD\FiniteNonlinearMemory.lean:191:2: type mismatch
  hfinal
has type
  |y n - y' n| ≤ (|B| + Lx) * δ / (1 - (|A| + Ly)) : Prop
but is expected to have type
  |y n - y' n| ≤ (|B| + Lx) * δ / (1 - |A| - Ly) : Prop
error: .\.\.\.\CRPCRD\FiniteNonlinearMemory.lean:233:22: application type mismatch
  finiteNonlinearUnresolved_step_difference A B Lx Ly N
argument
  N
has type
  ℕ → ℝ → ℝ → ℝ : Type
but is expected to have type
  ℕ → ℝ → ℝ : Type
info: .\.\.\.\CRPCRD\FiniteNonlinearMemory.lean:255:16: Try this: ring_nf
error: .\.\.\.\CRPCRD\FiniteNonlinearMemory.lean:252:63: unsolved goals
A B Lx Ly δ D₀ : ℝ
N : ℕ → ℝ → ℝ → ℝ
x x' y y' : ℕ → ℝ
hinit : |y 0 - y' 0| ≤ D₀
hy : IsFiniteNonlinearUnresolvedTrajectory A B N x y
hy' : IsFiniteNonlinearUnresolvedTrajectory A B N x' y'
hLx : 0 ≤ Lx
hLy : 0 ≤ Ly
hδ : 0 ≤ δ
hD₀ : 0 ≤ D₀
hinput : ∀ (n : ℕ), |x n - x' n| ≤ δ
hNL : ∀ (n : ℕ) (u u' v v' : ℝ), |N n u v - N n u' v'| ≤ Lx * |u - u'| + Ly * |v - v'|
r : ℝ := |A| + Ly
c : ℝ := |B| + Lx
hr0 : 0 ≤ r
hc0 : 0 ≤ c
n : ℕ
ih : |y n - y' n| ≤ r ^ n * D₀ + c * δ * ∑ k ∈ Finset.range n, r ^ k
hstep : |y (n + 1) - y' (n + 1)| ≤ (|A| + Ly) * |y n - y' n| + (|B| + Lx) * |x n - x' n|
hnext : |y (n + 1) - y' (n + 1)| ≤ r * |y n - y' n| + c * δ
⊢ r * r ^ n * D₀ + r * c * δ * ∑ x ∈ Finset.range n, r ^ x + c * δ =
    r * r ^ n * D₀ + r ^ n * c * δ + c * δ * ∑ x ∈ Finset.range n, r ^ x
error: .\.\.\.\CRPCRD\FiniteNonlinearMemory.lean:304:6: invalid 'calc' step, left-hand side is
  r * D₀ + r * (c * δ / (1 - r)) + c * δ : ℝ
but is expected to be
  r * (D₀ + c * δ / (1 - r)) + c * δ : ℝ
error: .\.\.\.\CRPCRD\FiniteNonlinearMemory.lean:305:45: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
  r * (c * δ / (1 - r)) + c * δ
A B Lx Ly δ D₀ : ℝ
N : ℕ → ℝ → ℝ → ℝ
x x' y y' : ℕ → ℝ
hinit : |y 0 - y' 0| ≤ D₀
hy : IsFiniteNonlinearUnresolvedTrajectory A B N x y
hy' : IsFiniteNonlinearUnresolvedTrajectory A B N x' y'
hLx : 0 ≤ Lx
hLy : 0 ≤ Ly
hδ : 0 ≤ δ
hD₀ : 0 ≤ D₀
hcontract : |A| + Ly < 1
hinput : ∀ (n : ℕ), |x n - x' n| ≤ δ
hNL : ∀ (n : ℕ) (u u' v v' : ℝ), |N n u v - N n u' v'| ≤ Lx * |u - u'| + Ly * |v - v'|
r : ℝ := |A| + Ly
c : ℝ := |B| + Lx
C : ℝ := D₀ + c * δ / (1 - r)
hr0 : 0 ≤ r
hr1 : r < 1
hden : 0 < 1 - r
hc0 : 0 ≤ c
hC0 : 0 ≤ C
hne : 1 - r ≠ 0
hgeom : r * (c * δ / (1 - r)) + c * δ = c * δ / (1 - r)
⊢ r * D₀ + r * (c * δ / (1 - r)) + c * δ = r * D₀ + c * δ / (1 - r)
error: .\.\.\.\CRPCRD\FiniteNonlinearMemory.lean:322:22: application type mismatch
  finiteNonlinearUnresolved_step_difference A B Lx Ly N
argument
  N
has type
  ℕ → ℝ → ℝ → ℝ : Type
but is expected to have type
  ℕ → ℝ → ℝ : Type
error: .\.\.\.\CRPCRD\FiniteNonlinearMemory.lean:337:2: type mismatch
  hfinal
has type
  |y n - y' n| ≤ D₀ + (|B| + Lx) * δ / (1 - (|A| + Ly)) : Prop
but is expected to have type
  |y n - y' n| ≤ D₀ + (|B| + Lx) * δ / (1 - |A| - Ly) : Prop
error: Lean exited with code 1
✖ [6677/6767] Building CRPCRD.FiniteReturnEnergyLedger
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteReturnEnergyLedger.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteReturnEnergyLedger.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteReturnEnergyLedger.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteReturnEnergyLedger.c --json
error: .\.\.\.\CRPCRD\FiniteReturnEnergyLedger.lean:24:4: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Real.instDivInvMonoid', and it does not have executable code
warning: .\.\.\.\CRPCRD\FiniteReturnEnergyLedger.lean:77:8: unused variable `y₀`
note: this linter can be disabled with `set_option linter.unusedVariables false`
warning: .\.\.\.\CRPCRD\FiniteReturnEnergyLedger.lean:78:8: unused variable `y₁`
note: this linter can be disabled with `set_option linter.unusedVariables false`
error: .\.\.\.\CRPCRD\FiniteReturnEnergyLedger.lean:118:2: not a positivity goal
error: .\.\.\.\CRPCRD\FiniteReturnEnergyLedger.lean:131:19: application type mismatch
  finiteResolvedReturnWork_eq_negative_unresolved_ledger x₀ x₁ y₁ 0 0 0 hfull
argument
  hfull
has type
  1 / 2 * (finiteLedgerNormSq x₁ + finiteLedgerNormSq y₁ - finiteLedgerNormSq x₀) = 0 : Prop
but is expected to have type
  1 / 2 * (finiteLedgerNormSq x₁ + finiteLedgerNormSq y₁ - finiteLedgerNormSq x₀) = -0 * (0 + 0) : Prop
error: Lean exited with code 1
✖ [6678/6767] Building CRPCRD.FiniteBlockMemory
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteBlockMemory.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteBlockMemory.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteBlockMemory.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteBlockMemory.c --json
error: .\.\.\.\CRPCRD\FiniteBlockMemory.lean:73:16: unsolved goals
case succ
A B C D : ℝ
z₀ : ℝ × ℝ
hy : ∀ (n : ℕ), (finiteBlockEvolution A B C D z₀ n).2 = 0
n : ℕ
ih : finiteBlockMemory A B C D z₀ n = 0
⊢ A = 0 ∨ finiteResolvedMemory A B (fun k => 0) n = 0
error: Lean exited with code 1
✖ [6679/6767] Building CRPCRD.FiniteCurvatureEnergy
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteCurvatureEnergy.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteCurvatureEnergy.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteCurvatureEnergy.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteCurvatureEnergy.c --json
error: .\.\.\.\CRPCRD\FiniteCurvatureEnergy.lean:32:11: expected token
error: .\.\.\.\CRPCRD\FiniteCurvatureEnergy.lean:40:6: unexpected token 'λ'; expected ')'
error: .\.\.\.\CRPCRD\FiniteCurvatureEnergy.lean:51:6: unexpected token 'λ'; expected ')'
error: .\.\.\.\CRPCRD\FiniteCurvatureEnergy.lean:69:6: unexpected token 'λ'; expected ')'
error: Lean exited with code 1
✖ [6680/6767] Building CRPCRD.FiniteGaugeCovariantDerivative
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteGaugeCovariantDerivative.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteGaugeCovariantDerivative.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteGaugeCovariantDerivative.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteGaugeCovariantDerivative.c --json
error: .\.\.\.\CRPCRD\FiniteGaugeCovariantDerivative.lean:20:4: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Complex.exp', and it does not have executable code
error: .\.\.\.\CRPCRD\FiniteGaugeCovariantDerivative.lean:57:4: failed to compile definition, compiler IR check failed at 'CRPCRD.finiteComplexGaugeTransform._rarg'. Error: depends on declaration 'CRPCRD.finiteUnitPhase', which has no executable code; consider marking definition as 'noncomputable'
error: .\.\.\.\CRPCRD\FiniteGaugeCovariantDerivative.lean:67:4: failed to compile definition, compiler IR check failed at 'CRPCRD.finiteCovariantDifference._rarg'. Error: depends on declaration 'CRPCRD.finiteUnitPhase', which has no executable code; consider marking definition as 'noncomputable'
error: Lean exited with code 1
✖ [6681/6767] Building CRPCRD.FinitePullbackConnection
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FinitePullbackConnection.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FinitePullbackConnection.olean -i .\.\.lake\build\lib\lean\CRPCRD\FinitePullbackConnection.ilean -c .\.\.lake\build\ir\CRPCRD\FinitePullbackConnection.c --json
warning: .\.\.\.\CRPCRD\FinitePullbackConnection.lean:253:5: unused variable `hclosed`
note: this linter can be disabled with `set_option linter.unusedVariables false`
error: .\.\.\.\CRPCRD\FinitePullbackConnection.lean:294:10: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
  discretePathEndpoint (discretePathEndpoint ?start rest) (discretePathReverseVertices ?start rest)
case cons
V : Type u_1
next : V
rest : List V
ih :
  ∀ (start : V), discretePathEndpoint (discretePathEndpoint start rest) (discretePathReverseVertices start rest) = start
start : V
⊢ discretePathEndpoint
      (discretePathEndpoint (discretePathEndpoint start (next :: rest)) (discretePathReverseVertices next rest))
      [start] =
    start
error: .\.\.\.\CRPCRD\FinitePullbackConnection.lean:340:2: unsolved goals
case right.hA
V : Type u_1
A : DiscreteConnection V
hA : ∀ (x y : V), A y x = -A x y
start : V
vertices : List V
⊢ ∀ (x y : V), A y x = -A x y
error: .\.\.\.\CRPCRD\FinitePullbackConnection.lean:477:2: tactic 'simp' failed, nested error:
maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
error: .\.\.\.\CRPCRD\FinitePullbackConnection.lean:487:2: tactic 'simp' failed, nested error:
maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
error: .\.\.\.\CRPCRD\FinitePullbackConnection.lean:507:17: unexpected token 'prefix'; expected '_' or identifier
error: .\.\.\.\CRPCRD\FinitePullbackConnection.lean:507:23: unexpected identifier; expected ':'
error: .\.\.\.\CRPCRD\FinitePullbackConnection.lean:509:13: unexpected token '++'; expected ':'
error: .\.\.\.\CRPCRD\FinitePullbackConnection.lean:510:49: unexpected token ']'; expected ':'
error: .\.\.\.\CRPCRD\FinitePullbackConnection.lean:511:42: unexpected token '++'; expected ':'
error: .\.\.\.\CRPCRD\FinitePullbackConnection.lean:512:48: unexpected token 'have'; expected ':'
error: .\.\.\.\CRPCRD\FinitePullbackConnection.lean:517:15: unexpected token '++'; expected ':'
error: .\.\.\.\CRPCRD\FinitePullbackConnection.lean:518:43: unexpected token '+'; expected ':'
error: .\.\.\.\CRPCRD\FinitePullbackConnection.lean:523:43: unexpected token '+'; expected ':'
error: .\.\.\.\CRPCRD\FinitePullbackConnection.lean:527:44: unexpected token '++'; expected ':'
error: .\.\.\.\CRPCRD\FinitePullbackConnection.lean:534:29: unexpected token 'prefix'; expected '_' or identifier
error: .\.\.\.\CRPCRD\FinitePullbackConnection.lean:534:35: unexpected identifier; expected ':'
error: .\.\.\.\CRPCRD\FinitePullbackConnection.lean:536:13: unexpected token '++'; expected ':'
error: .\.\.\.\CRPCRD\FinitePullbackConnection.lean:537:49: unexpected token ']'; expected ':'
error: .\.\.\.\CRPCRD\FinitePullbackConnection.lean:538:40: unexpected token '++'; expected ':'
error: Lean exited with code 1
✖ [6682/6767] Building CRPCRD.GaugeTransport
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
✖ [6683/6767] Building CRPCRD.FiniteDiagonalDensity
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteDiagonalDensity.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteDiagonalDensity.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteDiagonalDensity.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteDiagonalDensity.c --json
error: .\.\.\.\CRPCRD\FiniteDiagonalDensity.lean:29:4: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Real.instDivInvMonoid', and it does not have executable code
error: .\.\.\.\CRPCRD\FiniteDiagonalDensity.lean:49:4: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Real.instDivInvMonoid', and it does not have executable code
error: .\.\.\.\CRPCRD\FiniteDiagonalDensity.lean:54:2: failed to prove positivity/nonnegativity/nonzeroness
error: .\.\.\.\CRPCRD\FiniteDiagonalDensity.lean:60:26: unexpected token ':'; expected ')'
error: .\.\.\.\CRPCRD\FiniteDiagonalDensity.lean:57:55: unsolved goals
α β γ : ℝ
⊢ 1 / (12 * (1 + |β - γ| + |γ - α| + |α - β|)) * |β - γ| ≤ 1 / 12
error: .\.\.\.\CRPCRD\FiniteDiagonalDensity.lean:79:26: unexpected token ':'; expected ')'
error: .\.\.\.\CRPCRD\FiniteDiagonalDensity.lean:76:55: unsolved goals
α β γ : ℝ
⊢ 1 / (12 * (1 + |β - γ| + |γ - α| + |α - β|)) * |γ - α| ≤ 1 / 12
error: .\.\.\.\CRPCRD\FiniteDiagonalDensity.lean:98:26: unexpected token ':'; expected ')'
error: .\.\.\.\CRPCRD\FiniteDiagonalDensity.lean:95:55: unsolved goals
α β γ : ℝ
⊢ 1 / (12 * (1 + |β - γ| + |γ - α| + |α - β|)) * |α - β| ≤ 1 / 12
error: .\.\.\.\CRPCRD\FiniteDiagonalDensity.lean:132:4: dsimp made no progress
error: .\.\.\.\CRPCRD\FiniteDiagonalDensity.lean:117:4: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Real.instDivInvMonoid', and it does not have executable code
error: .\.\.\.\CRPCRD\FiniteDiagonalDensity.lean:173:4: unsolved goals
case h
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
⊢ ?m.12996

case pos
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
h : ?m.12996
⊢ False
error: .\.\.\.\CRPCRD\FiniteDiagonalDensity.lean:165:2: unsolved goals
case neg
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
⊢ False
error: .\.\.\.\CRPCRD\FiniteDiagonalDensity.lean:176:12: unexpected token 'λ'; expected command
info: .\.\.\.\CRPCRD\FiniteDiagonalDensity.lean:219:12: Try this: ring_nf
error: .\.\.\.\CRPCRD\FiniteDiagonalDensity.lean:217:38: unsolved goals
α β γ : ℝ
hab : α = β
hbc : β = γ
ρ₁ ρ₂ : FiniteDiagonalDensity3
hαβγ : α = β ∧ α = γ
⊢ β * ρ₁.a + β * ρ₁.b + γ * ρ₁.c = β * ρ₁.a + β * ρ₁.b + β * ρ₁.c
info: .\.\.\.\CRPCRD\FiniteDiagonalDensity.lean:226:12: Try this: ring_nf
error: .\.\.\.\CRPCRD\FiniteDiagonalDensity.lean:224:46: unsolved goals
α β γ : ℝ
hab : α = β
hbc : β = γ
ρ₁ ρ₂ : FiniteDiagonalDensity3
hαβγ : α = β ∧ α = γ
⊢ β * ρ₂.a + β * ρ₂.b + β * ρ₂.c = β * ρ₂.a + β * ρ₂.b + ρ₂.c * γ
error: Lean exited with code 1
✖ [6684/6767] Building CRPCRD.FiniteOverlapGluing
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteOverlapGluing.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteOverlapGluing.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteOverlapGluing.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteOverlapGluing.c --json
error: .\.\.\.\CRPCRD\FiniteOverlapGluing.lean:26:6: failed to synthesize
  OfNat (Fin N) 0
numerals are polymorphic in Lean, but the numeral `0` cannot be used in a context where the expected type is
  Fin N
due to the absence of the instance above

Additional diagnostic information may be available using the `set_option diagnostics true` command.
error: .\.\.\.\CRPCRD\FiniteOverlapGluing.lean:33:22: failed to synthesize
  OfNat (Fin N) 0
numerals are polymorphic in Lean, but the numeral `0` cannot be used in a context where the expected type is
  Fin N
due to the absence of the instance above

Additional diagnostic information may be available using the `set_option diagnostics true` command.
error: .\.\.\.\CRPCRD\FiniteOverlapGluing.lean:33:26: unknown constant 'Complex.conj'
error: .\.\.\.\CRPCRD\FiniteOverlapGluing.lean:37:10: unknown constant 'Complex.conj'
error: .\.\.\.\CRPCRD\FiniteOverlapGluing.lean:42:21: failed to synthesize
  OfNat (Fin N) 0
numerals are polymorphic in Lean, but the numeral `0` cannot be used in a context where the expected type is
  Fin N
due to the absence of the instance above

Additional diagnostic information may be available using the `set_option diagnostics true` command.
error: .\.\.\.\CRPCRD\FiniteOverlapGluing.lean:42:25: unknown constant 'Complex.conj'
error: .\.\.\.\CRPCRD\FiniteOverlapGluing.lean:44:21: failed to synthesize
  OfNat (Fin N) 0
numerals are polymorphic in Lean, but the numeral `0` cannot be used in a context where the expected type is
  Fin N
due to the absence of the instance above

Additional diagnostic information may be available using the `set_option diagnostics true` command.
error: .\.\.\.\CRPCRD\FiniteOverlapGluing.lean:44:26: unknown constant 'Complex.conj'
error: .\.\.\.\CRPCRD\FiniteOverlapGluing.lean:45:12: failed to synthesize
  OfNat (Fin N) 0
numerals are polymorphic in Lean, but the numeral `0` cannot be used in a context where the expected type is
  Fin N
due to the absence of the instance above

Additional diagnostic information may be available using the `set_option diagnostics true` command.
error: .\.\.\.\CRPCRD\FiniteOverlapGluing.lean:45:16: unknown constant 'Complex.conj'
error: .\.\.\.\CRPCRD\FiniteOverlapGluing.lean:46:23: failed to synthesize
  OfNat (Fin N) 0
numerals are polymorphic in Lean, but the numeral `0` cannot be used in a context where the expected type is
  Fin N
due to the absence of the instance above

Additional diagnostic information may be available using the `set_option diagnostics true` command.
error: .\.\.\.\CRPCRD\FiniteOverlapGluing.lean:45:40: unsolved goals
N : ℕ
g : FiniteTransitionSystem N
hcompose : ∀ (i j k : Fin N), g i j * g j k = g i k
hunit : ∀ (j : Fin N), g j sorry * sorry = 1
i j : Fin N
⊢ g i j * g j sorry * sorry = g i sorry * sorry
error: .\.\.\.\CRPCRD\FiniteOverlapGluing.lean:53:22: failed to synthesize
  OfNat (Fin N) 0
numerals are polymorphic in Lean, but the numeral `0` cannot be used in a context where the expected type is
  Fin N
due to the absence of the instance above

Additional diagnostic information may be available using the `set_option diagnostics true` command.
error: .\.\.\.\CRPCRD\FiniteOverlapGluing.lean:53:26: unknown constant 'Complex.conj'
error: .\.\.\.\CRPCRD\FiniteOverlapGluing.lean:55:6: unknown constant 'Complex.conj'
error: .\.\.\.\CRPCRD\FiniteOverlapGluing.lean:60:12: unknown constant 'Complex.conj'
error: .\.\.\.\CRPCRD\FiniteOverlapGluing.lean:60:39: failed to synthesize
  OfNat (Fin N) 0
numerals are polymorphic in Lean, but the numeral `0` cannot be used in a context where the expected type is
  Fin N
due to the absence of the instance above

Additional diagnostic information may be available using the `set_option diagnostics true` command.
error: .\.\.\.\CRPCRD\FiniteOverlapGluing.lean:62:12: unknown constant 'Complex.conj'
error: .\.\.\.\CRPCRD\FiniteOverlapGluing.lean:62:39: failed to synthesize
  OfNat (Fin N) 0
numerals are polymorphic in Lean, but the numeral `0` cannot be used in a context where the expected type is
  Fin N
due to the absence of the instance above

Additional diagnostic information may be available using the `set_option diagnostics true` command.
error: .\.\.\.\CRPCRD\FiniteOverlapGluing.lean:65:4: unknown constant 'Complex.conj'
error: .\.\.\.\CRPCRD\FiniteOverlapGluing.lean:66:13: failed to synthesize
  OfNat (Fin N) 0
numerals are polymorphic in Lean, but the numeral `0` cannot be used in a context where the expected type is
  Fin N
due to the absence of the instance above

Additional diagnostic information may be available using the `set_option diagnostics true` command.
error: .\.\.\.\CRPCRD\FiniteOverlapGluing.lean:66:17: unknown constant 'Complex.conj'
error: .\.\.\.\CRPCRD\FiniteOverlapGluing.lean:66:45: failed to synthesize
  OfNat (Fin N) 0
numerals are polymorphic in Lean, but the numeral `0` cannot be used in a context where the expected type is
  Fin N
due to the absence of the instance above

Additional diagnostic information may be available using the `set_option diagnostics true` command.
error: .\.\.\.\CRPCRD\FiniteOverlapGluing.lean:67:7: unknown constant 'Complex.conj'
error: .\.\.\.\CRPCRD\FiniteOverlapGluing.lean:67:34: failed to synthesize
  OfNat (Fin N) 0
numerals are polymorphic in Lean, but the numeral `0` cannot be used in a context where the expected type is
  Fin N
due to the absence of the instance above

Additional diagnostic information may be available using the `set_option diagnostics true` command.
error: .\.\.\.\CRPCRD\FiniteOverlapGluing.lean:68:9: unknown constant 'Complex.conj'
error: .\.\.\.\CRPCRD\FiniteOverlapGluing.lean:68:36: failed to synthesize
  OfNat (Fin N) 0
numerals are polymorphic in Lean, but the numeral `0` cannot be used in a context where the expected type is
  Fin N
due to the absence of the instance above

Additional diagnostic information may be available using the `set_option diagnostics true` command.
error: .\.\.\.\CRPCRD\FiniteOverlapGluing.lean:76:22: failed to synthesize
  OfNat (Fin N) 0
numerals are polymorphic in Lean, but the numeral `0` cannot be used in a context where the expected type is
  Fin N
due to the absence of the instance above

Additional diagnostic information may be available using the `set_option diagnostics true` command.
error: .\.\.\.\CRPCRD\FiniteOverlapGluing.lean:76:26: unknown constant 'Complex.conj'
error: .\.\.\.\CRPCRD\FiniteOverlapGluing.lean:86:22: failed to synthesize
  OfNat (Fin N) 0
numerals are polymorphic in Lean, but the numeral `0` cannot be used in a context where the expected type is
  Fin N
due to the absence of the instance above

Additional diagnostic information may be available using the `set_option diagnostics true` command.
error: .\.\.\.\CRPCRD\FiniteOverlapGluing.lean:86:26: unknown constant 'Complex.conj'
error: .\.\.\.\CRPCRD\FiniteOverlapGluing.lean:92:9: failed to synthesize
  OfNat (Fin N) 0
numerals are polymorphic in Lean, but the numeral `0` cannot be used in a context where the expected type is
  Fin N
due to the absence of the instance above

Additional diagnostic information may be available using the `set_option diagnostics true` command.
error: .\.\.\.\CRPCRD\FiniteOverlapGluing.lean:92:13: unknown constant 'Complex.conj'
error: .\.\.\.\CRPCRD\FiniteOverlapGluing.lean:93:13: failed to synthesize
  OfNat (Fin N) 0
numerals are polymorphic in Lean, but the numeral `0` cannot be used in a context where the expected type is
  Fin N
due to the absence of the instance above

Additional diagnostic information may be available using the `set_option diagnostics true` command.
error: .\.\.\.\CRPCRD\FiniteOverlapGluing.lean:93:17: unknown constant 'Complex.conj'
error: .\.\.\.\CRPCRD\FiniteOverlapGluing.lean:94:11: failed to synthesize
  OfNat (Fin N) 0
numerals are polymorphic in Lean, but the numeral `0` cannot be used in a context where the expected type is
  Fin N
due to the absence of the instance above

Additional diagnostic information may be available using the `set_option diagnostics true` command.
error: .\.\.\.\CRPCRD\FiniteOverlapGluing.lean:94:15: unknown constant 'Complex.conj'
error: .\.\.\.\CRPCRD\FiniteOverlapGluing.lean:95:13: failed to synthesize
  OfNat (Fin N) 0
numerals are polymorphic in Lean, but the numeral `0` cannot be used in a context where the expected type is
  Fin N
due to the absence of the instance above

Additional diagnostic information may be available using the `set_option diagnostics true` command.
error: .\.\.\.\CRPCRD\FiniteOverlapGluing.lean:95:17: unknown constant 'Complex.conj'
error: Lean exited with code 1
✖ [6686/6767] Building CRPCRD.FiniteComplexPositiveKernel
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteComplexPositiveKernel.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteComplexPositiveKernel.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteComplexPositiveKernel.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteComplexPositiveKernel.c --json
error: .\.\.\.\CRPCRD\FiniteComplexPositiveKernel.lean:29:12: unknown constant 'Complex.conj'
error: .\.\.\.\CRPCRD\FiniteComplexPositiveKernel.lean:27:4: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Complex.instNormedAddCommGroup', and it does not have executable code
error: .\.\.\.\CRPCRD\FiniteComplexPositiveKernel.lean:34:34: unknown constant 'Complex.conj'
warning: .\.\.\.\CRPCRD\FiniteComplexPositiveKernel.lean:34:2: declaration uses 'sorry'
error: .\.\.\.\CRPCRD\FiniteComplexPositiveKernel.lean:49:22: unsolved goals
N : ℕ
K : FiniteComplexPositiveKernel N
i : Fin N
e : Fin N → ℂ := fun j => if j = i then 1 else 0
⊢ ∑ x, sorry () * K.kernel x i = K.kernel i i
warning: .\.\.\.\CRPCRD\FiniteComplexPositiveKernel.lean:50:4: declaration uses 'sorry'
error: .\.\.\.\CRPCRD\FiniteComplexPositiveKernel.lean:58:19: unknown constant 'Complex.conj'
error: .\.\.\.\CRPCRD\FiniteComplexPositiveKernel.lean:121:4: failed to compile definition, compiler IR check failed at 'CRPCRD.Omnidirectional.finiteWeightedSampleKernel._rarg'. Error: depends on declaration 'Real.sqrt', which has no executable code; consider marking definition as 'noncomputable'
error: .\.\.\.\CRPCRD\FiniteComplexPositiveKernel.lean:139:2: tactic 'simp' failed, nested error:
maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
error: .\.\.\.\CRPCRD\FiniteComplexPositiveKernel.lean:154:4: failed to compile definition, compiler IR check failed at 'CRPCRD.Omnidirectional.finiteWeightedSampleKernelTrace._lambda_1'. Error: depends on declaration 'CRPCRD.Omnidirectional.finiteWeightedSampleKernel', which has no executable code; consider marking definition as 'noncomputable'
error: .\.\.\.\CRPCRD\FiniteComplexPositiveKernel.lean:207:6: unknown constant 'Complex.conj'
error: .\.\.\.\CRPCRD\FiniteComplexPositiveKernel.lean:208:49: unknown constant 'Complex.conj_mul'
info: .\.\.\.\CRPCRD\FiniteComplexPositiveKernel.lean:209:2: Try this: ring_nf
error: .\.\.\.\CRPCRD\FiniteComplexPositiveKernel.lean:207:66: unsolved goals
N : ℕ
K : FiniteComplexPositiveKernel N
w : FiniteNonnegativeWeights N
i j : Fin N
⊢ ↑√(w.value j) * sorry () * ↑√(w.value i) = sorry ()
error: .\.\.\.\CRPCRD\FiniteComplexPositiveKernel.lean:227:13: unknown constant 'Complex.conj_mul'
info: .\.\.\.\CRPCRD\FiniteComplexPositiveKernel.lean:228:2: Try this: ring_nf
error: .\.\.\.\CRPCRD\FiniteComplexPositiveKernel.lean:221:56: unsolved goals
N : ℕ
K : FiniteComplexPositiveKernel N
w : FiniteNonnegativeWeights N
c : Fin N → ℂ
i : Fin N
hi : i ∈ Finset.univ
j : Fin N
hj : j ∈ Finset.univ
⊢ sorry * ↑√(w.value i) * K.kernel i j * ↑√(w.value j) * c j = sorry * K.kernel i j * ↑√(w.value j) * c j
error: .\.\.\.\CRPCRD\FiniteComplexPositiveKernel.lean:249:34: unknown constant 'CRPCRD.Omnidirectional.FiniteComplexPositiveKernel.mk._flat_ctor'
error: Lean exited with code 1
✖ [6687/6767] Building CRPCRD.FiniteGramKernel
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteGramKernel.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteGramKernel.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteGramKernel.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteGramKernel.c --json
error: .\.\.\.\CRPCRD\FiniteGramKernel.lean:144:2: type mismatch
  sq_nonneg (φ i k)
has type
  0 ≤ φ i k ^ 2 : Prop
but is expected to have type
  0 ≤ φ i k * φ i k : Prop
error: Lean exited with code 1
✖ [6688/6767] Building CRPCRD.FiniteDensityReadout
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteDensityReadout.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteDensityReadout.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteDensityReadout.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteDensityReadout.c --json
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:60:15: unsolved goals
⊢ 2⁻¹ + 2⁻¹ = 1
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:54:4: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Real.instDivInvMonoid', and it does not have executable code
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:70:15: unsolved goals
⊢ 2⁻¹ + 2⁻¹ = 1
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:64:4: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Real.instDivInvMonoid', and it does not have executable code
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:107:15: unsolved goals
t : ℝ
ht : |t| ≤ 1 / 2
⊢ 2⁻¹ + 2⁻¹ = 1
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:98:4: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Real.instDivInvMonoid', and it does not have executable code
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:128:4: type mismatch, term
  hb
after simplification has type
  t = 0 : Prop
but is expected to have type
  False : Prop
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:153:33: application type mismatch
  mul_nonneg ha
argument
  ha
has type
  0 ≤ 1 / 2 + s : Prop
but is expected to have type
  0 ≤ 2⁻¹ + s : Prop
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:154:18: application type mismatch
  mul_nonneg hc
argument
  hc
has type
  0 ≤ 1 / 2 - s : Prop
but is expected to have type
  0 ≤ 2⁻¹ - s : Prop
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:143:4: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Real.instDivInvMonoid', and it does not have executable code
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:173:42: unsolved goals
hinj : Function.Injective secondCoordinateDetector
⊢ |1 / 4| ≤ 1 / 2
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:196:44: unsolved goals
hinj : Function.Injective offDiagonalDetector
⊢ |1 / 4| ≤ 1 / 2
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:211:36: unsolved goals
⊢ |1 / 4| ≤ 1 / 2
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:213:38: unsolved goals
⊢ |1 / 4| ≤ 1 / 2
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:214:38: unsolved goals
⊢ |1 / 4| ≤ 1 / 2
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:228:4: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Real.instDivInvMonoid', and it does not have executable code
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:246:4: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Real.instDivInvMonoid', and it does not have executable code
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:305:4: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Real.instDivInvMonoid', and it does not have executable code
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:367:46: unsolved goals
α β γ : ℝ
hinj : Function.Injective (realEntryLinearDetector α β γ)
A : ℝ := α - γ
hβzero : β = 0
hAzero : A = 0
hαγ : α = γ
ρ₀ : FiniteRealDensity2 := densityStateA
ρ₁ : FiniteRealDensity2 := densityStateDisk (1 / 4) 0 ⋯
⊢ γ * 2⁻¹ + γ * 2⁻¹ = γ * (2⁻¹ + 4⁻¹) + γ * (2⁻¹ - 4⁻¹)
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:374:2: unsolved goals
case this
α β γ : ℝ
hinj : Function.Injective (realEntryLinearDetector α β γ)
A : ℝ := α - γ
hconstant : ¬(β = 0 ∧ A = 0)
⊢ ?m.141200

case neg
α β γ : ℝ
hinj : Function.Injective (realEntryLinearDetector α β γ)
A : ℝ := α - γ
hconstant : ¬(β = 0 ∧ A = 0)
this : ?m.141200 := ?this
⊢ False
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:374:8: unexpected token 'λ'; expected command
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:451:42: unsolved goals
α β γ : ℝ
h : ∀ (ρ₁ ρ₂ : FiniteRealDensity2), realEntryLinearDetector α β γ ρ₁ = realEntryLinearDetector α β γ ρ₂
⊢ |1 / 4| ≤ 1 / 2
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:453:40: unsolved goals
α β γ : ℝ
h : ∀ (ρ₁ ρ₂ : FiniteRealDensity2), realEntryLinearDetector α β γ ρ₁ = realEntryLinearDetector α β γ ρ₂
hdiag :
  realEntryLinearDetector α β γ densityStateA = realEntryLinearDetector α β γ (densityStateDiagonalShift (1 / 4) ⋯)
⊢ |1 / 4| ≤ 1 / 2
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:515:2: unsolved goals
case this
α β γ : ℝ
hinj : Function.Injective (blochBallLinearDetector α β γ)
hconstant : ¬(α = 0 ∧ β = 0)
⊢ ?m.141600

case neg
α β γ : ℝ
hinj : Function.Injective (blochBallLinearDetector α β γ)
hconstant : ¬(α = 0 ∧ β = 0)
this : ?m.141600 := ?this
⊢ False
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:515:8: unexpected token 'λ'; expected command
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:608:4: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Real.instDivInvMonoid', and it does not have executable code
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:646:4: type mismatch, term
  congrArg (fun x => (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) / 2 + x) hread
after simplification has type
  (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) / 2 +
      blochBallLinearDetector (p * r + q * s) (p * s - q * r) ((p ^ 2 + q ^ 2 - r ^ 2 - s ^ 2) / 2) ρ₁ =
    (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) / 2 +
      blochBallLinearDetector (p * r + q * s) (p * s - q * r) ((p ^ 2 + q ^ 2 - r ^ 2 - s ^ 2) / 2) ρ₂ : Prop
but is expected to have type
  blochBallLinearDetector (p * r + q * s) (p * s - q * r) ((p ^ 2 + q ^ 2 - r ^ 2 - s ^ 2) / 2) ρ₁ =
    blochBallLinearDetector (p * r + q * s) (p * s - q * r) ((p ^ 2 + q ^ 2 - r ^ 2 - s ^ 2) / 2) ρ₂ : Prop
warning: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:761:64: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:781:4: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Real.instDivInvMonoid', and it does not have executable code
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:812:4: no applicable extensionality theorem found for
  FiniteHermitianDensity2
error: .\.\.\.\CRPCRD\FiniteDensityReadout.lean:821:4: no applicable extensionality theorem found for
  FiniteBlochBallState
error: Lean exited with code 1
✖ [6689/6767] Building CRPCRD.FinitePointerCommutant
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
✖ [6691/6767] Building CRPCRD.FiniteRepeatableRecords
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteRepeatableRecords.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteRepeatableRecords.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteRepeatableRecords.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteRepeatableRecords.c --json
error: .\.\.\.\CRPCRD\FiniteRepeatableRecords.lean:26:2: unknown constant 'Complex.conj'
error: .\.\.\.\CRPCRD\FiniteRepeatableRecords.lean:26:27: unknown constant 'Complex.conj'
warning: .\.\.\.\CRPCRD\FiniteRepeatableRecords.lean:60:15: `Complex.abs` has been deprecated: use the norm instead
warning: .\.\.\.\CRPCRD\FiniteRepeatableRecords.lean:70:16: `Complex.abs` has been deprecated: use the norm instead
warning: .\.\.\.\CRPCRD\FiniteRepeatableRecords.lean:81:15: `Complex.abs` has been deprecated: use the norm instead
error: Lean exited with code 1
✖ [6692/6767] Building CRPCRD.FiniteBroadcastRecords
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteBroadcastRecords.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteBroadcastRecords.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteBroadcastRecords.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteBroadcastRecords.c --json
error: .\.\.\.\CRPCRD\FiniteBroadcastRecords.lean:32:8: unknown constant 'Complex.conj'
warning: .\.\.\.\CRPCRD\FiniteBroadcastRecords.lean:53:2: declaration uses 'sorry'
warning: .\.\.\.\CRPCRD\FiniteBroadcastRecords.lean:47:8: declaration uses 'sorry'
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
error: .\.\.\.\CRPCRD\FiniteBroadcastRecords.lean:199:12: unknown constant 'Complex.conj'
warning: .\.\.\.\CRPCRD\FiniteBroadcastRecords.lean:200:2: declaration uses 'sorry'
error: Lean exited with code 1
✖ [6693/6767] Building CRPCRD.FiniteFisherInformation
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteFisherInformation.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteFisherInformation.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteFisherInformation.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteFisherInformation.c --json
error: .\.\.\.\CRPCRD\FiniteFisherInformation.lean:23:4: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Real.instDivInvMonoid', and it does not have executable code
error: .\.\.\.\CRPCRD\FiniteFisherInformation.lean:44:4: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Real.instDivInvMonoid', and it does not have executable code
error: .\.\.\.\CRPCRD\FiniteFisherInformation.lean:49:4: failed to compile definition, compiler IR check failed at 'CRPCRD.finiteMomentumSecondMoment._lambda_1'. Error: depends on declaration 'CRPCRD.finiteLocalMomentumNormSq', which has no executable code; consider marking definition as 'noncomputable'
error: .\.\.\.\CRPCRD\FiniteFisherInformation.lean:54:4: failed to compile definition, compiler IR check failed at 'CRPCRD.finiteMomentumVariance'. Error: depends on declaration 'CRPCRD.finiteMomentumSecondMoment', which has no executable code; consider marking definition as 'noncomputable'
warning: .\.\.\.\CRPCRD\FiniteFisherInformation.lean:88:12: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
error: .\.\.\.\CRPCRD\FiniteFisherInformation.lean:136:14: no goals to be solved
error: Lean exited with code 1
✖ [6694/6767] Building CRPCRD.FiniteDecoherence
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteDecoherence.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteDecoherence.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteDecoherence.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteDecoherence.c --json
error: .\.\.\.\CRPCRD\FiniteDecoherence.lean:26:2: unknown constant 'Complex.conj'
error: .\.\.\.\CRPCRD\FiniteDecoherence.lean:26:27: unknown constant 'Complex.conj'
error: .\.\.\.\CRPCRD\FiniteDecoherence.lean:36:7: unknown constant 'Complex.conj'
warning: .\.\.\.\CRPCRD\FiniteDecoherence.lean:55:4: `Complex.abs` has been deprecated: use the norm instead
warning: .\.\.\.\CRPCRD\FiniteDecoherence.lean:56:6: `Complex.abs` has been deprecated: use the norm instead
warning: .\.\.\.\CRPCRD\FiniteDecoherence.lean:56:23: `Complex.abs` has been deprecated: use the norm instead
warning: .\.\.\.\CRPCRD\FiniteDecoherence.lean:57:8: `Complex.abs` has been deprecated: use the norm instead
error: .\.\.\.\CRPCRD\FiniteDecoherence.lean:60:4: unknown constant 'Complex.abs_mul'
error: .\.\.\.\CRPCRD\FiniteDecoherence.lean:57:54: unsolved goals
c0 c1 : ℂ
e0 e1 : FiniteApparatusState2
⊢ (‖sorry ()‖ = c1.abs ∨ c0 = 0) ∨ sorry () * e0.1 + sorry () * e0.2 = 0
warning: .\.\.\.\CRPCRD\FiniteDecoherence.lean:58:2: declaration uses 'sorry'
warning: .\.\.\.\CRPCRD\FiniteDecoherence.lean:58:2: declaration uses 'sorry'
warning: .\.\.\.\CRPCRD\FiniteDecoherence.lean:75:16: `Complex.abs` has been deprecated: use the norm instead
warning: .\.\.\.\CRPCRD\FiniteDecoherence.lean:76:4: `Complex.abs` has been deprecated: use the norm instead
warning: .\.\.\.\CRPCRD\FiniteDecoherence.lean:77:6: `Complex.abs` has been deprecated: use the norm instead
warning: .\.\.\.\CRPCRD\FiniteDecoherence.lean:77:23: `Complex.abs` has been deprecated: use the norm instead
error: .\.\.\.\CRPCRD\FiniteDecoherence.lean:80:17: failed to synthesize
  Lattice ℂ

Additional diagnostic information may be available using the `set_option diagnostics true` command.
error: .\.\.\.\CRPCRD\FiniteDecoherence.lean:80:33: failed to synthesize
  Lattice ℂ

Additional diagnostic information may be available using the `set_option diagnostics true` command.
error: Lean exited with code 1
✖ [6695/6767] Building CRPCRD.FiniteCCRObstruction
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteCCRObstruction.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteCCRObstruction.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteCCRObstruction.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteCCRObstruction.c --json
error: .\.\.\.\CRPCRD\FiniteCCRObstruction.lean:20:4: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Complex.instNormedAddCommGroup', and it does not have executable code
error: .\.\.\.\CRPCRD\FiniteCCRObstruction.lean:29:2: tactic 'simp' failed, nested error:
maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
error: Lean exited with code 1
✖ [6696/6767] Building CRPCRD.FinitePureKernel
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FinitePureKernel.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FinitePureKernel.olean -i .\.\.lake\build\lib\lean\CRPCRD\FinitePureKernel.ilean -c .\.\.lake\build\ir\CRPCRD\FinitePureKernel.c --json
error: .\.\.\.\CRPCRD\FinitePureKernel.lean:295:6: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
  ∑ x ∈ ?m.19393, (?m.19394 x - ?m.19395 x)
n : ℕ
ψ f : Fin n → ℝ
hunit : ∑ i, ψ i ^ 2 = 1
⊢ ∑ i, ψ i * (f i - pureKernelOperator ψ f i) = 0
error: .\.\.\.\CRPCRD\FinitePureKernel.lean:306:8: unknown constant 'Complex.conj'
error: .\.\.\.\CRPCRD\FinitePureKernel.lean:325:14: unknown constant 'Complex.conj'
error: .\.\.\.\CRPCRD\FinitePureKernel.lean:330:15: unknown constant 'Complex.conj'
error: .\.\.\.\CRPCRD\FinitePureKernel.lean:330:36: unknown constant 'Complex.conj'
error: .\.\.\.\CRPCRD\FinitePureKernel.lean:331:13: unknown constant 'Complex.conj'
error: .\.\.\.\CRPCRD\FinitePureKernel.lean:331:38: unknown constant 'Complex.conj'
error: .\.\.\.\CRPCRD\FinitePureKernel.lean:332:14: unknown constant 'Complex.conj'
warning: .\.\.\.\CRPCRD\FinitePureKernel.lean:328:2: declaration uses 'sorry'
error: .\.\.\.\CRPCRD\FinitePureKernel.lean:346:4: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Complex.instNormedAddCommGroup', and it does not have executable code
warning: .\.\.\.\CRPCRD\FinitePureKernel.lean:351:3: `Complex.abs` has been deprecated: use the norm instead
error: .\.\.\.\CRPCRD\FinitePureKernel.lean:351:21: unknown constant 'Complex.conj'
error: .\.\.\.\CRPCRD\FinitePureKernel.lean:350:4: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Complex.instNormedAddCommGroup', and it does not have executable code
warning: .\.\.\.\CRPCRD\FinitePureKernel.lean:354:8: declaration uses 'sorry'
error: Lean exited with code 1
✖ [6697/6767] Building CRPCRD.SingletUniqueness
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
✖ [6698/6767] Building CRPCRD.FiniteCHSHOperator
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
✖ [6699/6767] Building CRPCRD.FiniteVectorCalculus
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
✖ [6700/6767] Building CRPCRD.FiniteTwoPathInterference
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteTwoPathInterference.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteTwoPathInterference.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteTwoPathInterference.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteTwoPathInterference.c --json
error: .\.\.\.\CRPCRD\FiniteTwoPathInterference.lean:78:4: failed to compile definition, compiler IR check failed at 'CRPCRD.twoPathAnglePhase'. Error: depends on declaration 'Real.cos', which has no executable code; consider marking definition as 'noncomputable'
error: .\.\.\.\CRPCRD\FiniteTwoPathInterference.lean:117:11: function expected at
  darkFringeState
term has type
  ?m.1594
error: .\.\.\.\CRPCRD\FiniteTwoPathInterference.lean:119:6: unknown identifier 'darkFringeState_shifted_intensity_unitPhase'
error: .\.\.\.\CRPCRD\FiniteTwoPathInterference.lean:118:44: unsolved goals
x✝ : Sort u_1
darkFringeState : x✝
A δ : ℝ
⊢ Complex.normSq (twoPathReadout (twoPathPhaseShift (twoPathAnglePhase δ) sorry)) = 4 * A ^ 2 * Real.sin (δ / 2) ^ 2
error: .\.\.\.\CRPCRD\FiniteTwoPathInterference.lean:133:8: unknown identifier 'unitPhase_contrast_normSq'
error: .\.\.\.\CRPCRD\FiniteTwoPathInterference.lean:164:2: unsolved goals
case mp.intro.calc.step
δ : ℝ
n : ℤ
hn : ↑n * Real.pi = δ / 2
⊢ 2 * (↑n * Real.pi) = 2 * ↑n * Real.pi
error: .\.\.\.\CRPCRD\FiniteTwoPathInterference.lean:180:9: function expected at
  darkFringeState
term has type
  ?m.3706
error: .\.\.\.\CRPCRD\FiniteTwoPathInterference.lean:182:6: unknown identifier 'darkFringeState_shifted_readout_angle_ne_zero_iff'
error: .\.\.\.\CRPCRD\FiniteTwoPathInterference.lean:181:46: unsolved goals
x✝ : Sort u_1
darkFringeState : x✝
A δ : ℝ
hA : 0 < A
⊢ twoPathReadout (twoPathPhaseShift (twoPathAnglePhase δ) sorry) ≠ 0 ↔ ¬∃ n, δ = 2 * ↑n * Real.pi
error: .\.\.\.\CRPCRD\FiniteTwoPathInterference.lean:207:9: function expected at
  darkFringeState
term has type
  ?m.4392
error: .\.\.\.\CRPCRD\FiniteTwoPathInterference.lean:213:8: unknown identifier 'darkFringeState_shifted_readout'
error: .\.\.\.\CRPCRD\FiniteTwoPathInterference.lean:217:6: unknown identifier 'darkFringeState_shifted_intensity_angle_pos'
error: .\.\.\.\CRPCRD\FiniteTwoPathInterference.lean:231:13: function expected at
  darkFringeState
term has type
  ?m.5186
error: .\.\.\.\CRPCRD\FiniteTwoPathInterference.lean:231:37: unsolved goals
x✝ : Sort u_1
darkFringeState : x✝
A δ : ℝ
hA : 0 < A
hsin : Real.sin (δ / 2) ≠ 0
⊢ Sort ?u.5815

x✝ : Sort u_1
darkFringeState : x✝
A δ : ℝ
hA : 0 < A
hsin : Real.sin (δ / 2) ≠ 0
⊢ ?m.5816
error: .\.\.\.\CRPCRD\FiniteTwoPathInterference.lean:297:40: unsolved goals
A : ℝ
u : ℂ
⊢ A * A * Complex.normSq (1 - u) = A ^ 2 * Complex.normSq (1 - u)
error: .\.\.\.\CRPCRD\FiniteTwoPathInterference.lean:311:26: application type mismatch
  sub_ne_zero.mpr hu
argument
  hu
has type
  u ≠ 1 : Prop
but is expected to have type
  1 ≠ u : Prop
error: .\.\.\.\CRPCRD\FiniteTwoPathInterference.lean:332:17: unknown constant 'Complex.conj'
error: .\.\.\.\CRPCRD\FiniteTwoPathInterference.lean:349:17: unknown constant 'Complex.conj'
error: .\.\.\.\CRPCRD\FiniteTwoPathInterference.lean:349:45: unsolved goals
a b u : ℂ
hu : Complex.normSq u = 1
⊢ Complex.normSq a + Complex.normSq b + 2 * (a * (starRingEnd ℂ) (u * b)).re =
    Complex.normSq a + Complex.normSq b + 2 * (a * sorry).re
warning: .\.\.\.\CRPCRD\FiniteTwoPathInterference.lean:361:2: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
error: .\.\.\.\CRPCRD\FiniteTwoPathInterference.lean:380:44: application type mismatch
  sub_ne_zero.mpr hune
argument
  hune
has type
  u ≠ 1 : Prop
but is expected to have type
  1 ≠ u : Prop
error: .\.\.\.\CRPCRD\FiniteTwoPathInterference.lean:415:2: unsolved goals
case left
A : ℝ
hA : 0 < A
u : ℂ
hu : u ≠ 1
⊢ (darkFringeState A).1 + (darkFringeState A).2 = 0
error: .\.\.\.\CRPCRD\FiniteTwoPathInterference.lean:417:4: type mismatch
  darkFringeState_shifted_readout_ne_zero hA u hu
has type
  twoPathReadout (twoPathPhaseShift u (darkFringeState A)) ≠ 0 : Prop
but is expected to have type
  (twoPathPhaseShift u (darkFringeState A)).1 + (twoPathPhaseShift u (darkFringeState A)).2 ≠
    twoPathReadout (0, 0) : Prop
error: Lean exited with code 1
✖ [6701/6767] Building CRPCRD.FiniteWinding
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteWinding.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteWinding.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteWinding.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteWinding.c --json
info: .\.\.\.\CRPCRD\FiniteWinding.lean:33:6: Try this: ring_nf
error: .\.\.\.\CRPCRD\FiniteWinding.lean:31:14: unsolved goals
case succ
θ : ℕ → ℝ
n : ℕ
ih : finitePhaseIncrementSum θ n = θ n - θ 0
⊢ ∑ x ∈ Finset.range n, θ (1 + x) + θ (1 + n) + (-∑ x ∈ Finset.range n, θ x - θ n) = θ (1 + n) - θ 0
error: .\.\.\.\CRPCRD\FiniteWinding.lean:77:4: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Real.instDivInvMonoid', and it does not have executable code
error: .\.\.\.\CRPCRD\FiniteWinding.lean:154:6: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
  ∑ x ∈ ?m.2259, (?m.2261 x + ?m.2262 x)
θ φ : ℕ → ℝ
n : ℕ
⊢ ∑ i ∈ Finset.range n, ((fun i => θ i + φ i) (i + 1) - (fun i => θ i + φ i) i) =
    ∑ i ∈ Finset.range n, (θ (i + 1) - θ i) + ∑ i ∈ Finset.range n, (φ (i + 1) - φ i)
error: .\.\.\.\CRPCRD\FiniteWinding.lean:174:6: tactic 'rewrite' failed, did not find instance of the pattern in the target expression
  θ n - θ 0
θ : ℕ → ℝ
n : ℕ
m : ℤ
hθ : θ n - θ 0 = 2 * Real.pi * ↑m
⊢ -θ n - -θ 0 = 2 * Real.pi * ↑(-m)
error: .\.\.\.\CRPCRD\FiniteWinding.lean:219:2: type mismatch, term
  finitePhaseIncrementSum_eq_endpoint_difference (fun i => θ (start + i)) length
after simplification has type
  finitePhaseIncrementSum (fun i => θ (start + i)) length = θ (start + length) - θ start : Prop
but is expected to have type
  ∑ x ∈ Finset.range length, θ (start + (x + 1)) - ∑ x ∈ Finset.range length, θ (start + x) =
    θ (start + length) - θ start : Prop
error: .\.\.\.\CRPCRD\FiniteWinding.lean:279:4: type mismatch
  Eq.symm hsum
has type
  2 * Real.pi * ↑(m + k) = 2 * Real.pi * ↑total : Prop
but is expected to have type
  2 * Real.pi * ↑total = 2 * Real.pi * ↑(m + k) : Prop
error: .\.\.\.\CRPCRD\FiniteWinding.lean:310:4: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Real.instDivInvMonoid', and it does not have executable code
error: Lean exited with code 1
✖ [6702/6767] Building CRPCRD.FiniteStereoDisparity
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteStereoDisparity.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteStereoDisparity.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteStereoDisparity.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteStereoDisparity.c --json
error: .\.\.\.\CRPCRD\FiniteStereoDisparity.lean:19:4: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Real.instDivInvMonoid', and it does not have executable code
error: .\.\.\.\CRPCRD\FiniteStereoDisparity.lean:24:4: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Real.instDivInvMonoid', and it does not have executable code
error: .\.\.\.\CRPCRD\FiniteStereoDisparity.lean:28:4: failed to compile definition, compiler IR check failed at 'CRPCRD.stereoDisparity'. Error: depends on declaration 'CRPCRD.stereoLeftCoordinate', which has no executable code; consider marking definition as 'noncomputable'
error: .\.\.\.\CRPCRD\FiniteStereoDisparity.lean:33:4: failed to compile definition, compiler IR check failed at 'CRPCRD.stereoDisparityAfterExchange'. Error: depends on declaration 'CRPCRD.stereoRightCoordinate', which has no executable code; consider marking definition as 'noncomputable'
warning: .\.\.\.\CRPCRD\FiniteStereoDisparity.lean:43:2: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice
note: this linter can be disabled with `set_option linter.unnecessarySeqFocus false`
error: .\.\.\.\CRPCRD\FiniteStereoDisparity.lean:58:12: unexpected token 'λ'; expected ')'
warning: .\.\.\.\CRPCRD\FiniteStereoDisparity.lean:125:6: this tactic is never executed
note: this linter can be disabled with `set_option linter.unreachableTactic false`
warning: .\.\.\.\CRPCRD\FiniteStereoDisparity.lean:125:6: 'ring' tactic does nothing
note: this linter can be disabled with `set_option linter.unusedTactic false`
error: Lean exited with code 1
✖ [6704/6767] Building CRPCRD.FiniteNodalCreation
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
✖ [6708/6767] Building CRPCRD.FiniteContinuity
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
✖ [6739/6767] Building CRPCRD.ObservationKernel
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
✖ [6740/6767] Building CRPCRD.FiniteGeneratorFactorization
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\FiniteGeneratorFactorization.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\FiniteGeneratorFactorization.olean -i .\.\.lake\build\lib\lean\CRPCRD\FiniteGeneratorFactorization.ilean -c .\.\.lake\build\ir\CRPCRD\FiniteGeneratorFactorization.c --json
error: .\.\.\.\CRPCRD\FiniteGeneratorFactorization.lean:28:14: unexpected token 'ᵀ'; expected ')'
error: .\.\.\.\CRPCRD\FiniteGeneratorFactorization.lean:50:14: unexpected token 'ᵀ'; expected ')'
error: .\.\.\.\CRPCRD\FiniteGeneratorFactorization.lean:90:25: unsolved goals
n : ℕ
J K Ω : RealOperator n
hsquare : J * J = -1
hfactor : K = -J * Ω
⊢ - -1 * Ω = -(-1 * Ω)
error: Lean exited with code 1
✖ [6741/6767] Building CRPCRD.PairExchange
trace: .> LEAN_PATH=.\.\.lake/packages\Cli\.lake\build\lib\lean;.\.\.lake/packages\batteries\.lake\build\lib\lean;.\.\.lake/packages\Qq\.lake\build\lib\lean;.\.\.lake/packages\aesop\.lake\build\lib\lean;.\.\.lake/packages\proofwidgets\.lake\build\lib\lean;.\.\.lake/packages\importGraph\.lake\build\lib\lean;.\.\.lake/packages\LeanSearchClient\.lake\build\lib\lean;.\.\.lake/packages\plausible\.lake\build\lib\lean;.\.\.lake/packages\mathlib\.lake\build\lib\lean;.\.\.lake\build\lib\lean c:\Users\dien1\.elan\toolchains\leanprover--lean4---v4.19.0\bin\lean.exe .\.\.\.\CRPCRD\PairExchange.lean -R .\.\.\. -o .\.\.lake\build\lib\lean\CRPCRD\PairExchange.olean -i .\.\.lake\build\lib\lean\CRPCRD\PairExchange.ilean -c .\.\.lake\build\ir\CRPCRD\PairExchange.c --json
error: .\.\.\.\CRPCRD\PairExchange.lean:31:42: unsolved goals
x : RealPair
⊢ (-x.1, -x.2) = -x
error: .\.\.\.\CRPCRD\PairExchange.lean:109:2: no applicable extensionality theorem found for
  ℂ
error: .\.\.\.\CRPCRD\PairExchange.lean:135:4: failed to compile definition, compiler IR check failed at 'CRPCRD.pairExchangeFlow'. Error: depends on declaration 'Real.cos', which has no executable code; consider marking definition as 'noncomputable'
error: Lean exited with code 1
✖ [6745/6767] Building CRPCRD.CrossProduct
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
Some required builds logged failures:
- CRPCRD.FiniteObservationFiberClosure
- CRPCRD.GeneralCocycleGluing
- CRPCRD.GeneralOneFormPullback
- CRPCRD.GeneralTwoFormPullback
- CRPCRD.FinitePairwiseCocycleCounterexample
- CRPCRD.TypedLocalToGlobalClosure
- CRPCRD.GeneralSymmetricImplicitConnection
- CRPCRD.FiniteDimensionalOrthogonalUnit
- CRPCRD.FiniteDimensionalBranchWeightOneDimCounterexample
- CRPCRD.AbstractBranchWeightEquation
- CRPCRD.FiniteGeneralDimensionalStabilizer
- CRPCRD.FiniteFactorialPhaseContrast
- CRPCRD.FiniteAlternatingPairFactorizationGeneral
- CRPCRD.PhaseContrast
- CRPCRD.FiniteDimensionalIsometryExtension
- CRPCRD.FiniteStochasticEvolution
- CRPCRD.AnisotropicMemoryEstimate
- CRPCRD.FiniteSpectralSectors
- CRPCRD.FiniteNonlinearMemory
- CRPCRD.FiniteReturnEnergyLedger
- CRPCRD.FiniteBlockMemory
- CRPCRD.FiniteCurvatureEnergy
- CRPCRD.FiniteGaugeCovariantDerivative
- CRPCRD.FinitePullbackConnection
- CRPCRD.GaugeTransport
- CRPCRD.FiniteDiagonalDensity
- CRPCRD.FiniteOverlapGluing
- CRPCRD.FiniteComplexPositiveKernel
- CRPCRD.FiniteGramKernel
- CRPCRD.FiniteDensityReadout
- CRPCRD.FinitePointerCommutant
- CRPCRD.AbstractRepeatableRecords
- CRPCRD.FiniteRepeatableRecords
- CRPCRD.FiniteBroadcastRecords
- CRPCRD.FiniteFisherInformation
- CRPCRD.FiniteDecoherence
- CRPCRD.FiniteCCRObstruction
- CRPCRD.FinitePureKernel
- CRPCRD.SingletUniqueness
- CRPCRD.FiniteCHSHOperator
- CRPCRD.FiniteVectorCalculus
- CRPCRD.FiniteTwoPathInterference
- CRPCRD.FiniteWinding
- CRPCRD.FiniteStereoDisparity
- CRPCRD.FiniteNodalCreation
- CRPCRD.FiniteContinuity
- CRPCRD.ObservationKernel
- CRPCRD.FiniteGeneratorFactorization
- CRPCRD.PairExchange
- CRPCRD.CrossProduct
error: build failed