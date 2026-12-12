import Mathlib

/-!
# Typed global update architecture

A type-level finite encoding of the promoted update composition in
Proposition 12.2 and Corollary 15.1 of
"Omnidirectional Complementary Relational Dynamics".

The data are explicitly typed as observation, promotion,
re-insertion, and state evolution maps. Their composition therefore
has state space X as its codomain. This records the typed architecture;
it does not prove existence of the physical maps or global analytic
well-posedness.
-/

namespace CRPCRD.Omnidirectional

/--
Typed data required to compose an observation-driven global update:
X is the state space, E the external input, D the observed data
space, and Y the promoted/reconstructed data space.
-/
structure TypedGlobalCRD (X E D Y : Type*) where
  observe : X → E → D
  promote : D → Y
  reinsert : X → Y → X
  evolve : ℝ → X → X

/-- The promoted global update, with its codomain fixed to the state space. -/
def typedGlobalUpdate
    {X E D Y : Type*} (A : TypedGlobalCRD X E D Y)
    (Δt : ℝ) : X → E → X :=
  fun x e =>
    A.evolve Δt (A.reinsert x (A.promote (A.observe x e)))

/-- The global update is exactly the typed composition of its four maps. -/
theorem typedGlobalUpdate_factorization
    {X E D Y : Type*} (A : TypedGlobalCRD X E D Y)
    (Δt : ℝ) (x : X) (e : E) :
    typedGlobalUpdate A Δt x e =
      A.evolve Δt (A.reinsert x (A.promote (A.observe x e))) := rfl

/-- The update always returns a state in X, by construction of the map types. -/
theorem typedGlobalUpdate_closed
    {X E D Y : Type*} (A : TypedGlobalCRD X E D Y)
    (Δt : ℝ) (x : X) (e : E) :
    ∃ x' : X, typedGlobalUpdate A Δt x e = x' :=
  ⟨typedGlobalUpdate A Δt x e, rfl⟩

end CRPCRD.Omnidirectional
