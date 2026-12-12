import Mathlib

/-!
# Typed local-to-global CRD updates

A type-explicit formalization of the state transition in equation
(120) and the type-compatibility clauses of Definition 12.1 in
"Omnidirectional Complementary Relational Dynamics".

The extraction, promotion, optional embedding, and next evolution
are separate declared maps. The type of the evolution input is the
embedding target, so a promoted object cannot be passed to an
incompatible evolution by accident. Equivariance of each stage
implies equivariance of the complete update.

This is an abstract typed composition result. It does not construct
a particular physical kernel, prove existence of a promotion map,
or establish the analytic well-posedness of a chosen evolution.
-/

namespace CRPCRD.Omnidirectional

/-- A local-to-global CRD update with all intermediate state types
and conversion maps declared explicitly. The common group action
represents an allowed change of local frame. -/
structure TypedClosedCRD (G X K Y E : Type*)
    [Group G]
    [MulAction G X] [MulAction G K]
    [MulAction G Y] [MulAction G E] where
  /-- Extract the relational kernel from the current state. -/
  extract : X → K
  /-- Promote the extracted kernel to a later relational state. -/
  promote : K → Y
  /-- Embed the promoted state into the declared evolution domain. -/
  embed : Y → E
  /-- Evolve from the declared input type back to the CRD state type. -/
  evolve : E → X
  extract_covariant : ∀ (g : G) (x : X), extract (g • x) = g • extract x
  promote_covariant : ∀ (g : G) (k : K), promote (g • k) = g • promote k
  embed_covariant : ∀ (g : G) (y : Y), embed (g • y) = g • embed y
  evolve_covariant : ∀ (g : G) (e : E), evolve (g • e) = g • evolve e

namespace TypedClosedCRD

variable {G X K Y E : Type*} [Group G]
  [MulAction G X] [MulAction G K]
  [MulAction G Y] [MulAction G E]

/-- The complete one-step update, with no implicit conversion
between the promoted state and the evolution input. -/
def step (C : TypedClosedCRD G X K Y E) : X → X :=
  fun x => C.evolve (C.embed (C.promote (C.extract x)))

/-- Every intermediate stage of the update is represented by a
well-typed function composition. -/
theorem step_eq_comp (C : TypedClosedCRD G X K Y E) :
    C.step = C.evolve ∘ C.embed ∘ C.promote ∘ C.extract := by
  rfl

/-- The complete update is covariant whenever extraction,
promotion, embedding, and evolution are each covariant. -/
theorem step_covariant (C : TypedClosedCRD G X K Y E)
    (g : G) (x : X) :
    C.step (g • x) = g • C.step x := by
  simp only [step, C.extract_covariant, C.promote_covariant,
    C.embed_covariant, C.evolve_covariant]

/-- Construct a closed update when the promoted state is already
the evolution input type. The embedding is then the identity. -/
def direct (extract : X → K) (promote : K → Y) (evolve : Y → X)
    (hExtract : ∀ (g : G) (x : X), extract (g • x) = g • extract x)
    (hPromote : ∀ (g : G) (k : K), promote (g • k) = g • promote k)
    (hEvolve : ∀ (g : G) (y : Y), evolve (g • y) = g • evolve y) :
    TypedClosedCRD G X K Y Y where
  extract := extract
  promote := promote
  embed := id
  evolve := evolve
  extract_covariant := hExtract
  promote_covariant := hPromote
  embed_covariant := by intro g y; rfl
  evolve_covariant := hEvolve

end TypedClosedCRD

end CRPCRD.Omnidirectional
