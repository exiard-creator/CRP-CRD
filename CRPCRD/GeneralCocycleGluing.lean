import Mathlib

/-!
# Arbitrary-index transition cocycles and reference trivialization

An algebraic extension of the finite patch calculation related to
Proposition 4.4 of "Omnidirectional Complementary Relational Dynamics".

The index type is arbitrary (not necessarily finite). A group-valued
transition system satisfying the exact composition law is determined
by its transitions to one reference index and therefore has a
coboundary factorization. Local representatives compatible with the
transitions are reconstructed from their value at the reference index.

This is a pointwise algebraic statement. It does not construct an open
cover, continuous transition functions, a topological line bundle, or
a sheaf gluing theorem.
-/

namespace CRPCRD.Omnidirectional

variable {I G : Type*} [Group G]

/-- A transition cocycle on an arbitrary index type factors through
any chosen reference index. The composition convention is
g(i,j) * g(j,k) = g(i,k). -/
theorem generalTransitionCocycle_reference_factorization
    (g : I → I → G)
    (hcomp : ∀ i j k, g i j * g j k = g i k)
    (r i j : I) :
    g i j = g i r * (g j r)⁻¹ := by
  calc
    g i j = (g i j * g j r) * (g j r)⁻¹ := by group
    _ = g i r * (g j r)⁻¹ := by rw [hcomp i j r]

/-- Every diagonal transition is the identity when the transition
system satisfies the cocycle composition law. -/
theorem generalTransitionCocycle_diagonal
    (g : I → I → G)
    (hcomp : ∀ i j k, g i j * g j k = g i k)
    (i : I) :
    g i i = 1 := by
  have h := hcomp i i i
  have h' : g i i * g i i = g i i * 1 := by simpa using h
  exact mul_left_cancel h'

/-- Oppositely oriented transitions are mutual inverses. -/
theorem generalTransitionCocycle_reverse
    (g : I → I → G)
    (hcomp : ∀ i j k, g i j * g j k = g i k)
    (i j : I) :
    g i j * g j i = 1 := by
  calc
    g i j * g j i = g i i := hcomp i j i
    _ = 1 := generalTransitionCocycle_diagonal g hcomp i

/-- A compatible family of local representatives is determined by
its representative at any chosen reference index. -/
theorem generalLocalRepresentatives_reference_reconstruction
    (g : I → I → G) (s : I → G)
    (hsection : ∀ i j, s i = g i j * s j)
    (r i : I) :
    s i = g i r * s r :=
  hsection i r

/-- The reference factorization and local-section reconstruction hold
together for an arbitrary index type. -/
theorem generalTransitionCocycle_and_section_reconstruction
    (g : I → I → G) (s : I → G)
    (hcomp : ∀ i j k, g i j * g j k = g i k)
    (hsection : ∀ i j, s i = g i j * s j)
    (r i j : I) :
    g i j = g i r * (g j r)⁻¹ ∧
      s i = g i r * s r :=
  ⟨generalTransitionCocycle_reference_factorization g hcomp r i j,
    generalLocalRepresentatives_reference_reconstruction g s hsection r i⟩



/-- The reverse-oriented transition product is also the identity. -/
theorem generalTransitionCocycle_reverse_left
    (g : I → I → G)
    (hcomp : ∀ i j k, g i j * g j k = g i k)
    (i j : I) :
    g j i * g i j = 1 := by
  calc
    g j i * g i j = g j j := hcomp j i j
    _ = 1 := generalTransitionCocycle_diagonal g hcomp j

/-- Two compatible local representative families agreeing at one
reference index agree at every index. -/
theorem generalLocalRepresentatives_unique_of_reference
    (g : I → I → G) (s t : I → G)
    (hs : ∀ i j, s i = g i j * s j)
    (ht : ∀ i j, t i = g i j * t j)
    (r : I) (href : s r = t r) :
    ∀ i, s i = t i := by
  intro i
  rw [hs i r, ht i r, href]


/-- A reference-index potential whose pairwise ratios recover every
transition in the cocycle. -/
def generalTransitionReferencePotential
    (g : I → I → G) (r : I) : I → G :=
  fun i => g i r

/-- Every transition is the ordered ratio of the two values of the
reference-index potential. -/
theorem generalTransitionCocycle_potential_representation
    (g : I → I → G)
    (hcomp : ∀ i j k, g i j * g j k = g i k)
    (r i j : I) :
    g i j =
      generalTransitionReferencePotential g r i *
        (generalTransitionReferencePotential g r j)⁻¹ :=
  generalTransitionCocycle_reference_factorization g hcomp r i j

/-- A transition system built from a vertex potential automatically
satisfies the cocycle composition law. -/
theorem generalTransitionPotential_satisfies_cocycle
    (p : I → G) (i j k : I) :
    (p i * (p j)⁻¹) * (p j * (p k)⁻¹) =
      p i * (p k)⁻¹ := by
  group

/-- Two potentials representing the same transition system differ
by one common right factor, independent of the index. -/
theorem generalTransitionPotential_unique_up_to_right_factor
    (p q : I → G)
    (hrep : ∀ i j, p i * (p j)⁻¹ = q i * (q j)⁻¹)
    (r i : I) :
    q i = p i * ((p r)⁻¹ * q r) := by
  calc
    q i = (q i * (q r)⁻¹) * q r := by group
    _ = (p i * (p r)⁻¹) * q r := by rw [← hrep i r]
    _ = p i * ((p r)⁻¹ * q r) := by group

/-- Changing the reference index changes the potential only by a
common right factor. -/
theorem generalTransitionReferencePotential_change_reference
    (g : I → I → G)
    (hcomp : ∀ i j k, g i j * g j k = g i k)
    (r s i : I) :
    generalTransitionReferencePotential g s i =
      generalTransitionReferencePotential g r i * g r s := by
  simpa [generalTransitionReferencePotential] using (hcomp i r s).symm

end CRPCRD.Omnidirectional
