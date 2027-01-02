import Mathlib
import CRPCRD.FinitePullbackConnection

/-!
# Finite discrete holonomy feedback identity

A finite-path, additive analogue of Proposition 22.23 in
"Complementary Relational Dynamics and Three-Dimensional Closure".

The edgewise connection velocity is decomposed into a curvature-damping
term, a returned-source term, and an exact temporal-gauge term. Along a
closed finite path the exact term telescopes to zero, leaving the
damping and source contributions to the instantaneous loop rate.

The affine-in-time corollary is an exact finite-dimensional model.
It is not a theorem about smooth continuum solutions, differential
forms, Taylor remainders for the PDE, or physical interferometric
holonomy. As in the paper, interpreting the connection integral as an
observable phase is an additional operational assumption.
-/

namespace CRPCRD.Omnidirectional

/-- Edgewise velocity of a finite discrete connection, including an
exact temporal-gauge contribution. -/
def finiteHolonomyFeedbackVelocity
    {V : Type*} (η coupling : ℝ)
    (damping returned : DiscreteConnection V)
    (Φ : DiscreteGaugeParameter V) : DiscreteConnection V :=
  fun i j =>
    -η * damping i j + coupling * returned i j +
      discreteGaugeDifferential Φ i j

/-- The integral of an exact vertex differential along a finite path
is its endpoint value minus its starting value. -/
theorem discretePathIntegral_exact
    {V : Type*} (Φ : DiscreteGaugeParameter V)
    (start : V) (vertices : List V) :
    discretePathIntegral
      (fun i j => discreteGaugeDifferential Φ i j) start vertices =
        Φ (discretePathEndpoint start vertices) - Φ start := by
  induction vertices generalizing start with
  | nil =>
      simp [discretePathIntegral, discretePathEndpoint]
  | cons next rest ih =>
      change (Φ next - Φ start) +
        discretePathIntegral (fun i j => discreteGaugeDifferential Φ i j)
          next rest =
        Φ (discretePathEndpoint next rest) - Φ start
      rw [ih]
      ring

/-- Additive path transport is linear in the edge cochain. -/
theorem discretePathIntegral_add
    {V : Type*} (A B : DiscreteConnection V)
    (start : V) (vertices : List V) :
    discretePathIntegral (fun i j => A i j + B i j) start vertices =
      discretePathIntegral A start vertices +
        discretePathIntegral B start vertices := by
  induction vertices generalizing start with
  | nil => simp [discretePathIntegral]
  | cons next rest ih =>
      simp [discretePathIntegral, ih]
      ring

/-- Additive path transport respects scalar multiplication. -/
theorem discretePathIntegral_smul
    {V : Type*} (c : ℝ) (A : DiscreteConnection V)
    (start : V) (vertices : List V) :
    discretePathIntegral (fun i j => c * A i j) start vertices =
      c * discretePathIntegral A start vertices := by
  induction vertices generalizing start with
  | nil => simp [discretePathIntegral]
  | cons next rest ih =>
      simp [discretePathIntegral, ih]
      ring

/-- The exact temporal-gauge term makes no contribution to a closed
finite-loop integral. -/
theorem discretePathIntegral_exact_closed
    {V : Type*} (Φ : DiscreteGaugeParameter V)
    (start : V) (vertices : List V)
    (hclosed : discretePathEndpoint start vertices = start) :
    discretePathIntegral
      (fun i j => discreteGaugeDifferential Φ i j) start vertices = 0 := by
  rw [discretePathIntegral_exact, hclosed]
  ring

/-- Finite closed-loop feedback identity: the exact temporal-gauge
term cancels, so the loop rate contains only damping and returned
source terms. This is the discrete algebraic counterpart of (272). -/
theorem finiteHolonomyFeedback_closed_rate
    {V : Type*} (η coupling : ℝ)
    (damping returned : DiscreteConnection V)
    (Φ : DiscreteGaugeParameter V)
    (start : V) (vertices : List V)
    (hclosed : discretePathEndpoint start vertices = start) :
    discretePathIntegral
      (finiteHolonomyFeedbackVelocity η coupling damping returned Φ)
      start vertices =
      -η * discretePathIntegral damping start vertices +
        coupling * discretePathIntegral returned start vertices := by
  unfold finiteHolonomyFeedbackVelocity
  rw [discretePathIntegral_add
      (fun i j => -η * damping i j + coupling * returned i j)
      (fun i j => discreteGaugeDifferential Φ i j) start vertices]
  rw [discretePathIntegral_add
      (fun i j => -η * damping i j)
      (fun i j => coupling * returned i j) start vertices]
  rw [discretePathIntegral_smul (-η) damping start vertices,
    discretePathIntegral_smul coupling returned start vertices,
    discretePathIntegral_exact_closed Φ start vertices hclosed]
  ring

/-- A connection evolving affinely with the finite feedback velocity. -/
def finiteAffineConnection
    {V : Type*} (A₀ velocity : DiscreteConnection V)
    (t : ℝ) : DiscreteConnection V :=
  fun i j => A₀ i j + t * velocity i j

/-- The change of finite loop phase in the affine model is time times
the instantaneous loop rate. -/
theorem finiteAffineHolonomy_increment
    {V : Type*} (A₀ velocity : DiscreteConnection V)
    (start : V) (vertices : List V) (τ : ℝ) :
    discretePathIntegral (finiteAffineConnection A₀ velocity τ)
        start vertices -
      discretePathIntegral (finiteAffineConnection A₀ velocity 0)
        start vertices =
      τ * discretePathIntegral velocity start vertices := by
  change
    discretePathIntegral
      (fun i j => A₀ i j + τ * velocity i j) start vertices -
    discretePathIntegral
      (fun i j => A₀ i j + 0 * velocity i j) start vertices =
      τ * discretePathIntegral velocity start vertices
  rw [discretePathIntegral_add
      A₀ (fun i j => τ * velocity i j) start vertices,
    discretePathIntegral_add
      A₀ (fun i j => 0 * velocity i j) start vertices,
    discretePathIntegral_smul τ velocity start vertices]
  have hz : discretePathIntegral (fun _ _ => 0) start vertices = 0 := by
    induction vertices generalizing start with
    | nil => simp [discretePathIntegral]
    | cons next rest ih => simp [discretePathIntegral, ih]
  simp [hz]


/-- Exact finite-time U(1) holonomy evolution for an affine
connection: along any finite path, the holonomy at time τ is the
initial holonomy multiplied by the exponential of τ times the
velocity's path integral. No closed-loop or antisymmetry assumption
is needed. -/
theorem finiteAffineHolonomy_evolution
    {V : Type*} (A₀ velocity : DiscreteConnection V)
    (start : V) (vertices : List V) (τ : ℝ) :
    discretePathHolonomy (finiteAffineConnection A₀ velocity τ)
        start vertices =
      Complex.exp
        (Complex.I *
          ((τ * discretePathIntegral velocity start vertices : ℝ) : ℂ)) *
        discretePathHolonomy A₀ start vertices := by
  have hbase :
      discretePathIntegral (finiteAffineConnection A₀ velocity 0)
        start vertices =
      discretePathIntegral A₀ start vertices := by
    congr 1
    funext i j
    simp [finiteAffineConnection]
  have hinc := finiteAffineHolonomy_increment A₀ velocity
    start vertices τ
  rw [hbase] at hinc
  have hreal :
      discretePathIntegral (finiteAffineConnection A₀ velocity τ)
          start vertices =
        discretePathIntegral A₀ start vertices +
          τ * discretePathIntegral velocity start vertices := by
    linarith
  unfold discretePathHolonomy
  have hcomplex :
      Complex.I *
          ((discretePathIntegral
            (finiteAffineConnection A₀ velocity τ) start vertices : ℝ) : ℂ) =
        Complex.I *
            (discretePathIntegral A₀ start vertices : ℂ) +
          Complex.I *
            ((τ * discretePathIntegral velocity start vertices : ℝ) : ℂ) := by
    rw [hreal]
    push_cast
    ring
  rw [hcomplex, Complex.exp_add]
  ring

/-- Exact closed-loop U(1) evolution under finite holonomy feedback.
For a closed path, the temporal-gauge differential cancels from the
loop integral, so the affine-time holonomy is governed only by the
damping and returned-source circulations. The formula combines the
finite affine evolution law with the closed-loop feedback identity. -/
theorem finiteHolonomyFeedback_closed_holonomy_evolution
    {V : Type*} (A₀ damping returned : DiscreteConnection V)
    (Φ : DiscreteGaugeParameter V)
    (start : V) (vertices : List V) (τ η coupling : ℝ)
    (hclosed : discretePathEndpoint start vertices = start) :
    discretePathHolonomy
        (finiteAffineConnection A₀
          (finiteHolonomyFeedbackVelocity η coupling damping returned Φ) τ)
        start vertices =
      Complex.exp
        (Complex.I *
          ((τ *
            (-η * discretePathIntegral damping start vertices +
              coupling * discretePathIntegral returned start vertices) : ℝ) : ℂ)) *
        discretePathHolonomy A₀ start vertices := by
  rw [finiteAffineHolonomy_evolution]
  rw [finiteHolonomyFeedback_closed_rate η coupling damping returned Φ
    start vertices hclosed]

/-- Pairing the closed-loop affine holonomies with opposite
returned-source couplings cancels the source contribution exactly.
The product isolates twice the damping circulation and is independent
of the temporal-gauge potential and of the sign of the source coupling.
This is a finite source-parity identity, not a continuum evolution law. -/
theorem finiteHolonomyFeedback_source_pair_product
    {V : Type*} (A₀ damping returned : DiscreteConnection V)
    (Φ : DiscreteGaugeParameter V)
    (start : V) (vertices : List V) (τ η coupling : ℝ)
    (hclosed : discretePathEndpoint start vertices = start) :
    discretePathHolonomy
        (finiteAffineConnection A₀
          (finiteHolonomyFeedbackVelocity η coupling damping returned Φ) τ)
        start vertices *
      discretePathHolonomy
        (finiteAffineConnection A₀
          (finiteHolonomyFeedbackVelocity η (-coupling) damping returned Φ) τ)
        start vertices =
      Complex.exp
        (Complex.I *
          ((τ * (-2 * η * discretePathIntegral damping start vertices) : ℝ) : ℂ)) *
        (discretePathHolonomy A₀ start vertices) ^ 2 := by
  have hplus := finiteAffineHolonomy_evolution A₀
    (finiteHolonomyFeedbackVelocity η coupling damping returned Φ)
    start vertices τ
  have hminus := finiteAffineHolonomy_evolution A₀
    (finiteHolonomyFeedbackVelocity η (-coupling) damping returned Φ)
    start vertices τ
  rw [finiteHolonomyFeedback_closed_rate η coupling damping returned Φ
    start vertices hclosed] at hplus
  rw [finiteHolonomyFeedback_closed_rate η (-coupling) damping returned Φ
    start vertices hclosed] at hminus
  rw [hplus, hminus]
  let d := discretePathIntegral damping start vertices
  let r := discretePathIntegral returned start vertices
  have hphase :
      Complex.I * (((τ * (-η * d + coupling * r) : ℝ) : ℂ)) +
        Complex.I * (((τ * (-η * d + -coupling * r) : ℝ) : ℂ)) =
      Complex.I * (((τ * (-2 * η * d) : ℝ) : ℂ)) := by
    push_cast
    ring
  calc
    (Complex.exp
          (Complex.I * (((τ * (-η * d + coupling * r) : ℝ) : ℂ))) *
        discretePathHolonomy A₀ start vertices) *
      (Complex.exp
          (Complex.I * (((τ * (-η * d + -coupling * r) : ℝ) : ℂ))) *
        discretePathHolonomy A₀ start vertices) =
      (Complex.exp
          (Complex.I * (((τ * (-η * d + coupling * r) : ℝ) : ℂ))) *
        Complex.exp
          (Complex.I * (((τ * (-η * d + -coupling * r) : ℝ) : ℂ)))) *
        (discretePathHolonomy A₀ start vertices) ^ 2 := by
          ring
    _ = (Complex.exp
          (Complex.I * (((τ * (-η * d + coupling * r) : ℝ) : ℂ)) +
            Complex.I * (((τ * (-η * d + -coupling * r) : ℝ) : ℂ)))) *
        (discretePathHolonomy A₀ start vertices) ^ 2 := by
          rw [← Complex.exp_add]
    _ = Complex.exp
          (Complex.I * (((τ * (-2 * η * d) : ℝ) : ℂ))) *
        (discretePathHolonomy A₀ start vertices) ^ 2 := by
          rw [hphase]

/-- Product law for two independently chosen returned-source
couplings on the same closed finite loop. Their source circulations add
in the exponent, while the common initial holonomy is squared. This
extends the opposite-coupling cancellation identity without requiring
the two couplings to be negatives of one another.

**Assumptions:** an arbitrary finite vertex type, discrete connection
cochains, a finite closed path, real damping and two real source
couplings. No curvature, positivity, or nonvanishing assumption is
required. -/
theorem finiteHolonomyFeedback_two_coupling_product
    {V : Type*} (A₀ damping returned : DiscreteConnection V)
    (Φ : DiscreteGaugeParameter V)
    (start : V) (vertices : List V) (τ η coupling₁ coupling₂ : ℝ)
    (hclosed : discretePathEndpoint start vertices = start) :
    discretePathHolonomy
        (finiteAffineConnection A₀
          (finiteHolonomyFeedbackVelocity η coupling₁ damping returned Φ) τ)
        start vertices *
      discretePathHolonomy
        (finiteAffineConnection A₀
          (finiteHolonomyFeedbackVelocity η coupling₂ damping returned Φ) τ)
        start vertices =
      Complex.exp
        (Complex.I *
          ((τ *
            (-2 * η * discretePathIntegral damping start vertices +
              (coupling₁ + coupling₂) *
                discretePathIntegral returned start vertices) : ℝ) : ℂ)) *
        (discretePathHolonomy A₀ start vertices) ^ 2 := by
  have h₁ := finiteAffineHolonomy_evolution A₀
    (finiteHolonomyFeedbackVelocity η coupling₁ damping returned Φ)
    start vertices τ
  have h₂ := finiteAffineHolonomy_evolution A₀
    (finiteHolonomyFeedbackVelocity η coupling₂ damping returned Φ)
    start vertices τ
  rw [finiteHolonomyFeedback_closed_rate η coupling₁ damping returned Φ
    start vertices hclosed] at h₁
  rw [finiteHolonomyFeedback_closed_rate η coupling₂ damping returned Φ
    start vertices hclosed] at h₂
  rw [h₁, h₂]
  let d := discretePathIntegral damping start vertices
  let r := discretePathIntegral returned start vertices
  have hphase :
      Complex.I * (((τ * (-η * d + coupling₁ * r) : ℝ) : ℂ)) +
        Complex.I * (((τ * (-η * d + coupling₂ * r) : ℝ) : ℂ)) =
      Complex.I *
        (((τ * (-2 * η * d + (coupling₁ + coupling₂) * r) : ℝ) : ℂ)) := by
    push_cast
    ring
  calc
    (Complex.exp
          (Complex.I * (((τ * (-η * d + coupling₁ * r) : ℝ) : ℂ))) *
        discretePathHolonomy A₀ start vertices) *
      (Complex.exp
          (Complex.I * (((τ * (-η * d + coupling₂ * r) : ℝ) : ℂ))) *
        discretePathHolonomy A₀ start vertices) =
      (Complex.exp
          (Complex.I * (((τ * (-η * d + coupling₁ * r) : ℝ) : ℂ))) *
        Complex.exp
          (Complex.I * (((τ * (-η * d + coupling₂ * r) : ℝ) : ℂ)))) *
        (discretePathHolonomy A₀ start vertices) ^ 2 := by
          ring
    _ =
      Complex.exp
        (Complex.I * (((τ * (-η * d + coupling₁ * r) : ℝ) : ℂ)) +
          Complex.I * (((τ * (-η * d + coupling₂ * r) : ℝ) : ℂ))) *
        (discretePathHolonomy A₀ start vertices) ^ 2 := by
          rw [← Complex.exp_add]
    _ =
      Complex.exp
        (Complex.I *
          (((τ * (-2 * η * d + (coupling₁ + coupling₂) * r) : ℝ) : ℂ))) *
        (discretePathHolonomy A₀ start vertices) ^ 2 := by
          rw [hphase]

/-- In the affine finite model, the closed-loop phase increment is
independent of the damping coefficient when the initial discrete
curvature is zero only if the chosen damping cochain itself vanishes.
This explicit premise prevents conflating zero curvature with zero
codifferential in an arbitrary discrete model. -/
theorem finiteAffineHolonomy_increment_zero_damping
    {V : Type*} (A₀ damping returned : DiscreteConnection V)
    (Φ : DiscreteGaugeParameter V)
    (start : V) (vertices : List V) (τ η coupling : ℝ)
    (hclosed : discretePathEndpoint start vertices = start)
    (hdamping : discretePathIntegral damping start vertices = 0) :
    discretePathIntegral
        (finiteAffineConnection A₀
          (finiteHolonomyFeedbackVelocity η coupling damping returned Φ) τ)
        start vertices -
      discretePathIntegral A₀ start vertices =
        coupling * τ * discretePathIntegral returned start vertices := by
  have hinc := finiteAffineHolonomy_increment A₀
    (finiteHolonomyFeedbackVelocity η coupling damping returned Φ)
    start vertices τ
  have hzero : finiteAffineConnection A₀
      (finiteHolonomyFeedbackVelocity η coupling damping returned Φ) 0 = A₀ := by
    funext i j
    simp [finiteAffineConnection]
  rw [hzero] at hinc
  have hinc' :
      discretePathIntegral
        (finiteAffineConnection A₀
          (finiteHolonomyFeedbackVelocity η coupling damping returned Φ) τ)
        start vertices - discretePathIntegral A₀ start vertices =
      τ * discretePathIntegral
        (finiteHolonomyFeedbackVelocity η coupling damping returned Φ)
        start vertices := hinc
  rw [hinc']
  rw [finiteHolonomyFeedback_closed_rate η coupling damping returned Φ
    start vertices hclosed]
  rw [hdamping]
  ring

/-- Reversing the returned source reverses its contribution to the
closed-loop rate while leaving the damping contribution unchanged. -/
theorem finiteHolonomyFeedback_source_reversal
    {V : Type*} (η coupling : ℝ)
    (damping returned : DiscreteConnection V)
    (Φ : DiscreteGaugeParameter V)
    (start : V) (vertices : List V)
    (hclosed : discretePathEndpoint start vertices = start) :
    discretePathIntegral
      (finiteHolonomyFeedbackVelocity η coupling damping
        (fun i j => -returned i j) Φ) start vertices =
      -η * discretePathIntegral damping start vertices -
        coupling * discretePathIntegral returned start vertices := by
  rw [finiteHolonomyFeedback_closed_rate η coupling damping
    (fun i j => -returned i j) Φ start vertices hclosed]
  have hneg :
      discretePathIntegral (fun i j => -returned i j) start vertices =
        -discretePathIntegral returned start vertices := by
    simpa using
      (discretePathIntegral_smul (-1) returned start vertices)
  rw [hneg]
  ring

/-- A closed-loop null control: if the returned source has zero
integral on the selected loop, its contribution to the loop rate
vanishes, independently of the coupling coefficient. -/
theorem finiteHolonomyFeedback_null_control
    {V : Type*} (η coupling : ℝ)
    (damping returned : DiscreteConnection V)
    (Φ : DiscreteGaugeParameter V)
    (start : V) (vertices : List V)
    (hclosed : discretePathEndpoint start vertices = start)
    (hnull : discretePathIntegral returned start vertices = 0) :
    discretePathIntegral
      (finiteHolonomyFeedbackVelocity η coupling damping returned Φ)
      start vertices =
      -η * discretePathIntegral damping start vertices := by
  rw [finiteHolonomyFeedback_closed_rate η coupling damping returned Φ
    start vertices hclosed, hnull]
  ring


/-- Product law for an arbitrary finite family of returned-source
couplings on one closed finite loop. The damping circulation is
accumulated once per member, while the independently chosen source
couplings add in the total phase. Thus the two-coupling product law
extends to a genuinely finite ensemble without imposing a sign or
nonvanishing condition on any coupling.

**Assumptions:** a finite index set, a finite closed path, and real
damping and source couplings. -/
theorem finiteHolonomyFeedback_finite_coupling_product
    {V ι : Type*} [DecidableEq ι]
    (A₀ damping returned : DiscreteConnection V)
    (Φ : DiscreteGaugeParameter V)
    (start : V) (vertices : List V) (τ η : ℝ)
    (s : Finset ι) (coupling : ι → ℝ)
    (hclosed : discretePathEndpoint start vertices = start) :
    (∏ k ∈ s,
      discretePathHolonomy
        (finiteAffineConnection A₀
          (finiteHolonomyFeedbackVelocity η (coupling k) damping returned Φ) τ)
        start vertices) =
      Complex.exp
        (Complex.I *
          (((τ *
            (-((s.card : ℝ) * η *
                discretePathIntegral damping start vertices) +
              (∑ k ∈ s, coupling k) *
                discretePathIntegral returned start vertices) : ℝ) : ℂ))) *
        (discretePathHolonomy A₀ start vertices) ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        Finset.card_insert_of_not_mem ha, ih]
      have hnew := finiteHolonomyFeedback_closed_holonomy_evolution
        A₀ damping returned Φ start vertices τ η (coupling a) hclosed
      calc
        (discretePathHolonomy
            (finiteAffineConnection A₀
              (finiteHolonomyFeedbackVelocity η (coupling a) damping returned Φ) τ)
            start vertices) *
          (Complex.exp
              (Complex.I *
                (((τ *
                  (-((s.card : ℝ) * η *
                      discretePathIntegral damping start vertices) +
                    (∑ k ∈ s, coupling k) *
                      discretePathIntegral returned start vertices) : ℝ) : ℂ))) *
            (discretePathHolonomy A₀ start vertices) ^ s.card) =
          (Complex.exp
              (Complex.I *
                (((τ *
                  (-η * discretePathIntegral damping start vertices +
                    coupling a * discretePathIntegral returned start vertices) : ℝ) : ℂ))) *
            Complex.exp
              (Complex.I *
                (((τ *
                  (-((s.card : ℝ) * η *
                      discretePathIntegral damping start vertices) +
                    (∑ k ∈ s, coupling k) *
                      discretePathIntegral returned start vertices) : ℝ) : ℂ)))) *
            (discretePathHolonomy A₀ start vertices *
              (discretePathHolonomy A₀ start vertices) ^ s.card) := by
                rw [hnew]
                ring
        _ =
          Complex.exp
            (Complex.I *
              (((τ *
                (-(((s.card + 1 : ℕ) : ℝ) * η *
                    discretePathIntegral damping start vertices) +
                  (coupling a + ∑ k ∈ s, coupling k) *
                    discretePathIntegral returned start vertices) : ℝ) : ℂ))) *
            (discretePathHolonomy A₀ start vertices) ^ (s.card + 1) := by
              rw [← Complex.exp_add, ← pow_succ']
              congr 1
              push_cast
              ring

/-- Product law for a finite ensemble of closed-loop feedback channels
with independently varying damping cochains and returned-source
couplings. Each channel contributes its own damping circulation and
source coefficient to the total phase, while every channel shares the
same initial connection and loop. This is a heterogeneous-channel
composition law, not merely a change in the number of identical
updates.

**Assumptions:** a finite index set, a common finite closed path and
initial connection, a family of real damping cochains, arbitrary real
source couplings, and a fixed damping parameter and affine step. -/
theorem finiteHolonomyFeedback_finite_channel_product
    {V ι : Type*} [DecidableEq ι]
    (A₀ : DiscreteConnection V)
    (damping : ι → DiscreteConnection V)
    (returned : DiscreteConnection V)
    (Φ : DiscreteGaugeParameter V)
    (start : V) (vertices : List V) (τ η : ℝ)
    (s : Finset ι) (coupling : ι → ℝ)
    (hclosed : discretePathEndpoint start vertices = start) :
    (∏ k ∈ s,
      discretePathHolonomy
        (finiteAffineConnection A₀
          (finiteHolonomyFeedbackVelocity η (coupling k)
            (damping k) returned Φ) τ)
        start vertices) =
      Complex.exp
        (Complex.I *
          (((τ *
            (-η * (∑ k ∈ s,
                discretePathIntegral (damping k) start vertices) +
              (∑ k ∈ s, coupling k) *
                discretePathIntegral returned start vertices) : ℝ) : ℂ))) *
        (discretePathHolonomy A₀ start vertices) ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        Finset.sum_insert ha, Finset.card_insert_of_not_mem ha, ih]
      have hnew := finiteHolonomyFeedback_closed_holonomy_evolution
        A₀ (damping a) returned Φ start vertices τ η (coupling a) hclosed
      calc
        (discretePathHolonomy
            (finiteAffineConnection A₀
              (finiteHolonomyFeedbackVelocity η (coupling a)
                (damping a) returned Φ) τ)
            start vertices) *
          (Complex.exp
              (Complex.I *
                (((τ *
                  (-η * (∑ k ∈ s,
                      discretePathIntegral (damping k) start vertices) +
                    (∑ k ∈ s, coupling k) *
                      discretePathIntegral returned start vertices) : ℝ) : ℂ))) *
            (discretePathHolonomy A₀ start vertices) ^ s.card) =
          (Complex.exp
              (Complex.I *
                (((τ *
                  (-η * discretePathIntegral (damping a) start vertices +
                    coupling a * discretePathIntegral returned start vertices) : ℝ) : ℂ))) *
            Complex.exp
              (Complex.I *
                (((τ *
                  (-η * (∑ k ∈ s,
                      discretePathIntegral (damping k) start vertices) +
                    (∑ k ∈ s, coupling k) *
                      discretePathIntegral returned start vertices) : ℝ) : ℂ)))) *
            (discretePathHolonomy A₀ start vertices *
              (discretePathHolonomy A₀ start vertices) ^ s.card) := by
                rw [hnew]
                ring
        _ =
          Complex.exp
            (Complex.I *
              (((τ *
                (-η * (discretePathIntegral (damping a) start vertices +
                    ∑ k ∈ s, discretePathIntegral (damping k) start vertices) +
                  (coupling a + ∑ k ∈ s, coupling k) *
                    discretePathIntegral returned start vertices) : ℝ) : ℂ))) *
            (discretePathHolonomy A₀ start vertices) ^ (s.card + 1) := by
              rw [← Complex.exp_add, ← pow_succ']
              congr 1
              push_cast
              ring


/-- Product law for a finite family of closed-loop feedback channels
with independently varying damping cochains, returned-source cochains,
and source couplings. Every channel contributes its own damping and
source circulation to the total phase, while all channels share the
same initial connection, temporal-gauge potential, and closed path.
This is a genuinely heterogeneous finite-channel composition law.

**Assumptions:** a finite index set, arbitrary real-valued edge
cochains and couplings for each channel, a common finite closed path,
and a common affine time step. No positivity or nonvanishing
assumption is required. -/
theorem finiteHolonomyFeedback_heterogeneous_channel_product
    {V ι : Type*} [DecidableEq ι]
    (A₀ : DiscreteConnection V)
    (damping returned : ι → DiscreteConnection V)
    (Φ : DiscreteGaugeParameter V)
    (start : V) (vertices : List V) (τ η : ℝ)
    (s : Finset ι) (coupling : ι → ℝ)
    (hclosed : discretePathEndpoint start vertices = start) :
    (∏ k ∈ s,
      discretePathHolonomy
        (finiteAffineConnection A₀
          (finiteHolonomyFeedbackVelocity η (coupling k)
            (damping k) (returned k) Φ) τ)
        start vertices) =
      Complex.exp
        (Complex.I *
          (((τ *
            (∑ k ∈ s,
              (-η * discretePathIntegral (damping k) start vertices +
                coupling k * discretePathIntegral (returned k) start vertices)) : ℝ) : ℂ))) *
        (discretePathHolonomy A₀ start vertices) ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        Finset.card_insert_of_not_mem ha, ih]
      have hnew := finiteHolonomyFeedback_closed_holonomy_evolution
        A₀ (damping a) (returned a) Φ start vertices τ η (coupling a) hclosed
      calc
        (discretePathHolonomy
            (finiteAffineConnection A₀
              (finiteHolonomyFeedbackVelocity η (coupling a)
                (damping a) (returned a) Φ) τ)
            start vertices) *
          (Complex.exp
              (Complex.I *
                (((τ *
                  (∑ k ∈ s,
                    (-η * discretePathIntegral (damping k) start vertices +
                      coupling k * discretePathIntegral (returned k) start vertices)) : ℝ) : ℂ))) *
            (discretePathHolonomy A₀ start vertices) ^ s.card) =
          (Complex.exp
              (Complex.I *
                (((τ *
                  (-η * discretePathIntegral (damping a) start vertices +
                    coupling a * discretePathIntegral (returned a) start vertices) : ℝ) : ℂ))) *
            Complex.exp
              (Complex.I *
                (((τ *
                  (∑ k ∈ s,
                    (-η * discretePathIntegral (damping k) start vertices +
                      coupling k * discretePathIntegral (returned k) start vertices)) : ℝ) : ℂ)))) *
            (discretePathHolonomy A₀ start vertices *
              (discretePathHolonomy A₀ start vertices) ^ s.card) := by
                rw [hnew]
                ring
        _ =
          Complex.exp
            (Complex.I *
              (((τ *
                ((-η * discretePathIntegral (damping a) start vertices +
                    coupling a * discretePathIntegral (returned a) start vertices) +
                  ∑ k ∈ s,
                    (-η * discretePathIntegral (damping k) start vertices +
                      coupling k * discretePathIntegral (returned k) start vertices)) : ℝ) : ℂ))) *
            (discretePathHolonomy A₀ start vertices) ^ (s.card + 1) := by
              rw [← Complex.exp_add, ← pow_succ']
              congr 1
              push_cast
              ring


/-- Product law for a finite family of closed-loop feedback channels
whose time step, damping coefficient, source coupling, damping
cochain, and returned-source cochain all vary independently by
channel. The total phase is the sum of each channel's own time-scaled
damping and source circulation, while the common initial holonomy is
raised to the number of channels.

**Assumptions:** a finite index set, a common finite closed path,
a common initial connection and temporal-gauge potential, and
arbitrary real channel parameters and edge cochains. -/
theorem finiteHolonomyFeedback_fullyVarying_channel_product
    {V ι : Type*} [DecidableEq ι]
    (A₀ : DiscreteConnection V)
    (damping returned : ι → DiscreteConnection V)
    (Φ : DiscreteGaugeParameter V)
    (start : V) (vertices : List V)
    (τ η coupling : ι → ℝ)
    (s : Finset ι)
    (hclosed : discretePathEndpoint start vertices = start) :
    (∏ k ∈ s,
      discretePathHolonomy
        (finiteAffineConnection A₀
          (finiteHolonomyFeedbackVelocity (η k) (coupling k)
            (damping k) (returned k) Φ) (τ k))
        start vertices) =
      Complex.exp
        (Complex.I *
          (((∑ k ∈ s,
            τ k *
              (-η k * discretePathIntegral (damping k) start vertices +
                coupling k * discretePathIntegral (returned k) start vertices)) : ℝ) : ℂ)) *
        (discretePathHolonomy A₀ start vertices) ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        Finset.card_insert_of_not_mem ha, ih]
      have hnew := finiteHolonomyFeedback_closed_holonomy_evolution
        A₀ (damping a) (returned a) Φ start vertices
          (τ a) (η a) (coupling a) hclosed
      calc
        (discretePathHolonomy
            (finiteAffineConnection A₀
              (finiteHolonomyFeedbackVelocity (η a) (coupling a)
                (damping a) (returned a) Φ) (τ a))
            start vertices) *
          (Complex.exp
              (Complex.I *
                (((∑ k ∈ s,
                  τ k *
                    (-η k * discretePathIntegral (damping k) start vertices +
                      coupling k * discretePathIntegral (returned k) start vertices)) : ℝ) : ℂ)) *
            (discretePathHolonomy A₀ start vertices) ^ s.card) =
          (Complex.exp
              (Complex.I *
                (((τ a *
                  (-η a * discretePathIntegral (damping a) start vertices +
                    coupling a * discretePathIntegral (returned a) start vertices)) : ℝ) : ℂ)) *
            Complex.exp
              (Complex.I *
                (((∑ k ∈ s,
                  τ k *
                    (-η k * discretePathIntegral (damping k) start vertices +
                      coupling k * discretePathIntegral (returned k) start vertices)) : ℝ) : ℂ))) *
            (discretePathHolonomy A₀ start vertices *
              (discretePathHolonomy A₀ start vertices) ^ s.card) := by
                rw [hnew]
                ring
        _ =
          Complex.exp
            (Complex.I *
              (((τ a *
                  (-η a * discretePathIntegral (damping a) start vertices +
                    coupling a * discretePathIntegral (returned a) start vertices) +
                ∑ k ∈ s,
                  τ k *
                    (-η k * discretePathIntegral (damping k) start vertices +
                      coupling k * discretePathIntegral (returned k) start vertices)) : ℝ) : ℂ)) *
            (discretePathHolonomy A₀ start vertices) ^ (s.card + 1) := by
              rw [← Complex.exp_add, ← pow_succ']
              congr 1
              push_cast
              ring



/-- The fully heterogeneous finite-channel holonomy product has
an exact phase decomposition across any disjoint partition of its
channel set. Each block contributes its own time-scaled damping and
source circulation, while the common initial holonomy exponent splits
as the sum of the two channel cardinalities.

**Assumptions:** a finite channel type, a common closed finite path,
a common initial connection and temporal-gauge potential, arbitrary
real channel parameters and edge cochains, and disjoint finite
channel subsets. No positivity or nonvanishing assumption is needed. -/
theorem finiteHolonomyFeedback_fullyVarying_channel_product_disjoint_union
    {V ι : Type*} [DecidableEq ι]
    (A₀ : DiscreteConnection V)
    (damping returned : ι → DiscreteConnection V)
    (Φ : DiscreteGaugeParameter V)
    (start : V) (vertices : List V)
    (τ η coupling : ι → ℝ)
    (s t : Finset ι)
    (hdisj : Disjoint s t)
    (hclosed : discretePathEndpoint start vertices = start) :
    (∏ k ∈ s ∪ t,
      discretePathHolonomy
        (finiteAffineConnection A₀
          (finiteHolonomyFeedbackVelocity (η k) (coupling k)
            (damping k) (returned k) Φ) (τ k))
        start vertices) =
      Complex.exp
        (Complex.I *
          (((∑ k ∈ s,
              τ k *
                (-η k * discretePathIntegral (damping k) start vertices +
                  coupling k * discretePathIntegral (returned k) start vertices) +
            ∑ k ∈ t,
              τ k *
                (-η k * discretePathIntegral (damping k) start vertices +
                  coupling k * discretePathIntegral (returned k) start vertices)) : ℝ) : ℂ)) *
        (discretePathHolonomy A₀ start vertices) ^ (s.card + t.card) := by
  rw [finiteHolonomyFeedback_fullyVarying_channel_product
    A₀ damping returned Φ start vertices τ η coupling (s ∪ t) hclosed]
  rw [Finset.sum_union hdisj, Finset.card_union_of_disjoint hdisj]



/-- The fully heterogeneous finite-channel holonomy product is
compatible with an arbitrary finite partition of the channel set.
The total phase is the sum of the block phases, and the multiplicity
of the common initial holonomy is the sum of the block cardinalities.

**Assumptions:** a finite channel type, a finite family of pairwise
disjoint finite channel blocks, a common closed finite path, a common
initial connection and temporal-gauge potential, and arbitrary real
channel parameters and edge cochains. No positivity or nonvanishing
assumption is required. -/
theorem finiteHolonomyFeedback_fullyVarying_channel_product_partition
    {V ι : Type*} [DecidableEq ι]
    (A₀ : DiscreteConnection V)
    (damping returned : ι → DiscreteConnection V)
    (Φ : DiscreteGaugeParameter V)
    (start : V) (vertices : List V)
    (τ η coupling : ι → ℝ)
    (blocks : Finset (Finset ι))
    (hdisj : (blocks : Set (Finset ι)).PairwiseDisjoint id)
    (hclosed : discretePathEndpoint start vertices = start) :
    (∏ k ∈ blocks.biUnion id,
      discretePathHolonomy
        (finiteAffineConnection A₀
          (finiteHolonomyFeedbackVelocity (η k) (coupling k)
            (damping k) (returned k) Φ) (τ k))
        start vertices) =
      Complex.exp
        (Complex.I *
          (((∑ b ∈ blocks, ∑ k ∈ b,
              τ k *
                (-η k * discretePathIntegral (damping k) start vertices +
                  coupling k * discretePathIntegral (returned k) start vertices)) : ℝ) : ℂ)) *
        (discretePathHolonomy A₀ start vertices) ^
          (∑ b ∈ blocks, b.card) := by
  rw [finiteHolonomyFeedback_fullyVarying_channel_product
    A₀ damping returned Φ start vertices τ η coupling
    (blocks.biUnion id) hclosed]
  rw [Finset.sum_biUnion hdisj, Finset.card_biUnion hdisj]
  simp only [id]



/-- The fully varying channel holonomy over a disjoint finite union
factors exactly into the product of the block holonomies, with each
block represented by its own accumulated phase and base-holonomy
multiplicity. This is a multiplicative block-composition law: it
retains the channelwise time, damping, source, and cochain variation
inside each block rather than only summing a global phase.

**Assumptions:** a finite channel type, a finite family of pairwise
disjoint finite channel blocks, a common closed finite path, a common
initial connection and temporal-gauge potential, and arbitrary real
channel parameters and edge cochains. -/
theorem finiteHolonomyFeedback_fullyVarying_channel_product_block_factorization
    {V ι : Type*} [DecidableEq ι]
    (A₀ : DiscreteConnection V)
    (damping returned : ι → DiscreteConnection V)
    (Φ : DiscreteGaugeParameter V)
    (start : V) (vertices : List V)
    (τ η coupling : ι → ℝ)
    (blocks : Finset (Finset ι))
    (hdisj : (blocks : Set (Finset ι)).PairwiseDisjoint id)
    (hclosed : discretePathEndpoint start vertices = start) :
    (∏ k ∈ blocks.biUnion id,
      discretePathHolonomy
        (finiteAffineConnection A₀
          (finiteHolonomyFeedbackVelocity (η k) (coupling k)
            (damping k) (returned k) Φ) (τ k))
        start vertices) =
    ∏ b ∈ blocks,
      (Complex.exp
        (Complex.I *
          (((∑ k ∈ b,
              τ k *
                (-η k * discretePathIntegral (damping k) start vertices +
                  coupling k * discretePathIntegral (returned k) start vertices)) : ℝ) : ℂ)) *
        (discretePathHolonomy A₀ start vertices) ^ b.card) := by
  classical
  rw [Finset.prod_biUnion hdisj]
  apply Finset.prod_congr rfl
  intro b hb
  exact finiteHolonomyFeedback_fullyVarying_channel_product
    A₀ damping returned Φ start vertices τ η coupling b hclosed


/-- The fully varying finite-channel holonomy product is invariant under
a bijective relabeling of its channel indices. Channelwise time steps,
damping coefficients, source couplings, and both edge cochains are
transported along the inverse relabeling, so the resulting product is
exactly the same complex number.

**Assumptions:** a finite channel index type, a permutation of that
type, a common closed finite path, a common initial connection and
temporal-gauge potential, and arbitrary real channel parameters and
edge cochains. -/
theorem finiteHolonomyFeedback_fullyVarying_channel_product_reindex
    {V ι : Type*} [DecidableEq ι]
    (A₀ : DiscreteConnection V)
    (damping returned : ι → DiscreteConnection V)
    (Φ : DiscreteGaugeParameter V)
    (start : V) (vertices : List V)
    (τ η coupling : ι → ℝ)
    (e : ι ≃ ι) (s : Finset ι)
    (hclosed : discretePathEndpoint start vertices = start) :
    (∏ k ∈ s,
      discretePathHolonomy
        (finiteAffineConnection A₀
          (finiteHolonomyFeedbackVelocity (η k) (coupling k)
            (damping k) (returned k) Φ) (τ k))
        start vertices) =
    (∏ k ∈ s.map e.toEmbedding,
      discretePathHolonomy
        (finiteAffineConnection A₀
          (finiteHolonomyFeedbackVelocity (η (e.symm k)) (coupling (e.symm k))
            (damping (e.symm k)) (returned (e.symm k)) Φ)
          (τ (e.symm k)))
        start vertices) := by
  classical
  rw [Finset.prod_map]
  apply Finset.prod_congr rfl
  intro k hk
  simp



/-- Channel relabeling is functorial under composition: transporting a
fully heterogeneous finite holonomy product first along one equivalence
and then along a second equivalence gives exactly the same product as
transporting once along their composite. This records compatibility of
the finite channel product with successive changes of channel labels,
including the inverse transport of every time, damping, source, and
cochain parameter.

**Assumptions:** a finite channel index type with decidable equality,
two equivalences of that type, a common closed finite path, a common
initial connection and temporal-gauge potential, and arbitrary real
channel parameters and edge cochains. -/
theorem finiteHolonomyFeedback_fullyVarying_channel_product_reindex_comp
    {V ι : Type*} [DecidableEq ι]
    (A₀ : DiscreteConnection V)
    (damping returned : ι → DiscreteConnection V)
    (Φ : DiscreteGaugeParameter V)
    (start : V) (vertices : List V)
    (τ η coupling : ι → ℝ)
    (e f : ι ≃ ι) (s : Finset ι)
    (hclosed : discretePathEndpoint start vertices = start) :
    (∏ k ∈ s,
      discretePathHolonomy
        (finiteAffineConnection A₀
          (finiteHolonomyFeedbackVelocity (η k) (coupling k)
            (damping k) (returned k) Φ) (τ k))
        start vertices) =
    (∏ k ∈ s.map (e.trans f).toEmbedding,
      discretePathHolonomy
        (finiteAffineConnection A₀
          (finiteHolonomyFeedbackVelocity
            (η ((e.trans f).symm k)) (coupling ((e.trans f).symm k))
            (damping ((e.trans f).symm k))
            (returned ((e.trans f).symm k)) Φ)
          (τ ((e.trans f).symm k)))
        start vertices) := by
  calc
    (∏ k ∈ s,
        discretePathHolonomy
          (finiteAffineConnection A₀
            (finiteHolonomyFeedbackVelocity (η k) (coupling k)
              (damping k) (returned k) Φ) (τ k))
          start vertices) =
      (∏ k ∈ s.map e.toEmbedding,
        discretePathHolonomy
          (finiteAffineConnection A₀
            (finiteHolonomyFeedbackVelocity
              (η (e.symm k)) (coupling (e.symm k))
              (damping (e.symm k)) (returned (e.symm k)) Φ)
            (τ (e.symm k)))
          start vertices) :=
      finiteHolonomyFeedback_fullyVarying_channel_product_reindex
        A₀ damping returned Φ start vertices τ η coupling e s hclosed
    _ =
      (∏ k ∈ (s.map e.toEmbedding).map f.toEmbedding,
        discretePathHolonomy
          (finiteAffineConnection A₀
            (finiteHolonomyFeedbackVelocity
              (η (e.symm (f.symm k)))
              (coupling (e.symm (f.symm k)))
              (damping (e.symm (f.symm k)))
              (returned (e.symm (f.symm k))) Φ)
            (τ (e.symm (f.symm k))))
          start vertices) :=
      finiteHolonomyFeedback_fullyVarying_channel_product_reindex
        A₀ (fun k => damping (e.symm k))
          (fun k => returned (e.symm k)) Φ start vertices
          (fun k => τ (e.symm k))
          (fun k => η (e.symm k))
          (fun k => coupling (e.symm k))
          f (s.map e.toEmbedding) hclosed
    _ =
      (∏ k ∈ s.map (e.trans f).toEmbedding,
        discretePathHolonomy
          (finiteAffineConnection A₀
            (finiteHolonomyFeedbackVelocity
              (η ((e.trans f).symm k))
              (coupling ((e.trans f).symm k))
              (damping ((e.trans f).symm k))
              (returned ((e.trans f).symm k)) Φ)
            (τ ((e.trans f).symm k)))
          start vertices) := by
            rw [Finset.map_map]
            simp



/-- A finite family of channel blocks admits an exact multiplicative
holonomy factorization even when the blocks overlap. Each occurrence
of a channel is counted once in every block containing it, so this law
retains overlap multiplicity instead of collapsing the family to its
set-theoretic union.

**Assumptions:** a finite channel type, an arbitrary finite family of
finite channel blocks (with no disjointness requirement), a common
closed finite path, a common initial connection and temporal-gauge
potential, and arbitrary real channel parameters and edge cochains.
No positivity or nonvanishing assumption is required. -/
theorem finiteHolonomyFeedback_fullyVarying_channel_product_overlapping_block_factorization
    {V ι : Type*} [DecidableEq ι]
    (A₀ : DiscreteConnection V)
    (damping returned : ι → DiscreteConnection V)
    (Φ : DiscreteGaugeParameter V)
    (start : V) (vertices : List V)
    (τ η coupling : ι → ℝ)
    (blocks : Finset (Finset ι))
    (hclosed : discretePathEndpoint start vertices = start) :
    (∏ b ∈ blocks,
      ∏ k ∈ b,
        discretePathHolonomy
          (finiteAffineConnection A₀
            (finiteHolonomyFeedbackVelocity (η k) (coupling k)
              (damping k) (returned k) Φ) (τ k))
          start vertices) =
      ∏ b ∈ blocks,
        (Complex.exp
          (Complex.I *
            (((∑ k ∈ b,
                τ k *
                  (-η k * discretePathIntegral (damping k) start vertices +
                    coupling k * discretePathIntegral (returned k) start vertices)) : ℝ) : ℂ)) *
          (discretePathHolonomy A₀ start vertices) ^ b.card) := by
  classical
  apply Finset.prod_congr rfl
  intro b hb
  exact finiteHolonomyFeedback_fullyVarying_channel_product
    A₀ damping returned Φ start vertices τ η coupling b hclosed


/-- A finite family of possibly overlapping channel blocks can be
collapsed into one aggregate holonomy expression. The accumulated
phase is the sum over all block-channel incidences, and the initial
holonomy is raised to the total incidence count. Thus a channel
belonging to several blocks contributes once per occurrence, rather
than once per element of the union.

**Assumptions:** a finite channel type, an arbitrary finite family
of finite channel blocks with no disjointness requirement, a common
closed finite path, a common initial connection and temporal-gauge
potential, and arbitrary real channel parameters and edge cochains.
No positivity or nonvanishing assumption is required. -/
theorem finiteHolonomyFeedback_fullyVarying_channel_product_overlapping_block_aggregate
    {V ι : Type*} [DecidableEq ι]
    (A₀ : DiscreteConnection V)
    (damping returned : ι → DiscreteConnection V)
    (Φ : DiscreteGaugeParameter V)
    (start : V) (vertices : List V)
    (τ η coupling : ι → ℝ)
    (blocks : Finset (Finset ι))
    (hclosed : discretePathEndpoint start vertices = start) :
    (∏ b ∈ blocks,
      ∏ k ∈ b,
        discretePathHolonomy
          (finiteAffineConnection A₀
            (finiteHolonomyFeedbackVelocity (η k) (coupling k)
              (damping k) (returned k) Φ) (τ k))
          start vertices) =
      Complex.exp
        (Complex.I *
          (((∑ b ∈ blocks, ∑ k ∈ b,
              τ k *
                (-η k * discretePathIntegral (damping k) start vertices +
                  coupling k * discretePathIntegral (returned k) start vertices)) : ℝ) : ℂ)) *
        (discretePathHolonomy A₀ start vertices) ^
          (∑ b ∈ blocks, b.card) := by

  classical
  rw [finiteHolonomyFeedback_fullyVarying_channel_product_overlapping_block_factorization
    A₀ damping returned Φ start vertices τ η coupling blocks hclosed]
  induction blocks using Finset.induction_on with
  | empty =>
      simp
  | @insert b s hb ih =>
      simp only [Finset.prod_insert hb, Finset.sum_insert hb, ih, pow_add]
      rw [mul_mul_mul_comm, ← Complex.exp_add]
      congr 1
      push_cast
      ring


/-- Dividing each channel holonomy by the common background holonomy
removes the repeated background contribution exactly: the product of
the normalized channel factors is the exponential of the total
feedback phase, independently of the number of channels.

**Assumptions:** a finite channel type, a common closed finite path,
a common initial connection and temporal-gauge potential, and
arbitrary real channel parameters and edge cochains. The background
holonomy is nonzero because it is an exponential; no positivity or
channelwise nonvanishing assumptions are needed. -/
theorem finiteHolonomyFeedback_fullyVarying_channel_product_background_normalized
    {V ι : Type*} [DecidableEq ι]
    (A₀ : DiscreteConnection V)
    (damping returned : ι → DiscreteConnection V)
    (Φ : DiscreteGaugeParameter V)
    (start : V) (vertices : List V)
    (τ η coupling : ι → ℝ)
    (s : Finset ι)
    (hclosed : discretePathEndpoint start vertices = start) :
    (∏ k ∈ s,
      (discretePathHolonomy
        (finiteAffineConnection A₀
          (finiteHolonomyFeedbackVelocity (η k) (coupling k)
            (damping k) (returned k) Φ) (τ k))
        start vertices /
        discretePathHolonomy A₀ start vertices)) =
      Complex.exp
        (Complex.I *
          (((∑ k ∈ s,
            τ k *
              (-η k * discretePathIntegral (damping k) start vertices +
                coupling k * discretePathIntegral (returned k) start vertices)) : ℝ) : ℂ)) := by
  classical
  have hbase : discretePathHolonomy A₀ start vertices ≠ 0 := by
    simp [discretePathHolonomy]
  rw [Finset.prod_div_distrib, Finset.prod_const, 
    finiteHolonomyFeedback_fullyVarying_channel_product
      A₀ damping returned Φ start vertices τ η coupling s hclosed]
  field_simp [hbase]

/-- The aggregate background-normalized holonomy of any finite
heterogeneous channel family has unit modulus. Thus arbitrary
channelwise damping, source coupling, and time variation can change
the accumulated phase but cannot change the magnitude of the
background-normalized closed-loop holonomy.

**Assumptions:** a finite channel type, a common closed finite path,
a common initial connection and temporal-gauge potential, and
arbitrary real channel parameters and edge cochains. No positivity,
nonvanishing of individual channel holonomies, or restrictions on
the channel parameters are required. -/
theorem finiteHolonomyFeedback_fullyVarying_channel_product_background_normalized_unit_norm
    {V ι : Type*} [DecidableEq ι]
    (A₀ : DiscreteConnection V)
    (damping returned : ι → DiscreteConnection V)
    (Φ : DiscreteGaugeParameter V)
    (start : V) (vertices : List V)
    (τ η coupling : ι → ℝ)
    (s : Finset ι)
    (hclosed : discretePathEndpoint start vertices = start) :
    ‖(∏ k ∈ s,
      (discretePathHolonomy
        (finiteAffineConnection A₀
          (finiteHolonomyFeedbackVelocity (η k) (coupling k)
            (damping k) (returned k) Φ) (τ k))
        start vertices /
        discretePathHolonomy A₀ start vertices))‖ = 1 := by
  rw [finiteHolonomyFeedback_fullyVarying_channel_product_background_normalized
    A₀ damping returned Φ start vertices τ η coupling s hclosed]
  rw [Complex.norm_exp]
  have hre :
      (Complex.I *
        (((∑ k ∈ s,
          τ k *
            (-η k * discretePathIntegral (damping k) start vertices +
              coupling k * discretePathIntegral (returned k) start vertices)) :
          ℝ) : ℂ)).re = 0 := by
    simp
  rw [hre]
  norm_num



/-- Background-normalized aggregation for an arbitrary finite family
of possibly overlapping channel blocks. Every channel occurrence is
normalized by the common initial holonomy, so repeated occurrences
contribute repeatedly to the aggregate feedback phase while no residual
power of the background holonomy remains.

**Assumptions:** a finite channel type with decidable equality, a
finite family of finite channel blocks with no disjointness requirement,
a common closed finite path, a common initial connection and
temporal-gauge potential, and arbitrary real channel parameters and
edge cochains. No positivity or channelwise nonvanishing assumption
is required. -/
theorem finiteHolonomyFeedback_fullyVarying_overlapping_blocks_background_normalized
    {V ι : Type*} [DecidableEq ι]
    (A₀ : DiscreteConnection V)
    (damping returned : ι → DiscreteConnection V)
    (Φ : DiscreteGaugeParameter V)
    (start : V) (vertices : List V)
    (τ η coupling : ι → ℝ)
    (blocks : Finset (Finset ι))
    (hclosed : discretePathEndpoint start vertices = start) :
    (∏ b ∈ blocks,
      ∏ k ∈ b,
        (discretePathHolonomy
          (finiteAffineConnection A₀
            (finiteHolonomyFeedbackVelocity (η k) (coupling k)
              (damping k) (returned k) Φ) (τ k))
          start vertices /
          discretePathHolonomy A₀ start vertices)) =
      Complex.exp
        (Complex.I *
          (((∑ b ∈ blocks, ∑ k ∈ b,
              τ k *
                (-η k * discretePathIntegral (damping k) start vertices +
                  coupling k * discretePathIntegral (returned k) start vertices)) : ℝ) : ℂ)) := by
  classical
  have hblock (b : Finset ι) :
      (∏ k ∈ b,
        (discretePathHolonomy
          (finiteAffineConnection A₀
            (finiteHolonomyFeedbackVelocity (η k) (coupling k)
              (damping k) (returned k) Φ) (τ k))
          start vertices /
          discretePathHolonomy A₀ start vertices)) =
        Complex.exp
          (Complex.I *
            (((∑ k ∈ b,
                τ k *
                  (-η k * discretePathIntegral (damping k) start vertices +
                    coupling k * discretePathIntegral (returned k) start vertices)) : ℝ) : ℂ)) := by
    exact finiteHolonomyFeedback_fullyVarying_channel_product_background_normalized
      A₀ damping returned Φ start vertices τ η coupling b hclosed
  have hfactor :
      (∏ b ∈ blocks,
        ∏ k ∈ b,
          (discretePathHolonomy
            (finiteAffineConnection A₀
              (finiteHolonomyFeedbackVelocity (η k) (coupling k)
                (damping k) (returned k) Φ) (τ k))
            start vertices /
            discretePathHolonomy A₀ start vertices)) =
        ∏ b ∈ blocks,
          Complex.exp
            (Complex.I *
              (((∑ k ∈ b,
                  τ k *
                    (-η k * discretePathIntegral (damping k) start vertices +
                      coupling k * discretePathIntegral (returned k) start vertices)) : ℝ) : ℂ)) := by
    apply Finset.prod_congr rfl
    intro b hb
    exact hblock b
  rw [hfactor, ← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]


/-- Background-normalized holonomy aggregation is multiplicative
under a disjoint split of the finite family of overlapping channel
blocks. The two subfamilies may themselves contain arbitrary overlaps;
only the block-index families must be disjoint. Their accumulated
feedback phases add, while the common background holonomy cancels
independently in each factor.

**Assumptions:** a finite channel type with decidable equality, two
disjoint finite families of finite channel blocks, a common closed
finite path, a common initial connection and temporal-gauge potential,
and arbitrary real channel parameters and edge cochains. No
positivity or channelwise nonvanishing assumption is required. -/
theorem finiteHolonomyFeedback_fullyVarying_overlapping_blocks_background_normalized_disjoint_union
    {V ι : Type*} [DecidableEq ι]
    (A₀ : DiscreteConnection V)
    (damping returned : ι → DiscreteConnection V)
    (Φ : DiscreteGaugeParameter V)
    (start : V) (vertices : List V)
    (τ η coupling : ι → ℝ)
    (left right : Finset (Finset ι))
    (hdisj : Disjoint left right)
    (hclosed : discretePathEndpoint start vertices = start) :
    (∏ b ∈ left ∪ right,
      ∏ k ∈ b,
        (discretePathHolonomy
          (finiteAffineConnection A₀
            (finiteHolonomyFeedbackVelocity (η k) (coupling k)
              (damping k) (returned k) Φ) (τ k))
          start vertices /
          discretePathHolonomy A₀ start vertices)) =
      (∏ b ∈ left,
        ∏ k ∈ b,
          (discretePathHolonomy
            (finiteAffineConnection A₀
              (finiteHolonomyFeedbackVelocity (η k) (coupling k)
                (damping k) (returned k) Φ) (τ k))
            start vertices /
            discretePathHolonomy A₀ start vertices)) *
      (∏ b ∈ right,
        ∏ k ∈ b,
          (discretePathHolonomy
            (finiteAffineConnection A₀
              (finiteHolonomyFeedbackVelocity (η k) (coupling k)
                (damping k) (returned k) Φ) (τ k))
            start vertices /
            discretePathHolonomy A₀ start vertices)) := by
  classical
  rw [Finset.prod_union hdisj]


/-- Multiplicative inclusion-exclusion for background-normalized
holonomy over two arbitrary finite families of channel blocks. Blocks
belonging to both families occur in each separate product, so the
intersection product is the exact correction that makes the union
product agree. No disjointness of the block families, nor of channels
inside distinct blocks, is required.

**Assumptions:** a finite channel type with decidable equality, two
arbitrary finite families of finite channel blocks, an arbitrary finite path, a common initial connection and temporal-gauge potential,
and arbitrary real channel parameters and edge cochains. No positivity
or channelwise nonvanishing assumption is required. -/
theorem finiteHolonomyFeedback_fullyVarying_overlapping_blocks_background_normalized_union_intersection
    {V ι : Type*} [DecidableEq ι]
    (A₀ : DiscreteConnection V)
    (damping returned : ι → DiscreteConnection V)
    (Φ : DiscreteGaugeParameter V)
    (start : V) (vertices : List V)
    (τ η coupling : ι → ℝ)
    (left right : Finset (Finset ι)) :
    (∏ b ∈ left ∪ right,
      ∏ k ∈ b,
        (discretePathHolonomy
          (finiteAffineConnection A₀
            (finiteHolonomyFeedbackVelocity (η k) (coupling k)
              (damping k) (returned k) Φ) (τ k))
          start vertices /
          discretePathHolonomy A₀ start vertices)) *
    (∏ b ∈ left ∩ right,
      ∏ k ∈ b,
        (discretePathHolonomy
          (finiteAffineConnection A₀
            (finiteHolonomyFeedbackVelocity (η k) (coupling k)
              (damping k) (returned k) Φ) (τ k))
          start vertices /
          discretePathHolonomy A₀ start vertices)) =
    (∏ b ∈ left,
      ∏ k ∈ b,
        (discretePathHolonomy
          (finiteAffineConnection A₀
            (finiteHolonomyFeedbackVelocity (η k) (coupling k)
              (damping k) (returned k) Φ) (τ k))
          start vertices /
          discretePathHolonomy A₀ start vertices)) *
    (∏ b ∈ right,
      ∏ k ∈ b,
        (discretePathHolonomy
          (finiteAffineConnection A₀
            (finiteHolonomyFeedbackVelocity (η k) (coupling k)
              (damping k) (returned k) Φ) (τ k))
          start vertices /
          discretePathHolonomy A₀ start vertices)) := by
  classical
  let factor : Finset ι → ℂ := fun b =>
    ∏ k ∈ b,
      (discretePathHolonomy
        (finiteAffineConnection A₀
          (finiteHolonomyFeedbackVelocity (η k) (coupling k)
            (damping k) (returned k) Φ) (τ k))
        start vertices /
        discretePathHolonomy A₀ start vertices)
  simpa [factor] using (Finset.prod_union_inter (s₁ := left) (s₂ := right) (f := factor))


/-- Background-normalized holonomy aggregation over a finite family of
possibly overlapping channel blocks is invariant under a bijective
relabeling of the channel type, provided every block and every
channel-dependent datum is transported along the same equivalence.
Unlike a union-based statement, this preserves each block incidence
and therefore retains overlap multiplicities.

**Assumptions:** a finite channel type with decidable equality, an
equivalence of channel types, an arbitrary finite family of finite
channel blocks, a common finite path and background connection, and
arbitrary real channel parameters and edge cochains. -/
theorem finiteHolonomyFeedback_fullyVarying_overlapping_blocks_background_normalized_reindex
    {V ι : Type*} [DecidableEq ι]
    (A₀ : DiscreteConnection V)
    (damping returned : ι → DiscreteConnection V)
    (Φ : DiscreteGaugeParameter V)
    (start : V) (vertices : List V)
    (τ η coupling : ι → ℝ)
    (e : ι ≃ ι) (blocks : Finset (Finset ι)) :
    (∏ b ∈ blocks,
      ∏ k ∈ b,
        (discretePathHolonomy
          (finiteAffineConnection A₀
            (finiteHolonomyFeedbackVelocity (η k) (coupling k)
              (damping k) (returned k) Φ) (τ k))
          start vertices /
          discretePathHolonomy A₀ start vertices)) =
    (∏ b ∈ blocks,
      ∏ k ∈ b.map e.toEmbedding,
        (discretePathHolonomy
          (finiteAffineConnection A₀
            (finiteHolonomyFeedbackVelocity
              (η (e.symm k)) (coupling (e.symm k))
              (damping (e.symm k)) (returned (e.symm k)) Φ)
            (τ (e.symm k)))
          start vertices /
          discretePathHolonomy A₀ start vertices)) := by
  classical
  apply Finset.prod_congr rfl
  intro b hb
  rw [Finset.prod_map]
  apply Finset.prod_congr rfl
  intro k hk
  simp


/-- Background-normalized holonomy over a finite family of overlapping
channel blocks is functorial under two successive channel relabelings.
Transporting every channel in every block first along e and then
along f gives the same normalized product as transporting once along
the composite equivalence. Block overlaps and their incidence
multiplicities are preserved.

**Assumptions:** a finite channel type with decidable equality, two
channel equivalences, an arbitrary finite family of finite channel
blocks, a common finite path and background connection, and arbitrary
real channel parameters and edge cochains. -/
theorem finiteHolonomyFeedback_fullyVarying_overlapping_blocks_background_normalized_reindex_comp
    {V ι : Type*} [DecidableEq ι]
    (A₀ : DiscreteConnection V)
    (damping returned : ι → DiscreteConnection V)
    (Φ : DiscreteGaugeParameter V)
    (start : V) (vertices : List V)
    (τ η coupling : ι → ℝ)
    (e f : ι ≃ ι) (blocks : Finset (Finset ι)) :
    (∏ b ∈ blocks,
      ∏ k ∈ b,
        (discretePathHolonomy
          (finiteAffineConnection A₀
            (finiteHolonomyFeedbackVelocity (η k) (coupling k)
              (damping k) (returned k) Φ) (τ k))
          start vertices /
          discretePathHolonomy A₀ start vertices)) =
    (∏ b ∈ blocks,
      ∏ k ∈ b.map (e.trans f).toEmbedding,
        (discretePathHolonomy
          (finiteAffineConnection A₀
            (finiteHolonomyFeedbackVelocity
              (η ((e.trans f).symm k)) (coupling ((e.trans f).symm k))
              (damping ((e.trans f).symm k))
              (returned ((e.trans f).symm k)) Φ)
            (τ ((e.trans f).symm k)))
          start vertices /
          discretePathHolonomy A₀ start vertices)) := by
  classical
  apply Finset.prod_congr rfl
  intro b hb
  rw [Finset.prod_map]
  apply Finset.prod_congr rfl
  intro k hk
  simp



/-- Additive inclusion-exclusion for the accumulated feedback phase
of two arbitrary finite families of possibly overlapping channel
blocks. The phase assigned to their union, plus the phase of their
intersection, equals the sum of the two individual family phases.
This is the real-valued ledger counterpart of the multiplicative
background-normalized holonomy inclusion-exclusion law.

**Assumptions:** a finite channel type with decidable equality, two
arbitrary finite families of finite channel blocks, a finite path,
and arbitrary real channel parameters and edge cochains. No
disjointness, positivity, or nonvanishing assumption is required. -/
theorem finiteHolonomyFeedback_fullyVarying_overlapping_blocks_background_normalized_phase_inclusion_exclusion
    {V ι : Type*} [DecidableEq ι]
    (damping returned : ι → DiscreteConnection V)
    (start : V) (vertices : List V)
    (τ η coupling : ι → ℝ)
    (left right : Finset (Finset ι)) :
    (∑ b ∈ left ∪ right, ∑ k ∈ b,
      τ k *
        (-η k * discretePathIntegral (damping k) start vertices +
          coupling k * discretePathIntegral (returned k) start vertices)) +
    (∑ b ∈ left ∩ right, ∑ k ∈ b,
      τ k *
        (-η k * discretePathIntegral (damping k) start vertices +
          coupling k * discretePathIntegral (returned k) start vertices)) =
    (∑ b ∈ left, ∑ k ∈ b,
      τ k *
        (-η k * discretePathIntegral (damping k) start vertices +
          coupling k * discretePathIntegral (returned k) start vertices)) +
    (∑ b ∈ right, ∑ k ∈ b,
      τ k *
        (-η k * discretePathIntegral (damping k) start vertices +
          coupling k * discretePathIntegral (returned k) start vertices)) := by
  classical
  let phase : Finset ι → ℝ := fun b =>
    ∑ k ∈ b,
      τ k *
        (-η k * discretePathIntegral (damping k) start vertices +
          coupling k * discretePathIntegral (returned k) start vertices)
  simpa [phase] using
    (Finset.sum_union_inter (s₁ := left) (s₂ := right) (f := phase))


/-- Three-family inclusion-exclusion for the accumulated feedback phase
over arbitrary finite families of possibly overlapping channel blocks.
The phase of the three-way union, corrected by the three pairwise
intersections, equals the sum of the three individual phases plus the
three-way intersection phase. This is the valuation law needed to
combine three independently selected block collections without
discarding any overlap multiplicity.

**Assumptions:** a finite channel type with decidable equality, three
arbitrary finite families of finite channel blocks, a finite path,
and arbitrary real channel parameters and edge cochains. No
disjointness, positivity, or nonvanishing assumption is required. -/
theorem finiteHolonomyFeedback_fullyVarying_overlapping_blocks_background_normalized_phase_inclusion_exclusion_three_families
    {V ι : Type*} [DecidableEq ι]
    (damping returned : ι → DiscreteConnection V)
    (start : V) (vertices : List V)
    (τ η coupling : ι → ℝ)
    (left middle right : Finset (Finset ι)) :
    (∑ b ∈ left ∪ middle ∪ right, ∑ k ∈ b,
      τ k *
        (-η k * discretePathIntegral (damping k) start vertices +
          coupling k * discretePathIntegral (returned k) start vertices)) +
    (∑ b ∈ left ∩ middle, ∑ k ∈ b,
      τ k *
        (-η k * discretePathIntegral (damping k) start vertices +
          coupling k * discretePathIntegral (returned k) start vertices)) +
    (∑ b ∈ left ∩ right, ∑ k ∈ b,
      τ k *
        (-η k * discretePathIntegral (damping k) start vertices +
          coupling k * discretePathIntegral (returned k) start vertices)) +
    (∑ b ∈ middle ∩ right, ∑ k ∈ b,
      τ k *
        (-η k * discretePathIntegral (damping k) start vertices +
          coupling k * discretePathIntegral (returned k) start vertices)) =
    (∑ b ∈ left, ∑ k ∈ b,
      τ k *
        (-η k * discretePathIntegral (damping k) start vertices +
          coupling k * discretePathIntegral (returned k) start vertices)) +
    (∑ b ∈ middle, ∑ k ∈ b,
      τ k *
        (-η k * discretePathIntegral (damping k) start vertices +
          coupling k * discretePathIntegral (returned k) start vertices)) +
    (∑ b ∈ right, ∑ k ∈ b,
      τ k *
        (-η k * discretePathIntegral (damping k) start vertices +
          coupling k * discretePathIntegral (returned k) start vertices)) +
    (∑ b ∈ left ∩ middle ∩ right, ∑ k ∈ b,
      τ k *
        (-η k * discretePathIntegral (damping k) start vertices +
          coupling k * discretePathIntegral (returned k) start vertices)) := by
  classical
  let phase : Finset ι → ℝ := fun b =>
    ∑ k ∈ b,
      τ k *
        (-η k * discretePathIntegral (damping k) start vertices +
          coupling k * discretePathIntegral (returned k) start vertices)
  have hAB := Finset.sum_union_inter (s₁ := left) (s₂ := middle) (f := phase)
  have hABC := Finset.sum_union_inter
    (s₁ := left ∪ middle) (s₂ := right) (f := phase)
  have hABCinter := Finset.sum_union_inter
    (s₁ := left ∩ right) (s₂ := middle ∩ right) (f := phase)
  have hunion : (left ∪ middle) ∩ right =
      (left ∩ right) ∪ (middle ∩ right) := by
    ext b
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto
  have hinter : (left ∩ right) ∩ (middle ∩ right) =
      left ∩ middle ∩ right := by
    ext b
    simp only [Finset.mem_inter]
    tauto
  dsimp [phase] at hAB hABC hABCinter
  rw [hunion] at hABC
  rw [hinter] at hABCinter
  linarith



/--
Four-family additive inclusion-exclusion for the accumulated feedback
phase over arbitrary overlapping finite channel-block families. The
union phase, all six pairwise intersection phases, and the four-way
intersection phase balance the four individual phases and all four
triple-intersection phases.

**Assumptions:** a finite channel type with decidable equality, four
arbitrary finite families of finite channel blocks, a finite path,
and arbitrary real channel parameters and edge cochains. No
disjointness, positivity, or nonvanishing assumption is required.
-/
theorem finiteHolonomyFeedback_fullyVarying_overlapping_blocks_background_normalized_phase_inclusion_exclusion_four_families
    {V ι : Type*} [DecidableEq ι]
    (damping returned : ι → DiscreteConnection V)
    (start : V) (vertices : List V)
    (τ η coupling : ι → ℝ)
    (left middle right fourth : Finset (Finset ι)) :
    (∑ b ∈ left ∪ middle ∪ right ∪ fourth, ∑ k ∈ b,
      τ k *
        (-η k * discretePathIntegral (damping k) start vertices +
          coupling k * discretePathIntegral (returned k) start vertices)) +
    (∑ b ∈ left ∩ middle, ∑ k ∈ b,
      τ k *
        (-η k * discretePathIntegral (damping k) start vertices +
          coupling k * discretePathIntegral (returned k) start vertices)) +
    (∑ b ∈ left ∩ right, ∑ k ∈ b,
      τ k *
        (-η k * discretePathIntegral (damping k) start vertices +
          coupling k * discretePathIntegral (returned k) start vertices)) +
    (∑ b ∈ left ∩ fourth, ∑ k ∈ b,
      τ k *
        (-η k * discretePathIntegral (damping k) start vertices +
          coupling k * discretePathIntegral (returned k) start vertices)) +
    (∑ b ∈ middle ∩ right, ∑ k ∈ b,
      τ k *
        (-η k * discretePathIntegral (damping k) start vertices +
          coupling k * discretePathIntegral (returned k) start vertices)) +
    (∑ b ∈ middle ∩ fourth, ∑ k ∈ b,
      τ k *
        (-η k * discretePathIntegral (damping k) start vertices +
          coupling k * discretePathIntegral (returned k) start vertices)) +
    (∑ b ∈ right ∩ fourth, ∑ k ∈ b,
      τ k *
        (-η k * discretePathIntegral (damping k) start vertices +
          coupling k * discretePathIntegral (returned k) start vertices)) +
    (∑ b ∈ left ∩ middle ∩ right ∩ fourth, ∑ k ∈ b,
      τ k *
        (-η k * discretePathIntegral (damping k) start vertices +
          coupling k * discretePathIntegral (returned k) start vertices)) =
    (∑ b ∈ left, ∑ k ∈ b,
      τ k *
        (-η k * discretePathIntegral (damping k) start vertices +
          coupling k * discretePathIntegral (returned k) start vertices)) +
    (∑ b ∈ middle, ∑ k ∈ b,
      τ k *
        (-η k * discretePathIntegral (damping k) start vertices +
          coupling k * discretePathIntegral (returned k) start vertices)) +
    (∑ b ∈ right, ∑ k ∈ b,
      τ k *
        (-η k * discretePathIntegral (damping k) start vertices +
          coupling k * discretePathIntegral (returned k) start vertices)) +
    (∑ b ∈ fourth, ∑ k ∈ b,
      τ k *
        (-η k * discretePathIntegral (damping k) start vertices +
          coupling k * discretePathIntegral (returned k) start vertices)) +
    (∑ b ∈ left ∩ middle ∩ right, ∑ k ∈ b,
      τ k *
        (-η k * discretePathIntegral (damping k) start vertices +
          coupling k * discretePathIntegral (returned k) start vertices)) +
    (∑ b ∈ left ∩ middle ∩ fourth, ∑ k ∈ b,
      τ k *
        (-η k * discretePathIntegral (damping k) start vertices +
          coupling k * discretePathIntegral (returned k) start vertices)) +
    (∑ b ∈ left ∩ right ∩ fourth, ∑ k ∈ b,
      τ k *
        (-η k * discretePathIntegral (damping k) start vertices +
          coupling k * discretePathIntegral (returned k) start vertices)) +
    (∑ b ∈ middle ∩ right ∩ fourth, ∑ k ∈ b,
      τ k *
        (-η k * discretePathIntegral (damping k) start vertices +
          coupling k * discretePathIntegral (returned k) start vertices)) := by
  classical
  let phase : Finset ι → ℝ := fun b =>
    ∑ k ∈ b,
      τ k *
        (-η k * discretePathIntegral (damping k) start vertices +
          coupling k * discretePathIntegral (returned k) start vertices)
  have hleftUnion :
      (left ∪ middle ∪ right) ∩ fourth =
        (left ∩ fourth) ∪ (middle ∩ fourth) ∪
          (right ∩ fourth) := by
    ext b
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto
  have hpairLM :
      (left ∩ fourth) ∩ (middle ∩ fourth) =
        left ∩ middle ∩ fourth := by
    ext b
    simp only [Finset.mem_inter]
    tauto
  have hpairLR :
      (left ∩ fourth) ∩ (right ∩ fourth) =
        left ∩ right ∩ fourth := by
    ext b
    simp only [Finset.mem_inter]
    tauto
  have hpairMR :
      (middle ∩ fourth) ∩ (right ∩ fourth) =
        middle ∩ right ∩ fourth := by
    ext b
    simp only [Finset.mem_inter]
    tauto
  have hquad :
      (left ∩ fourth) ∩ (middle ∩ fourth) ∩
          (right ∩ fourth) =
        left ∩ middle ∩ right ∩ fourth := by
    ext b
    simp only [Finset.mem_inter]
    tauto
  have hbase :
      (∑ b ∈ left ∪ middle ∪ right, phase b) +
        (∑ b ∈ left ∩ middle, phase b) +
        (∑ b ∈ left ∩ right, phase b) +
        (∑ b ∈ middle ∩ right, phase b) =
      (∑ b ∈ left, phase b) + (∑ b ∈ middle, phase b) +
        (∑ b ∈ right, phase b) +
        (∑ b ∈ left ∩ middle ∩ right, phase b) := by
    simpa [phase] using
      (finiteHolonomyFeedback_fullyVarying_overlapping_blocks_background_normalized_phase_inclusion_exclusion_three_families
        damping returned start vertices τ η coupling left middle right)
  have hinter :
      (∑ b ∈ (left ∪ middle ∪ right) ∩ fourth, phase b) +
        (∑ b ∈ left ∩ middle ∩ fourth, phase b) +
        (∑ b ∈ left ∩ right ∩ fourth, phase b) +
        (∑ b ∈ middle ∩ right ∩ fourth, phase b) =
      (∑ b ∈ left ∩ fourth, phase b) +
        (∑ b ∈ middle ∩ fourth, phase b) +
        (∑ b ∈ right ∩ fourth, phase b) +
        (∑ b ∈ left ∩ middle ∩ right ∩ fourth, phase b) := by
    have hthree :=
      finiteHolonomyFeedback_fullyVarying_overlapping_blocks_background_normalized_phase_inclusion_exclusion_three_families
        damping returned start vertices τ η coupling
        (left ∩ fourth) (middle ∩ fourth) (right ∩ fourth)
    rw [hquad, hpairLM, hpairLR, hpairMR, ← hleftUnion] at hthree
    simpa [phase] using hthree
  have hunionFourth :=
    Finset.sum_union_inter
      (s₁ := left ∪ middle ∪ right) (s₂ := fourth) (f := phase)
  dsimp only [phase] at hbase hinter hunionFourth
  linear_combination hunionFourth + hbase - hinter


/--
Multiplicative three-family inclusion-exclusion for
background-normalized holonomy over arbitrary overlapping finite
channel-block families. The union product, corrected by all three
pairwise-intersection products, equals the product of the three
individual family aggregates and the triple-intersection product.
Thus repeated block incidence is retained exactly at the holonomy
level, not only in the additive phase ledger.

**Assumptions:** a finite channel type with decidable equality, three
arbitrary finite families of finite channel blocks, a common finite
path and background connection, and arbitrary real channel
parameters and edge cochains. No disjointness, positivity, or
nonvanishing assumption is required.
-/

theorem finiteHolonomyFeedback_fullyVarying_overlapping_blocks_background_normalized_multiplicative_inclusion_exclusion_three_families
    {V ι : Type*} [DecidableEq ι]
    (A₀ : DiscreteConnection V)
    (damping returned : ι → DiscreteConnection V)
    (Φ : DiscreteGaugeParameter V)
    (start : V) (vertices : List V)
    (τ η coupling : ι → ℝ)
    (left middle right : Finset (Finset ι)) :
    let factor : Finset ι → ℂ := fun b =>
      ∏ k ∈ b,
        (discretePathHolonomy
          (finiteAffineConnection A₀
            (finiteHolonomyFeedbackVelocity (η k) (coupling k)
              (damping k) (returned k) Φ) (τ k))
          start vertices /
          discretePathHolonomy A₀ start vertices)
    (∏ b ∈ left ∪ middle ∪ right, factor b) *
      (∏ b ∈ left ∩ middle, factor b) *
      (∏ b ∈ left ∩ right, factor b) *
      (∏ b ∈ middle ∩ right, factor b) =
    (∏ b ∈ left, factor b) *
      (∏ b ∈ middle, factor b) *
      (∏ b ∈ right, factor b) *
      (∏ b ∈ left ∩ middle ∩ right, factor b) := by
  classical
  let factor : Finset ι → ℂ := fun b =>
    ∏ k ∈ b,
      (discretePathHolonomy
        (finiteAffineConnection A₀
          (finiteHolonomyFeedbackVelocity (η k) (coupling k)
            (damping k) (returned k) Φ) (τ k))
        start vertices /
        discretePathHolonomy A₀ start vertices)
  have hAB :=
    Finset.prod_union_inter (s₁ := left) (s₂ := middle)
      (f := factor)
  have hABC :=
    Finset.prod_union_inter (s₁ := left ∪ middle) (s₂ := right)
      (f := factor)
  have hABCinter :=
    Finset.prod_union_inter (s₁ := left ∩ right)
      (s₂ := middle ∩ right) (f := factor)
  have hunion :
      (left ∪ middle) ∩ right =
        (left ∩ right) ∪ (middle ∩ right) := by
    ext b
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto
  have hinter :
      (left ∩ right) ∩ (middle ∩ right) =
        left ∩ middle ∩ right := by
    ext b
    simp only [Finset.mem_inter]
    tauto
  rw [hinter] at hABCinter
  rw [hunion] at hABC
  change
    (∏ b ∈ left ∪ middle ∪ right, factor b) *
      (∏ b ∈ left ∩ middle, factor b) *
      (∏ b ∈ left ∩ right, factor b) *
      (∏ b ∈ middle ∩ right, factor b) =
    (∏ b ∈ left, factor b) *
      (∏ b ∈ middle, factor b) *
      (∏ b ∈ right, factor b) *
      (∏ b ∈ left ∩ middle ∩ right, factor b)
  linear_combination
    ((∏ b ∈ right, factor b) *
      (∏ b ∈ left ∩ middle ∩ right, factor b)) * hAB +
    ((∏ b ∈ left ∩ middle, factor b) *
      (∏ b ∈ left ∩ middle ∩ right, factor b)) * hABC -
    ((∏ b ∈ left ∪ middle ∪ right, factor b) *
      (∏ b ∈ left ∩ middle, factor b)) * hABCinter



/--
Multiplicative inclusion-exclusion for two arbitrary overlapping
families of finite channel blocks. The normalized holonomy product over
their union, multiplied by the product over their intersection, equals
the product of the two family products. This is the exact two-family
overlap correction, with each block retaining its own background
normalization.

**Assumptions:** a channel type with decidable equality, two arbitrary
finite families of finite channel blocks, a common finite path and
background connection, and arbitrary real channel parameters and edge
cochains. No disjointness, positivity, or nonvanishing assumption is
required.
-/
theorem finiteHolonomyFeedback_fullyVarying_overlapping_blocks_background_normalized_multiplicative_inclusion_exclusion_two_families
    {V ι : Type*} [DecidableEq ι]
    (A₀ : DiscreteConnection V)
    (damping returned : ι → DiscreteConnection V)
    (Φ : DiscreteGaugeParameter V)
    (start : V) (vertices : List V)
    (τ η coupling : ι → ℝ)
    (left right : Finset (Finset ι)) :
    let factor : Finset ι → ℂ := fun b =>
      ∏ k ∈ b,
        (discretePathHolonomy
          (finiteAffineConnection A₀
            (finiteHolonomyFeedbackVelocity (η k) (coupling k)
              (damping k) (returned k) Φ) (τ k))
          start vertices /
          discretePathHolonomy A₀ start vertices)
    (∏ b ∈ left ∪ right, factor b) *
      (∏ b ∈ left ∩ right, factor b) =
    (∏ b ∈ left, factor b) *
      (∏ b ∈ right, factor b) := by
  classical
  simpa using
    (finiteHolonomyFeedback_fullyVarying_overlapping_blocks_background_normalized_multiplicative_inclusion_exclusion_three_families
      A₀ damping returned Φ start vertices τ η coupling left right
      (∅ : Finset (Finset ι)))

/--
Multiplicative four-family inclusion-exclusion for background-normalized
holonomy over arbitrary overlapping finite channel-block families.
The product over the four-family union, all six pairwise intersections,
and the fourfold intersection equals the product over the four individual
families and all four triple intersections. This retains repeated block
incidence exactly at the holonomy level without requiring disjointness.

**Assumptions:** a channel type with decidable equality, four arbitrary
finite families of finite channel blocks, a common finite path and
background connection, and arbitrary real channel parameters and edge
cochains. No disjointness, positivity, or nonvanishing assumption is
required.
-/
theorem finiteHolonomyFeedback_fullyVarying_overlapping_blocks_background_normalized_multiplicative_inclusion_exclusion_four_families
    {V ι : Type*} [DecidableEq ι]
    (A₀ : DiscreteConnection V)
    (damping returned : ι → DiscreteConnection V)
    (Φ : DiscreteGaugeParameter V)
    (start : V) (vertices : List V)
    (τ η coupling : ι → ℝ)
    (left middle right fourth : Finset (Finset ι)) :
    let factor : Finset ι → ℂ := fun b =>
      ∏ k ∈ b,
        (discretePathHolonomy
          (finiteAffineConnection A₀
            (finiteHolonomyFeedbackVelocity (η k) (coupling k)
              (damping k) (returned k) Φ) (τ k))
          start vertices /
          discretePathHolonomy A₀ start vertices)
    let P : Finset (Finset ι) → ℂ := fun family =>
      ∏ b ∈ family, factor b
    P (left ∪ middle ∪ right ∪ fourth) *
        P (left ∩ middle) * P (left ∩ right) *
        P (left ∩ fourth) * P (middle ∩ right) *
        P (middle ∩ fourth) * P (right ∩ fourth) *
        P (left ∩ middle ∩ right ∩ fourth) =
      P left * P middle * P right * P fourth *
        P (left ∩ middle ∩ right) *
        P (left ∩ middle ∩ fourth) *
        P (left ∩ right ∩ fourth) *
        P (middle ∩ right ∩ fourth) := by
  classical
  let factor : Finset ι → ℂ := fun b =>
    ∏ k ∈ b,
      (discretePathHolonomy
        (finiteAffineConnection A₀
          (finiteHolonomyFeedbackVelocity (η k) (coupling k)
            (damping k) (returned k) Φ) (τ k))
        start vertices /
        discretePathHolonomy A₀ start vertices)
  let P : Finset (Finset ι) → ℂ := fun family =>
    ∏ b ∈ family, factor b
  have hthree :
      P (left ∪ middle ∪ right) *
          P (left ∩ middle) * P (left ∩ right) *
          P (middle ∩ right) =
        P left * P middle * P right *
          P (left ∩ middle ∩ right) := by
    simpa [P, factor] using
      (finiteHolonomyFeedback_fullyVarying_overlapping_blocks_background_normalized_multiplicative_inclusion_exclusion_three_families
        A₀ damping returned Φ start vertices τ η coupling
        left middle right)
  have hthreeD :
      P ((left ∩ fourth) ∪ (middle ∩ fourth) ∪ (right ∩ fourth)) *
          P ((left ∩ fourth) ∩ (middle ∩ fourth)) *
          P ((left ∩ fourth) ∩ (right ∩ fourth)) *
          P ((middle ∩ fourth) ∩ (right ∩ fourth)) =
        P (left ∩ fourth) * P (middle ∩ fourth) *
          P (right ∩ fourth) *
          P ((left ∩ fourth) ∩ (middle ∩ fourth) ∩
            (right ∩ fourth)) := by
    simpa [P, factor] using
      (finiteHolonomyFeedback_fullyVarying_overlapping_blocks_background_normalized_multiplicative_inclusion_exclusion_three_families
        A₀ damping returned Φ start vertices τ η coupling
        (left ∩ fourth) (middle ∩ fourth) (right ∩ fourth))
  have hunion :
      (left ∪ middle ∪ right) ∩ fourth =
        (left ∩ fourth) ∪ (middle ∩ fourth) ∪ (right ∩ fourth) := by
    ext b
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto
  have hquad :
      (left ∩ fourth) ∩ (middle ∩ fourth) ∩
          (right ∩ fourth) =
        left ∩ middle ∩ right ∩ fourth := by
    ext b
    simp only [Finset.mem_inter]
    tauto
  have hunionProduct :=
    Finset.prod_union_inter
      (s₁ := left ∪ middle ∪ right) (s₂ := fourth)
      (f := factor)
  rw [hunion] at hunionProduct
  change
    P (left ∪ middle ∪ right ∪ fourth) *
        P ((left ∩ fourth) ∪ (middle ∩ fourth) ∪ (right ∩ fourth)) =
      P (left ∪ middle ∪ right) * P fourth at hunionProduct
  have hpair1 :
      (left ∩ fourth) ∩ (middle ∩ fourth) =
        left ∩ middle ∩ fourth := by
    ext b
    simp only [Finset.mem_inter]
    tauto
  have hpair2 :
      (left ∩ fourth) ∩ (right ∩ fourth) =
        left ∩ right ∩ fourth := by
    ext b
    simp only [Finset.mem_inter]
    tauto
  have hpair3 :
      (middle ∩ fourth) ∩ (right ∩ fourth) =
        middle ∩ right ∩ fourth := by
    ext b
    simp only [Finset.mem_inter]
    tauto
  rw [hquad, hpair1, hpair2, hpair3] at hthreeD
  calc
    P (left ∪ middle ∪ right ∪ fourth) *
        P (left ∩ middle) * P (left ∩ right) *
        P (left ∩ fourth) * P (middle ∩ right) *
        P (middle ∩ fourth) * P (right ∩ fourth) *
        P (left ∩ middle ∩ right ∩ fourth)
        =
      (P (left ∪ middle ∪ right ∪ fourth) *
        P ((left ∩ fourth) ∪ (middle ∩ fourth) ∪
          (right ∩ fourth))) *
        (P (left ∩ middle) * P (left ∩ right) *
          P (middle ∩ right)) *
        (P (left ∩ middle ∩ fourth) *
          P (left ∩ right ∩ fourth) *
          P (middle ∩ right ∩ fourth)) := by
            linear_combination
              -(P (left ∪ middle ∪ right ∪ fourth) *
                P (left ∩ middle) * P (left ∩ right) *
                P (middle ∩ right)) * hthreeD
    _ =
      (P (left ∪ middle ∪ right) * P fourth) *
        (P (left ∩ middle) * P (left ∩ right) *
          P (middle ∩ right)) *
        (P (left ∩ middle ∩ fourth) *
          P (left ∩ right ∩ fourth) *
          P (middle ∩ right ∩ fourth)) := by
            linear_combination
              (P (left ∩ middle) * P (left ∩ right) *
                P (middle ∩ right) *
                P (left ∩ middle ∩ fourth) *
                P (left ∩ right ∩ fourth) *
                P (middle ∩ right ∩ fourth)) * hunionProduct
    _ =
      (P left * P middle * P right *
        P (left ∩ middle ∩ right)) * P fourth *
        (P (left ∩ middle ∩ fourth) *
          P (left ∩ right ∩ fourth) *
          P (middle ∩ right ∩ fourth)) := by
            linear_combination
              (P fourth *
                P (left ∩ middle ∩ fourth) *
                P (left ∩ right ∩ fourth) *
                P (middle ∩ right ∩ fourth)) * hthree
    _ =
      P left * P middle * P right * P fourth *
        P (left ∩ middle ∩ right) *
        P (left ∩ middle ∩ fourth) *
        P (left ∩ right ∩ fourth) *
        P (middle ∩ right ∩ fourth) := by
          ring


/--
For an arbitrary finite heterogeneous channel family, multiplying the
background-normalized holonomy at each channel by its partner with the
source coupling reversed cancels every returned-source contribution.
The aggregate phase is exactly the sum of the damping circulations,
with each channel retaining its own time and damping coefficient.

**Assumptions:** a finite channel type with decidable equality, a
common closed finite path, a common initial connection and temporal-gauge
potential, and arbitrary real channelwise times, damping coefficients,
source couplings, and edge cochains. No positivity, channelwise
nonvanishing, or homogeneity assumption is required.
-/
theorem finiteHolonomyFeedback_fullyVarying_channel_product_background_normalized_source_pair_cancellation
    {V ι : Type*} [DecidableEq ι]
    (A₀ : DiscreteConnection V)
    (damping returned : ι → DiscreteConnection V)
    (Φ : DiscreteGaugeParameter V)
    (start : V) (vertices : List V)
    (τ η coupling : ι → ℝ)
    (s : Finset ι)
    (hclosed : discretePathEndpoint start vertices = start) :
    (∏ k ∈ s,
      (discretePathHolonomy
        (finiteAffineConnection A₀
          (finiteHolonomyFeedbackVelocity (η k) (coupling k)
            (damping k) (returned k) Φ) (τ k))
        start vertices /
        discretePathHolonomy A₀ start vertices) *
      (discretePathHolonomy
        (finiteAffineConnection A₀
          (finiteHolonomyFeedbackVelocity (η k) (-coupling k)
            (damping k) (returned k) Φ) (τ k))
        start vertices /
        discretePathHolonomy A₀ start vertices)) =
      Complex.exp
        (Complex.I *
          (((∑ k ∈ s,
              τ k * (-2 * η k *
                discretePathIntegral (damping k) start vertices)) : ℝ) : ℂ)) := by
  classical
  let plusPhase : ℝ :=
    ∑ k ∈ s,
      τ k *
        (-η k * discretePathIntegral (damping k) start vertices +
          coupling k * discretePathIntegral (returned k) start vertices)
  let minusPhase : ℝ :=
    ∑ k ∈ s,
      τ k *
        (-η k * discretePathIntegral (damping k) start vertices +
          -coupling k * discretePathIntegral (returned k) start vertices)
  let dampingPhase : ℝ :=
    ∑ k ∈ s,
      τ k * (-2 * η k *
        discretePathIntegral (damping k) start vertices)
  have hplus :=
    finiteHolonomyFeedback_fullyVarying_channel_product_background_normalized
      A₀ damping returned Φ start vertices τ η coupling s hclosed
  have hminus :=
    finiteHolonomyFeedback_fullyVarying_channel_product_background_normalized
      A₀ damping returned Φ start vertices τ η
      (fun k => -coupling k) s hclosed
  have hphase : plusPhase + minusPhase = dampingPhase := by
    dsimp [plusPhase, minusPhase, dampingPhase]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have hplus' :
      (∏ k ∈ s,
        discretePathHolonomy
          (finiteAffineConnection A₀
            (finiteHolonomyFeedbackVelocity (η k) (coupling k)
              (damping k) (returned k) Φ) (τ k))
          start vertices /
          discretePathHolonomy A₀ start vertices) =
        Complex.exp (Complex.I * (plusPhase : ℂ)) := by
    simpa [plusPhase] using hplus
  have hminus' :
      (∏ k ∈ s,
        discretePathHolonomy
          (finiteAffineConnection A₀
            (finiteHolonomyFeedbackVelocity (η k) (-coupling k)
              (damping k) (returned k) Φ) (τ k))
          start vertices /
          discretePathHolonomy A₀ start vertices) =
        Complex.exp (Complex.I * (minusPhase : ℂ)) := by
    simpa [minusPhase] using hminus
  rw [Finset.prod_mul_distrib, hplus', hminus', ← Complex.exp_add]
  congr 1
  rw [← mul_add]
  congr 1
  rw [← Complex.ofReal_add]
  simpa [dampingPhase] using congrArg (fun x : ℝ => (x : ℂ)) hphase


/--
Source-reversal cancellation for an arbitrary finite family of
possibly overlapping channel blocks. Pairing each block's
background-normalized holonomy with the same block's holonomy under
reversal of every source coupling cancels the returned-source
circulation, leaving the damping circulation counted once for every
block-channel incidence. Overlapping blocks therefore retain their
multiplicity exactly.

**Assumptions:** a finite channel type with decidable equality, a
finite family of finite channel blocks, a common closed finite path,
a common initial connection and temporal-gauge potential, and
arbitrary real channelwise times, damping coefficients, source
couplings, and edge cochains. No disjointness, positivity, or
nonvanishing assumption is required.
-/
theorem finiteHolonomyFeedback_fullyVarying_overlapping_blocks_background_normalized_source_pair_cancellation
    {V ι : Type*} [DecidableEq ι]
    (A₀ : DiscreteConnection V)
    (damping returned : ι → DiscreteConnection V)
    (Φ : DiscreteGaugeParameter V)
    (start : V) (vertices : List V)
    (τ η coupling : ι → ℝ)
    (blocks : Finset (Finset ι))
    (hclosed : discretePathEndpoint start vertices = start) :
    (∏ b ∈ blocks, ∏ k ∈ b,
      (discretePathHolonomy
        (finiteAffineConnection A₀
          (finiteHolonomyFeedbackVelocity (η k) (coupling k)
            (damping k) (returned k) Φ) (τ k))
        start vertices /
        discretePathHolonomy A₀ start vertices) *
      (discretePathHolonomy
        (finiteAffineConnection A₀
          (finiteHolonomyFeedbackVelocity (η k) (-coupling k)
            (damping k) (returned k) Φ) (τ k))
        start vertices /
        discretePathHolonomy A₀ start vertices)) =
      Complex.exp
        (Complex.I *
          (((∑ b ∈ blocks, ∑ k ∈ b,
              τ k * (-2 * η k *
                discretePathIntegral (damping k) start vertices)) : ℝ) : ℂ)) := by
  classical
  let plusPhase : ℝ :=
    ∑ b ∈ blocks, ∑ k ∈ b,
      τ k *
        (-η k * discretePathIntegral (damping k) start vertices +
          coupling k * discretePathIntegral (returned k) start vertices)
  let minusPhase : ℝ :=
    ∑ b ∈ blocks, ∑ k ∈ b,
      τ k *
        (-η k * discretePathIntegral (damping k) start vertices +
          -coupling k * discretePathIntegral (returned k) start vertices)
  let dampingPhase : ℝ :=
    ∑ b ∈ blocks, ∑ k ∈ b,
      τ k * (-2 * η k *
        discretePathIntegral (damping k) start vertices)
  have hplus :=
    finiteHolonomyFeedback_fullyVarying_overlapping_blocks_background_normalized
      A₀ damping returned Φ start vertices τ η coupling blocks hclosed
  have hminus :=
    finiteHolonomyFeedback_fullyVarying_overlapping_blocks_background_normalized
      A₀ damping returned Φ start vertices τ η
      (fun k => -coupling k) blocks hclosed
  have hphase : plusPhase + minusPhase = dampingPhase := by
    dsimp [plusPhase, minusPhase, dampingPhase]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b hb
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have hplus' :
      (∏ b ∈ blocks, ∏ k ∈ b,
        (discretePathHolonomy
          (finiteAffineConnection A₀
            (finiteHolonomyFeedbackVelocity (η k) (coupling k)
              (damping k) (returned k) Φ) (τ k))
          start vertices /
          discretePathHolonomy A₀ start vertices)) =
        Complex.exp (Complex.I * (plusPhase : ℂ)) := by
    simpa [plusPhase] using hplus
  have hminus' :
      (∏ b ∈ blocks, ∏ k ∈ b,
        (discretePathHolonomy
          (finiteAffineConnection A₀
            (finiteHolonomyFeedbackVelocity (η k) (-coupling k)
              (damping k) (returned k) Φ) (τ k))
          start vertices /
          discretePathHolonomy A₀ start vertices)) =
        Complex.exp (Complex.I * (minusPhase : ℂ)) := by
    simpa [minusPhase] using hminus
  simp only [Finset.prod_mul_distrib]
  rw [hplus', hminus', ← Complex.exp_add]
  congr 1
  rw [← mul_add]
  congr 1
  rw [← Complex.ofReal_add]
  simpa [dampingPhase] using
    congrArg (fun x : ℝ => (x : ℂ)) hphase



/--
Selective source-reversal cancellation for an arbitrary finite family
of possibly overlapping channel blocks. A chosen finite set of channels
has its source coupling reversed in the partner product, so its returned-
source circulation cancels; channels outside that set retain twice their
original source circulation. Every block-channel incidence, including
overlaps, is counted with its original multiplicity.

**Assumptions:** a finite channel type with decidable equality, a finite
family of finite channel blocks, a selected finite channel subset, a
common closed finite path, a common initial connection and temporal-gauge
potential, and arbitrary real channelwise times, damping coefficients,
source couplings, and edge cochains. No disjointness, positivity, or
nonvanishing assumption is required.
-/
theorem finiteHolonomyFeedback_fullyVarying_overlapping_blocks_selective_source_pair_cancellation
    {V ι : Type*} [DecidableEq ι]
    (A₀ : DiscreteConnection V)
    (damping returned : ι → DiscreteConnection V)
    (Φ : DiscreteGaugeParameter V)
    (start : V) (vertices : List V)
    (τ η coupling : ι → ℝ)
    (blocks : Finset (Finset ι))
    (selected : Finset ι)
    (hclosed : discretePathEndpoint start vertices = start) :
    (∏ b ∈ blocks, ∏ k ∈ b,
      (discretePathHolonomy
        (finiteAffineConnection A₀
          (finiteHolonomyFeedbackVelocity (η k) (coupling k)
            (damping k) (returned k) Φ) (τ k))
        start vertices /
        discretePathHolonomy A₀ start vertices) *
      (discretePathHolonomy
        (finiteAffineConnection A₀
          (finiteHolonomyFeedbackVelocity (η k)
            (if k ∈ selected then -coupling k else coupling k)
            (damping k) (returned k) Φ) (τ k))
        start vertices /
        discretePathHolonomy A₀ start vertices)) =
      Complex.exp
        (Complex.I *
          (((∑ b ∈ blocks, ∑ k ∈ b,
              τ k *
                (-2 * η k * discretePathIntegral (damping k) start vertices +
                  (if k ∈ selected then 0 else
                    2 * coupling k *
                      discretePathIntegral (returned k) start vertices))) : ℝ) : ℂ)) := by
  classical
  let adjustedCoupling : ι → ℝ := fun k =>
    if k ∈ selected then -coupling k else coupling k
  let plusPhase : ℝ :=
    ∑ b ∈ blocks, ∑ k ∈ b,
      τ k *
        (-η k * discretePathIntegral (damping k) start vertices +
          coupling k * discretePathIntegral (returned k) start vertices)
  let adjustedPhase : ℝ :=
    ∑ b ∈ blocks, ∑ k ∈ b,
      τ k *
        (-η k * discretePathIntegral (damping k) start vertices +
          adjustedCoupling k *
            discretePathIntegral (returned k) start vertices)
  let residualPhase : ℝ :=
    ∑ b ∈ blocks, ∑ k ∈ b,
      τ k *
        (-2 * η k * discretePathIntegral (damping k) start vertices +
          (if k ∈ selected then 0 else
            2 * coupling k *
              discretePathIntegral (returned k) start vertices))
  have hplus :=
    finiteHolonomyFeedback_fullyVarying_overlapping_blocks_background_normalized
      A₀ damping returned Φ start vertices τ η coupling blocks hclosed
  have hadjusted :=
    finiteHolonomyFeedback_fullyVarying_overlapping_blocks_background_normalized
      A₀ damping returned Φ start vertices τ η adjustedCoupling blocks hclosed
  have hphase : plusPhase + adjustedPhase = residualPhase := by
    dsimp [plusPhase, adjustedPhase, residualPhase, adjustedCoupling]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b hb
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hs : k ∈ selected <;> simp [hs] <;> ring
  have hplus' :
      (∏ b ∈ blocks, ∏ k ∈ b,
        (discretePathHolonomy
          (finiteAffineConnection A₀
            (finiteHolonomyFeedbackVelocity (η k) (coupling k)
              (damping k) (returned k) Φ) (τ k))
          start vertices /
          discretePathHolonomy A₀ start vertices)) =
        Complex.exp (Complex.I * (plusPhase : ℂ)) := by
    simpa [plusPhase] using hplus
  have hadjusted' :
      (∏ b ∈ blocks, ∏ k ∈ b,
        (discretePathHolonomy
          (finiteAffineConnection A₀
            (finiteHolonomyFeedbackVelocity (η k) (adjustedCoupling k)
              (damping k) (returned k) Φ) (τ k))
          start vertices /
          discretePathHolonomy A₀ start vertices)) =
        Complex.exp (Complex.I * (adjustedPhase : ℂ)) := by
    simpa [adjustedPhase] using hadjusted
  simp only [Finset.prod_mul_distrib]
  rw [hplus', hadjusted', ← Complex.exp_add]
  congr 1
  rw [← mul_add]
  congr 1
  rw [← Complex.ofReal_add]
  simpa [residualPhase] using
    congrArg (fun x : ℝ => (x : ℂ)) hphase



/--
Blockwise selective source-reversal for an arbitrary finite family
of possibly overlapping channel blocks. The partner reverses the
source coupling only inside selected blocks, rather than globally
per channel. Thus a channel occurring in both selected and unselected
blocks contributes cancellation on selected incidences and twice its
source circulation on unselected incidences. Overlap multiplicity is
preserved incidence by incidence.

**Assumptions:** a finite channel type with decidable equality, a
finite family of finite channel blocks, a selected subfamily of blocks,
a common closed finite path, a common initial connection and
temporal-gauge potential, and arbitrary real channelwise parameters
and edge cochains. No disjointness, positivity, or nonvanishing
assumption is required.
-/
theorem finiteHolonomyFeedback_fullyVarying_overlapping_blocks_blockwise_source_pair_cancellation
    {V ι : Type*} [DecidableEq ι]
    (A₀ : DiscreteConnection V)
    (damping returned : ι → DiscreteConnection V)
    (Φ : DiscreteGaugeParameter V)
    (start : V) (vertices : List V)
    (τ η coupling : ι → ℝ)
    (blocks selectedBlocks : Finset (Finset ι))
    (hclosed : discretePathEndpoint start vertices = start) :
    (∏ b ∈ blocks,
      ∏ k ∈ b,
        (discretePathHolonomy
          (finiteAffineConnection A₀
            (finiteHolonomyFeedbackVelocity (η k) (coupling k)
              (damping k) (returned k) Φ) (τ k))
          start vertices /
          discretePathHolonomy A₀ start vertices) *
        (discretePathHolonomy
          (finiteAffineConnection A₀
            (finiteHolonomyFeedbackVelocity (η k)
              (if b ∈ selectedBlocks then -coupling k else coupling k)
              (damping k) (returned k) Φ) (τ k))
          start vertices /
          discretePathHolonomy A₀ start vertices)) =
      Complex.exp
        (Complex.I *
          (((∑ b ∈ blocks, ∑ k ∈ b,
              τ k *
                (-2 * η k * discretePathIntegral (damping k) start vertices +
                  (if b ∈ selectedBlocks then 0 else
                    2 * coupling k *
                      discretePathIntegral (returned k) start vertices))) : ℝ) : ℂ)) := by
  classical
  let adjustedCoupling (b : Finset ι) : ι → ℝ := fun k =>
    if b ∈ selectedBlocks then -coupling k else coupling k
  let plusPhase : ℝ :=
    ∑ b ∈ blocks, ∑ k ∈ b,
      τ k *
        (-η k * discretePathIntegral (damping k) start vertices +
          coupling k * discretePathIntegral (returned k) start vertices)
  let adjustedPhase : ℝ :=
    ∑ b ∈ blocks, ∑ k ∈ b,
      τ k *
        (-η k * discretePathIntegral (damping k) start vertices +
          adjustedCoupling b k *
            discretePathIntegral (returned k) start vertices)
  let residualPhase : ℝ :=
    ∑ b ∈ blocks, ∑ k ∈ b,
      τ k *
        (-2 * η k * discretePathIntegral (damping k) start vertices +
          (if b ∈ selectedBlocks then 0 else
            2 * coupling k *
              discretePathIntegral (returned k) start vertices))
  have hplus :=
    finiteHolonomyFeedback_fullyVarying_overlapping_blocks_background_normalized
      A₀ damping returned Φ start vertices τ η coupling blocks hclosed
  have hadjusted :
      (∏ b ∈ blocks,
        ∏ k ∈ b,
          (discretePathHolonomy
            (finiteAffineConnection A₀
              (finiteHolonomyFeedbackVelocity (η k) (adjustedCoupling b k)
                (damping k) (returned k) Φ) (τ k))
            start vertices /
            discretePathHolonomy A₀ start vertices)) =
        Complex.exp (Complex.I * (adjustedPhase : ℂ)) := by
    have hblock (b : Finset ι) :
        (∏ k ∈ b,
          (discretePathHolonomy
            (finiteAffineConnection A₀
              (finiteHolonomyFeedbackVelocity (η k) (adjustedCoupling b k)
                (damping k) (returned k) Φ) (τ k))
            start vertices /
            discretePathHolonomy A₀ start vertices)) =
          Complex.exp
            (Complex.I *
              (((∑ k ∈ b,
                  τ k *
                    (-η k * discretePathIntegral (damping k) start vertices +
                      adjustedCoupling b k *
                        discretePathIntegral (returned k) start vertices)) : ℝ) : ℂ)) := by
      exact finiteHolonomyFeedback_fullyVarying_channel_product_background_normalized
        A₀ damping returned Φ start vertices τ η (adjustedCoupling b) b hclosed
    have hfactor :
        (∏ b ∈ blocks,
          ∏ k ∈ b,
            (discretePathHolonomy
              (finiteAffineConnection A₀
                (finiteHolonomyFeedbackVelocity (η k) (adjustedCoupling b k)
                  (damping k) (returned k) Φ) (τ k))
              start vertices /
              discretePathHolonomy A₀ start vertices)) =
          ∏ b ∈ blocks,
            Complex.exp
              (Complex.I *
                (((∑ k ∈ b,
                    τ k *
                      (-η k * discretePathIntegral (damping k) start vertices +
                        adjustedCoupling b k *
                          discretePathIntegral (returned k) start vertices)) : ℝ) : ℂ)) := by
      apply Finset.prod_congr rfl
      intro b hb
      exact hblock b
    rw [hfactor, ← Complex.exp_sum]
    congr 1
    dsimp [adjustedPhase]
    push_cast
    rw [Finset.mul_sum]
  have hphase : plusPhase + adjustedPhase = residualPhase := by
    dsimp [plusPhase, adjustedPhase, residualPhase, adjustedCoupling]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b hb
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hs : b ∈ selectedBlocks <;> simp [hs] <;> ring
  have hplus' :
      (∏ b ∈ blocks,
        ∏ k ∈ b,
          (discretePathHolonomy
            (finiteAffineConnection A₀
              (finiteHolonomyFeedbackVelocity (η k) (coupling k)
                (damping k) (returned k) Φ) (τ k))
            start vertices /
            discretePathHolonomy A₀ start vertices)) =
        Complex.exp (Complex.I * (plusPhase : ℂ)) := by
    simpa [plusPhase] using hplus
  simp only [Finset.prod_mul_distrib]
  rw [hplus', hadjusted, ← Complex.exp_add]
  congr 1
  rw [← mul_add]
  congr 1
  rw [← Complex.ofReal_add]
  simpa [residualPhase] using
    congrArg (fun x : ℝ => (x : ℂ)) hphase


end CRPCRD.Omnidirectional
