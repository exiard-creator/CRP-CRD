import Mathlib

/-!
# Finite factorial contrast for dynamical and geometric phases

A direct finite algebraic formalization of Proposition 14.1 in
"Omnidirectional Complementary Relational Dynamics: Sphere-Indexed
Kernels, Gauge Transport, Memory, and Two-Turn Return".

The four-cell contrast is odd in both the prepared-flow sign and
the loop orientation. It therefore cancels every preparation-only
term and every loop-only term, retaining the bilinear dynamical
contribution plus the corresponding contrast of the residual error.
This is an algebraic discrimination identity, not an experimental
validation or a derivation of the physical radial profile.
-/

namespace CRPCRD.Omnidirectional

noncomputable section

/-- The four-cell phase contrast, with the paper's normalization. -/
def finiteDoubleOddContrast (F : ℝ → ℝ → ℝ) (k₀ : ℝ) : ℝ :=
  (F k₀ 1 - F (-k₀) 1 - F k₀ (-1) + F (-k₀) (-1)) / 4

/-- A phase table with a bilinear dynamical term, a loop-only
geometric term, a preparation-only term, and a residual interaction. -/
def finiteFactorialPhase
    (k₀ A : ℝ)
    (G P E : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun k s => s * k * A + G s 0 + P k 0 + E k s

/-- The double-odd contrast of the ideal bilinear term is k₀ A. -/
theorem finiteDoubleOddContrast_bilinear
    (k₀ A : ℝ) :
    finiteDoubleOddContrast (fun k s => s * k * A) k₀ =
      k₀ * A := by
  unfold finiteDoubleOddContrast
  ring

/-- A term independent of prepared-flow sign is canceled by the
double-odd contrast. -/
theorem finiteDoubleOddContrast_loop_only
    (k₀ : ℝ) (G : ℝ → ℝ) :
    finiteDoubleOddContrast (fun _ s => G s) k₀ = 0 := by
  unfold finiteDoubleOddContrast
  ring

/-- A term independent of loop orientation is canceled by the
double-odd contrast. -/
theorem finiteDoubleOddContrast_preparation_only
    (k₀ : ℝ) (P : ℝ → ℝ) :
    finiteDoubleOddContrast (fun k _ => P k) k₀ = 0 := by
  unfold finiteDoubleOddContrast
  ring

/-- The four-cell contrast of the full model separates the
bilinear dynamical contribution from nuisance terms. -/
theorem finiteFactorialPhase_contrast
    (k₀ A : ℝ) (G P E : ℝ → ℝ → ℝ) :
    finiteDoubleOddContrast
      (finiteFactorialPhase k₀ A G P E) k₀ =
      k₀ * A + finiteDoubleOddContrast E k₀ := by
  unfold finiteDoubleOddContrast finiteFactorialPhase
  ring

/-- If the residual interaction is even in either factor, its
double-odd contrast vanishes. -/
theorem finiteDoubleOddContrast_residual_zero_of_even_flow
    (k₀ : ℝ) (E : ℝ → ℝ → ℝ)
    (heven : ∀ s, E k₀ s = E (-k₀) s) :
    finiteDoubleOddContrast E k₀ = 0 := by
  unfold finiteDoubleOddContrast
  dsimp
  rw [heven 1, heven (-1)]
  ring

/-- If the residual interaction is even under loop reversal, its
double-odd contrast vanishes. -/
theorem finiteDoubleOddContrast_residual_zero_of_even_loop
    (k₀ : ℝ) (E : ℝ → ℝ → ℝ)
    (heven : ∀ k, E k 1 = E k (-1)) :
    finiteDoubleOddContrast E k₀ = 0 := by
  unfold finiteDoubleOddContrast
  dsimp
  rw [heven k₀, heven (-k₀)]
  ring

/-- An aligned-gradient null preparation, represented by A = 0,
has no ideal bilinear double-odd signal. -/
theorem finiteFactorialPhase_aligned_null
    (k₀ : ℝ) (G P E : ℝ → ℝ → ℝ) :
    finiteDoubleOddContrast
      (finiteFactorialPhase k₀ 0 G P E) k₀ =
      finiteDoubleOddContrast E k₀ := by
  rw [finiteFactorialPhase_contrast]
  ring

/-- Reversing the prepared-flow amplitude reverses the ideal
dynamical contrast. -/
theorem finiteDoubleOddContrast_flow_reversal
    (k₀ A : ℝ) :
    finiteDoubleOddContrast (fun k s => s * k * (-A)) k₀ =
      - finiteDoubleOddContrast (fun k s => s * k * A) k₀ := by
  unfold finiteDoubleOddContrast
  ring

/-- Reversing the orientation convention changes the sign of the
ideal bilinear dynamical contrast. -/
theorem finiteDoubleOddContrast_loop_reversal
    (k₀ A : ℝ) :
    finiteDoubleOddContrast (fun k s => (-s) * k * A) k₀ =
      - finiteDoubleOddContrast (fun k s => s * k * A) k₀ := by
  unfold finiteDoubleOddContrast
  ring


/-- The odd component under reversal of the prepared-flow sign. -/
def finiteFlowOddPart (F : ℝ → ℝ → ℝ) (k s : ℝ) : ℝ :=
  (F k s - F (-k) s) / 2

/-- The odd component under reversal of loop orientation. -/
def finiteLoopOddPart (F : ℝ → ℝ → ℝ) (k s : ℝ) : ℝ :=
  (F k s - F k (-s)) / 2

/-- The pointwise component odd under both sign reversals. -/
def finiteDoubleOddPart (F : ℝ → ℝ → ℝ) (k s : ℝ) : ℝ :=
  (F k s - F (-k) s - F k (-s) + F (-k) (-s)) / 4

/-- The double-odd projection of the bilinear prepared-flow
and loop term returns their product times the coupling coefficient. -/
theorem finiteDoubleOddPart_bilinear
    (k s A : ℝ) :
    finiteDoubleOddPart (fun x y => y * x * A) k s =
      k * s * A := by
  unfold finiteDoubleOddPart
  ring

/-- A term depending only on loop amplitude is removed by the
double-odd projection at arbitrary amplitudes. -/
theorem finiteDoubleOddPart_loop_only
    (k s : ℝ) (G : ℝ → ℝ) :
    finiteDoubleOddPart (fun _ y => G y) k s = 0 := by
  unfold finiteDoubleOddPart
  ring

/-- A term depending only on prepared-flow amplitude is removed by
the double-odd projection at arbitrary amplitudes. -/
theorem finiteDoubleOddPart_preparation_only
    (k s : ℝ) (P : ℝ → ℝ) :
    finiteDoubleOddPart (fun x _ => P x) k s = 0 := by
  unfold finiteDoubleOddPart
  ring

/-- The arbitrary-amplitude factorial model separates its bilinear
signal from loop-only, preparation-only, and residual terms. -/
theorem finiteFactorialPhase_doubleOddPart
    (k s A : ℝ) (G P E : ℝ → ℝ → ℝ) :
    finiteDoubleOddPart (finiteFactorialPhase k A G P E) k s =
      k * s * A + finiteDoubleOddPart E k s := by
  unfold finiteDoubleOddPart finiteFactorialPhase
  ring

/-- The arbitrary-amplitude aligned-null preparation removes the
ideal bilinear signal and leaves only the residual double-odd part. -/
theorem finiteFactorialPhase_doubleOddPart_aligned_null
    (k s : ℝ) (G P E : ℝ → ℝ → ℝ) :
    finiteDoubleOddPart (finiteFactorialPhase k 0 G P E) k s =
      finiteDoubleOddPart E k s := by
  rw [finiteFactorialPhase_doubleOddPart]
  ring

/-- Adding a term even under prepared-flow reversal does not change
the double-odd projection at arbitrary amplitudes. -/
theorem finiteDoubleOddPart_add_flow_even
    (F G : ℝ → ℝ → ℝ) (k s : ℝ)
    (heven : ∀ y, G k y = G (-k) y) :
    finiteDoubleOddPart (fun x y => F x y + G x y) k s =
      finiteDoubleOddPart F k s := by
  unfold finiteDoubleOddPart
  simp only [heven]

  ring

/-- Adding a term even under loop reversal does not change the
double-odd projection at arbitrary amplitudes. -/
theorem finiteDoubleOddPart_add_loop_even
    (F G : ℝ → ℝ → ℝ) (k s : ℝ)
    (heven : ∀ x, G x s = G x (-s)) :
    finiteDoubleOddPart (fun x y => F x y + G x y) k s =
      finiteDoubleOddPart F k s := by
  unfold finiteDoubleOddPart
  simp only [heven]

  ring

/-- The four-cell contrast is evaluation of the double-odd
component at the normalized experimental settings. -/
theorem finiteDoubleOddContrast_eq_doubleOddPart
    (F : ℝ → ℝ → ℝ) (k₀ : ℝ) :
    finiteDoubleOddContrast F k₀ = finiteDoubleOddPart F k₀ 1 := by
  rfl

/-- Flow-odd projection is odd under prepared-flow reversal. -/
theorem finiteFlowOddPart_neg_flow
    (F : ℝ → ℝ → ℝ) (k s : ℝ) :
    finiteFlowOddPart F (-k) s = -finiteFlowOddPart F k s := by
  unfold finiteFlowOddPart
  ring

/-- Loop-odd projection is odd under orientation reversal. -/
theorem finiteLoopOddPart_neg_loop
    (F : ℝ → ℝ → ℝ) (k s : ℝ) :
    finiteLoopOddPart F k (-s) = -finiteLoopOddPart F k s := by
  unfold finiteLoopOddPart
  ring

/-- Applying the flow-odd projection twice is idempotent. -/
theorem finiteFlowOddPart_idempotent
    (F : ℝ → ℝ → ℝ) (k s : ℝ) :
    finiteFlowOddPart (fun x y => finiteFlowOddPart F x y) k s =
      finiteFlowOddPart F k s := by
  unfold finiteFlowOddPart
  ring

/-- Applying the loop-odd projection twice is idempotent. -/
theorem finiteLoopOddPart_idempotent
    (F : ℝ → ℝ → ℝ) (k s : ℝ) :
    finiteLoopOddPart (fun x y => finiteLoopOddPart F x y) k s =
      finiteLoopOddPart F k s := by
  unfold finiteLoopOddPart
  ring

/-- The flow-odd and loop-odd projections commute. -/
theorem finiteOddProjections_commute
    (F : ℝ → ℝ → ℝ) (k s : ℝ) :
    finiteFlowOddPart
      (fun x y => finiteLoopOddPart F x y) k s =
    finiteLoopOddPart
      (fun x y => finiteFlowOddPart F x y) k s := by
  unfold finiteFlowOddPart finiteLoopOddPart
  ring

/-- The double-odd projection is itself idempotent. -/
theorem finiteDoubleOddPart_idempotent
    (F : ℝ → ℝ → ℝ) (k s : ℝ) :
    finiteDoubleOddPart
      (fun x y => finiteDoubleOddPart F x y) k s =
      finiteDoubleOddPart F k s := by
  unfold finiteDoubleOddPart
  ring


/-- The arbitrary-amplitude double-odd projection is additive in
the phase table. -/
theorem finiteDoubleOddPart_add
    (F G : ℝ → ℝ → ℝ) (k s : ℝ) :
    finiteDoubleOddPart (fun x y => F x y + G x y) k s =
      finiteDoubleOddPart F k s + finiteDoubleOddPart G k s := by
  unfold finiteDoubleOddPart
  ring

/-- The arbitrary-amplitude double-odd projection is homogeneous
under real rescaling of the phase table. -/
theorem finiteDoubleOddPart_smul
    (a : ℝ) (F : ℝ → ℝ → ℝ) (k s : ℝ) :
    finiteDoubleOddPart (fun x y => a * F x y) k s =
      a * finiteDoubleOddPart F k s := by
  unfold finiteDoubleOddPart
  ring

/-- The double-odd projection changes sign under prepared-flow
reversal. -/
theorem finiteDoubleOddPart_neg_flow
    (F : ℝ → ℝ → ℝ) (k s : ℝ) :
    finiteDoubleOddPart F (-k) s =
      -finiteDoubleOddPart F k s := by
  unfold finiteDoubleOddPart
  ring

/-- The double-odd projection changes sign under loop-orientation
reversal. -/
theorem finiteDoubleOddPart_neg_loop
    (F : ℝ → ℝ → ℝ) (k s : ℝ) :
    finiteDoubleOddPart F k (-s) =
      -finiteDoubleOddPart F k s := by
  unfold finiteDoubleOddPart
  ring

/-- Reversing both signs leaves the double-odd projection
unchanged. -/
theorem finiteDoubleOddPart_neg_both
    (F : ℝ → ℝ → ℝ) (k s : ℝ) :
    finiteDoubleOddPart F (-k) (-s) =
      finiteDoubleOddPart F k s := by
  unfold finiteDoubleOddPart
  ring


/-- The four-cell contrast is linear in the phase table. -/
theorem finiteDoubleOddContrast_add
    (F G : ℝ → ℝ → ℝ) (k₀ : ℝ) :
    finiteDoubleOddContrast (fun k s => F k s + G k s) k₀ =
      finiteDoubleOddContrast F k₀ +
        finiteDoubleOddContrast G k₀ := by
  unfold finiteDoubleOddContrast
  ring

/-- The four-cell contrast is homogeneous under real rescaling. -/
theorem finiteDoubleOddContrast_smul
    (c : ℝ) (F : ℝ → ℝ → ℝ) (k₀ : ℝ) :
    finiteDoubleOddContrast (fun k s => c * F k s) k₀ =
      c * finiteDoubleOddContrast F k₀ := by
  unfold finiteDoubleOddContrast
  ring

/-- Adding any term even in the prepared-flow sign leaves the
double-odd contrast unchanged. -/
theorem finiteDoubleOddContrast_add_flow_even
    (F G : ℝ → ℝ → ℝ) (k₀ : ℝ)
    (heven : ∀ s, G k₀ s = G (-k₀) s) :
    finiteDoubleOddContrast (fun k s => F k s + G k s) k₀ =
      finiteDoubleOddContrast F k₀ := by
  unfold finiteDoubleOddContrast
  dsimp
  change
    ((F k₀ 1 + G k₀ 1) - (F (-k₀) 1 + G (-k₀) 1) -
      (F k₀ (-1) + G k₀ (-1)) +
      (F (-k₀) (-1) + G (-k₀) (-1))) / 4 =
    (F k₀ 1 - F (-k₀) 1 - F k₀ (-1) + F (-k₀) (-1)) / 4
  rw [heven 1, heven (-1)]
  ring

/-- Adding any term even under loop reversal leaves the
double-odd contrast unchanged. -/
theorem finiteDoubleOddContrast_add_loop_even
    (F G : ℝ → ℝ → ℝ) (k₀ : ℝ)
    (heven : ∀ k, G k 1 = G k (-1)) :
    finiteDoubleOddContrast (fun k s => F k s + G k s) k₀ =
      finiteDoubleOddContrast F k₀ := by
  unfold finiteDoubleOddContrast
  change
    ((F k₀ 1 + G k₀ 1) - (F (-k₀) 1 + G (-k₀) 1) -
      (F k₀ (-1) + G k₀ (-1)) +
      (F (-k₀) (-1) + G (-k₀) (-1))) / 4 =
    (F k₀ 1 - F (-k₀) 1 - F k₀ (-1) + F (-k₀) (-1)) / 4
  rw [heven k₀, heven (-k₀)]
  ring



/-- The even component under prepared-flow reversal. -/
def finiteFlowEvenPart (F : ℝ → ℝ → ℝ) (k s : ℝ) : ℝ :=
  (F k s + F (-k) s) / 2

/-- The even component under loop reversal. -/
def finiteLoopEvenPart (F : ℝ → ℝ → ℝ) (k s : ℝ) : ℝ :=
  (F k s + F k (-s)) / 2

/-- The double-odd component is the composition of the two
commuting odd projections. -/
theorem finiteDoubleOddPart_eq_composed_projections
    (F : ℝ → ℝ → ℝ) (k s : ℝ) :
    finiteDoubleOddPart F k s =
      finiteFlowOddPart
        (fun x y => finiteLoopOddPart F x y) k s := by
  unfold finiteDoubleOddPart finiteFlowOddPart finiteLoopOddPart
  ring

/-- Every two-sign phase table splits into its four parity sectors:
even-even, even-odd, odd-even, and odd-odd. -/
theorem finiteFourSectorParityDecomposition
    (F : ℝ → ℝ → ℝ) (k s : ℝ) :
    finiteFlowEvenPart
        (fun x y => finiteLoopEvenPart F x y) k s +
      finiteFlowEvenPart
        (fun x y => finiteLoopOddPart F x y) k s +
      finiteFlowOddPart
        (fun x y => finiteLoopEvenPart F x y) k s +
      finiteFlowOddPart
        (fun x y => finiteLoopOddPart F x y) k s =
      F k s := by
  unfold finiteFlowEvenPart finiteLoopEvenPart
    finiteFlowOddPart finiteLoopOddPart
  ring

/-- The four parity sectors are an additive reconstruction of the
entire phase table, with the double-odd sector isolated by the
factorial contrast. -/
theorem finiteFourSectorParityDecomposition_with_doubleOdd
    (F : ℝ → ℝ → ℝ) (k₀ : ℝ) :
    finiteFlowEvenPart
        (fun x y => finiteLoopEvenPart F x y) k₀ 1 +
      finiteFlowEvenPart
        (fun x y => finiteLoopOddPart F x y) k₀ 1 +
      finiteFlowOddPart
        (fun x y => finiteLoopEvenPart F x y) k₀ 1 +
      finiteDoubleOddPart F k₀ 1 =
      F k₀ 1 := by
  rw [finiteDoubleOddPart_eq_composed_projections]
  exact finiteFourSectorParityDecomposition F k₀ 1



/-- At arbitrary prepared-flow and loop amplitudes, the
double-odd projection is bounded by the mean absolute magnitude of
its four sampled residual values. -/
theorem finiteDoubleOddPart_abs_le_corner_mean
    (E : ℝ → ℝ → ℝ) (k s : ℝ) :
    |finiteDoubleOddPart E k s| ≤
      (|E k s| + |E (-k) s| +
        |E k (-s)| + |E (-k) (-s)|) / 4 := by
  unfold finiteDoubleOddPart
  have hfirst :
      |E k s - E (-k) s| ≤ |E k s| + |E (-k) s| := by
    simpa only [sub_eq_add_neg, abs_neg] using
      (abs_add_le (E k s) (-(E (-k) s)))
  have hsecond :
      |(E k s - E (-k) s) - E k (-s)| ≤
        |E k s| + |E (-k) s| + |E k (-s)| := by
    calc
      |(E k s - E (-k) s) - E k (-s)| ≤
          |E k s - E (-k) s| + |E k (-s)| := by
            simpa only [sub_eq_add_neg, abs_neg] using
              (abs_add_le (E k s - E (-k) s) (-(E k (-s))))
      _ ≤ |E k s| + |E (-k) s| + |E k (-s)| := by
            linarith [hfirst]
  have hthird :
      |(E k s - E (-k) s - E k (-s)) +
          E (-k) (-s)| ≤
        |E k s| + |E (-k) s| +
          |E k (-s)| + |E (-k) (-s)| := by
    calc
      |(E k s - E (-k) s - E k (-s)) +
          E (-k) (-s)| ≤
          |E k s - E (-k) s - E k (-s)| +
            |E (-k) (-s)| := abs_add_le _ _
      _ ≤ |E k s| + |E (-k) s| +
            |E k (-s)| + |E (-k) (-s)| := by
            linarith [hsecond]
  rw [abs_div]
  have hfour : (0 : ℝ) ≤ 4 := by norm_num
  rw [abs_of_nonneg hfour]
  exact (div_le_div_of_nonneg_right hthird
    (by norm_num : (0 : ℝ) ≤ 4))

/-- If the residual at each of the four arbitrary-amplitude corners
is bounded by ε, then the double-odd projection has the same error
bound. -/
theorem finiteDoubleOddPart_abs_le_of_cornerwise_bound
    (E : ℝ → ℝ → ℝ) (k s ε : ℝ)
    (h11 : |E k s| ≤ ε)
    (h_11 : |E (-k) s| ≤ ε)
    (h1_1 : |E k (-s)| ≤ ε)
    (h_1_1 : |E (-k) (-s)| ≤ ε) :
    |finiteDoubleOddPart E k s| ≤ ε := by
  have hmean := finiteDoubleOddPart_abs_le_corner_mean E k s
  have hsum :
      |E k s| + |E (-k) s| +
        |E k (-s)| + |E (-k) (-s)| ≤ 4 * ε := by
    linarith
  have hdiv := div_le_div_of_nonneg_right hsum
    (by norm_num : (0 : ℝ) ≤ 4)
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)] at hdiv
  nlinarith

/-- The residual four-cell contrast is bounded by the mean absolute
magnitude of its four sampled residual values. This gives a direct
deterministic error envelope for the factorial estimator. -/
theorem finiteDoubleOddContrast_abs_le_corner_mean
    (E : ℝ → ℝ → ℝ) (k₀ : ℝ) :
    |finiteDoubleOddContrast E k₀| ≤
      (|E k₀ 1| + |E (-k₀) 1| +
        |E k₀ (-1)| + |E (-k₀) (-1)|) / 4 := by
  unfold finiteDoubleOddContrast
  have hfirst :
      |E k₀ 1 - E (-k₀) 1| ≤
        |E k₀ 1| + |E (-k₀) 1| := by
    simpa only [sub_eq_add_neg, abs_neg] using
      (abs_add_le (E k₀ 1) (-(E (-k₀) 1)))
  have hsecond :
      |(E k₀ 1 - E (-k₀) 1) - E k₀ (-1)| ≤
        |E k₀ 1| + |E (-k₀) 1| + |E k₀ (-1)| := by
    calc
      |(E k₀ 1 - E (-k₀) 1) - E k₀ (-1)| ≤
          |E k₀ 1 - E (-k₀) 1| + |E k₀ (-1)| := by
            simpa only [sub_eq_add_neg, abs_neg] using
              (abs_add_le (E k₀ 1 - E (-k₀) 1) (-(E k₀ (-1))))
      _ ≤ |E k₀ 1| + |E (-k₀) 1| + |E k₀ (-1)| := by
            linarith [hfirst]
  have hthird :
      |(E k₀ 1 - E (-k₀) 1 - E k₀ (-1)) +
          E (-k₀) (-1)| ≤
        |E k₀ 1| + |E (-k₀) 1| +
          |E k₀ (-1)| + |E (-k₀) (-1)| := by
    calc
      |(E k₀ 1 - E (-k₀) 1 - E k₀ (-1)) +
          E (-k₀) (-1)| ≤
          |E k₀ 1 - E (-k₀) 1 - E k₀ (-1)| +
            |E (-k₀) (-1)| := abs_add_le _ _
      _ ≤ |E k₀ 1| + |E (-k₀) 1| +
            |E k₀ (-1)| + |E (-k₀) (-1)| := by
            linarith [hsecond]
  rw [abs_div]
  have hfour : (0 : ℝ) ≤ 4 := by norm_num
  rw [abs_of_nonneg hfour]
  exact (div_le_div_of_nonneg_right hthird (by norm_num : (0 : ℝ) ≤ 4))


/-- Uniform cornerwise residual control by ε implies the same
absolute error bound for the normalized four-cell contrast. -/
theorem finiteDoubleOddContrast_abs_le_of_cornerwise_bound
    (E : ℝ → ℝ → ℝ) (k₀ ε : ℝ)
    (h11 : |E k₀ 1| ≤ ε)
    (h_11 : |E (-k₀) 1| ≤ ε)
    (h1_1 : |E k₀ (-1)| ≤ ε)
    (h_1_1 : |E (-k₀) (-1)| ≤ ε) :
    |finiteDoubleOddContrast E k₀| ≤ ε := by
  have hmean := finiteDoubleOddContrast_abs_le_corner_mean E k₀
  have hsum :
      |E k₀ 1| + |E (-k₀) 1| +
        |E k₀ (-1)| + |E (-k₀) (-1)| ≤ 4 * ε := by
    linarith
  have hdiv := div_le_div_of_nonneg_right hsum
    (by norm_num : (0 : ℝ) ≤ 4)
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)] at hdiv
  nlinarith

end

end CRPCRD.Omnidirectional
