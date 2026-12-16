import Mathlib

/-!
# The squared-radius additive equation for branch weights

This module formalizes the scalar functional-equation step in the
proof of Theorem 8.14 of "Complementary Relational Dynamics and
Three-Dimensional Closure".

The source obtains
  f (sqrt (r^2 + s^2)) = f r + f s
from orthogonal additivity, then defines g(x) = f(sqrt x).
The module proves additivity, nonnegativity, and monotonicity of g,
fixes its values on nonnegative rationals, and derives g(x) = x on
the full nonnegative real domain using rational density. The density
lemma is discharged internally by the Archimedean property of ℝ.
Consequently, the scalar uniqueness step does not need the source's
continuity assumption. Radiality from unitary invariance is handled
separately in the branch-weight modules.
-/

namespace CRPCRD

noncomputable section

/-- The profile obtained by expressing a radial branch weight in
squared-radius coordinates. -/
def squaredRadiusBranchProfile (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f (Real.sqrt x)

/--
The Pythagorean functional equation for f becomes ordinary additivity
for the squared-radius profile g(x) = f(sqrt x), on nonnegative inputs.
This is the exact substitution used between equations (51) and the
additive-function conclusion in the proof of Theorem 8.14.
-/
theorem squaredRadiusBranchProfile_add
    (f : ℝ → ℝ)
    (horth : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s →
      f (Real.sqrt (r ^ 2 + s ^ 2)) = f r + f s)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    squaredRadiusBranchProfile f (x + y) =
      squaredRadiusBranchProfile f x +
        squaredRadiusBranchProfile f y := by
  have hsx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  have hsy : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy
  calc
    squaredRadiusBranchProfile f (x + y) =
        f (Real.sqrt (x + y)) := rfl
    _ = f (Real.sqrt ((Real.sqrt x) ^ 2 +
          (Real.sqrt y) ^ 2)) := by rw [hsx, hsy]
    _ = f (Real.sqrt x) + f (Real.sqrt y) :=
      horth (Real.sqrt x) (Real.sqrt y)
        (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)
    _ = squaredRadiusBranchProfile f x +
          squaredRadiusBranchProfile f y := rfl

/-- Unit-radius normalization transfers to unit squared radius. -/
theorem squaredRadiusBranchProfile_one
    (f : ℝ → ℝ) (hunit : f 1 = 1) :
    squaredRadiusBranchProfile f 1 = 1 := by
  simpa [squaredRadiusBranchProfile] using hunit

/-- Nonnegativity of f transfers to the squared-radius profile
on its natural nonnegative domain. -/
theorem squaredRadiusBranchProfile_nonneg
    (f : ℝ → ℝ) (hf : ∀ r, 0 ≤ r → 0 ≤ f r)
    (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ squaredRadiusBranchProfile f x := by
  exact hf (Real.sqrt x) (Real.sqrt_nonneg x)

/--
The squared-radius profile is the identity exactly when the original
radial profile is the squared radius. This isolates the final algebraic
translation from the additive-function conclusion to the branch-weight
formula in Theorem 8.14.
-/
theorem squaredRadiusBranchProfile_eq_id_iff
    (f : ℝ → ℝ) :
    (∀ x, 0 ≤ x → squaredRadiusBranchProfile f x = x) ↔
      (∀ r, 0 ≤ r → f r = r ^ 2) := by
  constructor
  · intro h r hr
    have hs : Real.sqrt (r ^ 2) = r := by
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hr]
    simpa [squaredRadiusBranchProfile, hs] using
      h (r ^ 2) (sq_nonneg r)
  · intro h x hx
    have hr := h (Real.sqrt x) (Real.sqrt_nonneg x)
    simpa [squaredRadiusBranchProfile, Real.sq_sqrt hx] using hr

/-- Once the additive profile is known to be the identity, the
original radial branch weight is the squared radius. -/
theorem squaredRadiusBranchProfile_eq_id_gives_square
    (f : ℝ → ℝ)
    (h : ∀ x, 0 ≤ x → squaredRadiusBranchProfile f x = x)
    (r : ℝ) (hr : 0 ≤ r) :
    f r = r ^ 2 :=
  (squaredRadiusBranchProfile_eq_id_iff f).mp h r hr


/--
Nonnegativity of the squared-radius profile makes its additive law
monotone on the nonnegative reals. This is the order-theoretic step
needed before the continuity/rational-density argument in Theorem 8.14.
-/
theorem squaredRadiusBranchProfile_monotone
    (f : ℝ → ℝ)
    (hadd : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      squaredRadiusBranchProfile f (x + y) =
        squaredRadiusBranchProfile f x +
          squaredRadiusBranchProfile f y)
    (hnonneg : ∀ x : ℝ, 0 ≤ x →
      0 ≤ squaredRadiusBranchProfile f x)
    {x y : ℝ} (hxy : x ≤ y) (hx : 0 ≤ x) :
    squaredRadiusBranchProfile f x ≤ squaredRadiusBranchProfile f y := by
  have hdiff : 0 ≤ y - x := sub_nonneg.mpr hxy
  have h := hadd x (y - x) hx hdiff
  have hnon := hnonneg (y - x) hdiff
  calc
    squaredRadiusBranchProfile f x ≤
        squaredRadiusBranchProfile f x +
          squaredRadiusBranchProfile f (y - x) :=
      le_add_of_nonneg_right hnon
    _ = squaredRadiusBranchProfile f (x + (y - x)) := h.symm
    _ = squaredRadiusBranchProfile f y := by
      congr 1
      linarith

/-- The normalized additive squared-radius profile agrees with the
identity on every nonnegative natural number. -/
theorem squaredRadiusBranchProfile_natCast
    (f : ℝ → ℝ)
    (hadd : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      squaredRadiusBranchProfile f (x + y) =
        squaredRadiusBranchProfile f x +
          squaredRadiusBranchProfile f y)
    (hone : squaredRadiusBranchProfile f 1 = 1) :
    ∀ n : ℕ, squaredRadiusBranchProfile f (n : ℝ) = (n : ℝ) := by
  intro n
  induction n with
  | zero =>
      have hzero := hadd 0 0 (le_refl 0) (le_refl 0)
      simp only [zero_add] at hzero
      have hp : squaredRadiusBranchProfile f 0 = 0 := by
        nlinarith [hzero]
      simpa [hp]
  | succ n ih =>
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have h := hadd (n : ℝ) 1 hn (by norm_num)
      rw [ih, hone] at h
      simpa [Nat.cast_succ] using h

/-- The additive law also fixes every nonnegative integer input;
this packages the natural-number case in the form used by the
monotonicity squeeze argument. -/
theorem squaredRadiusBranchProfile_nonneg_intCast
    (f : ℝ → ℝ)
    (hadd : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      squaredRadiusBranchProfile f (x + y) =
        squaredRadiusBranchProfile f x +
          squaredRadiusBranchProfile f y)
    (hone : squaredRadiusBranchProfile f 1 = 1)
    (n : ℕ) :
    squaredRadiusBranchProfile f (n : ℤ) = (n : ℤ) := by
  have hn := squaredRadiusBranchProfile_natCast f hadd hone n
  simpa using hn


/--
Additivity implies natural-number homogeneity on the nonnegative
domain. This is the finite-multiple identity used to establish the
profile on rational inputs.
-/
theorem squaredRadiusBranchProfile_nat_mul
    (f : ℝ → ℝ)
    (hadd : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      squaredRadiusBranchProfile f (x + y) =
        squaredRadiusBranchProfile f x +
          squaredRadiusBranchProfile f y)
    (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    squaredRadiusBranchProfile f ((n : ℝ) * x) =
      (n : ℝ) * squaredRadiusBranchProfile f x := by
  induction n with
  | zero =>
      have hz := hadd 0 0 (le_rfl) (le_rfl)
      simp only [zero_add] at hz
      have hzero : squaredRadiusBranchProfile f 0 = 0 := by linarith
      simp [hzero]
  | succ n ih =>
      have hnx : 0 ≤ (n : ℝ) * x :=
        mul_nonneg (Nat.cast_nonneg n) hx
      have hadd' := hadd ((n : ℝ) * x) x hnx hx
      calc
        squaredRadiusBranchProfile f (((n + 1 : ℕ) : ℝ) * x) =
            squaredRadiusBranchProfile f ((n : ℝ) * x + x) := by
              congr 1
              push_cast
              ring
        _ = squaredRadiusBranchProfile f ((n : ℝ) * x) +
              squaredRadiusBranchProfile f x := hadd'
        _ = ((n : ℝ) + 1) * squaredRadiusBranchProfile f x := by
              rw [ih]
              ring
        _ = ((n + 1 : ℕ) : ℝ) * squaredRadiusBranchProfile f x := by
              push_cast
              ring


/-- Additivity and unit normalization determine the profile at every
positive reciprocal natural number. -/
theorem squaredRadiusBranchProfile_reciprocal
    (f : ℝ → ℝ)
    (hadd : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      squaredRadiusBranchProfile f (x + y) =
        squaredRadiusBranchProfile f x +
          squaredRadiusBranchProfile f y)
    (hone : squaredRadiusBranchProfile f 1 = 1)
    (n : ℕ) (hn : 0 < n) :
    squaredRadiusBranchProfile f (1 / (n : ℝ)) =
      1 / (n : ℝ) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hmul := squaredRadiusBranchProfile_nat_mul
    f hadd n (1 / (n : ℝ)) (by positivity)
  have harg : (n : ℝ) * (1 / (n : ℝ)) = 1 := by
    field_simp
  rw [harg, hone] at hmul
  have hcancel :
      (n : ℝ) * squaredRadiusBranchProfile f (1 / (n : ℝ)) =
        (n : ℝ) * (1 / (n : ℝ)) := by
    calc
      (n : ℝ) * squaredRadiusBranchProfile f (1 / (n : ℝ)) = 1 :=
        hmul.symm
      _ = (n : ℝ) * (1 / (n : ℝ)) := harg.symm
  exact mul_left_cancel₀ hnR hcancel

/-- The normalized additive profile agrees with the identity on all
nonnegative fractions with natural numerator and positive natural
denominator. This is the rational-data step toward uniqueness in
Theorem 8.14; the extension from rational to arbitrary real inputs
still requires an order-density argument. -/
theorem squaredRadiusBranchProfile_nat_div
    (f : ℝ → ℝ)
    (hadd : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      squaredRadiusBranchProfile f (x + y) =
        squaredRadiusBranchProfile f x +
          squaredRadiusBranchProfile f y)
    (hone : squaredRadiusBranchProfile f 1 = 1)
    (m n : ℕ) (hn : 0 < n) :
    squaredRadiusBranchProfile f ((m : ℝ) / (n : ℝ)) =
      (m : ℝ) / (n : ℝ) := by
  have hrec := squaredRadiusBranchProfile_reciprocal
    f hadd hone n hn
  have hmul := squaredRadiusBranchProfile_nat_mul
    f hadd m (1 / (n : ℝ)) (by positivity)
  have hratio : (m : ℝ) * (1 / (n : ℝ)) =
      (m : ℝ) / (n : ℝ) := by
    field_simp
  calc
    squaredRadiusBranchProfile f ((m : ℝ) / (n : ℝ)) =
        squaredRadiusBranchProfile f ((m : ℝ) * (1 / (n : ℝ))) := by
          congr 1
          exact hratio.symm
    _ = (m : ℝ) * squaredRadiusBranchProfile f (1 / (n : ℝ)) := hmul
    _ = (m : ℝ) / (n : ℝ) := by
          rw [hrec]
          exact hratio


/--
Continuity at a limit point upgrades the rational-value theorem to
that point. The sequence is supplied as nonnegative rational values
in numerator/positive-denominator form, so this lemma isolates the
topological passage without choosing a particular rational
approximation algorithm.
-/
theorem squaredRadiusBranchProfile_eq_at_limit_of_rational_sequence
    (f : ℝ → ℝ)
    (hadd : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      squaredRadiusBranchProfile f (x + y) =
        squaredRadiusBranchProfile f x +
          squaredRadiusBranchProfile f y)
    (hone : squaredRadiusBranchProfile f 1 = 1)
    (x : ℝ) (q : ℕ → ℝ)
    (hq_rational : ∀ n, ∃ m k : ℕ, 0 < k ∧
      q n = (m : ℝ) / (k : ℝ))
    (hq_limit : Filter.Tendsto q (Filter.atTop : Filter ℕ) (nhds x))
    (hcontinuous :
      ContinuousAt (squaredRadiusBranchProfile f) x) :
    squaredRadiusBranchProfile f x = x := by
  have hq_values : ∀ n,
      squaredRadiusBranchProfile f (q n) = q n := by
    intro n
    obtain ⟨m, k, hk, hrepr⟩ := hq_rational n
    rw [hrepr]
    exact squaredRadiusBranchProfile_nat_div f hadd hone m k hk
  have hsequence :
      (fun n => squaredRadiusBranchProfile f (q n)) = q := by
    funext n
    exact hq_values n
  have hprofile_limit :
      Filter.Tendsto (fun n : ℕ =>
        squaredRadiusBranchProfile f (q n))
          (Filter.atTop : Filter ℕ)
          (nhds (squaredRadiusBranchProfile f x)) :=
    hcontinuous.tendsto.comp hq_limit
  have hidentity_limit :
      Filter.Tendsto (fun n : ℕ =>
        squaredRadiusBranchProfile f (q n))
          (Filter.atTop : Filter ℕ) (nhds x) := by
    simpa [hsequence] using hq_limit
  haveI : Filter.NeBot (Filter.atTop : Filter ℕ) := Filter.atTop_neBot
  exact tendsto_nhds_unique (l := (Filter.atTop : Filter ℕ))
    hprofile_limit hidentity_limit


/-- Continuity of the original radial profile transfers to the
squared-radius profile because the real square-root map is continuous. -/
theorem squaredRadiusBranchProfile_continuousAt
    (f : ℝ → ℝ) (hf : Continuous f) (x : ℝ) :
    ContinuousAt (squaredRadiusBranchProfile f) x := by
  change ContinuousAt (fun y : ℝ => f (Real.sqrt y)) x
  exact hf.continuousAt.comp
    (Real.continuous_sqrt.continuousAt)

/--
The rational-sequence limit theorem can therefore be applied directly
when the original radial profile is continuous on the real line.
-/
theorem squaredRadiusBranchProfile_eq_at_limit_of_rational_sequence_of_continuous
    (f : ℝ → ℝ)
    (hf : Continuous f)
    (hadd : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      squaredRadiusBranchProfile f (x + y) =
        squaredRadiusBranchProfile f x +
          squaredRadiusBranchProfile f y)
    (hone : squaredRadiusBranchProfile f 1 = 1)
    (x : ℝ) (q : ℕ → ℝ)
    (hq_rational : ∀ n, ∃ m k : ℕ, 0 < k ∧
      q n = (m : ℝ) / (k : ℝ))
    (hq_limit : Filter.Tendsto q (Filter.atTop : Filter ℕ) (nhds x)) :
    squaredRadiusBranchProfile f x = x := by
  exact squaredRadiusBranchProfile_eq_at_limit_of_rational_sequence
    f hadd hone x q hq_rational hq_limit
    (squaredRadiusBranchProfile_continuousAt f hf x)


/-- Local continuity of f at sqrt x is sufficient for continuity of
the squared-radius profile at x. -/
theorem squaredRadiusBranchProfile_continuousAt_of_continuousAt
    (f : ℝ → ℝ) (x : ℝ)
    (hf : ContinuousAt f (Real.sqrt x)) :
    ContinuousAt (squaredRadiusBranchProfile f) x := by
  change ContinuousAt (fun y : ℝ => f (Real.sqrt y)) x
  exact hf.comp Real.continuous_sqrt.continuousAt

/--
Local version of the rational-sequence uniqueness result. It requires
continuity only at the square root of the target radius, rather than
global continuity of f.
-/
theorem squaredRadiusBranchProfile_eq_at_limit_of_rational_sequence_of_continuousAt
    (f : ℝ → ℝ)
    (hadd : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      squaredRadiusBranchProfile f (x + y) =
        squaredRadiusBranchProfile f x +
          squaredRadiusBranchProfile f y)
    (hone : squaredRadiusBranchProfile f 1 = 1)
    (x : ℝ) (q : ℕ → ℝ)
    (hq_rational : ∀ n, ∃ m k : ℕ, 0 < k ∧
      q n = (m : ℝ) / (k : ℝ))
    (hq_limit : Filter.Tendsto q (Filter.atTop : Filter ℕ) (nhds x))
    (hf : ContinuousAt f (Real.sqrt x)) :
    squaredRadiusBranchProfile f x = x := by
  exact squaredRadiusBranchProfile_eq_at_limit_of_rational_sequence
    f hadd hone x q hq_rational hq_limit
    (squaredRadiusBranchProfile_continuousAt_of_continuousAt f x hf)


/--
Order-density of nonnegative rational inputs, together with
nonnegativity, additivity, and unit normalization, determines the
squared-radius profile at every nonnegative real input.  The density
hypothesis is stated explicitly as the existence of a natural
numerator and positive natural denominator between any two distinct
nonnegative reals.  Thus this theorem isolates the order-theoretic
rational-density step without hiding it inside a chosen sequence.
-/
theorem squaredRadiusBranchProfile_eq_id_of_rational_density
    (f : ℝ → ℝ)
    (hadd : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      squaredRadiusBranchProfile f (x + y) =
        squaredRadiusBranchProfile f x +
          squaredRadiusBranchProfile f y)
    (hone : squaredRadiusBranchProfile f 1 = 1)
    (hnonneg : ∀ x : ℝ, 0 ≤ x →
      0 ≤ squaredRadiusBranchProfile f x)
    (hdense : ∀ a b : ℝ, 0 ≤ a → a < b →
      ∃ m n : ℕ, 0 < n ∧
        a < (m : ℝ) / (n : ℝ) ∧
        (m : ℝ) / (n : ℝ) < b)
    (x : ℝ) (hx : 0 ≤ x) :
    squaredRadiusBranchProfile f x = x := by
  have hmono : ∀ {a b : ℝ}, a ≤ b → 0 ≤ a →
      squaredRadiusBranchProfile f a ≤ squaredRadiusBranchProfile f b := by
    intro a b hab ha
    exact squaredRadiusBranchProfile_monotone f hadd hnonneg hab ha
  by_cases hle : squaredRadiusBranchProfile f x ≤ x
  · rcases lt_or_eq_of_le hle with hlt | heq
    · obtain ⟨m, n, hn, hleft, hright⟩ :=
        hdense (squaredRadiusBranchProfile f x) x
          (hnonneg x hx) hlt
      have hq := squaredRadiusBranchProfile_nat_div
        f hadd hone m n hn
      have hbound := hmono (le_of_lt hright)
        (le_trans (hnonneg x hx) (le_of_lt hleft))
      rw [hq] at hbound
      linarith
    · exact heq
  · have hlt : x < squaredRadiusBranchProfile f x :=
      lt_of_not_ge hle
    obtain ⟨m, n, hn, hleft, hright⟩ :=
      hdense x (squaredRadiusBranchProfile f x) hx hlt
    have hq := squaredRadiusBranchProfile_nat_div
      f hadd hone m n hn
    have hbound := hmono (le_of_lt hleft) hx
    rw [hq] at hbound
    linarith


/--
End-to-end scalar form of the Theorem 8.14 functional-equation
argument: orthogonal Pythagorean additivity, unit normalization,
nonnegativity, and the explicit nonnegative-rational density property
force the radial profile to be the squared radius.  This theorem
isolates the one-variable uniqueness argument; it does not derive the
radial profile from unitary invariance on a Hilbert space.
-/
theorem radialBranchProfile_eq_sq_of_rational_density
    (f : ℝ → ℝ)
    (horth : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s →
      f (Real.sqrt (r ^ 2 + s ^ 2)) = f r + f s)
    (hunit : f 1 = 1)
    (hf_nonneg : ∀ r, 0 ≤ r → 0 ≤ f r)
    (hdense : ∀ a b : ℝ, 0 ≤ a → a < b →
      ∃ m n : ℕ, 0 < n ∧
        a < (m : ℝ) / (n : ℝ) ∧
        (m : ℝ) / (n : ℝ) < b)
    (r : ℝ) (hr : 0 ≤ r) :
    f r = r ^ 2 := by
  have hadd := squaredRadiusBranchProfile_add f horth
  have hone := squaredRadiusBranchProfile_one f hunit
  have hnonneg := squaredRadiusBranchProfile_nonneg f hf_nonneg
  have hid : ∀ x, 0 ≤ x →
      squaredRadiusBranchProfile f x = x := by
    intro x hx
    exact squaredRadiusBranchProfile_eq_id_of_rational_density
      f hadd hone hnonneg hdense x hx
  exact squaredRadiusBranchProfile_eq_id_gives_square f hid r hr


/--
Every open interval between nonnegative real numbers contains a
nonnegative rational represented by a natural numerator and a
positive natural denominator.  The proof uses Mathlib's Archimedean
rational-density theorem and converts the positive rational's
canonical integer numerator to a natural number.
-/
theorem nonneg_rational_density
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ m n : ℕ, 0 < n ∧
      a < (m : ℝ) / (n : ℝ) ∧
      (m : ℝ) / (n : ℝ) < b := by
  obtain ⟨q, haq, hqb⟩ := exists_rat_btwn hab
  have hqposR : (0 : ℝ) < (q : ℝ) :=
    lt_of_le_of_lt ha haq
  have hqpos : 0 < q := by exact_mod_cast hqposR
  have hnum : 0 < q.num := Rat.num_pos.mpr hqpos
  let m : ℕ := q.num.toNat
  let n : ℕ := q.den
  have hm : (m : ℤ) = q.num := by
    dsimp [m]
    exact Int.toNat_of_nonneg (le_of_lt hnum)
  have hn : 0 < n := by
    dsimp [n]
    exact Rat.pos q
  have hqreal : (q : ℝ) = (m : ℝ) / (n : ℝ) := by
    rw [← q.num_divInt_den, Rat.divInt_eq_div]
    simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
    rw [← hm]
    simp [n, Int.cast_natCast]
  exact ⟨m, n, hn, by simpa [hqreal] using haq,
    by simpa [hqreal] using hqb⟩

/-- The scalar uniqueness theorem with rational density discharged
internally by Mathlib's Archimedean property of the real numbers. -/
theorem radialBranchProfile_eq_sq
    (f : ℝ → ℝ)
    (horth : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s →
      f (Real.sqrt (r ^ 2 + s ^ 2)) = f r + f s)
    (hunit : f 1 = 1)
    (hf_nonneg : ∀ r, 0 ≤ r → 0 ≤ f r)
    (r : ℝ) (hr : 0 ≤ r) :
    f r = r ^ 2 := by
  exact radialBranchProfile_eq_sq_of_rational_density
    f horth hunit hf_nonneg
    (fun a b ha hab => nonneg_rational_density ha hab) r hr

end

end CRPCRD
