import Mathlib
import CRPCRD.FiniteQubitTensorSU2Action

/-!
# Finite-qubit ladder operators and pairing combinatorics

Source relation: Proposition 16.5 of Section 16 in
*Complementary Relational Dynamics and Three-Dimensional Closure*
states uniqueness (up to phase) of the normalized two-qubit vector
invariant under U ⊗ U for every U ∈ SU(2). Its proof uses invariance
under third-axis rotations and an infinitesimal first-axis generator,
then verifies full invariance directly. It is not a general
multi-qubit ladder-algebra proposition. The present file develops a
separate finite-(2k)-qubit representation-theoretic extension of
the proof's infinitesimal-generator calculation.

For bit-string amplitudes, E and F are the sums of the one-site
transitions 1 → 0 and 0 → 1, and H is diagonal with weight
(number of zero bits) − (number of one bits). The file proves the
sl₂ commutators [H,E]=2E, [H,F]=−2F, and [E,F]=H, annihilation of
the standard and arbitrary paired-singlet vectors, and the dimension
C(2k,k)−C(2k,k+1) of the common E/F/H kernel in the middle-weight
layer. It also develops noncrossing-pairing and Dyck-word
combinatorics and a conditional linear-independence/dimension result.

Scope boundary: the paper's Proposition 16.5 is the two-qubit
normalized-singlet statement. The general 2k-qubit ladder algebra,
pairing family, and Catalan dimension calculation are finite
representation-theoretic extensions, not propositions stated in the
paper. The code defines the common infinitesimal kernel, but does not
prove that it equals the fixed-vector subspace of the group action
defined in FiniteQubitTensorSU2Action.lean; the Lie-algebra-to-group
integration step is not formalized. It constructs a concrete Catalan-sized noncrossing pairing
family and proves that its singlets form a basis of the finite
middle-weight E/F/H common kernel. The code does not identify this
infinitesimal kernel with the fixed-vector subspace of the full group
action; the Lie-algebra-to-group integration step remains open.

The E/F/H convention is the standard complexified spin-ladder
normalization; the singlet vectors are unnormalized, which does not
change their annihilation equations. These statements do not imply
that the CRP alone selects a tensor-product Hilbert space, a spin
representation, or the physical interpretation of the singlet.

UNVERIFIED: this module has not been checked by the project's Lean
4.19.0 / Mathlib 4.19.0 build.
-/

namespace CRPCRD

/-- Number of zero bits in a finite qubit bit-string. -/
def finiteQubitZeroCount (n : Nat) (x : FiniteQubitBitString n) : Nat :=
  (Finset.univ.filter (fun i : Fin n => x i = 0)).card

/-- Number of one bits in a finite qubit bit-string. -/
def finiteQubitOneCount (n : Nat) (x : FiniteQubitBitString n) : Nat :=
  (Finset.univ.filter (fun i : Fin n => x i = 1)).card

/-- The raising operator E: at output string x, sum the amplitudes
of strings obtained by changing one zero of x into a one.
Equivalently, E changes one input 1 into output 0. -/
noncomputable def finiteQubitLadderE (n : Nat)
    (v : FiniteQubitBitString n → ℂ) :
    FiniteQubitBitString n → ℂ :=
  fun x => ∑ i : Fin n,
    if x i = 0 then v (Function.update x i 1) else 0

/-- The lowering operator F: at output string x, sum the amplitudes
of strings obtained by changing one one of x into a zero.
Equivalently, F changes one input 0 into output 1. -/
noncomputable def finiteQubitLadderF (n : Nat)
    (v : FiniteQubitBitString n → ℂ) :
    FiniteQubitBitString n → ℂ :=
  fun x => ∑ i : Fin n,
    if x i = 1 then v (Function.update x i 0) else 0

/-- The diagonal Cartan operator H, with weight
(number of zero bits) − (number of one bits). -/
def finiteQubitLadderH (n : Nat)
    (v : FiniteQubitBitString n → ℂ) :
    FiniteQubitBitString n → ℂ :=
  fun x =>
    ((finiteQubitZeroCount n x : ℂ) -
      (finiteQubitOneCount n x : ℂ)) * v x

/-- Bit-strings with exactly m one-bits: the computational labels
of the m-th weight layer. -/
def finiteQubitWeightIndex (n m : Nat) :=
  {x : FiniteQubitBitString n // finiteQubitOneCount n x = m}

noncomputable instance finiteQubitWeightIndexFintype (n m : Nat) :
    Fintype (finiteQubitWeightIndex n m) := by
  classical
  letI : Fintype (FiniteQubitBitString n) := inferInstance
  letI : Finite (finiteQubitWeightIndex n m) :=
    Finite.of_injective
      (fun x : finiteQubitWeightIndex n m => x.1)
      (fun x y h => Subtype.ext h)
  exact Fintype.ofFinite (finiteQubitWeightIndex n m)


/-- The m-th weight subspace consists of vectors whose coordinates
vanish on every bit-string that does not have exactly m one-bits. -/
noncomputable def finiteQubitWeightSubspace (n m : Nat) :
    Submodule ℂ (FiniteQubitBitString n → ℂ) where
  carrier := {v | ∀ x : FiniteQubitBitString n,
    finiteQubitOneCount n x ≠ m → v x = 0}
  zero_mem' := by
    intro x hx
    simp
  add_mem' := by
    intro v w hv hw x hx
    simp [hv x hx, hw x hx]
  smul_mem' := by
    intro c v hv x hx
    simp [hv x hx]

/-- The coordinate delta vector at a weight-layer label. -/
def finiteQubitWeightBasisVector {n m : Nat}
    (x : finiteQubitWeightIndex n m) :
    FiniteQubitBitString n → ℂ :=
  fun y => if y = x.1 then 1 else 0

/-- Every coordinate delta vector indexed by the m-th weight layer
is supported in that weight layer. -/
theorem finiteQubitWeightBasisVector_mem
    {n m : Nat} (x : finiteQubitWeightIndex n m) :
    ∀ y : FiniteQubitBitString n,
      finiteQubitOneCount n y ≠ m →
        finiteQubitWeightBasisVector x y = 0 := by
  intro y hy
  by_cases h : y = x.1
  · subst y
    exact (hy x.2).elim
  · simp [finiteQubitWeightBasisVector, h]

/-- Each coordinate delta vector belongs to the corresponding
weight subspace. -/
theorem finiteQubitWeightBasisVector_mem_subspace
    {n m : Nat} (x : finiteQubitWeightIndex n m) :
    finiteQubitWeightBasisVector x ∈ finiteQubitWeightSubspace n m := by
  change ∀ y : FiniteQubitBitString n,
    finiteQubitOneCount n y ≠ m →
      finiteQubitWeightBasisVector x y = 0
  exact finiteQubitWeightBasisVector_mem x

/-- The coordinate delta vectors indexed by the m-th weight layer
are linearly independent as vectors in the weight subspace. -/
theorem finiteQubitWeightBasisVector_linearIndependent
    (n m : Nat) :
    LinearIndependent ℂ
      (fun x : finiteQubitWeightIndex n m =>
        (⟨finiteQubitWeightBasisVector x,
          finiteQubitWeightBasisVector_mem_subspace x⟩ :
          finiteQubitWeightSubspace n m)) := by
  classical
  intro l₁ l₂ hlin
  apply Finsupp.ext
  intro x
  let eval : finiteQubitWeightSubspace n m →ₗ[ℂ] ℂ :=
    { toFun := fun v => v.1 x.1
      map_add' := by intro v w; rfl
      map_smul' := by intro c v; rfl }
  have hcoord := congrArg eval hlin
  have hcoord' :
      (∑ i in l₁.support, l₁ i *
        finiteQubitWeightBasisVector i x.1) =
      (∑ i in l₂.support, l₂ i *
        finiteQubitWeightBasisVector i x.1) := by
    simpa [eval, Finsupp.linearCombination_apply, Finsupp.sum_apply,
      Finsupp.sum, smul_eq_mul] using hcoord
  have hleft :
      (∑ i in l₁.support, l₁ i *
        finiteQubitWeightBasisVector i x.1) = l₁ x := by
    classical
    rw [Finset.sum_eq_single x]
    · simp [finiteQubitWeightBasisVector]
    · intro i hi hix
      have hne : x.1 ≠ i.1 := by
        intro h
        apply hix
        exact Subtype.ext h.symm
      simp [finiteQubitWeightBasisVector, hne]
    · intro hx
      have hxzero : l₁ x = 0 := Finsupp.not_mem_support_iff.mp hx
      simp [hxzero]
  have hright :
      (∑ i in l₂.support, l₂ i *
        finiteQubitWeightBasisVector i x.1) = l₂ x := by
    classical
    rw [Finset.sum_eq_single x]
    · simp [finiteQubitWeightBasisVector]
    · intro i hi hix
      have hne : x.1 ≠ i.1 := by
        intro h
        apply hix
        exact Subtype.ext h.symm
      simp [finiteQubitWeightBasisVector, hne]
    · intro hx
      have hxzero : l₂ x = 0 := Finsupp.not_mem_support_iff.mp hx
      simp [hxzero]
  exact hleft.symm.trans (hcoord'.trans hright)

/-- Every vector in the weight subspace is the finite sum of its
coordinates times the corresponding coordinate delta vectors. -/
theorem finiteQubitWeightSubspace_eq_coordinate_sum
    {n m : Nat} (v : finiteQubitWeightSubspace n m) :
    v.1 =
      ∑ x : finiteQubitWeightIndex n m,
        v.1 x.1 • finiteQubitWeightBasisVector x := by
  classical
  funext y
  by_cases hy : finiteQubitOneCount n y = m
  · let x₀ : finiteQubitWeightIndex n m := ⟨y, hy⟩
    simp only [Finset.sum_apply, Pi.smul_apply]
    rw [Finset.sum_eq_single x₀]
    · simp [x₀, finiteQubitWeightBasisVector]
    · intro x hx hne
      have hxy : y ≠ x.1 := by
        intro h
        apply hne
        exact Subtype.ext h.symm
      have hzero : finiteQubitWeightBasisVector x y = 0 := by
        simp [finiteQubitWeightBasisVector, hxy]
      change (v.1 x.1) * finiteQubitWeightBasisVector x y = 0
      rw [hzero]
      simp
    · simp [x₀]
  · have hv : v.1 y = 0 := v.2 y hy
    rw [hv]
    simp only [Finset.sum_apply, Pi.smul_apply]
    symm
    apply Finset.sum_eq_zero
    intro x hx
    have hxy : y ≠ x.1 := by
      intro h
      subst y
      exact hy x.2
    simp [finiteQubitWeightBasisVector, hxy]

/-- The coordinate delta vectors span the entire m-th weight subspace. -/
theorem finiteQubitWeightBasisVector_span
    (n m : Nat) :
    Submodule.span ℂ
      (Set.range (fun x : finiteQubitWeightIndex n m =>
        (⟨finiteQubitWeightBasisVector x,
          finiteQubitWeightBasisVector_mem_subspace x⟩ :
          finiteQubitWeightSubspace n m))) = ⊤ := by
  classical
  apply Submodule.eq_top_iff'.2
  intro v
  have hsum :
      (∑ x : finiteQubitWeightIndex n m,
        v.1 x.1 •
          (⟨finiteQubitWeightBasisVector x,
            finiteQubitWeightBasisVector_mem_subspace x⟩ :
            finiteQubitWeightSubspace n m)) ∈
        Submodule.span ℂ
          (Set.range (fun x : finiteQubitWeightIndex n m =>
            (⟨finiteQubitWeightBasisVector x,
              finiteQubitWeightBasisVector_mem_subspace x⟩ :
              finiteQubitWeightSubspace n m))) := by
    apply Submodule.sum_mem
    intro x hx
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨x, rfl⟩
  have hrepr :
      v =
        ∑ x : finiteQubitWeightIndex n m,
          v.1 x.1 •
            (⟨finiteQubitWeightBasisVector x,
              finiteQubitWeightBasisVector_mem_subspace x⟩ :
              finiteQubitWeightSubspace n m) := by
    apply Subtype.ext
    simpa using finiteQubitWeightSubspace_eq_coordinate_sum v
  rw [hrepr]
  exact hsum


/-- The set of coordinates carrying a one in a bit-string. -/
def finiteQubitOnePositions {n : Nat}
    (x : FiniteQubitBitString n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => x i = 1)

/-- Every element of the two-point bit alphabet is either zero or one. -/
theorem finiteQubitFinTwo_eq_zero_or_one (b : Fin 2) :
    b = 0 ∨ b = 1 := by
  have hb : b.val < 2 := b.isLt
  have hval : b.val = 0 ∨ b.val = 1 := by omega
  rcases hval with h | h
  · left
    exact Fin.ext h
  · right
    exact Fin.ext h

/-- Bit-strings with exactly m one-bits are equivalent to the
m-element subsets of the coordinate set. -/
def finiteQubitWeightIndexEquivPowersetCard (n m : Nat) :
    finiteQubitWeightIndex n m ≃
      {s : Finset (Fin n) // s ∈ Finset.univ.powersetCard m} where
  toFun x :=
    ⟨finiteQubitOnePositions x.1, by
      simp only [Finset.mem_powersetCard, Finset.mem_univ, true_and]
      simpa [finiteQubitOnePositions, finiteQubitOneCount] using x.2⟩
  invFun s :=
    ⟨(fun i => if i ∈ s.1 then (1 : Fin 2) else 0), by
      have hcard := (Finset.mem_powersetCard.mp s.2).2
      have hfilter :
          Finset.univ.filter
            (fun i : Fin n =>
              (if i ∈ s.1 then (1 : Fin 2) else 0) = 1) = s.1 := by
        ext i
        simp
      change
        (Finset.univ.filter
          (fun i : Fin n =>
            (if i ∈ s.1 then (1 : Fin 2) else 0) = 1)).card = m
      rw [hfilter]
      exact hcard⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    rcases finiteQubitFinTwo_eq_zero_or_one (x.1 i) with h | h
    · simp [finiteQubitOnePositions, h]
    · simp [finiteQubitOnePositions, h]
  right_inv s := by
    apply Subtype.ext
    ext i
    simp [finiteQubitOnePositions]

/-- The number of labels in the m-th weight layer is the binomial
coefficient C(n,m), by identifying labels with m-element subsets. -/
theorem finiteQubitWeightIndex_card (n m : Nat) :
    Fintype.card (finiteQubitWeightIndex n m) = Nat.choose n m := by
  classical
  rw [Fintype.card_congr (finiteQubitWeightIndexEquivPowersetCard n m)]
  simp [Finset.card_powersetCard]

/-- The coordinate delta vectors form a basis of the m-th weight
subspace. -/
noncomputable def finiteQubitWeightBasis (n m : Nat) :
    Basis (finiteQubitWeightIndex n m) ℂ
      (finiteQubitWeightSubspace n m) :=
  Basis.mk
    (finiteQubitWeightBasisVector_linearIndependent n m)
    (by
      rw [finiteQubitWeightBasisVector_span])

/-- The m-th weight subspace has dimension C(n,m), since its
coordinate delta vectors form a basis indexed by the weight layer. -/
theorem finiteQubitWeightSubspace_finrank (n m : Nat) :
    Module.finrank ℂ (finiteQubitWeightSubspace n m) = Nat.choose n m := by
  classical
  rw [Module.finrank_eq_card_basis (finiteQubitWeightBasis n m)]
  exact finiteQubitWeightIndex_card n m

@[simp]
theorem finiteQubitWeightBasisVector_at
    {n m : Nat} (x : finiteQubitWeightIndex n m) :
    finiteQubitWeightBasisVector x x.1 = 1 := by
  simp [finiteQubitWeightBasisVector]

@[simp]
theorem finiteQubitWeightBasisVector_ne
    {n m : Nat} (x : finiteQubitWeightIndex n m)
    (y : FiniteQubitBitString n) (h : y ≠ x.1) :
    finiteQubitWeightBasisVector x y = 0 := by
  simp [finiteQubitWeightBasisVector, h]


/-! ### One-site update counting lemmas

The following identities isolate the change in the two bit-counts when a
single coordinate is flipped. They are prerequisites for the ladder
commutator calculations below. -/

/-- Changing a zero at site i into a one removes exactly one zero. -/
theorem finiteQubitZeroCount_update_one
    {n : Nat} (x : FiniteQubitBitString n) (i : Fin n)
    (h : x i = 0) :
    finiteQubitZeroCount n (Function.update x i 1) =
      finiteQubitZeroCount n x - 1 := by
  classical
  have hset :
      (Finset.univ.filter
        (fun j : Fin n => Function.update x i 1 j = 0)) =
        (Finset.univ.filter (fun j : Fin n => x j = 0)).erase i := by
    ext j
    by_cases hji : j = i
    · subst j
      simp [h]
    · simp [hji, Function.update]
  simp [finiteQubitZeroCount, hset, h]

/-- Changing a zero at site i into a one adds exactly one one. -/
theorem finiteQubitOneCount_update_one
    {n : Nat} (x : FiniteQubitBitString n) (i : Fin n)
    (h : x i = 0) :
    finiteQubitOneCount n (Function.update x i 1) =
      finiteQubitOneCount n x + 1 := by
  classical
  have hset :
      (Finset.univ.filter
        (fun j : Fin n => Function.update x i 1 j = 1)) =
        insert i (Finset.univ.filter (fun j : Fin n => x j = 1)) := by
    ext j
    by_cases hji : j = i
    · subst j
      simp [h]
    · simp [hji, Function.update]
  simp [finiteQubitOneCount, hset, h]

/-- Changing a one at site i into a zero adds exactly one zero. -/
theorem finiteQubitZeroCount_update_zero
    {n : Nat} (x : FiniteQubitBitString n) (i : Fin n)
    (h : x i = 1) :
    finiteQubitZeroCount n (Function.update x i 0) =
      finiteQubitZeroCount n x + 1 := by
  classical
  have hset :
      (Finset.univ.filter
        (fun j : Fin n => Function.update x i 0 j = 0)) =
        insert i (Finset.univ.filter (fun j : Fin n => x j = 0)) := by
    ext j
    by_cases hji : j = i
    · subst j
      simp [h]
    · simp [hji, Function.update]
  simp [finiteQubitZeroCount, hset, h]

/-- Changing a one at site i into a zero removes exactly one one. -/
theorem finiteQubitOneCount_update_zero
    {n : Nat} (x : FiniteQubitBitString n) (i : Fin n)
    (h : x i = 1) :
    finiteQubitOneCount n (Function.update x i 0) =
      finiteQubitOneCount n x - 1 := by
  classical
  have hset :
      (Finset.univ.filter
        (fun j : Fin n => Function.update x i 0 j = 1)) =
        (Finset.univ.filter (fun j : Fin n => x j = 1)).erase i := by
    ext j
    by_cases hji : j = i
    · subst j
      simp [h]
    · simp [hji, Function.update]
  simp [finiteQubitOneCount, hset, h]


/-! ### Standard Hermitian inner product and the E/F adjoint relation -/

/-- The standard Hermitian inner product on the finite-dimensional
space of complex-valued qubit bit-string functions. The convention is
conjugate-linear in the first argument and linear in the second. -/
noncomputable def finiteQubitInnerProduct (n : Nat)
    (v w : FiniteQubitBitString n → ℂ) : ℂ :=
  ∑ x ∈ (Finset.univ : Finset (FiniteQubitBitString n)), star (v x) * w x

/-- For a fixed site, flipping that bit is a permutation of all
bit-strings. It exchanges the zero-site and one-site contributions. -/
theorem finiteQubitInnerProduct_site_flip
    {n : Nat} (v w : FiniteQubitBitString n → ℂ) (i : Fin n) :
    (∑ x ∈ (Finset.univ : Finset (FiniteQubitBitString n)),
      star
        (if x i = 0 then v (Function.update x i 1) else 0) * w x) =
    (∑ y : FiniteQubitBitString n,
      star (v y) *
        (if y i = 1 then w (Function.update y i 0) else 0)) := by
  classical
  let flipFun : FiniteQubitBitString n → FiniteQubitBitString n :=
    fun x => Function.update x i (if x i = 0 then 1 else 0)
  have hflip : Function.Involutive flipFun := by
    intro x
    funext j
    by_cases hj : j = i
    · subst j
      rcases finiteQubitFinTwo_eq_zero_or_one (x i) with h | h
      · simp [flipFun, Function.update, h]
      · simp [flipFun, Function.update, h]
    · simp [flipFun, Function.update, hj]
  let flip : FiniteQubitBitString n ≃ FiniteQubitBitString n :=
    Equiv.ofBijective flipFun
      ⟨(by
          intro x y hxy
          calc
            x = flipFun (flipFun x) := (hflip x).symm
            _ = flipFun (flipFun y) := congrArg flipFun hxy
            _ = y := hflip y),
        (by
          intro y
          exact ⟨flipFun y, hflip y⟩)⟩
  refine Fintype.sum_equiv flip _ _ ?_
  intro x
  dsimp [flip]
  rcases finiteQubitFinTwo_eq_zero_or_one (x i) with h | h
  · have hupdate :
        Function.update (Function.update x i 1) i 0 = x := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [Function.update, h]
      · simp [Function.update, hj]
    simp [flipFun, Function.update, Function.update_self, h, hupdate]
  · simp [flipFun, Function.update, Function.update_self, h]

/-- E and F are adjoints for the standard Hermitian inner product:
the raising operator on the first argument is adjoint to the
lowering operator on the second argument. -/
theorem finiteQubitLadderE_adjoint_F
    (n : Nat) (v w : FiniteQubitBitString n → ℂ) :
    finiteQubitInnerProduct n (finiteQubitLadderE n v) w =
      finiteQubitInnerProduct n v (finiteQubitLadderF n w) := by
  classical
  unfold finiteQubitInnerProduct finiteQubitLadderE finiteQubitLadderF
  simp only [star_sum, Finset.sum_mul, Finset.mul_sum]
  calc
    (∑ x ∈ (Finset.univ : Finset (FiniteQubitBitString n)), ∑ i : Fin n,
      star (if x i = 0 then v (Function.update x i 1) else 0) * w x) =
      ∑ i : Fin n, ∑ x ∈ (Finset.univ : Finset (FiniteQubitBitString n)),
        star (if x i = 0 then v (Function.update x i 1) else 0) * w x := by
          rw [Finset.sum_comm]
    _ = ∑ i : Fin n, ∑ y : FiniteQubitBitString n,
        star (v y) *
          (if y i = 1 then w (Function.update y i 0) else 0) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact finiteQubitInnerProduct_site_flip v w i
    _ = ∑ x ∈ (Finset.univ : Finset (FiniteQubitBitString n)), ∑ i : Fin n,
        star (v x) *
          (if x i = 1 then w (Function.update x i 0) else 0) := by
          rw [Finset.sum_comm]

/-! ### Norm identity and injectivity of F on positive-weight layers -/

/-- The standard inner product is Hermitian. -/
theorem finiteQubitInnerProduct_conj_symm
    (n : Nat) (v w : FiniteQubitBitString n → ℂ) :
    star (finiteQubitInnerProduct n v w) =
      finiteQubitInnerProduct n w v := by
  classical
  unfold finiteQubitInnerProduct
  simp only [star_sum]
  apply Finset.sum_congr rfl
  intro x hx
  simp only [star_mul, star_star, mul_comm]

/-- The inner product is additive in its first vector argument
with conjugate-linear scalar convention. -/
theorem finiteQubitInnerProduct_sub_left
    (n : Nat) (v₁ v₂ w : FiniteQubitBitString n → ℂ) :
    finiteQubitInnerProduct n (v₁ - v₂) w =
      finiteQubitInnerProduct n v₁ w -
        finiteQubitInnerProduct n v₂ w := by
  classical
  unfold finiteQubitInnerProduct
  simp only [Pi.sub_apply, star_sub, sub_mul, Finset.sum_sub_distrib]

/-- Pulling a scalar out of the first argument conjugates it. -/
theorem finiteQubitInnerProduct_smul_left
    (n : Nat) (c : ℂ) (v w : FiniteQubitBitString n → ℂ) :
    finiteQubitInnerProduct n (c • v) w =
      star c * finiteQubitInnerProduct n v w := by
  classical
  unfold finiteQubitInnerProduct
  simp only [Pi.smul_apply, smul_eq_mul, star_mul]
  calc
    (∑ x ∈ (Finset.univ : Finset (FiniteQubitBitString n)),
        (star (v x) * star c) * w x) =
      ∑ x ∈ (Finset.univ : Finset (FiniteQubitBitString n)),
        star c * (star (v x) * w x) := by
          apply Finset.sum_congr rfl
          intro x hx
          ring
    _ = star c *
        (∑ x ∈ (Finset.univ : Finset (FiniteQubitBitString n)),
          star (v x) * w x) := by
          rw [Finset.mul_sum]

/-- The real part of the squared norm is the sum of the squares
of all real and imaginary coordinates. -/
theorem finiteQubitInnerProduct_self_re
    (n : Nat) (v : FiniteQubitBitString n → ℂ) :
    (finiteQubitInnerProduct n v v).re =
      ∑ x ∈ (Finset.univ : Finset (FiniteQubitBitString n)),
        ((v x).re ^ 2 + (v x).im ^ 2) := by
  classical
  unfold finiteQubitInnerProduct
  change
    (∑ x ∈ (Finset.univ : Finset (FiniteQubitBitString n)),
      star (v x) * v x).re =
    ∑ x ∈ (Finset.univ : Finset (FiniteQubitBitString n)),
      ((v x).re ^ 2 + (v x).im ^ 2)
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl ?_
  intro (x : FiniteQubitBitString n) hx
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  <;> ring

/-- The numbers of zero and one coordinates add up to the
number of qubit sites. -/
theorem finiteQubitZeroCount_add_oneCount
    {n : Nat} (x : FiniteQubitBitString n) :
    finiteQubitZeroCount n x + finiteQubitOneCount n x = n := by
  classical
  let z := Finset.univ.filter (fun i : Fin n => x i = 0)
  let o := Finset.univ.filter (fun i : Fin n => x i = 1)
  have hunion : z ∪ o = Finset.univ := by
    ext i
    simp only [Finset.mem_union, z, o, Finset.mem_filter,
      Finset.mem_univ, true_and]
    rcases finiteQubitFinTwo_eq_zero_or_one (x i) with h | h
    · simp [h]
    · simp [h]
  have hdisj : Disjoint z o := by
    rw [Finset.disjoint_left]
    intro i hi ho
    simp only [z, o, Finset.mem_filter, Finset.mem_univ,
      true_and] at hi ho
    omega
  change z.card + o.card = n
  rw [← Finset.card_union_of_disjoint hdisj, hunion]
  simp

/-- The signed ladder weight is the zero-count minus one-count
value on the m-th layer. It is integer-valued because it is negative
above the middle layer; using Nat subtraction here would truncate it. -/
def finiteQubitWeightEigenvalue (k m : Nat) : ℤ :=
  (2 * (k : ℤ)) - 2 * (m : ℤ)

/-- H acts by the signed scalar 2k−2m on the m-th weight layer
of a 2k-qubit system. The eigenvalue is represented in ℤ so that
weights above the middle layer remain negative. -/
theorem finiteQubitLadderH_weight_subspace
    {k m : Nat} (w : finiteQubitWeightSubspace (2 * k) m) :
    finiteQubitLadderH (2 * k) w.1 =
      ((finiteQubitWeightEigenvalue k m : ℤ) : ℂ) • w.1 := by
  funext x
  by_cases hx : finiteQubitOneCount (2 * k) x = m
  · have hcount := finiteQubitZeroCount_add_oneCount x
    have hzero :
        finiteQubitZeroCount (2 * k) x = 2 * k - m := by
      rw [hx] at hcount
      omega
    have hcoeff :
        ((finiteQubitZeroCount (2 * k) x : ℂ) -
          (finiteQubitOneCount (2 * k) x : ℂ)) =
          ((finiteQubitWeightEigenvalue k m : ℤ) : ℂ) := by
      rw [hzero, hx]
      simp only [finiteQubitWeightEigenvalue]
      have hmle : m ≤ 2 * k := by omega
      rw [Nat.cast_sub hmle]
      push_cast
      ring
    simp [finiteQubitLadderH, hcoeff, smul_eq_mul]
  · have hw := w.2 x hx
    simp [finiteQubitLadderH, hw, smul_eq_mul]



/-! ### Preservation and shifting of weight layers under E and F -/

/-- E maps the m-th weight subspace into the (m-1)-st weight
subspace whenever m is positive. Each nonzero summand comes from
a string with one additional one-bit. -/
theorem finiteQubitLadderE_maps_weight
    {n m : Nat} (hm : 0 < m)
    (v : finiteQubitWeightSubspace n m) :
    finiteQubitLadderE n v.1 ∈
      finiteQubitWeightSubspace n (m - 1) := by
  change ∀ x : FiniteQubitBitString n,
    finiteQubitOneCount n x ≠ m - 1 →
      finiteQubitLadderE n v.1 x = 0
  intro x hx
  unfold finiteQubitLadderE
  apply Finset.sum_eq_zero
  intro i hi
  by_cases hxi : x i = 0
  · have hcount := finiteQubitOneCount_update_one x i hxi
    have hinput :
        finiteQubitOneCount n (Function.update x i 1) ≠ m := by
      intro heq
      apply hx
      omega
    simp [hxi, v.2 (Function.update x i 1) hinput]
  · simp [hxi]

/-- F maps the m-th weight subspace into the (m+1)-st weight
subspace. Each nonzero summand comes from a string with one fewer
one-bit than the output string. -/
theorem finiteQubitLadderF_maps_weight
    {n m : Nat} (v : finiteQubitWeightSubspace n m) :
    finiteQubitLadderF n v.1 ∈
      finiteQubitWeightSubspace n (m + 1) := by
  change ∀ x : FiniteQubitBitString n,
    finiteQubitOneCount n x ≠ m + 1 →
      finiteQubitLadderF n v.1 x = 0
  intro x hx
  unfold finiteQubitLadderF
  apply Finset.sum_eq_zero
  intro i hi
  by_cases hxi : x i = 1
  · have hcount := finiteQubitOneCount_update_zero x i hxi
    have hinput :
        finiteQubitOneCount n (Function.update x i 0) ≠ m := by
      intro heq
      apply hx
      have hpos : 0 < finiteQubitOneCount n x := by
        apply Finset.card_pos.mpr
        exact ⟨i, by simp [finiteQubitOneCount, hxi]⟩
      omega
    simp [hxi, v.2 (Function.update x i 0) hinput]
  · simp [hxi]

/-- E annihilates the zero-one-bit weight subspace: there is no
weight layer with one fewer one-bit, and every potential input
coordinate is outside the zero-bit support. -/
theorem finiteQubitLadderE_zero_weight
    {n : Nat} (v : finiteQubitWeightSubspace n 0) :
    finiteQubitLadderE n v.1 = 0 := by
  funext x
  unfold finiteQubitLadderE
  apply Finset.sum_eq_zero
  intro i hi
  by_cases hxi : x i = 0
  · have hcount := finiteQubitOneCount_update_one x i hxi
    have hinput :
        finiteQubitOneCount n (Function.update x i 1) ≠ 0 := by
      omega
    simp [hxi, v.2 (Function.update x i 1) hinput]
  · simp [hxi]

/-! ### Commutation of updates at distinct sites -/

/-- Updating two distinct bit positions is independent of update order. -/
theorem finiteQubit_update_comm
    {n : Nat} (x : FiniteQubitBitString n)
    (i j : Fin n) (hij : i ≠ j) (a b : Fin 2) :
    Function.update (Function.update x i a) j b =
      Function.update (Function.update x j b) i a := by
  funext k
  by_cases hki : k = i
  · subst k
    simp [Function.update, hij, Ne.symm hij]
  · by_cases hkj : k = j
    · subst k
      simp [Function.update, hij, Ne.symm hij]
    · simp [Function.update, hki, hkj]


/-! ### Support and zero-weight property of the standard pairing singlet -/

/-- A nonzero standard-pairing singlet component has opposite bits
at the two sites of every adjacent pair. -/
theorem finiteQubitStandardPairingSinglet_pair_ne
    (k : Nat) (x : FiniteQubitBitString (2 * k))
    (hx : finiteQubitStandardPairingSinglet k x ≠ 0)
    (j : Fin k) :
    x ⟨2 * j.val, by omega⟩ ≠
      x ⟨2 * j.val + 1, by omega⟩ := by
  intro hsame
  have hfactor :
      (if x ⟨2 * j.val, by omega⟩ =
          x ⟨2 * j.val + 1, by omega⟩ then (0 : ℂ)
       else if x ⟨2 * j.val, by omega⟩ = 0 then 1 else -1) = 0 := by
    simp [hsame]
  have hzero : finiteQubitStandardPairingSinglet k x = 0 := by
    exact Finset.prod_eq_zero (Finset.mem_univ j) hfactor
  exact hx hzero

/-- Swap the two positions inside each adjacent pair. -/
def finiteQubitPairingPartnerEquiv (k : Nat) :
    Fin (2 * k) ≃ Fin (2 * k) :=
  (finiteQubitPairingIndexEquiv k).symm.trans
    ((Equiv.prodCongr (Equiv.refl (Fin k))
        (Equiv.swap (0 : Fin 2) 1)).trans
      (finiteQubitPairingIndexEquiv k))

@[simp]
theorem finiteQubitPairingPartnerEquiv_involutive
    (k : Nat) (i : Fin (2 * k)) :
    finiteQubitPairingPartnerEquiv k
        (finiteQubitPairingPartnerEquiv k i) = i := by
  let A := finiteQubitPairingIndexEquiv k
  let B := Equiv.prodCongr (Equiv.refl (Fin k))
    (Equiv.swap (0 : Fin 2) 1)
  change A (B (A.symm (A (B (A.symm i))))) = i
  have hB (p : Fin k × Fin 2) : B (B p) = p := by
    rcases p with ⟨j, b⟩
    fin_cases b <;> simp [B]
  rw [A.symm_apply_apply, hB, A.apply_symm_apply]

/-- If every adjacent pair has opposite bits, swapping the two sites
changes a zero-position into a one-position, and conversely. -/
theorem finiteQubitPairingPartnerEquiv_ne
    (k : Nat) (x : FiniteQubitBitString (2 * k))
    (hpair : ∀ j : Fin k,
      x ⟨2 * j.val, by omega⟩ ≠
        x ⟨2 * j.val + 1, by omega⟩)
    (i : Fin (2 * k)) :
    x (finiteQubitPairingPartnerEquiv k i) ≠ x i := by
  let A := finiteQubitPairingIndexEquiv k
  let B := Equiv.prodCongr (Equiv.refl (Fin k))
    (Equiv.swap (0 : Fin 2) 1)
  let p := A.symm i
  have hi : A p = i := A.apply_symm_apply i
  rcases p with ⟨j, b⟩
  change A (j, b) = i at hi
  change x (A (B (A.symm i))) ≠ x i
  rw [← hi]
  simp only [Equiv.symm_apply_apply]
  change x (A (B (j, b))) ≠ x (A (j, b))
  fin_cases b
  · simpa [A, B, Equiv.prodCongr_apply,
      finiteQubitPairingIndexEquiv_apply, Nat.add_comm] using (hpair j).symm
  · simpa [A, B, Equiv.prodCongr_apply,
      finiteQubitPairingIndexEquiv_apply, Nat.add_comm] using hpair j

/-- Under the opposite-bit condition, zero positions and one positions
are in bijection by swapping the two sites of each pair. -/
def finiteQubitZeroPositionsEquivOnePositions
    (k : Nat) (x : FiniteQubitBitString (2 * k))
    (hpair : ∀ j : Fin k,
      x ⟨2 * j.val, by omega⟩ ≠
        x ⟨2 * j.val + 1, by omega⟩) :
    {i : Fin (2 * k) // x i = 0} ≃
      {i : Fin (2 * k) // x i = 1} where
  toFun i :=
    ⟨finiteQubitPairingPartnerEquiv k i.1, by
      have hdiff := finiteQubitPairingPartnerEquiv_ne k x hpair i.1
      have hnot : x (finiteQubitPairingPartnerEquiv k i.1) ≠ 0 := by
        intro hz
        exact hdiff (hz.trans i.2.symm)
      rcases finiteQubitFinTwo_eq_zero_or_one
          (x (finiteQubitPairingPartnerEquiv k i.1)) with hz | ho
      · exact (hnot hz).elim
      · exact ho
    ⟩
  invFun i :=
    ⟨finiteQubitPairingPartnerEquiv k i.1, by
      have hdiff := finiteQubitPairingPartnerEquiv_ne k x hpair i.1
      have hnot : x (finiteQubitPairingPartnerEquiv k i.1) ≠ 1 := by
        intro hz
        exact hdiff (hz.trans i.2.symm)
      rcases finiteQubitFinTwo_eq_zero_or_one
          (x (finiteQubitPairingPartnerEquiv k i.1)) with hz | ho
      · exact hz
      · exact (hnot ho).elim
    ⟩
  left_inv i := by
    apply Subtype.ext
    exact finiteQubitPairingPartnerEquiv_involutive k i.1
  right_inv i := by
    apply Subtype.ext
    exact finiteQubitPairingPartnerEquiv_involutive k i.1

/-- If every adjacent pair has opposite bits, exactly k positions are
zero and exactly k positions are one. The proof counts all positions,
and uses the pair-swap bijection to equate the two counts. -/
theorem finiteQubitPairing_bit_counts
    (k : Nat) (x : FiniteQubitBitString (2 * k))
    (hpair : ∀ j : Fin k,
      x ⟨2 * j.val, by omega⟩ ≠
        x ⟨2 * j.val + 1, by omega⟩) :
    finiteQubitZeroCount (2 * k) x = k ∧
      finiteQubitOneCount (2 * k) x = k := by
  classical
  have hcard :
      finiteQubitZeroCount (2 * k) x =
        finiteQubitOneCount (2 * k) x := by
    have h := Fintype.card_congr
      (finiteQubitZeroPositionsEquivOnePositions k x hpair)
    simpa [finiteQubitZeroCount, finiteQubitOneCount, Fintype.card_subtype] using h
  let zeros : Finset (Fin (2 * k)) :=
    Finset.univ.filter (fun i => x i = 0)
  let ones : Finset (Fin (2 * k)) :=
    Finset.univ.filter (fun i => x i = 1)
  have hdisj : Disjoint zeros ones := by
    apply Finset.disjoint_left.mpr
    intro i hi0 hi1
    simp only [zeros, Finset.mem_filter, Finset.mem_univ, true_and] at hi0
    simp only [ones, Finset.mem_filter, Finset.mem_univ, true_and] at hi1
    exact (show (0 : Fin 2) ≠ 1 by decide) (hi0.symm.trans hi1)
  have hunion : zeros ∪ ones = Finset.univ := by
    ext i
    simp only [Finset.mem_union, zeros, ones, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_univ]
    rcases finiteQubitFinTwo_eq_zero_or_one (x i) with h | h
    · simp [h]
    · simp [h]
  have htotal :
      finiteQubitZeroCount (2 * k) x +
        finiteQubitOneCount (2 * k) x = 2 * k := by
    have h := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj] at h
    simpa [zeros, ones, finiteQubitZeroCount,
      finiteQubitOneCount] using h
  constructor <;> omega

/-- Every nonzero component of the standard pairing singlet has
exactly k zero bits and k one bits. -/
theorem finiteQubitStandardPairingSinglet_bit_counts
    (k : Nat) (x : FiniteQubitBitString (2 * k))
    (hx : finiteQubitStandardPairingSinglet k x ≠ 0) :
    finiteQubitZeroCount (2 * k) x = k ∧
      finiteQubitOneCount (2 * k) x = k := by
  apply finiteQubitPairing_bit_counts k x
  exact finiteQubitStandardPairingSinglet_pair_ne k x hx

/-- The Cartan operator H annihilates the standard adjacent-pairing
singlet, since every nonzero component has equal zero and one counts. -/
theorem finiteQubitLadderH_standardPairingSinglet (k : Nat) :
    finiteQubitLadderH (2 * k)
      (finiteQubitStandardPairingSinglet k) = 0 := by
  funext x
  by_cases hx : finiteQubitStandardPairingSinglet k x = 0
  · simp [finiteQubitLadderH, hx]
  · obtain ⟨hzero, hone⟩ :=
      finiteQubitStandardPairingSinglet_bit_counts k x hx
    simp [finiteQubitLadderH, hzero, hone]


/-! ### The H-E ladder commutator -/

/-- At a site whose bit is zero, changing it to one lowers the
(zero-count minus one-count) weight by exactly two. -/
theorem finiteQubitWeight_update_one
    {n : Nat} (x : FiniteQubitBitString n) (i : Fin n)
    (h : x i = 0) :
    ((finiteQubitZeroCount n (Function.update x i 1) : ℂ) -
      (finiteQubitOneCount n (Function.update x i 1) : ℂ)) =
    ((finiteQubitZeroCount n x : ℂ) -
      (finiteQubitOneCount n x : ℂ)) - 2 := by
  have hzero := finiteQubitZeroCount_update_one x i h
  have hone := finiteQubitOneCount_update_one x i h
  have hpos : 0 < finiteQubitZeroCount n x := by
    apply Finset.card_pos.mpr
    exact ⟨i, by simp [finiteQubitZeroCount, h]⟩
  have hzero' :
      finiteQubitZeroCount n x =
        finiteQubitZeroCount n (Function.update x i 1) + 1 := by
    rw [hzero]
    omega
  rw [hzero', hone]
  push_cast
  ring

/-- The commutator [H,E] is 2E on every finite-qubit vector.
Each nonzero summand of E changes one input 1 to an output 0,
increasing the diagonal H-weight by two. -/
theorem finiteQubitLadderHE_commutator
    (n : Nat) (v : FiniteQubitBitString n → ℂ) :
    finiteQubitLadderH n (finiteQubitLadderE n v) -
      finiteQubitLadderE n (finiteQubitLadderH n v) =
        2 • finiteQubitLadderE n v := by
  funext x
  simp only [finiteQubitLadderH, finiteQubitLadderE, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : x i = 0
  · simp [h]
    rw [finiteQubitWeight_update_one x i h]
    ring
  · simp [h]


/-! ### The H-F ladder commutator -/

/-- At a site whose bit is one, changing it to zero raises the
(zero-count minus one-count) weight by exactly two. -/
theorem finiteQubitWeight_update_zero
    {n : Nat} (x : FiniteQubitBitString n) (i : Fin n)
    (h : x i = 1) :
    ((finiteQubitZeroCount n (Function.update x i 0) : ℂ) -
      (finiteQubitOneCount n (Function.update x i 0) : ℂ)) =
    ((finiteQubitZeroCount n x : ℂ) -
      (finiteQubitOneCount n x : ℂ)) + 2 := by
  have hzero := finiteQubitZeroCount_update_zero x i h
  have hone := finiteQubitOneCount_update_zero x i h
  have hpos : 0 < finiteQubitOneCount n x := by
    apply Finset.card_pos.mpr
    exact ⟨i, by simp [finiteQubitOneCount, h]⟩
  have hone' :
      finiteQubitOneCount n x =
        finiteQubitOneCount n (Function.update x i 0) + 1 := by
    rw [hone]
    omega
  rw [hzero, hone']
  push_cast
  ring

/-- The commutator [H,F] is -2F on every finite-qubit vector.
Each nonzero summand of F changes one input 0 to an output 1,
lowering the diagonal H-weight by two. -/
theorem finiteQubitLadderHF_commutator
    (n : Nat) (v : FiniteQubitBitString n → ℂ) :
    finiteQubitLadderH n (finiteQubitLadderF n v) -
      finiteQubitLadderF n (finiteQubitLadderH n v) =
        (-2) • finiteQubitLadderF n v := by
  funext x
  simp only [finiteQubitLadderH, finiteQubitLadderF, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : x i = 1
  · simp [h]
    rw [finiteQubitWeight_update_zero x i h]
    ring
  · simp [h]


/-! ### Double-sum expansion and off-diagonal cancellation for [E,F] -/

/-- Expand E(F v) at a component into its ordered pair of site indices. -/
theorem finiteQubitLadderEF_doubleSum
    (n : Nat) (v : FiniteQubitBitString n → ℂ)
    (x : FiniteQubitBitString n) :
    finiteQubitLadderE n (finiteQubitLadderF n v) x =
      ∑ i : Fin n, ∑ j : Fin n,
        if x i = 0 then
          if Function.update x i 1 j = 1 then
            v (Function.update (Function.update x i 1) j 0)
          else 0
        else 0 := by
  simp only [finiteQubitLadderE, finiteQubitLadderF]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hxi : x i = 0 <;> simp [hxi]

/-- Expand F(E v) at a component into its ordered pair of site indices. -/
theorem finiteQubitLadderFE_doubleSum
    (n : Nat) (v : FiniteQubitBitString n → ℂ)
    (x : FiniteQubitBitString n) :
    finiteQubitLadderF n (finiteQubitLadderE n v) x =
      ∑ j : Fin n, ∑ i : Fin n,
        if x j = 1 then
          if Function.update x j 0 i = 0 then
            v (Function.update (Function.update x j 0) i 1)
          else 0
        else 0 := by
  simp only [finiteQubitLadderE, finiteQubitLadderF]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hxj : x j = 1 <;> simp [hxj]

/-- For distinct sites, the mixed zero/one transition in E(F v)
equals the corresponding transition in F(E v). This is the
off-diagonal cancellation identity, using commutation of distinct
coordinate updates. -/
theorem finiteQubitLadder_offDiagonal_term_eq
    {n : Nat} (v : FiniteQubitBitString n → ℂ)
    (x : FiniteQubitBitString n) (i j : Fin n)
    (hij : i ≠ j) (hi : x i = 0) (hj : x j = 1) :
    (if x i = 0 then
      if Function.update x i 1 j = 1 then
        v (Function.update (Function.update x i 1) j 0)
      else 0
     else 0) =
    (if x j = 1 then
      if Function.update x j 0 i = 0 then
        v (Function.update (Function.update x j 0) i 1)
      else 0
     else 0) := by
  have hji : Function.update x i 1 j = 1 := by
    simp [Function.update, hij, hj]
  have hij' : Function.update x j 0 i = 0 := by
    simp [Function.update, hij, hi]
  rw [if_pos hi, if_pos hji, if_pos hj, if_pos hij']
  exact congrArg v (finiteQubit_update_comm x i j hij 1 0)


/-- The difference of the two ordered mixed-transition terms is
supported exactly on the diagonal site pair. -/
theorem finiteQubitLadder_commutator_term
    {n : Nat} (v : FiniteQubitBitString n → ℂ)
    (x : FiniteQubitBitString n) (i j : Fin n) :
    (if x i = 0 then
      if Function.update x i 1 j = 1 then
        v (Function.update (Function.update x i 1) j 0)
      else 0
     else 0) -
    (if x j = 1 then
      if Function.update x j 0 i = 0 then
        v (Function.update (Function.update x j 0) i 1)
      else 0
     else 0) =
      if i = j then
        if x i = 0 then v x else if x i = 1 then -v x else 0
      else 0 := by
  by_cases hij : i = j
  · subst j
    rcases finiteQubitFinTwo_eq_zero_or_one (x i) with h | h
    · have hu :
          Function.update (Function.update x i 1) i 0 = x := by
        funext t
        by_cases hti : t = i <;> simp [Function.update, hti, h]
      simp [h, Function.update, hu]
    · have hu :
          Function.update (Function.update x i 0) i 1 = x := by
        funext t
        by_cases hti : t = i <;> simp [Function.update, hti, h]
      simp [h, Function.update, hu]
  · rcases finiteQubitFinTwo_eq_zero_or_one (x i) with hi0 | hi1
    · rcases finiteQubitFinTwo_eq_zero_or_one (x j) with hj0 | hj1
      · simp [Function.update, hi0, hj0, hij, Ne.symm hij]
      · have hji : Function.update x i 1 j = 1 := by
          simp [Function.update, Ne.symm hij, hj1]
        have hij' : Function.update x j 0 i = 0 := by
          simp [Function.update, hij, hi0]
        rw [if_pos hi0, if_pos hji, if_pos hj1, if_pos hij']
        rw [finiteQubit_update_comm x i j hij 1 0]
        simp [hij]
    · rcases finiteQubitFinTwo_eq_zero_or_one (x j) with hj0 | hj1
      · simp [Function.update, hi1, hj0, hij, Ne.symm hij]
      · simp [Function.update, hi1, hj1, hij, Ne.symm hij]

/-- Summing the pairwise commutator terms over the inner site index
leaves only the diagonal term at the outer site. -/
theorem finiteQubitLadder_commutator_inner_sum
    {n : Nat} (v : FiniteQubitBitString n → ℂ)
    (x : FiniteQubitBitString n) (i : Fin n) :
    (∑ j : Fin n,
      ((if x i = 0 then
          if Function.update x i 1 j = 1 then
            v (Function.update (Function.update x i 1) j 0)
          else 0
        else 0) -
       (if x j = 1 then
          if Function.update x j 0 i = 0 then
            v (Function.update (Function.update x j 0) i 1)
          else 0
        else 0))) =
      (if x i = 0 then v x else if x i = 1 then -v x else 0) := by
  classical
  rw [Finset.sum_eq_single i]
  · simpa using
      (finiteQubitLadder_commutator_term (v := v) (x := x) i i)
  · intro j hj hji
    have hterm :=
      finiteQubitLadder_commutator_term (v := v) (x := x) i j
    have hne : i ≠ j := Ne.symm hji
    simp [hne] at hterm
    simpa [hne] using hterm
  · simp

/-- The diagonal site contributions sum to the zero-count minus
one-count weight. -/
theorem finiteQubitLadder_diagonal_sum
    {n : Nat} (v : FiniteQubitBitString n → ℂ)
    (x : FiniteQubitBitString n) :
    (∑ i : Fin n,
      (if x i = 0 then v x else if x i = 1 then -v x else 0)) =
      ((finiteQubitZeroCount n x : ℂ) -
        (finiteQubitOneCount n x : ℂ)) * v x := by
  classical
  have hterm (i : Fin n) :
      (if x i = 0 then v x else if x i = 1 then -v x else 0) =
        ((if x i = 0 then (1 : ℂ) else 0) -
          (if x i = 1 then (1 : ℂ) else 0)) * v x := by
    rcases finiteQubitFinTwo_eq_zero_or_one (x i) with h | h
    · simp [h]
    · simp [h]
  calc
    _ = ∑ i : Fin n,
        ((if x i = 0 then (1 : ℂ) else 0) -
          (if x i = 1 then (1 : ℂ) else 0)) * v x := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hterm i
    _ = ((∑ i : Fin n, (if x i = 0 then (1 : ℂ) else 0)) -
          (∑ i : Fin n, (if x i = 1 then (1 : ℂ) else 0))) * v x := by
      rw [← Finset.sum_mul, ← Finset.sum_sub_distrib]
    _ = ((finiteQubitZeroCount n x : ℂ) -
          (finiteQubitOneCount n x : ℂ)) * v x := by
      simp [finiteQubitZeroCount, finiteQubitOneCount, Finset.sum_boole]

/-- The full ladder commutator [E,F] is the diagonal Cartan operator H.
All distinct-site terms cancel, and the same-site terms count zeros
with sign +1 and ones with sign -1. -/
theorem finiteQubitLadderEF_commutator
    (n : Nat) (v : FiniteQubitBitString n → ℂ) :
    finiteQubitLadderE n (finiteQubitLadderF n v) -
      finiteQubitLadderF n (finiteQubitLadderE n v) =
        finiteQubitLadderH n v := by
  funext x
  change
    finiteQubitLadderE n (finiteQubitLadderF n v) x -
      finiteQubitLadderF n (finiteQubitLadderE n v) x =
        finiteQubitLadderH n v x
  rw [finiteQubitLadderEF_doubleSum, finiteQubitLadderFE_doubleSum]
  -- Reindex F(E v) so both sums use the same outer site.
  conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  change _ =
    ((finiteQubitZeroCount n x : ℂ) -
      (finiteQubitOneCount n x : ℂ)) * v x
  rw [← finiteQubitLadder_diagonal_sum (v := v) (x := x)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_sub_distrib]
  exact finiteQubitLadder_commutator_inner_sum (v := v) (x := x) i


/-- The norm identity associated with the E/F adjoint pair:
‖F w‖² − ‖E w‖² = ⟨H w,w⟩. -/
theorem finiteQubitLadder_norm_identity
    (n : Nat) (w : FiniteQubitBitString n → ℂ) :
    finiteQubitInnerProduct n (finiteQubitLadderF n w)
        (finiteQubitLadderF n w) -
      finiteQubitInnerProduct n (finiteQubitLadderE n w)
        (finiteQubitLadderE n w) =
      finiteQubitInnerProduct n (finiteQubitLadderH n w) w := by
  have h₁ :=
    finiteQubitLadderE_adjoint_F n
      (finiteQubitLadderF n w) w
  have h₂ :=
    finiteQubitLadderE_adjoint_F n w
      (finiteQubitLadderE n w)
  have h₂' :
      finiteQubitInnerProduct n
          (finiteQubitLadderF n (finiteQubitLadderE n w)) w =
        finiteQubitInnerProduct n
          (finiteQubitLadderE n w) (finiteQubitLadderE n w) := by
    calc
      finiteQubitInnerProduct n
          (finiteQubitLadderF n (finiteQubitLadderE n w)) w =
        star
          (finiteQubitInnerProduct n w
            (finiteQubitLadderF n (finiteQubitLadderE n w))) := by
              symm
              exact finiteQubitInnerProduct_conj_symm n w
                (finiteQubitLadderF n (finiteQubitLadderE n w))
      _ = star
          (finiteQubitInnerProduct n
            (finiteQubitLadderE n w) (finiteQubitLadderE n w)) := by
              rw [← h₂]
      _ = finiteQubitInnerProduct n
          (finiteQubitLadderE n w) (finiteQubitLadderE n w) := by
              exact (finiteQubitInnerProduct_conj_symm n
                (finiteQubitLadderE n w) (finiteQubitLadderE n w))
  calc
    finiteQubitInnerProduct n (finiteQubitLadderF n w)
        (finiteQubitLadderF n w) -
      finiteQubitInnerProduct n (finiteQubitLadderE n w)
        (finiteQubitLadderE n w) =
      finiteQubitInnerProduct n
          (finiteQubitLadderE n (finiteQubitLadderF n w)) w -
        finiteQubitInnerProduct n
          (finiteQubitLadderF n (finiteQubitLadderE n w)) w := by
            rw [← h₁, h₂']
    _ = finiteQubitInnerProduct n
          (finiteQubitLadderE n (finiteQubitLadderF n w) -
            finiteQubitLadderF n (finiteQubitLadderE n w)) w := by
              rw [finiteQubitInnerProduct_sub_left]
    _ = finiteQubitInnerProduct n (finiteQubitLadderH n w) w := by
          rw [finiteQubitLadderEF_commutator]

/-- If m<k, then F is injective on the m-th weight subspace
of a 2k-qubit system. -/
theorem finiteQubitLadderF_injective_on_weight
    {k m : Nat} (hm : m < k)
    (w : finiteQubitWeightSubspace (2 * k) m)
    (hF : finiteQubitLadderF (2 * k) w.1 = 0) :
    w.1 = 0 := by
  classical
  let c : Nat := 2 * k - 2 * m
  have hc : 0 < c := by
    dsimp [c]
    omega
  have hH := finiteQubitLadderH_weight_subspace w
  have hid := finiteQubitLadder_norm_identity (2 * k) w.1
  have hscalar :
      (finiteQubitInnerProduct (2 * k)
        (finiteQubitLadderH (2 * k) w.1) w.1).re =
        (c : ℝ) *
          (finiteQubitInnerProduct (2 * k) w.1 w.1).re := by
    rw [hH, finiteQubitInnerProduct_smul_left]
    have hweight : finiteQubitWeightEigenvalue k m = (c : ℤ) := by
      have hle : 2 * m ≤ 2 * k :=
        Nat.mul_le_mul_left 2 (Nat.le_of_lt hm)
      simp [finiteQubitWeightEigenvalue, c, Nat.cast_sub hle]
    rw [hweight]
    simp [Complex.mul_re]
  have hEq :
      0 -
        (finiteQubitInnerProduct (2 * k)
          (finiteQubitLadderE (2 * k) w.1)
          (finiteQubitLadderE (2 * k) w.1)).re =
        (c : ℝ) *
          (finiteQubitInnerProduct (2 * k) w.1 w.1).re := by
    have hreal := congrArg Complex.re hid
    rw [hF] at hreal
    have hzero :
        finiteQubitInnerProduct (2 * k)
          (0 : FiniteQubitBitString (2 * k) → ℂ)
          (0 : FiniteQubitBitString (2 * k) → ℂ) = 0 := by
      simp [finiteQubitInnerProduct]
    rw [hzero, hscalar] at hreal
    simpa only [Complex.sub_re, Complex.zero_re] using hreal
  have hEnonneg :
      0 ≤ (finiteQubitInnerProduct (2 * k)
        (finiteQubitLadderE (2 * k) w.1)
        (finiteQubitLadderE (2 * k) w.1)).re := by
    rw [finiteQubitInnerProduct_self_re]
    exact Finset.sum_nonneg fun x hx =>
      add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hWnonneg :
      0 ≤ (finiteQubitInnerProduct (2 * k) w.1 w.1).re := by
    rw [finiteQubitInnerProduct_self_re]
    exact Finset.sum_nonneg fun x hx =>
      add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hcpos : 0 < (c : ℝ) := by exact_mod_cast hc
  have hprod_nonneg :
      0 ≤ (c : ℝ) *
        (finiteQubitInnerProduct (2 * k) w.1 w.1).re :=
    mul_nonneg (le_of_lt hcpos) hWnonneg
  have hprod_zero :
      (c : ℝ) *
        (finiteQubitInnerProduct (2 * k) w.1 w.1).re = 0 := by
    linarith
  have hWzero :
      (finiteQubitInnerProduct (2 * k) w.1 w.1).re = 0 := by
    exact (mul_eq_zero.mp hprod_zero).resolve_left (ne_of_gt hcpos)
  have hsum :
      (∑ x : FiniteQubitBitString (2 * k),
        ((w.1 x).re ^ 2 + (w.1 x).im ^ 2)) = 0 := by
    calc
      (∑ x : FiniteQubitBitString (2 * k),
          ((w.1 x).re ^ 2 + (w.1 x).im ^ 2)) =
        (finiteQubitInnerProduct (2 * k) w.1 w.1).re :=
          (finiteQubitInnerProduct_self_re (2 * k) w.1).symm
      _ = 0 := hWzero
  have hcoord (x : FiniteQubitBitString (2 * k)) :
      w.1 x = 0 := by
    have hle :
        (w.1 x).re ^ 2 + (w.1 x).im ^ 2 ≤
          ∑ y : FiniteQubitBitString (2 * k),
            ((w.1 y).re ^ 2 + (w.1 y).im ^ 2) :=
      Finset.single_le_sum
        (fun y hy => add_nonneg
          (sq_nonneg ((w.1 y).re)) (sq_nonneg ((w.1 y).im)))
        (Finset.mem_univ x)
    rw [hsum] at hle
    have hre : (w.1 x).re = 0 := by
      nlinarith [sq_nonneg (w.1 x).re, sq_nonneg (w.1 x).im]
    have him : (w.1 x).im = 0 := by
      nlinarith [sq_nonneg (w.1 x).re, sq_nonneg (w.1 x).im]
    exact Complex.ext hre him
  funext x
  exact hcoord x

/-! ### Local cancellation on one standard singlet pair -/

/-- On a single adjacent pair, the two contributions to E cancel:
the |01⟩ and |10⟩ singlet components have opposite signs. -/
theorem finiteQubitLadderE_standardPairingSinglet_one :
    finiteQubitLadderE 2
      (finiteQubitStandardPairingSinglet 1) = 0 := by
  funext x
  rcases finiteQubitFinTwo_eq_zero_or_one (x 0) with h0 | h0
  <;> rcases finiteQubitFinTwo_eq_zero_or_one (x 1) with h1 | h1
  <;> simp [finiteQubitLadderE, finiteQubitStandardPairingSinglet,
      Function.update, h0, h1]

/-- On a single adjacent pair, the two contributions to F cancel
for the same opposite-sign reason. -/
theorem finiteQubitLadderF_standardPairingSinglet_one :
    finiteQubitLadderF 2
      (finiteQubitStandardPairingSinglet 1) = 0 := by
  funext x
  rcases finiteQubitFinTwo_eq_zero_or_one (x 0) with h0 | h0
  <;> rcases finiteQubitFinTwo_eq_zero_or_one (x 1) with h1 | h1
  <;> simp [finiteQubitLadderF, finiteQubitStandardPairingSinglet,
      Function.update, h0, h1]



/-! ### Extracting one pair factor from the singlet product -/

/-- The standard-pairing singlet product can be split into the
factor belonging to a chosen pair and the product over all remaining
pairs. This isolates the only factor affected by a coordinate update. -/
theorem finiteQubitStandardPairingSinglet_factor_at
    (k : Nat) (x : FiniteQubitBitString (2 * k)) (j : Fin k) :
    finiteQubitStandardPairingSinglet k x =
      (if x ⟨2 * j.val, by omega⟩ =
          x ⟨2 * j.val + 1, by omega⟩ then 0
       else if x ⟨2 * j.val, by omega⟩ = 0 then 1 else -1) *
      (∏ l ∈ (Finset.univ.erase j),
        if x ⟨2 * l.val, by omega⟩ =
            x ⟨2 * l.val + 1, by omega⟩ then 0
        else if x ⟨2 * l.val, by omega⟩ = 0 then 1 else -1) := by
  classical
  change
    (∏ l : Fin k,
      if x ⟨2 * l.val, by omega⟩ =
          x ⟨2 * l.val + 1, by omega⟩ then (0 : ℂ)
      else if x ⟨2 * l.val, by omega⟩ = 0 then 1 else -1) =
      (if x ⟨2 * j.val, by omega⟩ =
          x ⟨2 * j.val + 1, by omega⟩ then 0
       else if x ⟨2 * j.val, by omega⟩ = 0 then 1 else -1) *
      (∏ l ∈ Finset.univ.erase j,
        if x ⟨2 * l.val, by omega⟩ =
            x ⟨2 * l.val + 1, by omega⟩ then (0 : ℂ)
        else if x ⟨2 * l.val, by omega⟩ = 0 then 1 else -1)
  rw [← Finset.prod_erase_mul (s := Finset.univ)
    (f := fun l : Fin k =>
      if x ⟨2 * l.val, by omega⟩ =
          x ⟨2 * l.val + 1, by omega⟩ then (0 : ℂ)
      else if x ⟨2 * l.val, by omega⟩ = 0 then 1 else -1)
    (Finset.mem_univ j)]
  exact mul_comm _ _


/-! ### Invariance of the remaining pair factors under a local update -/

/-- Distinct pair labels give distinct physical sites, regardless of
which of the two coordinates is selected. This uses injectivity of the
pair-index equivalence rather than repeatedly solving the same
two-coordinate arithmetic constraints. -/
theorem finiteQubitPairingIndexEquiv_pair_ne
    (k : Nat) {j l : Fin k} (hjl : j ≠ l)
    (b c : Fin 2) :
    finiteQubitPairingIndexEquiv k (j, b) ≠
      finiteQubitPairingIndexEquiv k (l, c) := by
  intro h
  have hpair :
      (j, b) = (l, c) :=
    (finiteQubitPairingIndexEquiv k).injective h
  exact hjl (congrArg Prod.fst hpair)

/-- Updating the even coordinate of pair j leaves every factor
belonging to a different pair unchanged. -/
theorem finiteQubitStandardPairingSinglet_restFactors_update_left
    (k : Nat) (x : FiniteQubitBitString (2 * k)) (j : Fin k)
    (a : Fin 2) :
    (∏ l ∈ (Finset.univ.erase j),
      if Function.update x ⟨2 * j.val, by omega⟩ a
            ⟨2 * l.val, by omega⟩ =
          Function.update x ⟨2 * j.val, by omega⟩ a
            ⟨2 * l.val + 1, by omega⟩ then (0 : ℂ)
      else if Function.update x ⟨2 * j.val, by omega⟩ a
            ⟨2 * l.val, by omega⟩ = 0 then (1 : ℂ) else -1) =
    (∏ l ∈ (Finset.univ.erase j),
      if x ⟨2 * l.val, by omega⟩ =
          x ⟨2 * l.val + 1, by omega⟩ then (0 : ℂ)
      else if x ⟨2 * l.val, by omega⟩ = 0 then (1 : ℂ) else -1) := by
  classical
  apply Finset.prod_congr rfl
  intro l hl
  have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
  have hleft :
      (⟨2 * j.val, by omega⟩ : Fin (2 * k)) ≠
        ⟨2 * l.val, by omega⟩ := by
    simpa [finiteQubitPairingIndexEquiv_apply] using
      (finiteQubitPairingIndexEquiv_pair_ne k (Ne.symm hlj)
        (0 : Fin 2) 0)
  have hright :
      (⟨2 * j.val, by omega⟩ : Fin (2 * k)) ≠
        ⟨2 * l.val + 1, by omega⟩ := by
    simpa [finiteQubitPairingIndexEquiv_apply, Nat.add_comm] using
      (finiteQubitPairingIndexEquiv_pair_ne k (Ne.symm hlj)
        (0 : Fin 2) 1)
  have hleftUpdate :
      Function.update x ⟨2 * j.val, by omega⟩ a
        ⟨2 * l.val, by omega⟩ = x ⟨2 * l.val, by omega⟩ :=
    Function.update_of_ne (Ne.symm hleft) a x
  have hrightUpdate :
      Function.update x ⟨2 * j.val, by omega⟩ a
        ⟨2 * l.val + 1, by omega⟩ =
          x ⟨2 * l.val + 1, by omega⟩ :=
    Function.update_of_ne (Ne.symm hright) a x
  rw [hleftUpdate, hrightUpdate]

/-- Updating the odd coordinate of pair j leaves every factor
belonging to a different pair unchanged. -/
theorem finiteQubitStandardPairingSinglet_restFactors_update_right
    (k : Nat) (x : FiniteQubitBitString (2 * k)) (j : Fin k)
    (a : Fin 2) :
    (∏ l ∈ (Finset.univ.erase j),
      if Function.update x ⟨2 * j.val + 1, by omega⟩ a
            ⟨2 * l.val, by omega⟩ =
          Function.update x ⟨2 * j.val + 1, by omega⟩ a
            ⟨2 * l.val + 1, by omega⟩ then (0 : ℂ)
      else if Function.update x ⟨2 * j.val + 1, by omega⟩ a
            ⟨2 * l.val, by omega⟩ = 0 then (1 : ℂ) else -1) =
    (∏ l ∈ (Finset.univ.erase j),
      if x ⟨2 * l.val, by omega⟩ =
          x ⟨2 * l.val + 1, by omega⟩ then (0 : ℂ)
      else if x ⟨2 * l.val, by omega⟩ = 0 then (1 : ℂ) else -1) := by
  classical
  apply Finset.prod_congr rfl
  intro l hl
  have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
  have hleft :
      (⟨2 * j.val + 1, by omega⟩ : Fin (2 * k)) ≠
        ⟨2 * l.val, by omega⟩ := by
    simpa [finiteQubitPairingIndexEquiv_apply, Nat.add_comm] using
      (finiteQubitPairingIndexEquiv_pair_ne k (Ne.symm hlj)
        (1 : Fin 2) 0)
  have hright :
      (⟨2 * j.val + 1, by omega⟩ : Fin (2 * k)) ≠
        ⟨2 * l.val + 1, by omega⟩ := by
    simpa [finiteQubitPairingIndexEquiv_apply, Nat.add_comm] using
      (finiteQubitPairingIndexEquiv_pair_ne k (Ne.symm hlj)
        (1 : Fin 2) 1)
  have hleftUpdate :
      Function.update x ⟨2 * j.val + 1, by omega⟩ a
        ⟨2 * l.val, by omega⟩ = x ⟨2 * l.val, by omega⟩ :=
    Function.update_of_ne (Ne.symm hleft) a x
  have hrightUpdate :
      Function.update x ⟨2 * j.val + 1, by omega⟩ a
        ⟨2 * l.val + 1, by omega⟩ =
          x ⟨2 * l.val + 1, by omega⟩ :=
    Function.update_of_ne (Ne.symm hright) a x
  rw [hleftUpdate, hrightUpdate]


/-! ### Conditional sign reversal for one standard singlet pair -/

/-- For either site of a chosen adjacent pair, the conditional
contribution to F changes sign when the partner site is used.
The factors belonging to all other pairs are common, so the identity
reduces to the four possible values of the two selected bits. -/
theorem finiteQubitStandardPairingSinglet_conditional_sign_flip
    (k : Nat) (y : FiniteQubitBitString (2 * k)) (j : Fin k) :
    (if y ⟨2 * j.val, by omega⟩ = 1 then
      finiteQubitStandardPairingSinglet k
        (Function.update y ⟨2 * j.val, by omega⟩ 0) else 0) =
    -(if y ⟨2 * j.val + 1, by omega⟩ = 1 then
      finiteQubitStandardPairingSinglet k
        (Function.update y ⟨2 * j.val + 1, by omega⟩ 0) else 0) := by
  classical
  let i₀ : Fin (2 * k) := ⟨2 * j.val, by omega⟩
  let i₁ : Fin (2 * k) := ⟨2 * j.val + 1, by omega⟩
  have hleft := finiteQubitStandardPairingSinglet_factor_at
    k (Function.update y i₀ 0) j
  have hright := finiteQubitStandardPairingSinglet_factor_at
    k (Function.update y i₁ 0) j
  dsimp [i₀, i₁] at hleft hright
  have hrestLeft :=
    finiteQubitStandardPairingSinglet_restFactors_update_left
      (k := k) (x := y) (j := j) (a := (0 : Fin 2))
  have hrestRight :=
    finiteQubitStandardPairingSinglet_restFactors_update_right
      (k := k) (x := y) (j := j) (a := (0 : Fin 2))
  -- Compose the factorization equalities with the unchanged-rest
  -- equalities by congruence. This avoids asking the rewriter to match
  -- nested Function.update expressions modulo Fin proof terms.
  have hleft' := hleft.trans
    (congrArg
      (fun z : ℂ =>
        (if Function.update y i₀ 0 i₀ =
              Function.update y i₀ 0 i₁ then (0 : ℂ)
         else if Function.update y i₀ 0 i₀ = 0 then 1 else -1) * z)
      hrestLeft)
  have hright' := hright.trans
    (congrArg
      (fun z : ℂ =>
        (if Function.update y i₁ 0 i₀ =
              Function.update y i₁ 0 i₁ then (0 : ℂ)
         else if Function.update y i₁ 0 i₀ = 0 then 1 else -1) * z)
      hrestRight)
  rw [hleft', hright']
  change
    (if y i₀ = 1 then
      (if Function.update y i₀ 0 i₀ =
            Function.update y i₀ 0 i₁ then (0 : ℂ)
       else if Function.update y i₀ 0 i₀ = 0 then 1 else -1) *
        (∏ l ∈ Finset.univ.erase j,
          if y ⟨2 * l.val, by omega⟩ =
              y ⟨2 * l.val + 1, by omega⟩ then (0 : ℂ)
          else if y ⟨2 * l.val, by omega⟩ = 0 then 1 else -1)
      else 0) =
    -(if y i₁ = 1 then
      (if Function.update y i₁ 0 i₀ =
            Function.update y i₁ 0 i₁ then (0 : ℂ)
       else if Function.update y i₁ 0 i₀ = 0 then 1 else -1) *
        (∏ l ∈ Finset.univ.erase j,
          if y ⟨2 * l.val, by omega⟩ =
              y ⟨2 * l.val + 1, by omega⟩ then (0 : ℂ)
          else if y ⟨2 * l.val, by omega⟩ = 0 then 1 else -1)
      else 0)
  generalize hx₀ : y i₀ = b₀
  generalize hx₁ : y i₁ = b₁
  fin_cases b₀ <;> fin_cases b₁ <;>
    simp [i₀, i₁, Function.update, hx₀, hx₁]


/-! ### Pairwise cancellation for E on the standard pairing singlet -/

/-- The two E-contributions associated with one adjacent pair cancel.
This is the zero-bit / update-to-one counterpart of the conditional
sign reversal for F. -/
theorem finiteQubitStandardPairingSinglet_E_conditional_sign_flip
    (k : Nat) (y : FiniteQubitBitString (2 * k)) (j : Fin k) :
    (if y ⟨2 * j.val, by omega⟩ = 0 then
      finiteQubitStandardPairingSinglet k
        (Function.update y ⟨2 * j.val, by omega⟩ 1) else 0) =
    -(if y ⟨2 * j.val + 1, by omega⟩ = 0 then
      finiteQubitStandardPairingSinglet k
        (Function.update y ⟨2 * j.val + 1, by omega⟩ 1) else 0) := by
  classical
  let i₀ : Fin (2 * k) := ⟨2 * j.val, by omega⟩
  let i₁ : Fin (2 * k) := ⟨2 * j.val + 1, by omega⟩
  have hleft := finiteQubitStandardPairingSinglet_factor_at
    k (Function.update y i₀ 1) j
  have hright := finiteQubitStandardPairingSinglet_factor_at
    k (Function.update y i₁ 1) j
  dsimp [i₀, i₁] at hleft hright
  have hrestLeft :=
    finiteQubitStandardPairingSinglet_restFactors_update_left
      (k := k) (x := y) (j := j) (a := (1 : Fin 2))
  have hrestRight :=
    finiteQubitStandardPairingSinglet_restFactors_update_right
      (k := k) (x := y) (j := j) (a := (1 : Fin 2))
  -- Compose the factorization equalities with the unchanged-rest
  -- equalities by congruence. This avoids rewriting a nested update
  -- expression whose Fin proof terms are only propositionally equal.
  have hleft' := hleft.trans
    (congrArg
      (fun z : ℂ =>
        (if Function.update y i₀ 1 i₀ =
              Function.update y i₀ 1 i₁ then (0 : ℂ)
         else if Function.update y i₀ 1 i₀ = 0 then 1 else -1) * z)
      hrestLeft)
  have hright' := hright.trans
    (congrArg
      (fun z : ℂ =>
        (if Function.update y i₁ 1 i₀ =
              Function.update y i₁ 1 i₁ then (0 : ℂ)
         else if Function.update y i₁ 1 i₀ = 0 then 1 else -1) * z)
      hrestRight)
  rw [hleft', hright']
  change
    (if y i₀ = 0 then
      (if Function.update y i₀ 1 i₀ =
            Function.update y i₀ 1 i₁ then (0 : ℂ)
       else if Function.update y i₀ 1 i₀ = 0 then 1 else -1) *
        (∏ l ∈ Finset.univ.erase j,
          if y ⟨2 * l.val, by omega⟩ =
              y ⟨2 * l.val + 1, by omega⟩ then (0 : ℂ)
          else if y ⟨2 * l.val, by omega⟩ = 0 then 1 else -1)
      else 0) =
    -(if y i₁ = 0 then
      (if Function.update y i₁ 1 i₀ =
            Function.update y i₁ 1 i₁ then (0 : ℂ)
       else if Function.update y i₁ 1 i₀ = 0 then 1 else -1) *
        (∏ l ∈ Finset.univ.erase j,
          if y ⟨2 * l.val, by omega⟩ =
              y ⟨2 * l.val + 1, by omega⟩ then (0 : ℂ)
          else if y ⟨2 * l.val, by omega⟩ = 0 then 1 else -1)
      else 0)
  generalize hx₀ : y i₀ = b₀
  generalize hx₁ : y i₁ = b₁
  fin_cases b₀ <;> fin_cases b₁ <;>
    simp [i₀, i₁, Function.update, hx₀, hx₁]

/-- The E-operator annihilates the standard adjacent-pairing singlet
for every number k of pairs. Reindexing the site sum by
Fin k × Fin 2 groups the two sites of each pair, and the local
conditional sign-reversal identity cancels each two-term sum. -/
theorem finiteQubitLadderE_standardPairingSinglet (k : Nat) :
    finiteQubitLadderE (2 * k)
      (finiteQubitStandardPairingSinglet k) = 0 := by
  classical
  funext y
  change
    (∑ i : Fin (2 * k),
      if y i = 0 then
        finiteQubitStandardPairingSinglet k
          (Function.update y i 1) else 0) = 0
  let g : Fin k × Fin 2 → ℂ := fun p =>
    if y (finiteQubitPairingIndexEquiv k p) = 0 then
      finiteQubitStandardPairingSinglet k
        (Function.update y (finiteQubitPairingIndexEquiv k p) 1)
    else 0
  calc
    (∑ i : Fin (2 * k),
      if y i = 0 then
        finiteQubitStandardPairingSinglet k
          (Function.update y i 1) else 0) =
      ∑ p : Fin k × Fin 2, g p := by
        symm
        exact (Fintype.sum_equiv
          (finiteQubitPairingIndexEquiv k).symm
          (fun i : Fin (2 * k) =>
            if y i = 0 then
              finiteQubitStandardPairingSinglet k
                (Function.update y i 1) else 0)
          g
          (by intro i; simp [g])).symm
    _ = ∑ j : Fin k, ∑ b : Fin 2, g (j, b) := by
        rw [Fintype.sum_prod_type]
    _ = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hidx0 :
            finiteQubitPairingIndexEquiv k (j, (0 : Fin 2)) =
              ⟨2 * j.val, by omega⟩ := by
          apply Fin.ext
          simp [finiteQubitPairingIndexEquiv_apply]
        have hidx1 :
            finiteQubitPairingIndexEquiv k (j, (1 : Fin 2)) =
              ⟨2 * j.val + 1, by omega⟩ := by
          apply Fin.ext
          simp [finiteQubitPairingIndexEquiv_apply]
          omega
        have hcancel :
            g (j, 0) = -g (j, 1) := by
          simpa [g, hidx0, hidx1] using
            (finiteQubitStandardPairingSinglet_E_conditional_sign_flip
              k y j)
        simp [Fin.sum_univ_succ, hcancel]


/-! ### Pairwise cancellation for F on the standard pairing singlet -/

/-- The F-operator annihilates the standard adjacent-pairing singlet
for every number k of pairs. Reindexing the site sum by
Fin k × Fin 2 groups the two sites of each pair, and the existing
conditional sign-reversal identity cancels each two-term sum. -/
theorem finiteQubitLadderF_standardPairingSinglet (k : Nat) :
    finiteQubitLadderF (2 * k)
      (finiteQubitStandardPairingSinglet k) = 0 := by
  classical
  funext y
  change
    (∑ i : Fin (2 * k),
      if y i = 1 then
        finiteQubitStandardPairingSinglet k
          (Function.update y i 0) else 0) = 0
  let g : Fin k × Fin 2 → ℂ := fun p =>
    if y (finiteQubitPairingIndexEquiv k p) = 1 then
      finiteQubitStandardPairingSinglet k
        (Function.update y (finiteQubitPairingIndexEquiv k p) 0)
    else 0
  calc
    (∑ i : Fin (2 * k),
      if y i = 1 then
        finiteQubitStandardPairingSinglet k
          (Function.update y i 0) else 0) =
      ∑ p : Fin k × Fin 2, g p := by
        symm
        exact (Fintype.sum_equiv
          (finiteQubitPairingIndexEquiv k).symm
          (fun i : Fin (2 * k) =>
            if y i = 1 then
              finiteQubitStandardPairingSinglet k
                (Function.update y i 0) else 0)
          g
          (by intro i; simp [g])).symm
    _ = ∑ j : Fin k, ∑ b : Fin 2, g (j, b) := by
        rw [Fintype.sum_prod_type]
    _ = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hidx0 :
            finiteQubitPairingIndexEquiv k (j, (0 : Fin 2)) =
              ⟨2 * j.val, by omega⟩ := by
          apply Fin.ext
          simp [finiteQubitPairingIndexEquiv_apply]
        have hidx1 :
            finiteQubitPairingIndexEquiv k (j, (1 : Fin 2)) =
              ⟨2 * j.val + 1, by omega⟩ := by
          apply Fin.ext
          simp [finiteQubitPairingIndexEquiv_apply]
          omega
        have hcancel :
            g (j, 0) = -g (j, 1) := by
          simpa [g, hidx0, hidx1] using
            (finiteQubitStandardPairingSinglet_conditional_sign_flip
              k y j)
        simp [Fin.sum_univ_succ, hcancel]



/-! ### Linear-map packaging of the ladder operators on weight layers -/

/-- The raising operator E as a complex-linear map on the full
finite-dimensional amplitude space. -/
noncomputable def finiteQubitLadderELinearMap (n : Nat) :
    (FiniteQubitBitString n → ℂ) →ₗ[ℂ]
      (FiniteQubitBitString n → ℂ) where
  toFun := finiteQubitLadderE n
  map_add' v w := by
    funext x
    change
      (∑ i : Fin n, if x i = 0 then (v + w) (Function.update x i 1) else 0) =
        (∑ i : Fin n, if x i = 0 then v (Function.update x i 1) else 0) +
          ∑ i : Fin n, if x i = 0 then w (Function.update x i 1) else 0
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : x i = 0 <;> simp [h]
  map_smul' c v := by
    funext x
    simp [finiteQubitLadderE, Finset.mul_sum]

/-- The lowering operator F as a complex-linear map on the full
finite-dimensional amplitude space. -/
noncomputable def finiteQubitLadderFLinearMap (n : Nat) :
    (FiniteQubitBitString n → ℂ) →ₗ[ℂ]
      (FiniteQubitBitString n → ℂ) where
  toFun := finiteQubitLadderF n
  map_add' v w := by
    funext x
    change
      (∑ i : Fin n, if x i = 1 then (v + w) (Function.update x i 0) else 0) =
        (∑ i : Fin n, if x i = 1 then v (Function.update x i 0) else 0) +
          ∑ i : Fin n, if x i = 1 then w (Function.update x i 0) else 0
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : x i = 1 <;> simp [h]
  map_smul' c v := by
    funext x
    simp [finiteQubitLadderF, Finset.mul_sum]

/-- F restricted to the (k-1)-st weight subspace, with codomain
restricted to the k-th weight subspace. -/
noncomputable def finiteQubitLadderFWeightMap (k : Nat) (hk : 0 < k) :
    finiteQubitWeightSubspace (2 * k) (k - 1) →ₗ[ℂ]
      finiteQubitWeightSubspace (2 * k) k := by
  let f :=
    (finiteQubitLadderFLinearMap (2 * k)).comp
      (Submodule.subtype (finiteQubitWeightSubspace (2 * k) (k - 1)))
  exact f.codRestrict
    (finiteQubitWeightSubspace (2 * k) k) (by
      intro w
      simpa [Nat.sub_add_cancel hk] using
        finiteQubitLadderF_maps_weight w)

/-- E restricted to the k-th weight subspace, with codomain
restricted to the (k-1)-st weight subspace. -/
noncomputable def finiteQubitLadderEWeightMap (k : Nat) (hk : 0 < k) :
    finiteQubitWeightSubspace (2 * k) k →ₗ[ℂ]
      finiteQubitWeightSubspace (2 * k) (k - 1) := by
  let f :=
    (finiteQubitLadderELinearMap (2 * k)).comp
      (Submodule.subtype (finiteQubitWeightSubspace (2 * k) k))
  exact f.codRestrict
    (finiteQubitWeightSubspace (2 * k) (k - 1)) (by
      intro w
      exact finiteQubitLadderE_maps_weight hk w)

/-- The composition E ∘ F is injective on the (k-1)-st weight
subspace for every positive k. To prove injectivity, apply the
composition to the difference of two inputs. The adjoint identity
then gives a zero norm for F of that difference, and the previously
established injectivity of F below the middle weight gives equality
of the original inputs. -/
theorem finiteQubitLadderEF_injective_on_weight
    (k : Nat) (hk : 0 < k) :
    Function.Injective
      ((finiteQubitLadderEWeightMap k hk).comp
        (finiteQubitLadderFWeightMap k hk)) := by
  classical
  intro u v huv
  let w : finiteQubitWeightSubspace (2 * k) (k - 1) := u - v
  have hw :
      ((finiteQubitLadderEWeightMap k hk).comp
        (finiteQubitLadderFWeightMap k hk)) w = 0 := by
    change
      ((finiteQubitLadderEWeightMap k hk).comp
        (finiteQubitLadderFWeightMap k hk)) (u - v) = 0
    rw [map_sub, huv, sub_self]
  have hEF :
      finiteQubitLadderE (2 * k)
        (finiteQubitLadderF (2 * k) w.1) = 0 := by
    have hval := congrArg Subtype.val hw
    simpa [finiteQubitLadderEWeightMap, finiteQubitLadderFWeightMap,
      finiteQubitLadderELinearMap, finiteQubitLadderFLinearMap] using hval
  have hadj :=
    finiteQubitLadderE_adjoint_F (2 * k)
      (finiteQubitLadderF (2 * k) w.1) w.1
  rw [hEF] at hadj
  have hnorm :
      finiteQubitInnerProduct (2 * k)
        (finiteQubitLadderF (2 * k) w.1)
        (finiteQubitLadderF (2 * k) w.1) = 0 := by
    simpa [finiteQubitInnerProduct] using hadj.symm
  have hsum :
      (∑ x : FiniteQubitBitString (2 * k),
        ((finiteQubitLadderF (2 * k) w.1 x).re ^ 2 +
          (finiteQubitLadderF (2 * k) w.1 x).im ^ 2)) = 0 := by
    calc
      (∑ x : FiniteQubitBitString (2 * k),
          ((finiteQubitLadderF (2 * k) w.1 x).re ^ 2 +
            (finiteQubitLadderF (2 * k) w.1 x).im ^ 2)) =
        (finiteQubitInnerProduct (2 * k)
          (finiteQubitLadderF (2 * k) w.1)
          (finiteQubitLadderF (2 * k) w.1)).re :=
            (finiteQubitInnerProduct_self_re (2 * k)
              (finiteQubitLadderF (2 * k) w.1)).symm
      _ = 0 := congrArg Complex.re hnorm
  have hFzero :
      finiteQubitLadderF (2 * k) w.1 = 0 := by
    funext x
    have hle :
        (finiteQubitLadderF (2 * k) w.1 x).re ^ 2 +
          (finiteQubitLadderF (2 * k) w.1 x).im ^ 2 ≤
          ∑ y : FiniteQubitBitString (2 * k),
            ((finiteQubitLadderF (2 * k) w.1 y).re ^ 2 +
              (finiteQubitLadderF (2 * k) w.1 y).im ^ 2) :=
      Finset.single_le_sum
        (fun y hy => add_nonneg
          (sq_nonneg ((finiteQubitLadderF (2 * k) w.1 y).re))
          (sq_nonneg ((finiteQubitLadderF (2 * k) w.1 y).im)))
        (Finset.mem_univ x)
    rw [hsum] at hle
    have hre : (finiteQubitLadderF (2 * k) w.1 x).re = 0 := by
      nlinarith [sq_nonneg
        (finiteQubitLadderF (2 * k) w.1 x).re,
        sq_nonneg (finiteQubitLadderF (2 * k) w.1 x).im]
    have him : (finiteQubitLadderF (2 * k) w.1 x).im = 0 := by
      nlinarith [sq_nonneg
        (finiteQubitLadderF (2 * k) w.1 x).re,
        sq_nonneg (finiteQubitLadderF (2 * k) w.1 x).im]
    exact Complex.ext hre him
  have hwzero :
      w.1 = 0 :=
    finiteQubitLadderF_injective_on_weight (by omega) w hFzero
  have hwsub : u - v = 0 := by
    apply Subtype.ext
    exact hwzero
  exact sub_eq_zero.mp hwsub



/-! ### Surjectivity and kernel dimension of the raising operator -/

/-- Since the weight-(k-1) subspace is finite-dimensional, the
injective endomorphism E ∘ F on that subspace is also surjective. -/
theorem finiteQubitLadderEF_surjective_on_weight
    (k : Nat) (hk : 0 < k) :
    Function.Surjective
      ((finiteQubitLadderEWeightMap k hk).comp
        (finiteQubitLadderFWeightMap k hk)) := by
  let f : finiteQubitWeightSubspace (2 * k) (k - 1) →ₗ[ℂ]
      finiteQubitWeightSubspace (2 * k) (k - 1) :=
    (finiteQubitLadderEWeightMap k hk).comp
      (finiteQubitLadderFWeightMap k hk)
  exact (LinearMap.injective_iff_surjective (f := f)).mp
    (finiteQubitLadderEF_injective_on_weight k hk)

/-- Surjectivity of E follows from surjectivity of E ∘ F. -/
theorem finiteQubitLadderE_surjective_on_weight
    (k : Nat) (hk : 0 < k) :
    Function.Surjective (finiteQubitLadderEWeightMap k hk) := by
  intro y
  obtain ⟨x, hx⟩ :=
    finiteQubitLadderEF_surjective_on_weight k hk y
  exact ⟨finiteQubitLadderFWeightMap k hk x, hx⟩

/-- The kernel of E on the k-th weight layer has dimension
C(2k,k) - C(2k,k-1), by rank-nullity and surjectivity of E. -/
theorem finiteQubitLadderE_kernel_finrank
    (k : Nat) (hk : 0 < k) :
    Module.finrank ℂ
        (LinearMap.ker (finiteQubitLadderEWeightMap k hk)) =
      Nat.choose (2 * k) k - Nat.choose (2 * k) (k - 1) := by
  classical
  let E := finiteQubitLadderEWeightMap k hk
  have hsurj : Function.Surjective E :=
    finiteQubitLadderE_surjective_on_weight k hk
  have hrange :
      Module.finrank ℂ (LinearMap.range E) =
        Module.finrank ℂ
          (finiteQubitWeightSubspace (2 * k) (k - 1)) := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top]
  have hnull := LinearMap.finrank_range_add_finrank_ker E
  rw [hrange, finiteQubitWeightSubspace_finrank,
    finiteQubitWeightSubspace_finrank] at hnull
  have hnull' :
      Nat.choose (2 * k) (k - 1) +
          Module.finrank ℂ (LinearMap.ker E) = Nat.choose (2 * k) k := by
    simpa using hnull
  calc
    Module.finrank ℂ (LinearMap.ker E) =
        Nat.choose (2 * k) (k - 1) +
          Module.finrank ℂ (LinearMap.ker E) - Nat.choose (2 * k) (k - 1) := by omega
    _ = Nat.choose (2 * k) k - Nat.choose (2 * k) (k - 1) := by
      rw [hnull']

/-- Binomial symmetry identifies C(2k,k-1) with C(2k,k+1). -/
theorem finiteQubitChoose_middle_adjacent_symm
    (k : Nat) (hk : 0 < k) :
    Nat.choose (2 * k) (k - 1) =
      Nat.choose (2 * k) (k + 1) := by
  have h := Nat.choose_symm (show k + 1 ≤ 2 * k by omega)
  simpa [show 2 * k - (k + 1) = k - 1 by omega] using h

/-- The E-annihilated vectors in the k-th weight layer have
dimension C(2k,k) - C(2k,k+1), equivalently
C(2k,k) - C(2k,k-1). -/
theorem finiteQubitLadderE_kernel_finrank_choose_symmetric
    (k : Nat) (hk : 0 < k) :
    Module.finrank ℂ
        (LinearMap.ker (finiteQubitLadderEWeightMap k hk)) =
      Nat.choose (2 * k) k - Nat.choose (2 * k) (k + 1) := by
  rw [finiteQubitLadderE_kernel_finrank k hk,
    finiteQubitChoose_middle_adjacent_symm k hk]



/-! ### The middle-weight E-kernel is the infinitesimal invariant space -/

/-- On the middle weight layer of a 2k-qubit system, E-annihilation
forces F-annihilation. The norm identity gives
‖F v‖² - ‖E v‖² = ⟨H v,v⟩; both the E term and the H term vanish
on the stated hypotheses. -/
theorem finiteQubitLadderE_zero_implies_F_zero_on_middle_weight
    (k : Nat) (v : finiteQubitWeightSubspace (2 * k) k)
    (hE : finiteQubitLadderE (2 * k) v.1 = 0) :
    finiteQubitLadderF (2 * k) v.1 = 0 := by
  have hH : finiteQubitLadderH (2 * k) v.1 = 0 := by
    have h := finiteQubitLadderH_weight_subspace v
    have hweight : finiteQubitWeightEigenvalue k k = 0 := by
      simp [finiteQubitWeightEigenvalue]
    simpa [hweight] using h
  have hid := finiteQubitLadder_norm_identity (2 * k) v.1
  rw [hE, hH] at hid
  have hnorm :
      finiteQubitInnerProduct (2 * k)
        (finiteQubitLadderF (2 * k) v.1)
        (finiteQubitLadderF (2 * k) v.1) = 0 := by
    simpa [finiteQubitInnerProduct] using hid
  have hsum :
      (∑ z : FiniteQubitBitString (2 * k),
        ((finiteQubitLadderF (2 * k) v.1 z).re ^ 2 +
          (finiteQubitLadderF (2 * k) v.1 z).im ^ 2)) = 0 := by
    calc
      (∑ z : FiniteQubitBitString (2 * k),
          ((finiteQubitLadderF (2 * k) v.1 z).re ^ 2 +
            (finiteQubitLadderF (2 * k) v.1 z).im ^ 2)) =
        (finiteQubitInnerProduct (2 * k)
          (finiteQubitLadderF (2 * k) v.1)
          (finiteQubitLadderF (2 * k) v.1)).re :=
            (finiteQubitInnerProduct_self_re (2 * k)
              (finiteQubitLadderF (2 * k) v.1)).symm
      _ = 0 := congrArg Complex.re hnorm
  funext x
  have hle :
      (finiteQubitLadderF (2 * k) v.1 x).re ^ 2 +
        (finiteQubitLadderF (2 * k) v.1 x).im ^ 2 ≤
        ∑ y : FiniteQubitBitString (2 * k),
          ((finiteQubitLadderF (2 * k) v.1 y).re ^ 2 +
            (finiteQubitLadderF (2 * k) v.1 y).im ^ 2) :=
    Finset.single_le_sum
      (fun y hy => add_nonneg
        (sq_nonneg ((finiteQubitLadderF (2 * k) v.1 y).re))
        (sq_nonneg ((finiteQubitLadderF (2 * k) v.1 y).im)))
      (Finset.mem_univ x)
  rw [hsum] at hle
  have hre : (finiteQubitLadderF (2 * k) v.1 x).re = 0 := by
    nlinarith [sq_nonneg (finiteQubitLadderF (2 * k) v.1 x).re,
      sq_nonneg (finiteQubitLadderF (2 * k) v.1 x).im]
  have him : (finiteQubitLadderF (2 * k) v.1 x).im = 0 := by
    nlinarith [sq_nonneg (finiteQubitLadderF (2 * k) v.1 x).re,
      sq_nonneg (finiteQubitLadderF (2 * k) v.1 x).im]
  exact Complex.ext hre him

/-- The middle-weight vectors annihilated by all three ladder
operators E, F, and H. This is the infinitesimal-invariant subspace
inside the weight-k layer of the 2k-qubit representation. -/
noncomputable def finiteQubitMiddleWeightInfinitesimalInvariantSubspace
    (k : Nat) :
    Submodule ℂ (finiteQubitWeightSubspace (2 * k) k) where
  carrier := {v |
    finiteQubitLadderE (2 * k) v.1 = 0 ∧
    finiteQubitLadderF (2 * k) v.1 = 0 ∧
    finiteQubitLadderH (2 * k) v.1 = 0}
  zero_mem' := by
    constructor
    · funext x
      simp [finiteQubitLadderE]
    constructor
    · funext x
      simp [finiteQubitLadderF]
    · funext x
      simp [finiteQubitLadderH]
  add_mem' := by
    intro v w hv hw
    constructor
    · have hEadd :
        finiteQubitLadderE (2 * k) (v.1 + w.1) =
          finiteQubitLadderE (2 * k) v.1 +
            finiteQubitLadderE (2 * k) w.1 := by
        change finiteQubitLadderELinearMap (2 * k) (v.1 + w.1) =
          finiteQubitLadderELinearMap (2 * k) v.1 +
            finiteQubitLadderELinearMap (2 * k) w.1
        exact map_add _ _ _
      change finiteQubitLadderE (2 * k) (v.1 + w.1) = 0
      rw [hEadd, hv.1, hw.1, zero_add]
    constructor
    · have hFadd :
        finiteQubitLadderF (2 * k) (v.1 + w.1) =
          finiteQubitLadderF (2 * k) v.1 +
            finiteQubitLadderF (2 * k) w.1 := by
        change finiteQubitLadderFLinearMap (2 * k) (v.1 + w.1) =
          finiteQubitLadderFLinearMap (2 * k) v.1 +
            finiteQubitLadderFLinearMap (2 * k) w.1
        exact map_add _ _ _
      change finiteQubitLadderF (2 * k) (v.1 + w.1) = 0
      rw [hFadd, hv.2.1, hw.2.1, zero_add]
    · have hadd :
        finiteQubitLadderH (2 * k) (v.1 + w.1) =
          finiteQubitLadderH (2 * k) v.1 +
            finiteQubitLadderH (2 * k) w.1 := by
        funext x
        simp only [finiteQubitLadderH, Pi.add_apply, mul_add]
      change finiteQubitLadderH (2 * k) (v.1 + w.1) = 0
      rw [hadd, hv.2.2, hw.2.2, add_zero]
  smul_mem' := by
    intro c v hv
    constructor
    · have hEsmul :
        finiteQubitLadderE (2 * k) (c • v.1) =
          c • finiteQubitLadderE (2 * k) v.1 := by
        change finiteQubitLadderELinearMap (2 * k) (c • v.1) =
          c • finiteQubitLadderELinearMap (2 * k) v.1
        exact map_smul _ _ _
      change finiteQubitLadderE (2 * k) (c • v.1) = 0
      rw [hEsmul, hv.1, smul_zero]
    constructor
    · have hFsmul :
        finiteQubitLadderF (2 * k) (c • v.1) =
          c • finiteQubitLadderF (2 * k) v.1 := by
        change finiteQubitLadderFLinearMap (2 * k) (c • v.1) =
          c • finiteQubitLadderFLinearMap (2 * k) v.1
        exact map_smul _ _ _
      change finiteQubitLadderF (2 * k) (c • v.1) = 0
      rw [hFsmul, hv.2.1, smul_zero]
    · have hsmul :
        finiteQubitLadderH (2 * k) (c • v.1) =
          c • finiteQubitLadderH (2 * k) v.1 := by
        funext x
        simp [finiteQubitLadderH, smul_eq_mul]
        ring
      change finiteQubitLadderH (2 * k) (c • v.1) = 0
      rw [hsmul, hv.2.2, smul_zero]

/-- In the middle weight layer, the E-kernel is exactly the common
kernel of E, F, and H. Thus E-annihilation is equivalent there to
infinitesimal SU(2)-invariance. -/
theorem finiteQubitMiddleWeightEKernel_eq_infinitesimalInvariant
    (k : Nat) (hk : 0 < k) :
    LinearMap.ker (finiteQubitLadderEWeightMap k hk) =
      finiteQubitMiddleWeightInfinitesimalInvariantSubspace k := by
  ext v
  constructor
  · intro hv
    have hE : finiteQubitLadderE (2 * k) v.1 = 0 := by
      simpa [finiteQubitLadderEWeightMap, finiteQubitLadderELinearMap] using
        congrArg Subtype.val hv
    have hF :=
      finiteQubitLadderE_zero_implies_F_zero_on_middle_weight k v hE
    have hH := finiteQubitLadderH_weight_subspace v
    have hH' : finiteQubitLadderH (2 * k) v.1 = 0 := by
      have hweight : finiteQubitWeightEigenvalue k k = 0 := by
        simp [finiteQubitWeightEigenvalue]
      simpa [hweight] using hH
    exact ⟨hE, hF, hH'⟩
  · intro hv
    apply Subtype.ext
    simpa [finiteQubitLadderEWeightMap, finiteQubitLadderELinearMap] using hv.1

/-- The infinitesimal-invariant subspace in the middle weight layer
has dimension C(2k,k) - C(2k,k+1), by its equality with the E-kernel. -/
theorem finiteQubitMiddleWeightInfinitesimalInvariant_finrank
    (k : Nat) (hk : 0 < k) :
    Module.finrank ℂ
        (finiteQubitMiddleWeightInfinitesimalInvariantSubspace k) =
      Nat.choose (2 * k) k - Nat.choose (2 * k) (k + 1) := by
  rw [← finiteQubitMiddleWeightEKernel_eq_infinitesimalInvariant k hk]
  exact finiteQubitLadderE_kernel_finrank_choose_symmetric k hk



/-! ### General perfect pairings and their singlet vectors -/

/-- A labelled perfect pairing of the 2k sites. The equivalence
identifies each site with a pair label and one of its two endpoints.
It therefore encodes an arbitrary fixed-point-free involution,
together with an orientation and enumeration of its pairs. -/
structure FiniteQubitPerfectPairing (k : Nat) where
  indexEquiv : Fin k × Fin 2 ≃ Fin (2 * k)

/-- The partner of a site is the other endpoint with the same pair
label. -/
def finiteQubitPerfectPairingPartner {k : Nat}
    (P : FiniteQubitPerfectPairing k) (i : Fin (2 * k)) :
    Fin (2 * k) :=
  let q := P.indexEquiv.symm i
  P.indexEquiv (q.1, Equiv.swap (0 : Fin 2) 1 q.2)

/-- The partner operation is an involution. -/
theorem finiteQubitPerfectPairingPartner_involutive
    {k : Nat} (P : FiniteQubitPerfectPairing k)
    (i : Fin (2 * k)) :
    finiteQubitPerfectPairingPartner P
      (finiteQubitPerfectPairingPartner P i) = i := by
  simp [finiteQubitPerfectPairingPartner]

/-- No site is paired with itself. -/
theorem finiteQubitPerfectPairingPartner_fixedPointFree
    {k : Nat} (P : FiniteQubitPerfectPairing k)
    (i : Fin (2 * k)) :
    finiteQubitPerfectPairingPartner P i ≠ i := by
  intro h
  let q : Fin k × Fin 2 := P.indexEquiv.symm i
  have hpair :
      P.indexEquiv (q.1, Equiv.swap (0 : Fin 2) 1 q.2) =
        P.indexEquiv q := by
    simpa [finiteQubitPerfectPairingPartner, q] using h
  have h' :
      (q.1, Equiv.swap (0 : Fin 2) 1 q.2) = q :=
    P.indexEquiv.injective hpair
  have hb := congrArg Prod.snd h'
  rcases q with ⟨j, b⟩
  simp only [Prod.snd] at hb
  fin_cases b <;> norm_num [Equiv.swap_apply_def] at hb

/-- The crossing pattern i < j < p(i) < p(j) does not occur.
This is the noncrossing condition for a perfect pairing on the
linearly ordered sites. -/
def finiteQubitPerfectPairingNoncrossing {k : Nat}
    (P : FiniteQubitPerfectPairing k) : Prop :=
  ¬ ∃ i j : Fin (2 * k),
    i < j ∧ j < finiteQubitPerfectPairingPartner P i ∧
      finiteQubitPerfectPairingPartner P i <
        finiteQubitPerfectPairingPartner P j

/-- The unnormalized singlet vector associated with an oriented
perfect pairing. A pair contributes zero when its bits agree, +1
when its first endpoint is 0 and its second endpoint is 1, and -1
when the first endpoint is 1 and the second endpoint is 0. The
component is the product of these pair contributions. -/
def finiteQubitPerfectPairingSinglet {k : Nat}
    (P : FiniteQubitPerfectPairing k) :
    FiniteQubitBitString (2 * k) → ℂ :=
  fun x => ∏ j : Fin k,
    if x (P.indexEquiv (j, 0)) = x (P.indexEquiv (j, 1)) then 0
    else if x (P.indexEquiv (j, 0)) = 0 then 1 else -1

/-- The standard adjacent pairing, represented by the existing
pairing-index equivalence (j,b) ↦ 2j+b. -/
def finiteQubitStandardPerfectPairing (k : Nat) :
    FiniteQubitPerfectPairing k where
  indexEquiv := finiteQubitPairingIndexEquiv k

/-- For the standard adjacent pairing, the general paired-singlet
definition is exactly the existing standard-pairing singlet. -/
theorem finiteQubitPerfectPairingSinglet_standard
    (k : Nat) (x : FiniteQubitBitString (2 * k)) :
    finiteQubitPerfectPairingSinglet
        (finiteQubitStandardPerfectPairing k) x =
      finiteQubitStandardPairingSinglet k x := by
  simp [finiteQubitPerfectPairingSinglet,
    finiteQubitStandardPerfectPairing,
    finiteQubitStandardPairingSinglet,
    finiteQubitPairingIndexEquiv_apply, Nat.add_comm]


/-! ### E/H/F invariance for arbitrary perfect-pairing singlets -/

/-- The site permutation which identifies the standard adjacent-pair
coordinates with the sites of an arbitrary labelled pairing. -/
def finiteQubitPerfectPairingSiteEquiv {k : Nat}
    (P : FiniteQubitPerfectPairing k) :
    Fin (2 * k) ≃ Fin (2 * k) :=
  (finiteQubitPairingIndexEquiv k).symm.trans P.indexEquiv

/-- Reindex a bit-string by a permutation of its sites. -/
def finiteQubitSiteRelabel {n : Nat} (e : Fin n ≃ Fin n)
    (x : FiniteQubitBitString n) : FiniteQubitBitString n :=
  fun i => x (e i)

/-- Reindex a vector by the corresponding permutation of bit-string
coordinates. -/
def finiteQubitVectorRelabel {n : Nat} (e : Fin n ≃ Fin n)
    (v : FiniteQubitBitString n → ℂ) :
    FiniteQubitBitString n → ℂ :=
  fun x => v (finiteQubitSiteRelabel e x)

/-- Site relabelling preserves the number of zero coordinates. -/
theorem finiteQubitZeroCount_siteRelabel
    {n : Nat} (e : Fin n ≃ Fin n)
    (x : FiniteQubitBitString n) :
    finiteQubitZeroCount n (finiteQubitSiteRelabel e x) =
      finiteQubitZeroCount n x := by
  classical
  let equiv :
      {i : Fin n // x (e i) = 0} ≃ {i : Fin n // x i = 0} :=
    { toFun := fun i => ⟨e i.1, i.2⟩
      invFun := fun i => ⟨e.symm i.1, by simpa using i.2⟩
      left_inv := by
        intro i
        apply Subtype.ext
        exact e.symm_apply_apply i.1
      right_inv := by
        intro i
        apply Subtype.ext
        exact e.apply_symm_apply i.1 }
  have hcard := Fintype.card_congr equiv
  simpa [finiteQubitZeroCount, finiteQubitSiteRelabel,
    Fintype.card_subtype] using hcard

/-- Site relabelling preserves the number of one coordinates. -/
theorem finiteQubitOneCount_siteRelabel
    {n : Nat} (e : Fin n ≃ Fin n)
    (x : FiniteQubitBitString n) :
    finiteQubitOneCount n (finiteQubitSiteRelabel e x) =
      finiteQubitOneCount n x := by
  classical
  let equiv :
      {i : Fin n // x (e i) = 1} ≃ {i : Fin n // x i = 1} :=
    { toFun := fun i => ⟨e i.1, i.2⟩
      invFun := fun i => ⟨e.symm i.1, by simpa using i.2⟩
      left_inv := by
        intro i
        apply Subtype.ext
        exact e.symm_apply_apply i.1
      right_inv := by
        intro i
        apply Subtype.ext
        exact e.apply_symm_apply i.1 }
  have hcard := Fintype.card_congr equiv
  simpa [finiteQubitOneCount, finiteQubitSiteRelabel,
    Fintype.card_subtype] using hcard

/-- Updating a site and then relabelling is the same as relabelling
first and updating the corresponding site. -/
theorem finiteQubitSiteRelabel_update
    {n : Nat} (e : Fin n ≃ Fin n)
    (x : FiniteQubitBitString n) (i : Fin n) (a : Fin 2) :
    finiteQubitSiteRelabel e (Function.update x (e i) a) =
      Function.update (finiteQubitSiteRelabel e x) i a := by
  funext j
  by_cases h : j = i
  · subst j
    simp [finiteQubitSiteRelabel]
  · have hne : e j ≠ e i := by
      intro heq
      exact h (e.injective heq)
    simp [finiteQubitSiteRelabel, Function.update, h, hne]

/-- E commutes with every permutation of the sites. -/
theorem finiteQubitLadderE_siteRelabel
    {n : Nat} (e : Fin n ≃ Fin n)
    (v : FiniteQubitBitString n → ℂ) :
    finiteQubitLadderE n (finiteQubitVectorRelabel e v) =
      finiteQubitVectorRelabel e (finiteQubitLadderE n v) := by
  classical
  funext x
  change
    (∑ i : Fin n,
      if x i = 0 then
        v (finiteQubitSiteRelabel e (Function.update x i 1)) else 0) =
    ∑ j : Fin n,
      if x (e j) = 0 then
        v (Function.update (finiteQubitSiteRelabel e x) j 1) else 0
  calc
    (∑ i : Fin n,
      if x i = 0 then
        v (finiteQubitSiteRelabel e (Function.update x i 1)) else 0) =
      ∑ j : Fin n,
        if x (e j) = 0 then
          v (finiteQubitSiteRelabel e (Function.update x (e j) 1)) else 0 := by
            symm
            refine Fintype.sum_equiv e _ _ ?_
            intro i
            simp [finiteQubitSiteRelabel_update]
    _ = ∑ j : Fin n,
        if x (e j) = 0 then
          v (Function.update (finiteQubitSiteRelabel e x) j 1) else 0 := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [finiteQubitSiteRelabel_update]

/-- H commutes with every permutation of the sites. -/
theorem finiteQubitLadderH_siteRelabel
    {n : Nat} (e : Fin n ≃ Fin n)
    (v : FiniteQubitBitString n → ℂ) :
    finiteQubitLadderH n (finiteQubitVectorRelabel e v) =
      finiteQubitVectorRelabel e (finiteQubitLadderH n v) := by
  funext x
  simp only [finiteQubitLadderH, finiteQubitVectorRelabel,
    finiteQubitSiteRelabel, finiteQubitZeroCount_siteRelabel,
    finiteQubitOneCount_siteRelabel]

/-- F commutes with every permutation of the sites. The proof
reindexes the finite sum over the flipped-one site and uses the
equivariance of a single-site update. -/
theorem finiteQubitLadderF_siteRelabel
    {n : Nat} (e : Fin n ≃ Fin n)
    (v : FiniteQubitBitString n → ℂ) :
    finiteQubitLadderF n (finiteQubitVectorRelabel e v) =
      finiteQubitVectorRelabel e (finiteQubitLadderF n v) := by
  classical
  funext x
  change
    (∑ i : Fin n,
      if x i = 1 then
        v (finiteQubitSiteRelabel e (Function.update x i 0)) else 0) =
    ∑ j : Fin n,
      if x (e j) = 1 then
        v (Function.update (finiteQubitSiteRelabel e x) j 0) else 0
  calc
    (∑ i : Fin n,
      if x i = 1 then
        v (finiteQubitSiteRelabel e (Function.update x i 0)) else 0) =
      ∑ j : Fin n,
        if x (e j) = 1 then
          v (finiteQubitSiteRelabel e (Function.update x (e j) 0)) else 0 := by
            symm
            refine Fintype.sum_equiv e _ _ ?_
            intro i
            simp [finiteQubitSiteRelabel_update]
    _ = ∑ j : Fin n,
        if x (e j) = 1 then
          v (Function.update (finiteQubitSiteRelabel e x) j 0) else 0 := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [finiteQubitSiteRelabel_update]

/-- The three finite qubit ladder operators E, F, and H are
equivariant under every permutation of the sites. In particular,
site relabelling preserves their simultaneous kernel, the finite
infinitesimal-invariant sector. -/
theorem finiteQubitLadderOperators_siteRelabel_equivariant
    {n : Nat} (e : Fin n ≃ Fin n)
    (v : FiniteQubitBitString n → ℂ) :
    finiteQubitLadderE n (finiteQubitVectorRelabel e v) =
        finiteQubitVectorRelabel e (finiteQubitLadderE n v) ∧
      finiteQubitLadderF n (finiteQubitVectorRelabel e v) =
        finiteQubitVectorRelabel e (finiteQubitLadderF n v) ∧
      finiteQubitLadderH n (finiteQubitVectorRelabel e v) =
        finiteQubitVectorRelabel e (finiteQubitLadderH n v) := by
  exact ⟨finiteQubitLadderE_siteRelabel e v,
    finiteQubitLadderF_siteRelabel e v,
    finiteQubitLadderH_siteRelabel e v⟩

/-- The standard adjacent-pair coordinates are sent to the chosen
pair's two oriented endpoints by the site permutation. -/
@[simp]
theorem finiteQubitPerfectPairingSiteEquiv_apply
    {k : Nat} (P : FiniteQubitPerfectPairing k)
    (j : Fin k) (b : Fin 2) :
    finiteQubitPerfectPairingSiteEquiv P
        (finiteQubitPairingIndexEquiv k (j, b)) =
      P.indexEquiv (j, b) := by
  change P.indexEquiv
      ((finiteQubitPairingIndexEquiv k).symm
        (finiteQubitPairingIndexEquiv k (j, b))) =
      P.indexEquiv (j, b)
  rw [(finiteQubitPairingIndexEquiv k).symm_apply_apply]

/-- An arbitrary paired singlet is the site-relabelled standard
adjacent-pairing singlet. -/
theorem finiteQubitPerfectPairingSinglet_eq_relabelled_standard
    {k : Nat} (P : FiniteQubitPerfectPairing k)
    (x : FiniteQubitBitString (2 * k)) :
    finiteQubitPerfectPairingSinglet P x =
      finiteQubitVectorRelabel
        (finiteQubitPerfectPairingSiteEquiv P)
        (finiteQubitStandardPairingSinglet k) x := by
  classical
  simp only [finiteQubitPerfectPairingSinglet,
    finiteQubitVectorRelabel, finiteQubitSiteRelabel,
    finiteQubitStandardPairingSinglet,
    finiteQubitPerfectPairingSiteEquiv,
    Equiv.trans_apply]
  apply Finset.prod_congr rfl
  intro j hj
  have h0 : finiteQubitPairingIndexEquiv k (j, (0 : Fin 2)) =
      ⟨2 * j.val, by omega⟩ := by
    apply Fin.ext
    simp [finiteQubitPairingIndexEquiv_apply]
  have h1 : finiteQubitPairingIndexEquiv k (j, (1 : Fin 2)) =
      ⟨2 * j.val + 1, by omega⟩ := by
    apply Fin.ext
    simp [finiteQubitPairingIndexEquiv_apply]
    omega
  have h0inv :
      (finiteQubitPairingIndexEquiv k).symm
          (⟨2 * j.val, by omega⟩ : Fin (2 * k)) = (j, (0 : Fin 2)) := by
    rw [← h0]
    exact (finiteQubitPairingIndexEquiv k).symm_apply_apply (j, (0 : Fin 2))
  have h1inv :
      (finiteQubitPairingIndexEquiv k).symm
          (⟨2 * j.val + 1, by omega⟩ : Fin (2 * k)) = (j, (1 : Fin 2)) := by
    rw [← h1]
    exact (finiteQubitPairingIndexEquiv k).symm_apply_apply (j, (1 : Fin 2))
  simp [h0inv, h1inv, finiteQubitPerfectPairingSiteEquiv_apply,
    finiteQubitPairingIndexEquiv_apply]

/-- For any oriented perfect pairing, every computational-basis
component of its unnormalized singlet has squared magnitude zero or one.
This extends the standard adjacent-pairing component statement through
the explicit finite site-relabeling equivalence. -/
theorem finiteQubitPerfectPairingSinglet_component_normSq_zero_or_one
    {k : Nat} (P : FiniteQubitPerfectPairing k)
    (x : FiniteQubitBitString (2 * k)) :
    Complex.normSq (finiteQubitPerfectPairingSinglet P x) = 0 ∨
      Complex.normSq (finiteQubitPerfectPairingSinglet P x) = 1 := by
  rw [finiteQubitPerfectPairingSinglet_eq_relabelled_standard]
  simpa [finiteQubitVectorRelabel] using
    finiteQubitStandardPairingSinglet_component_normSq_zero_or_one k
      (finiteQubitSiteRelabel (finiteQubitPerfectPairingSiteEquiv P) x)


/-- Exact support criterion for an arbitrary oriented perfect-pairing
singlet: a computational-basis coefficient is nonzero exactly when
the two bits at the paired endpoints differ, for every pair. -/
theorem finiteQubitPerfectPairingSinglet_ne_zero_iff
    {k : Nat} (P : FiniteQubitPerfectPairing k)
    (x : FiniteQubitBitString (2 * k)) :
    finiteQubitPerfectPairingSinglet P x ≠ 0 ↔
      ∀ j : Fin k,
        x (P.indexEquiv (j, 0)) ≠ x (P.indexEquiv (j, 1)) := by
  rw [finiteQubitPerfectPairingSinglet_eq_relabelled_standard]
  let e := finiteQubitPerfectPairingSiteEquiv P
  have h0 (j : Fin k) :
      finiteQubitPairingIndexEquiv k (j, (0 : Fin 2)) =
        ⟨2 * j.val, by omega⟩ := by
    apply Fin.ext
    simp [finiteQubitPairingIndexEquiv_apply]
  have h1 (j : Fin k) :
      finiteQubitPairingIndexEquiv k (j, (1 : Fin 2)) =
        ⟨2 * j.val + 1, by omega⟩ := by
    apply Fin.ext
    simp [finiteQubitPairingIndexEquiv_apply]
    omega
  have he0 (j : Fin k) :
      e ⟨2 * j.val, by omega⟩ = P.indexEquiv (j, (0 : Fin 2)) := by
    rw [← h0 j, finiteQubitPerfectPairingSiteEquiv_apply]
  have he1 (j : Fin k) :
      e ⟨2 * j.val + 1, by omega⟩ = P.indexEquiv (j, (1 : Fin 2)) := by
    rw [← h1 j, finiteQubitPerfectPairingSiteEquiv_apply]
  have hstandard :=
    finiteQubitStandardPairingSinglet_ne_zero_iff k
      (finiteQubitSiteRelabel e x)
  constructor
  · intro hx j
    have hj := (hstandard.mp hx) j
    change x (e ⟨2 * j.val, by omega⟩) ≠
      x (e ⟨2 * j.val + 1, by omega⟩) at hj
    rw [he0 j, he1 j] at hj
    exact hj
  · intro hx
    apply hstandard.mpr
    intro j
    show x (e ⟨2 * j.val, by omega⟩) ≠
      x (e ⟨2 * j.val + 1, by omega⟩)
    exact he0 j ▸ he1 j ▸ hx j


/-- Every nonzero component of an arbitrary paired singlet has
exactly k zero bits and k one bits. -/
theorem finiteQubitPerfectPairingSinglet_bit_counts
    {k : Nat} (P : FiniteQubitPerfectPairing k)
    (x : FiniteQubitBitString (2 * k))
    (hx : finiteQubitPerfectPairingSinglet P x ≠ 0) :
    finiteQubitZeroCount (2 * k) x = k ∧
      finiteQubitOneCount (2 * k) x = k := by
  have hstandard :
      finiteQubitStandardPairingSinglet k
        (finiteQubitSiteRelabel
          (finiteQubitPerfectPairingSiteEquiv P) x) ≠ 0 := by
    simpa [finiteQubitPerfectPairingSinglet_eq_relabelled_standard] using hx
  obtain ⟨hz, ho⟩ :=
    finiteQubitStandardPairingSinglet_bit_counts k
      (finiteQubitSiteRelabel
        (finiteQubitPerfectPairingSiteEquiv P) x) hstandard
  constructor
  · simpa [finiteQubitZeroCount_siteRelabel] using hz
  · simpa [finiteQubitOneCount_siteRelabel] using ho

/-- The general perfect-pairing singlet is supported on the middle
weight layer, since every nonzero component has one 1 in each pair. -/
theorem finiteQubitPerfectPairingSinglet_mem_middleWeight
    {k : Nat} (P : FiniteQubitPerfectPairing k) :
    finiteQubitPerfectPairingSinglet P ∈
      finiteQubitWeightSubspace (2 * k) k := by
  intro x hx
  by_contra hnonzero
  have hcounts :=
    finiteQubitPerfectPairingSinglet_bit_counts P x hnonzero
  exact hx hcounts.2

/-- E annihilates the singlet associated with every labelled,
oriented perfect pairing. The proof transports the established
pairwise cancellation for the standard pairing through the site
permutation induced by the arbitrary pairing. -/
theorem finiteQubitLadderE_perfectPairingSinglet
    {k : Nat} (P : FiniteQubitPerfectPairing k) :
    finiteQubitLadderE (2 * k)
      (finiteQubitPerfectPairingSinglet P) = 0 := by
  rw [show finiteQubitPerfectPairingSinglet P =
      finiteQubitVectorRelabel
        (finiteQubitPerfectPairingSiteEquiv P)
        (finiteQubitStandardPairingSinglet k) from by
          funext x
          exact finiteQubitPerfectPairingSinglet_eq_relabelled_standard P x]
  rw [finiteQubitLadderE_siteRelabel]
  rw [finiteQubitLadderE_standardPairingSinglet]
  funext x
  simp [finiteQubitVectorRelabel]

/-- H annihilates every arbitrary perfect-pairing singlet, since
its support lies entirely in the middle weight layer. -/
theorem finiteQubitLadderH_perfectPairingSinglet
    {k : Nat} (P : FiniteQubitPerfectPairing k) :
    finiteQubitLadderH (2 * k)
      (finiteQubitPerfectPairingSinglet P) = 0 := by
  funext x
  by_cases hx : finiteQubitPerfectPairingSinglet P x = 0
  · simp [finiteQubitLadderH, hx]
  · obtain ⟨hz, ho⟩ :=
      finiteQubitPerfectPairingSinglet_bit_counts P x hx
    simp [finiteQubitLadderH, hz, ho]

/-- F annihilates every arbitrary perfect-pairing singlet. This
follows from E-annihilation on the middle weight layer, using the
already established implication E v = 0 → F v = 0 there. -/
theorem finiteQubitLadderF_perfectPairingSinglet
    {k : Nat} (P : FiniteQubitPerfectPairing k) :
    finiteQubitLadderF (2 * k)
      (finiteQubitPerfectPairingSinglet P) = 0 := by
  exact finiteQubitLadderE_zero_implies_F_zero_on_middle_weight k
    ⟨finiteQubitPerfectPairingSinglet P,
      finiteQubitPerfectPairingSinglet_mem_middleWeight P⟩
    (finiteQubitLadderE_perfectPairingSinglet P)


/-! ### Dyck words associated with noncrossing perfect pairings -/

/-- The bit at a site is 0 exactly when the site is the left endpoint
of its pair, and 1 exactly when it is the right endpoint. -/
def finiteQubitPerfectPairingDyckWord {k : Nat}
    (P : FiniteQubitPerfectPairing k) :
    FiniteQubitBitString (2 * k) :=
  fun i =>
    if i < finiteQubitPerfectPairingPartner P i then 0 else 1

/-- A site is a left endpoint exactly when its Dyck-word bit is 0. -/
theorem finiteQubitPerfectPairingDyckWord_zero_iff_left
    {k : Nat} (P : FiniteQubitPerfectPairing k)
    (i : Fin (2 * k)) :
    finiteQubitPerfectPairingDyckWord P i = 0 ↔
      i < finiteQubitPerfectPairingPartner P i := by
  simp [finiteQubitPerfectPairingDyckWord]

/-- A site is a right endpoint exactly when its Dyck-word bit is 1. -/
theorem finiteQubitPerfectPairingDyckWord_one_iff_right
    {k : Nat} (P : FiniteQubitPerfectPairing k)
    (i : Fin (2 * k)) :
    finiteQubitPerfectPairingDyckWord P i = 1 ↔
      finiteQubitPerfectPairingPartner P i < i := by
  constructor
  · intro h
    by_cases hleft : i < finiteQubitPerfectPairingPartner P i
    · simp [finiteQubitPerfectPairingDyckWord, hleft] at h
    · have hne := finiteQubitPerfectPairingPartner_fixedPointFree P i
      exact lt_of_le_of_ne (le_of_not_gt hleft) hne
  · intro h
    simp [finiteQubitPerfectPairingDyckWord, not_lt_of_gt h]

/-- The partner of a left endpoint is its right endpoint, so the two
bits of every paired pair are different. -/
theorem finiteQubitPerfectPairingDyckWord_partner_flip
    {k : Nat} (P : FiniteQubitPerfectPairing k)
    (i : Fin (2 * k)) :
    finiteQubitPerfectPairingDyckWord P
        (finiteQubitPerfectPairingPartner P i) =
      if finiteQubitPerfectPairingDyckWord P i = 0 then 1 else 0 := by
  by_cases h : i < finiteQubitPerfectPairingPartner P i
  · have hright :
        ¬ finiteQubitPerfectPairingPartner P i <
          finiteQubitPerfectPairingPartner P
            (finiteQubitPerfectPairingPartner P i) := by
      rw [finiteQubitPerfectPairingPartner_involutive]
      exact not_lt_of_gt h
    simp [finiteQubitPerfectPairingDyckWord, h, hright]
  · have hleft :
        finiteQubitPerfectPairingPartner P i < i := by
      have hle : finiteQubitPerfectPairingPartner P i ≤ i :=
        le_of_not_gt h
      exact lt_of_le_of_ne hle
        (finiteQubitPerfectPairingPartner_fixedPointFree P i)
    have hrev :
        finiteQubitPerfectPairingPartner P
            (finiteQubitPerfectPairingPartner P i) = i :=
      finiteQubitPerfectPairingPartner_involutive P i
    simp [finiteQubitPerfectPairingDyckWord, h, hleft, hrev]

/-- The left-endpoint set is exactly the zero-position set of the
associated word. Thus different left-endpoint sets give different
words, including when the pairings are restricted to be noncrossing. -/
theorem finiteQubitPerfectPairingDyckWord_eq_of_leftEndpoints_eq
    {k : Nat} (P Q : FiniteQubitPerfectPairing k)
    (hleft : ∀ i : Fin (2 * k),
      i < finiteQubitPerfectPairingPartner P i ↔
        i < finiteQubitPerfectPairingPartner Q i) :
    finiteQubitPerfectPairingDyckWord P =
      finiteQubitPerfectPairingDyckWord Q := by
  funext i
  by_cases h : i < finiteQubitPerfectPairingPartner P i
  · have hq : i < finiteQubitPerfectPairingPartner Q i := (hleft i).mp h
    simp [finiteQubitPerfectPairingDyckWord, h, hq]
  · have hq : ¬ i < finiteQubitPerfectPairingPartner Q i :=
      fun hq => h ((hleft i).mpr hq)
    simp [finiteQubitPerfectPairingDyckWord, h, hq]

/-- If two pairings have different left-endpoint sets, their words
are different. -/
theorem finiteQubitPerfectPairingDyckWord_ne_of_leftEndpoints_ne
    {k : Nat} (P Q : FiniteQubitPerfectPairing k)
    (hleft : ¬ ∀ i : Fin (2 * k),
      i < finiteQubitPerfectPairingPartner P i ↔
        i < finiteQubitPerfectPairingPartner Q i) :
    finiteQubitPerfectPairingDyckWord P ≠
      finiteQubitPerfectPairingDyckWord Q := by
  intro hwords
  apply hleft
  intro i
  have h := congrFun hwords i
  simpa [finiteQubitPerfectPairingDyckWord_zero_iff_left] using
    (show (finiteQubitPerfectPairingDyckWord P i = 0) ↔
      (finiteQubitPerfectPairingDyckWord Q i = 0) by rw [h])

/-- Every paired endpoint receives opposite bits in the Dyck word. -/
theorem finiteQubitPerfectPairingDyckWord_pair_bits_ne
    {k : Nat} (P : FiniteQubitPerfectPairing k)
    (j : Fin k) :
    finiteQubitPerfectPairingDyckWord P
        (P.indexEquiv (j, 0)) ≠
      finiteQubitPerfectPairingDyckWord P
        (P.indexEquiv (j, 1)) := by
  have hp0 :
      finiteQubitPerfectPairingPartner P (P.indexEquiv (j, 0)) =
        P.indexEquiv (j, 1) := by
    simp [finiteQubitPerfectPairingPartner]
  have hp1 :
      finiteQubitPerfectPairingPartner P (P.indexEquiv (j, 1)) =
        P.indexEquiv (j, 0) := by
    simp [finiteQubitPerfectPairingPartner]
  have hne := finiteQubitPerfectPairingPartner_fixedPointFree
    P (P.indexEquiv (j, 0))
  rw [hp0] at hne
  by_cases h : P.indexEquiv (j, 0) < P.indexEquiv (j, 1)
  · have hnot : ¬ P.indexEquiv (j, 1) < P.indexEquiv (j, 0) :=
      not_lt_of_ge (le_of_lt h)
    simp [finiteQubitPerfectPairingDyckWord, hp0, hp1, h, hnot]
  · have hrev : P.indexEquiv (j, 1) < P.indexEquiv (j, 0) :=
      lt_of_le_of_ne (le_of_not_gt h) hne
    simp [finiteQubitPerfectPairingDyckWord, hp0, hp1, h, hrev]

/-- The associated word is nonzero in the general singlet: every
local pair factor is either +1 or -1. -/
theorem finiteQubitPerfectPairingSinglet_DyckWord_ne_zero
    {k : Nat} (P : FiniteQubitPerfectPairing k) :
    finiteQubitPerfectPairingSinglet P
      (finiteQubitPerfectPairingDyckWord P) ≠ 0 := by
  unfold finiteQubitPerfectPairingSinglet
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  have hbits :=
    finiteQubitPerfectPairingDyckWord_pair_bits_ne P j
  simp only [ne_eq] at hbits
  by_cases h :
      finiteQubitPerfectPairingDyckWord P
        (P.indexEquiv (j, 0)) = 0
  · have hsecond : finiteQubitPerfectPairingDyckWord P
        (P.indexEquiv (j, 1)) = 1 := by
      rcases finiteQubitFinTwo_eq_zero_or_one
          (finiteQubitPerfectPairingDyckWord P (P.indexEquiv (j, 1))) with hzero | hone
      · exact False.elim (hbits (h.trans hzero.symm))
      · exact hone
    simp [h, hsecond]
  · have hone :
        finiteQubitPerfectPairingDyckWord P
          (P.indexEquiv (j, 0)) = 1 := by
      exact (finiteQubitFinTwo_eq_zero_or_one
        (finiteQubitPerfectPairingDyckWord P (P.indexEquiv (j, 0)))).resolve_left h
    have hsecond_ne_one :
        finiteQubitPerfectPairingDyckWord P (P.indexEquiv (j, 1)) ≠ 1 := by
      intro hsecond
      exact hbits (hone.trans hsecond.symm)
    have hzero :
        finiteQubitPerfectPairingDyckWord P
          (P.indexEquiv (j, 1)) = 0 :=
      (finiteQubitFinTwo_eq_zero_or_one
        (finiteQubitPerfectPairingDyckWord P (P.indexEquiv (j, 1)))).resolve_right
          hsecond_ne_one
    simp [hone, hzero]

/-- The prefix counts used in the Dyck condition. -/
def finiteQubitDyckPrefixZeroCount {k : Nat}
    (w : FiniteQubitBitString (2 * k)) (t : Fin (2 * k + 1)) : Nat :=
  (Finset.univ.filter
    (fun i : Fin (2 * k) => i.val < t.val ∧ w i = 0)).card

def finiteQubitDyckPrefixOneCount {k : Nat}
    (w : FiniteQubitBitString (2 * k)) (t : Fin (2 * k + 1)) : Nat :=
  (Finset.univ.filter
    (fun i : Fin (2 * k) => i.val < t.val ∧ w i = 1)).card

/-- A Dyck word has equal total numbers of zeros and ones and every
prefix has at least as many zeros as ones. -/
def finiteQubitDyckWord {k : Nat}
    (w : FiniteQubitBitString (2 * k)) : Prop :=
  finiteQubitZeroCount (2 * k) w =
      finiteQubitOneCount (2 * k) w ∧
    ∀ t : Fin (2 * k + 1),
      finiteQubitDyckPrefixOneCount w t ≤
        finiteQubitDyckPrefixZeroCount w t

/-- The partner involution pairs every zero position of the word
with a unique one position, so the total counts are equal. -/
theorem finiteQubitPerfectPairingDyckWord_total_balance
    {k : Nat} (P : FiniteQubitPerfectPairing k) :
    finiteQubitZeroCount (2 * k)
        (finiteQubitPerfectPairingDyckWord P) =
      finiteQubitOneCount (2 * k)
        (finiteQubitPerfectPairingDyckWord P) := by
  classical
  let w := finiteQubitPerfectPairingDyckWord P
  let e :
      {i : Fin (2 * k) // w i = 0} ≃ {i : Fin (2 * k) // w i = 1} :=
    { toFun := fun i =>
        ⟨finiteQubitPerfectPairingPartner P i.1, by
          have h := finiteQubitPerfectPairingDyckWord_partner_flip P i.1
          simpa [w, i.2] using h⟩
      invFun := fun i =>
        ⟨finiteQubitPerfectPairingPartner P i.1, by
          have h := finiteQubitPerfectPairingDyckWord_partner_flip P i.1
          have hone : w i.1 = 1 := i.2
          simpa [w, hone] using h⟩
      left_inv := by
        intro i
        apply Subtype.ext
        exact finiteQubitPerfectPairingPartner_involutive P i.1
      right_inv := by
        intro i
        apply Subtype.ext
        exact finiteQubitPerfectPairingPartner_involutive P i.1 }
  have hcard := Fintype.card_congr e
  simpa [w, finiteQubitZeroCount, finiteQubitOneCount,
    Fintype.card_subtype] using hcard

/-- For every prefix, right endpoints in the prefix inject into left
endpoints in the same prefix by sending a site to its partner. -/
theorem finiteQubitPerfectPairingDyckWord_prefix_balance
    {k : Nat} (P : FiniteQubitPerfectPairing k)
    (t : Fin (2 * k + 1)) :
    finiteQubitDyckPrefixOneCount
        (finiteQubitPerfectPairingDyckWord P) t ≤
      finiteQubitDyckPrefixZeroCount
        (finiteQubitPerfectPairingDyckWord P) t := by
  classical
  let w := finiteQubitPerfectPairingDyckWord P
  let A : Type := {i : Fin (2 * k) // i.val < t.val ∧ w i = 1}
  let B : Type := {i : Fin (2 * k) // i.val < t.val ∧ w i = 0}
  let f : A → B := fun i : A =>
    ⟨finiteQubitPerfectPairingPartner P i.1, by
      have hright :=
        (finiteQubitPerfectPairingDyckWord_one_iff_right P i.1).mp i.2.2
      have hlt : (finiteQubitPerfectPairingPartner P i.1).val <
          i.1.val := Fin.lt_iff_val_lt_val.mp hright
      have hprefix := Nat.lt_trans hlt i.2.1
      have hflip :=
        finiteQubitPerfectPairingDyckWord_partner_flip P i.1
      have hzero : w (finiteQubitPerfectPairingPartner P i.1) = 0 := by
        have hone : w i.1 = 1 := i.2.2
        simpa [w, hone] using hflip
      exact ⟨hprefix, hzero⟩⟩
  have hinj : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    have hval := congrArg Subtype.val h
    have := congrArg (finiteQubitPerfectPairingPartner P) hval
    simpa [f, finiteQubitPerfectPairingPartner_involutive] using this
  have hcard := Fintype.card_le_of_injective f hinj
  simpa [A, B, w, finiteQubitDyckPrefixOneCount,
    finiteQubitDyckPrefixZeroCount, Fintype.card_subtype] using hcard

/-- The left-endpoint word of every noncrossing perfect pairing is a
Dyck word. (The prefix argument in fact holds for every pairing.) -/
theorem finiteQubitPerfectPairingNoncrossing_DyckWord
    {k : Nat} (P : FiniteQubitPerfectPairing k)
    (_hnc : finiteQubitPerfectPairingNoncrossing P) :
    finiteQubitDyckWord (finiteQubitPerfectPairingDyckWord P) := by
  exact ⟨finiteQubitPerfectPairingDyckWord_total_balance P,
    finiteQubitPerfectPairingDyckWord_prefix_balance P⟩



/-- Every nonempty finite set of natural-number profiles on a finite
index type has a componentwise-maximal member. The proof maximizes the
sum of the coordinates; a strict componentwise increase would strictly
increase that sum. -/
theorem finiteQubitProfile_exists_componentwise_maximal_finset
    {n : Nat} (S : Finset (Fin n → Nat)) (hS : S.Nonempty) :
    ∃ m ∈ S, ∀ x ∈ S,
      (∀ i : Fin n, m i ≤ x i) →
        ∀ i : Fin n, x i ≤ m i := by
  let score : (Fin n → Nat) → Nat := fun p => ∑ i : Fin n, p i
  let scores := S.image score
  have hscores : scores.Nonempty := by
    rcases hS with ⟨p, hp⟩
    exact ⟨score p, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
  let M := scores.max' hscores
  have hMmem : M ∈ scores := Finset.max'_mem scores hscores
  obtain ⟨m, hmS, hmScore⟩ := Finset.mem_image.mp hMmem
  refine ⟨m, hmS, ?_⟩
  intro x hx hmx i
  by_contra hnot
  have hlt : m i < x i := Nat.lt_of_not_ge hnot
  have hsum : score m < score x := by
    dsimp [score]
    exact Finset.sum_lt_sum
      (fun j hj => hmx j)
      ⟨i, Finset.mem_univ _, hlt⟩
  have hxScore : score x ∈ scores :=
    Finset.mem_image.mpr ⟨x, hx, rfl⟩
  have hscoreLe : score x ≤ M :=
    Finset.le_max' scores (score x) hxScore
  rw [hmScore] at hsum
  exact (Nat.not_lt_of_ge hscoreLe) hsum

/-! ### Dyck-prefix dominance and the triangular support condition -/

/-- The prefix profile records the number of left endpoints in every
initial segment of the associated Dyck word. -/
def finiteQubitPerfectPairingDyckPrefixProfile {k : Nat}
    (P : FiniteQubitPerfectPairing k) : Fin (2 * k + 1) → Nat :=
  fun t => finiteQubitDyckPrefixZeroCount
    (finiteQubitPerfectPairingDyckWord P) t


/-! ### Prefix profiles determine the underlying binary word

A prefix profile records the number of zeroes in every initial segment.
The difference between consecutive entries is exactly the indicator that
the newly added site carries a zero. Hence the full profile determines
the word, without requiring noncrossing.
UNVERIFIED: pending the user's Lean 4.19.0 / Mathlib 4.19.0 build.
-/

/-- Extending a prefix by one site increases its zero count by one
exactly when that site carries zero. -/
theorem finiteQubitDyckPrefixZeroCount_succ
    {k : Nat} (w : FiniteQubitBitString (2 * k))
    (i : Fin (2 * k)) :
    finiteQubitDyckPrefixZeroCount w
        (⟨i.val + 1, by omega⟩ : Fin (2 * k + 1)) =
      finiteQubitDyckPrefixZeroCount w
        (⟨i.val, by omega⟩ : Fin (2 * k + 1)) +
      (if w i = 0 then 1 else 0) := by
  classical
  let t₀ : Fin (2 * k + 1) := ⟨i.val, by omega⟩
  let t₁ : Fin (2 * k + 1) := ⟨i.val + 1, by omega⟩
  have hfilter :
      Finset.univ.filter
          (fun j : Fin (2 * k) => j.val < t₁.val ∧ w j = 0) =
        (if w i = 0 then
          insert i (Finset.univ.filter
            (fun j : Fin (2 * k) => j.val < t₀.val ∧ w j = 0))
        else
          Finset.univ.filter
            (fun j : Fin (2 * k) => j.val < t₀.val ∧ w j = 0)) := by
    ext j
    by_cases hji : j = i
    · subst j
      by_cases hzero : w i = 0
      · simp [hzero, t₀, t₁, Finset.mem_filter]
      · simp [hzero, t₀, t₁, Finset.mem_filter]
    · have hval : j.val ≠ i.val := by
        intro hval
        apply hji
        exact Fin.ext hval
      have hlt : j.val < i.val + 1 ↔ j.val < i.val := by
        omega
      by_cases hzero : w i = 0
      · simp only [hzero, if_pos, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hbound, hbit⟩
          exact Or.inr ⟨by dsimp [t₀, t₁] at *; omega, hbit⟩
        · rintro (heq | ⟨hbound, hbit⟩)
          · exact False.elim (hji heq)
          · exact ⟨by dsimp [t₀, t₁] at *; omega, hbit⟩
      · simp [hzero, t₀, t₁, hlt]
  change
    (Finset.univ.filter
      (fun j : Fin (2 * k) => j.val < t₁.val ∧ w j = 0)).card =
    (Finset.univ.filter
      (fun j : Fin (2 * k) => j.val < t₀.val ∧ w j = 0)).card +
      (if w i = 0 then 1 else 0)
  rw [hfilter]
  by_cases hzero : w i = 0
  · have hnot :
        i ∉ Finset.univ.filter
          (fun j : Fin (2 * k) => j.val < t₀.val ∧ w j = 0) := by
      simp [t₀, Finset.mem_filter]
    simp [hzero, Finset.card_insert_of_not_mem, hnot]
  · simp [hzero]

/-- Equal zero-prefix profiles determine equal binary words. -/
theorem finiteQubitBitString_eq_of_prefixZeroCount_eq
    {k : Nat} {u v : FiniteQubitBitString (2 * k)}
    (h : ∀ t : Fin (2 * k + 1),
      finiteQubitDyckPrefixZeroCount u t =
        finiteQubitDyckPrefixZeroCount v t) :
    u = v := by
  funext i
  have hu := finiteQubitDyckPrefixZeroCount_succ u i
  have hv := finiteQubitDyckPrefixZeroCount_succ v i
  have ht0 :
      finiteQubitDyckPrefixZeroCount u
        (⟨i.val, by omega⟩ : Fin (2 * k + 1)) =
      finiteQubitDyckPrefixZeroCount v
        (⟨i.val, by omega⟩ : Fin (2 * k + 1)) := h _
  have ht1 :
      finiteQubitDyckPrefixZeroCount u
        (⟨i.val + 1, by omega⟩ : Fin (2 * k + 1)) =
      finiteQubitDyckPrefixZeroCount v
        (⟨i.val + 1, by omega⟩ : Fin (2 * k + 1)) := h _
  have hcount :
      (if u i = 0 then 1 else 0) =
        (if v i = 0 then 1 else 0) := by
    rw [← ht1, ← ht0] at hv
    omega
  rcases finiteQubitFinTwo_eq_zero_or_one (u i) with hu0 | hu1 <;>
    rcases finiteQubitFinTwo_eq_zero_or_one (v i) with hv0 | hv1
  · exact hu0.trans hv0.symm
  · have hfalse : False := by simpa [hu0, hv1] using hcount
    exact hfalse.elim
  · have hfalse : False := by simpa [hu1, hv0] using hcount
    exact hfalse.elim
  · exact hu1.trans hv1.symm

/-- Equality of perfect-pairing prefix profiles implies equality of
their associated binary Dyck words. -/
theorem finiteQubitPerfectPairingDyckWord_eq_of_profile_eq
    {k : Nat} (P Q : FiniteQubitPerfectPairing k)
    (h :
      finiteQubitPerfectPairingDyckPrefixProfile P =
        finiteQubitPerfectPairingDyckPrefixProfile Q) :
    finiteQubitPerfectPairingDyckWord P =
      finiteQubitPerfectPairingDyckWord Q := by
  apply finiteQubitBitString_eq_of_prefixZeroCount_eq
  intro t
  exact congrFun h t

/-- Equal Dyck-prefix profiles determine the same set of left
endpoints. This is the first recovery step from a profile toward the
full pairing: the profile fixes which sites open pairs, while the
noncrossing condition is still needed to recover their partners. -/
theorem finiteQubitPerfectPairing_leftEndpoints_eq_of_profile_eq
    {k : Nat} (P Q : FiniteQubitPerfectPairing k)
    (h :
      finiteQubitPerfectPairingDyckPrefixProfile P =
        finiteQubitPerfectPairingDyckPrefixProfile Q) :
    {i : Fin (2 * k) |
      i < finiteQubitPerfectPairingPartner P i} =
    {i : Fin (2 * k) |
      i < finiteQubitPerfectPairingPartner Q i} := by
  have hword :=
    finiteQubitPerfectPairingDyckWord_eq_of_profile_eq P Q h
  ext i
  simp only [Set.mem_setOf_eq]
  rw [← finiteQubitPerfectPairingDyckWord_zero_iff_left P i,
    ← finiteQubitPerfectPairingDyckWord_zero_iff_left Q i]
  rw [hword]



/-- On any indexed family of perfect pairings, injectivity of the
associated binary-word map implies injectivity of the prefix-profile
map. This reduces profile injectivity to the left-endpoint/U-position
identification for the recursive Dyck pairing family.
UNVERIFIED: pending the user's Lean 4.19.0 / Mathlib 4.19.0 build. -/
theorem finiteQubitPerfectPairingDyckPrefixProfile_injective_of_DyckWord_injective
    {k : Nat} {α : Type*}
    (F : α → FiniteQubitPerfectPairing k)
    (hword : Function.Injective
      (fun a => finiteQubitPerfectPairingDyckWord (F a))) :
    Function.Injective
      (fun a => finiteQubitPerfectPairingDyckPrefixProfile (F a)) := by
  intro a b hab
  apply hword
  exact finiteQubitPerfectPairingDyckWord_eq_of_profile_eq
    (F a) (F b) hab

/-- Prefix-dominance order: P is below Q when every prefix contains
at least as many left endpoints of P as of Q. -/
def finiteQubitPerfectPairingDyckLE {k : Nat}
    (P Q : FiniteQubitPerfectPairing k) : Prop :=
  ∀ t : Fin (2 * k + 1),
    finiteQubitPerfectPairingDyckPrefixProfile Q t ≤
      finiteQubitPerfectPairingDyckPrefixProfile P t

theorem finiteQubitPerfectPairingDyckLE_refl
    {k : Nat} (P : FiniteQubitPerfectPairing k) :
    finiteQubitPerfectPairingDyckLE P P := by
  intro t
  exact Nat.le_refl _

theorem finiteQubitPerfectPairingDyckLE_trans
    {k : Nat} (P Q R : FiniteQubitPerfectPairing k)
    (hPQ : finiteQubitPerfectPairingDyckLE P Q)
    (hQR : finiteQubitPerfectPairingDyckLE Q R) :
    finiteQubitPerfectPairingDyckLE P R := by
  intro t
  exact Nat.le_trans (hQR t) (hPQ t)

/-- Mutual dominance is equality of prefix profiles: antisymmetry
holds on the induced Dyck-prefix profiles. -/
theorem finiteQubitPerfectPairingDyckLE_antisymm_profile
    {k : Nat} (P Q : FiniteQubitPerfectPairing k)
    (hPQ : finiteQubitPerfectPairingDyckLE P Q)
    (hQP : finiteQubitPerfectPairingDyckLE Q P) :
    finiteQubitPerfectPairingDyckPrefixProfile P =
      finiteQubitPerfectPairingDyckPrefixProfile Q := by
  funext t
  exact Nat.le_antisymm (hQP t) (hPQ t)

/-- A nonzero paired-singlet coefficient forces opposite bits at
the two endpoints of every P-pair. -/
theorem finiteQubitPerfectPairingSinglet_partner_bits_ne
    {k : Nat} (P : FiniteQubitPerfectPairing k)
    (x : FiniteQubitBitString (2 * k))
    (hx : finiteQubitPerfectPairingSinglet P x ≠ 0)
    (i : Fin (2 * k)) :
    x i ≠ x (finiteQubitPerfectPairingPartner P i) := by
  have hstandard :
      finiteQubitStandardPairingSinglet k
        (finiteQubitSiteRelabel
          (finiteQubitPerfectPairingSiteEquiv P) x) ≠ 0 := by
    simpa [finiteQubitPerfectPairingSinglet_eq_relabelled_standard] using hx
  let p := P.indexEquiv.symm i
  have hi : P.indexEquiv p = i :=
    P.indexEquiv.apply_symm_apply i
  rcases p with ⟨j, b⟩
  change P.indexEquiv (j, b) = i at hi
  have hpair :=
    finiteQubitStandardPairingSinglet_pair_ne k
      (finiteQubitSiteRelabel
        (finiteQubitPerfectPairingSiteEquiv P) x) hstandard j
  have h0 : finiteQubitPairingIndexEquiv k (j, (0 : Fin 2)) =
      ⟨2 * j.val, by omega⟩ := by
    apply Fin.ext
    simp [finiteQubitPairingIndexEquiv_apply]
  have h1 : finiteQubitPairingIndexEquiv k (j, (1 : Fin 2)) =
      ⟨2 * j.val + 1, by omega⟩ := by
    apply Fin.ext
    simp [finiteQubitPairingIndexEquiv_apply]
    omega
  have hpair' :
      x (P.indexEquiv (j, 0)) ≠
        x (P.indexEquiv (j, 1)) := by
    have hpair' := hpair
    change
      x (finiteQubitPerfectPairingSiteEquiv P
        ⟨2 * j.val, by omega⟩) ≠
      x (finiteQubitPerfectPairingSiteEquiv P
        ⟨2 * j.val + 1, by omega⟩) at hpair'
    have hs0 :
        finiteQubitPerfectPairingSiteEquiv P
            (⟨2 * j.val, by omega⟩ : Fin (2 * k)) =
          P.indexEquiv (j, 0) := by
      change P.indexEquiv
        ((finiteQubitPairingIndexEquiv k).symm
          (⟨2 * j.val, by omega⟩ : Fin (2 * k))) =
          P.indexEquiv (j, 0)
      rw [← h0, Equiv.symm_apply_apply]
    have hs1 :
        finiteQubitPerfectPairingSiteEquiv P
            (⟨2 * j.val + 1, by omega⟩ : Fin (2 * k)) =
          P.indexEquiv (j, 1) := by
      change P.indexEquiv
        ((finiteQubitPairingIndexEquiv k).symm
          (⟨2 * j.val + 1, by omega⟩ : Fin (2 * k))) =
          P.indexEquiv (j, 1)
      rw [← h1, Equiv.symm_apply_apply]
    simpa [hs0, hs1] using hpair'
  rw [← hi]
  fin_cases b
  · simpa [finiteQubitPerfectPairingPartner] using hpair'
  · simpa [finiteQubitPerfectPairingPartner] using hpair'.symm

theorem finiteQubitPerfectPairingSinglet_nonzero_implies_pair_split
    {k : Nat} (P Q : FiniteQubitPerfectPairing k) :
    finiteQubitPerfectPairingSinglet P
        (finiteQubitPerfectPairingDyckWord Q) ≠ 0 →
      ∀ i : Fin (2 * k),
        finiteQubitPerfectPairingDyckWord Q i ≠
          finiteQubitPerfectPairingDyckWord Q
            (finiteQubitPerfectPairingPartner P i) := by
  intro h i
  exact finiteQubitPerfectPairingSinglet_partner_bits_ne P
    (finiteQubitPerfectPairingDyckWord Q) h i

/-- If the P-singlet coefficient at Q's Dyck word is nonzero, then
P dominates Q in prefix order. Each Q-left endpoint in a prefix is
sent to the earlier endpoint of its P-pair. Pair splitting makes this
map injective, and its image consists of P-left endpoints in the
same prefix. -/
theorem finiteQubitPerfectPairingSinglet_nonzero_implies_DyckLE
    {k : Nat} (P Q : FiniteQubitPerfectPairing k)
    (hcoeff :
      finiteQubitPerfectPairingSinglet P
        (finiteQubitPerfectPairingDyckWord Q) ≠ 0) :
    finiteQubitPerfectPairingDyckLE P Q := by
  classical
  have hsplit :=
    finiteQubitPerfectPairingSinglet_nonzero_implies_pair_split P Q hcoeff
  intro t
  let wP := finiteQubitPerfectPairingDyckWord P
  let wQ := finiteQubitPerfectPairingDyckWord Q
  let A : Type := {i : Fin (2 * k) // i.val < t.val ∧ wQ i = 0}
  let B : Type := {i : Fin (2 * k) // i.val < t.val ∧ wP i = 0}
  let f : A → B := fun i : A =>
    ⟨if i.1 < finiteQubitPerfectPairingPartner P i.1
      then i.1 else finiteQubitPerfectPairingPartner P i.1, by
      by_cases hleft : i.1 < finiteQubitPerfectPairingPartner P i.1
      · simpa [hleft] using
          (⟨i.2.1,
            (finiteQubitPerfectPairingDyckWord_zero_iff_left P i.1).2 hleft⟩ :
            i.1.val < t.val ∧ finiteQubitPerfectPairingDyckWord P i.1 = 0)
      · have hright :
            finiteQubitPerfectPairingPartner P i.1 < i.1 := by
          have hle := le_of_not_gt hleft
          exact lt_of_le_of_ne hle
            (finiteQubitPerfectPairingPartner_fixedPointFree P i.1)
        have hmem :
            (finiteQubitPerfectPairingPartner P i.1).val < t.val ∧
              finiteQubitPerfectPairingDyckWord P
                (finiteQubitPerfectPairingPartner P i.1) = 0 := by
          refine ⟨Nat.lt_trans
            (Fin.lt_iff_val_lt_val.mp hright) i.2.1, ?_⟩
          exact (finiteQubitPerfectPairingDyckWord_zero_iff_left P
            (finiteQubitPerfectPairingPartner P i.1)).2
              (by simpa [finiteQubitPerfectPairingPartner_involutive]
                using hright)
        simpa [hleft] using hmem⟩
  have hinj : Function.Injective f := by
    intro i j h
    have hv := congrArg Subtype.val h
    by_cases hi : i.1 < finiteQubitPerfectPairingPartner P i.1
    · by_cases hj : j.1 < finiteQubitPerfectPairingPartner P j.1
      · have hEq : i.1 = j.1 := by simpa [f, hi, hj] using hv
        exact Subtype.ext hEq
      · have hEq : i.1 = finiteQubitPerfectPairingPartner P j.1 := by
          simpa [f, hi, hj] using hv
        apply False.elim
        apply hsplit j.1
        calc
          wQ j.1 = 0 := j.2.2
          _ = wQ (finiteQubitPerfectPairingPartner P j.1) := by
            rw [← hEq]
            exact i.2.2.symm
    · by_cases hj : j.1 < finiteQubitPerfectPairingPartner P j.1
      · have hEq : finiteQubitPerfectPairingPartner P i.1 = j.1 := by
          simpa [f, hi, hj] using hv
        apply False.elim
        apply hsplit i.1
        calc
          wQ i.1 = 0 := i.2.2
          _ = wQ (finiteQubitPerfectPairingPartner P i.1) := by
            rw [hEq]
            exact j.2.2.symm
      · have hEq : finiteQubitPerfectPairingPartner P i.1 =
            finiteQubitPerfectPairingPartner P j.1 := by
          simpa [f, hi, hj] using hv
        have hEq' := congrArg (finiteQubitPerfectPairingPartner P) hEq
        have hEq'' : i.1 = j.1 := by
          simpa [finiteQubitPerfectPairingPartner_involutive] using hEq'
        exact Subtype.ext hEq''
  have hcard := Fintype.card_le_of_injective f hinj
  simpa [A, B, wP, wQ, finiteQubitPerfectPairingDyckPrefixProfile,
    finiteQubitDyckPrefixZeroCount, Fintype.card_subtype] using hcard



/-! ### Interval closure for noncrossing pairings -/

/-- In a noncrossing pairing, every site strictly inside a paired
interval is paired to another site strictly inside that interval.
Otherwise its pair would cross the pair defining the outer interval. -/
theorem finiteQubitPerfectPairingNoncrossing_partner_inside_interval
    {k : Nat} (P : FiniteQubitPerfectPairing k)
    (hnc : finiteQubitPerfectPairingNoncrossing P)
    (i j x : Fin (2 * k))
    (hij : i < j)
    (hp : finiteQubitPerfectPairingPartner P i = j)
    (hix : i < x) (hxj : x < j) :
    i < finiteQubitPerfectPairingPartner P x ∧
      finiteQubitPerfectPairingPartner P x < j := by
  have hpx_ne_i :
      finiteQubitPerfectPairingPartner P x ≠ i := by
    intro heq
    have hEq := congrArg (finiteQubitPerfectPairingPartner P) heq
    rw [finiteQubitPerfectPairingPartner_involutive P x, hp] at hEq
    exact (ne_of_lt hxj) hEq
  have hpx_ne_j :
      finiteQubitPerfectPairingPartner P x ≠ j := by
    intro heq
    have hEq := congrArg (finiteQubitPerfectPairingPartner P) heq
    rw [finiteQubitPerfectPairingPartner_involutive P x] at hEq
    have hpj : finiteQubitPerfectPairingPartner P j = i := by
      calc
        finiteQubitPerfectPairingPartner P j =
            finiteQubitPerfectPairingPartner P
              (finiteQubitPerfectPairingPartner P i) := by rw [hp]
        _ = i := finiteQubitPerfectPairingPartner_involutive P i
    rw [hpj] at hEq
    exact (ne_of_gt hix) hEq
  constructor
  · by_contra hnot
    have hlt :
        finiteQubitPerfectPairingPartner P x < i :=
      lt_of_le_of_ne (le_of_not_gt hnot) hpx_ne_i
    apply hnc
    have hpxx := finiteQubitPerfectPairingPartner_involutive P x
    exact ⟨finiteQubitPerfectPairingPartner P x, i,
      hlt,
      by simpa [hpxx] using hix,
      by simpa [hpxx, hp] using hxj⟩
  · by_contra hnot
    have hlt :
        j < finiteQubitPerfectPairingPartner P x :=
      lt_of_le_of_ne (le_of_not_gt hnot) hpx_ne_j.symm
    apply hnc
    exact ⟨i, x, hix,
      by simpa [hp] using hxj,
      by simpa [hp] using hlt⟩


/-! ### Endpoint balance on a noncrossing paired interval -/

/-- Number of left endpoints in the closed interval [i,j] of the
Dyck word associated with P. -/
def finiteQubitPerfectPairingIntervalZeroCount {k : Nat}
    (P : FiniteQubitPerfectPairing k) (i j : Fin (2 * k)) : Nat :=
  Fintype.card {x : Fin (2 * k) //
    i ≤ x ∧ x ≤ j ∧ finiteQubitPerfectPairingDyckWord P x = 0}

/-- Number of right endpoints in the closed interval [i,j] of the
Dyck word associated with P. -/
def finiteQubitPerfectPairingIntervalOneCount {k : Nat}
    (P : FiniteQubitPerfectPairing k) (i j : Fin (2 * k)) : Nat :=
  Fintype.card {x : Fin (2 * k) //
    i ≤ x ∧ x ≤ j ∧ finiteQubitPerfectPairingDyckWord P x = 1}

/-- If P is noncrossing and pairs i with j (i < j), its partner
involution restricts to the closed interval [i,j]. The endpoints
are exchanged, and every interior site stays in the interior. -/
theorem finiteQubitPerfectPairingNoncrossing_partner_preserves_closed_interval
    {k : Nat} (P : FiniteQubitPerfectPairing k)
    (hnc : finiteQubitPerfectPairingNoncrossing P)
    (i j x : Fin (2 * k)) (hij : i < j)
    (hp : finiteQubitPerfectPairingPartner P i = j)
    (hix : i ≤ x) (hxj : x ≤ j) :
    i ≤ finiteQubitPerfectPairingPartner P x ∧
      finiteQubitPerfectPairingPartner P x ≤ j := by
  by_cases hxi : x = i
  · subst x
    rw [hp]
    exact ⟨le_of_lt hij, le_rfl⟩
  · by_cases hxj' : x = j
    · subst x
      have hpj :
          finiteQubitPerfectPairingPartner P j = i := by
        calc
          finiteQubitPerfectPairingPartner P j =
              finiteQubitPerfectPairingPartner P
                (finiteQubitPerfectPairingPartner P i) := by rw [hp]
          _ = i := finiteQubitPerfectPairingPartner_involutive P i
      rw [hpj]
      exact ⟨le_rfl, le_of_lt hij⟩
    · have hix' : i < x :=
        lt_of_le_of_ne hix (Ne.symm hxi)
      have hxj'' : x < j :=
        lt_of_le_of_ne hxj hxj'
      obtain ⟨hleft, hright⟩ :=
        finiteQubitPerfectPairingNoncrossing_partner_inside_interval
          P hnc i j x hij hp hix' hxj''
      exact ⟨le_of_lt hleft, le_of_lt hright⟩

/-- On a noncrossing paired interval [i,j], the partner involution
is a bijection from its left endpoints to its right endpoints.
Thus the two endpoint counts on the interval are equal. -/
theorem finiteQubitPerfectPairingNoncrossing_interval_endpoint_balance
    {k : Nat} (P : FiniteQubitPerfectPairing k)
    (hnc : finiteQubitPerfectPairingNoncrossing P)
    (i j : Fin (2 * k)) (hij : i < j)
    (hp : finiteQubitPerfectPairingPartner P i = j) :
    finiteQubitPerfectPairingIntervalZeroCount P i j =
      finiteQubitPerfectPairingIntervalOneCount P i j := by
  classical
  let e :
      {x : Fin (2 * k) //
        i ≤ x ∧ x ≤ j ∧ finiteQubitPerfectPairingDyckWord P x = 0} ≃
      {x : Fin (2 * k) //
        i ≤ x ∧ x ≤ j ∧ finiteQubitPerfectPairingDyckWord P x = 1} :=
    { toFun := fun x => by
        refine ⟨finiteQubitPerfectPairingPartner P x.1, ?_⟩
        obtain ⟨hlo, hhi⟩ :=
          finiteQubitPerfectPairingNoncrossing_partner_preserves_closed_interval
            P hnc i j x.1 hij hp x.2.1 x.2.2.1
        have hflip :=
          finiteQubitPerfectPairingDyckWord_partner_flip P x.1
        simp [x.2.2.2] at hflip
        exact ⟨hlo, hhi, hflip⟩
      invFun := fun x => by
        refine ⟨finiteQubitPerfectPairingPartner P x.1, ?_⟩
        obtain ⟨hlo, hhi⟩ :=
          finiteQubitPerfectPairingNoncrossing_partner_preserves_closed_interval
            P hnc i j x.1 hij hp x.2.1 x.2.2.1
        have hflip :=
          finiteQubitPerfectPairingDyckWord_partner_flip P x.1
        have hzero : finiteQubitPerfectPairingDyckWord P
            (finiteQubitPerfectPairingPartner P x.1) = 0 := by
          simp [x.2.2.2] at hflip
          exact hflip
        exact ⟨hlo, hhi, hzero⟩
      left_inv := fun x => by
        apply Subtype.ext
        exact finiteQubitPerfectPairingPartner_involutive P x.1
      right_inv := fun x => by
        apply Subtype.ext
        exact finiteQubitPerfectPairingPartner_involutive P x.1 }
  have hcard := Fintype.card_congr e
  simpa [finiteQubitPerfectPairingIntervalZeroCount,
    finiteQubitPerfectPairingIntervalOneCount] using hcard


/-! ### Strict endpoint imbalance before the paired right endpoint -/

/-- Before the right endpoint j of the pair starting at i, the
closed subinterval [i,t] has strictly more left endpoints than
right endpoints. The right endpoints map injectively to their
partners in [i,t], while i is a left endpoint not in that image. -/
theorem finiteQubitPerfectPairingNoncrossing_interval_strict_prefix_balance
    {k : Nat} (P : FiniteQubitPerfectPairing k)
    (hnc : finiteQubitPerfectPairingNoncrossing P)
    (i j t : Fin (2 * k)) (hij : i < j)
    (hp : finiteQubitPerfectPairingPartner P i = j)
    (hit : i ≤ t) (htj : t < j) :
    finiteQubitPerfectPairingIntervalOneCount P i t <
      finiteQubitPerfectPairingIntervalZeroCount P i t := by
  classical
  let A : Type := {x : Fin (2 * k) //
    i ≤ x ∧ x ≤ t ∧ finiteQubitPerfectPairingDyckWord P x = 0}
  let B : Type := {x : Fin (2 * k) //
    i ≤ x ∧ x ≤ t ∧ finiteQubitPerfectPairingDyckWord P x = 1}
  let f : B → A := fun x : B =>
    ⟨finiteQubitPerfectPairingPartner P x.1, by
      have hclosed :=
        finiteQubitPerfectPairingNoncrossing_partner_preserves_closed_interval
          P hnc i j x.1 hij hp x.2.1
          (le_trans x.2.2.1 (le_of_lt htj))
      have hright :=
        (finiteQubitPerfectPairingDyckWord_one_iff_right P x.1).mp
          x.2.2.2
      have hzero :
          finiteQubitPerfectPairingDyckWord P
            (finiteQubitPerfectPairingPartner P x.1) = 0 := by
        have hflip :=
          finiteQubitPerfectPairingDyckWord_partner_flip P x.1
        simpa [x.2.2.2] using hflip
      exact ⟨hclosed.1, le_of_lt (lt_of_lt_of_le hright x.2.2.1),
        hzero⟩⟩
  have hinj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    have hval := congrArg Subtype.val h
    calc
      x.1 = finiteQubitPerfectPairingPartner P
          (finiteQubitPerfectPairingPartner P x.1) :=
        (finiteQubitPerfectPairingPartner_involutive P x.1).symm
      _ = finiteQubitPerfectPairingPartner P
          (finiteQubitPerfectPairingPartner P y.1) :=
        congrArg (finiteQubitPerfectPairingPartner P) hval
      _ = y.1 := finiteQubitPerfectPairingPartner_involutive P y.1
  have hnot_surj : ¬ Function.Surjective f := by
    intro hsurj
    have hi_left :
        finiteQubitPerfectPairingDyckWord P i = 0 :=
      (finiteQubitPerfectPairingDyckWord_zero_iff_left P i).2
        (by simpa [hp] using hij)
    obtain ⟨x, hx⟩ := hsurj
      (⟨i, le_rfl, hit, hi_left⟩ : A)
    have hpartner : finiteQubitPerfectPairingPartner P x.1 = i := by
      have hval : (f x).1 = i := congrArg (fun z : A => z.1) hx
      exact hval
    have hxi : x.1 = j := by
      calc
        x.1 = finiteQubitPerfectPairingPartner P
            (finiteQubitPerfectPairingPartner P x.1) :=
          (finiteQubitPerfectPairingPartner_involutive P x.1).symm
        _ = finiteQubitPerfectPairingPartner P i :=
          congrArg (finiteQubitPerfectPairingPartner P) hpartner
        _ = j := hp
    exact (not_le_of_gt htj) (hxi ▸ x.2.2.1)
  have hcard := Fintype.card_lt_of_injective_not_surjective f hinj hnot_surj
  simpa [A, B, f, finiteQubitPerfectPairingIntervalOneCount,
    finiteQubitPerfectPairingIntervalZeroCount] using hcard



/-- For a noncrossing pairing, the partner of a left endpoint is
the first position at which the closed interval from that endpoint
contains equally many left and right endpoints. Before the partner,
the left-endpoint count is strictly larger; at the partner the two
counts balance.

**Assumptions:** a finite perfect pairing on `Fin (2*k)`, its
noncrossing condition, and a chosen left endpoint. This is a
finite combinatorial characterization; it does not identify
auxiliary pair labels or endpoint orientations. -/
theorem finiteQubitPerfectPairingNoncrossing_partner_first_balance_point
    {k : Nat} (P : FiniteQubitPerfectPairing k)
    (hnc : finiteQubitPerfectPairingNoncrossing P)
    (i : Fin (2 * k))
    (hi : i < finiteQubitPerfectPairingPartner P i)
    (t : Fin (2 * k))
    (hit : i ≤ t)
    (htj : t ≤ finiteQubitPerfectPairingPartner P i) :
    finiteQubitPerfectPairingIntervalOneCount P i t =
        finiteQubitPerfectPairingIntervalZeroCount P i t ↔
      t = finiteQubitPerfectPairingPartner P i := by
  constructor
  · intro hbalance
    by_contra hne
    have hbefore : t < finiteQubitPerfectPairingPartner P i :=
      lt_of_le_of_ne htj hne
    have hstrict :=
      finiteQubitPerfectPairingNoncrossing_interval_strict_prefix_balance
        P hnc i (finiteQubitPerfectPairingPartner P i) t hi rfl hit hbefore
    omega
  · intro h
    subst t
    exact (finiteQubitPerfectPairingNoncrossing_interval_endpoint_balance
      P hnc i (finiteQubitPerfectPairingPartner P i) hi rfl).symm


/-! ### Uniqueness of the noncrossing matching from its Dyck word -/

/-- If two noncrossing pairings have the same Dyck word, then their
partner involutions agree. This is the precise unlabelled-pairing
uniqueness statement: the structure also stores arbitrary pair labels
and endpoint orientations, which are not determined by the word. -/
theorem finiteQubitPerfectPairingNoncrossing_partner_eq_of_DyckWord_eq
    {k : Nat} (P Q : FiniteQubitPerfectPairing k)
    (hncP : finiteQubitPerfectPairingNoncrossing P)
    (hncQ : finiteQubitPerfectPairingNoncrossing Q)
    (hwords :
      finiteQubitPerfectPairingDyckWord P =
        finiteQubitPerfectPairingDyckWord Q) :
    ∀ i : Fin (2 * k),
      finiteQubitPerfectPairingPartner P i =
        finiteQubitPerfectPairingPartner Q i := by
  classical
  have hzero (i j : Fin (2 * k)) :
      finiteQubitPerfectPairingIntervalZeroCount P i j =
        finiteQubitPerfectPairingIntervalZeroCount Q i j := by
    simp [finiteQubitPerfectPairingIntervalZeroCount, hwords]
  have hone (i j : Fin (2 * k)) :
      finiteQubitPerfectPairingIntervalOneCount P i j =
        finiteQubitPerfectPairingIntervalOneCount Q i j := by
    simp [finiteQubitPerfectPairingIntervalOneCount, hwords]
  have hleft_partner :
      ∀ i : Fin (2 * k),
        i < finiteQubitPerfectPairingPartner P i →
        finiteQubitPerfectPairingPartner P i =
          finiteQubitPerfectPairingPartner Q i := by
    intro i hiP
    have hbitP :
        finiteQubitPerfectPairingDyckWord P i = 0 :=
      (finiteQubitPerfectPairingDyckWord_zero_iff_left P i).mpr hiP
    have hbitQ :
        finiteQubitPerfectPairingDyckWord Q i = 0 := by
      rw [← hwords]
      exact hbitP
    have hiQ :=
      (finiteQubitPerfectPairingDyckWord_zero_iff_left Q i).mp hbitQ
    let jP := finiteQubitPerfectPairingPartner P i
    let jQ := finiteQubitPerfectPairingPartner Q i
    have hnot_lt_PQ : ¬ jP < jQ := by
      intro hlt
      have hbal :=
        finiteQubitPerfectPairingNoncrossing_interval_endpoint_balance
          P hncP i jP hiP rfl
      have hstrict :=
        finiteQubitPerfectPairingNoncrossing_interval_strict_prefix_balance
          Q hncQ i jQ jP hiQ rfl (le_of_lt hiP) hlt
      rw [← hzero i jP, ← hone i jP, hbal] at hstrict
      exact (Nat.lt_irrefl _) hstrict
    have hnot_lt_QP : ¬ jQ < jP := by
      intro hlt
      have hbal :=
        finiteQubitPerfectPairingNoncrossing_interval_endpoint_balance
          Q hncQ i jQ hiQ rfl
      have hstrict :=
        finiteQubitPerfectPairingNoncrossing_interval_strict_prefix_balance
          P hncP i jP jQ hiP rfl (le_of_lt hiQ) hlt
      rw [hzero i jQ, hone i jQ, hbal] at hstrict
      exact (Nat.lt_irrefl _) hstrict
    exact le_antisymm (le_of_not_gt hnot_lt_QP)
      (le_of_not_gt hnot_lt_PQ)
  intro i
  by_cases hiP : i < finiteQubitPerfectPairingPartner P i
  · exact hleft_partner i hiP
  · have hrightP :
        finiteQubitPerfectPairingPartner P i < i := by
      have hne := finiteQubitPerfectPairingPartner_fixedPointFree P i
      exact lt_of_le_of_ne (le_of_not_gt hiP) hne
    let l := finiteQubitPerfectPairingPartner P i
    have hleftL : l < finiteQubitPerfectPairingPartner P l := by
      dsimp [l]
      rw [finiteQubitPerfectPairingPartner_involutive]
      exact hrightP
    have hpartnerL := hleft_partner l hleftL
    have hQL : finiteQubitPerfectPairingPartner Q l = i := by
      calc
        finiteQubitPerfectPairingPartner Q l =
            finiteQubitPerfectPairingPartner P l := hpartnerL.symm
        _ = i := finiteQubitPerfectPairingPartner_involutive P i
    have hQinv := finiteQubitPerfectPairingPartner_involutive Q l
    rw [hQL] at hQinv
    calc
      finiteQubitPerfectPairingPartner P i = l := rfl
      _ = finiteQubitPerfectPairingPartner Q i := hQinv.symm


/-- For noncrossing perfect pairings, equality of the full
Dyck-prefix profiles determines the partner involution. The profile
first determines the binary Dyck word; noncrossing then forces the
same stack matching. This is uniqueness of the unlabelled matching,
not equality of auxiliary pair labels or endpoint-orientation data.
UNVERIFIED: pending the user's Lean 4.19.0 / Mathlib 4.19.0 build. -/
theorem finiteQubitPerfectPairingNoncrossing_partner_eq_of_profile_eq
    {k : Nat} (P Q : FiniteQubitPerfectPairing k)
    (hncP : finiteQubitPerfectPairingNoncrossing P)
    (hncQ : finiteQubitPerfectPairingNoncrossing Q)
    (hprofile :
      finiteQubitPerfectPairingDyckPrefixProfile P =
        finiteQubitPerfectPairingDyckPrefixProfile Q) :
    ∀ i : Fin (2 * k),
      finiteQubitPerfectPairingPartner P i =
        finiteQubitPerfectPairingPartner Q i := by
  have hword :=
    finiteQubitPerfectPairingDyckWord_eq_of_profile_eq P Q hprofile
  exact finiteQubitPerfectPairingNoncrossing_partner_eq_of_DyckWord_eq
    P Q hncP hncQ hword

/-- A finite linear relation among paired singlets with distinct
Dyck-prefix profiles has all coefficients zero. -/
theorem finiteQubitPerfectPairingSinglet_relation_zero_of_profiles_injective
    {k : Nat} (S : Finset (FiniteQubitPerfectPairing k))
    (hprofiles : Function.Injective
      (fun P : {P // P ∈ S} =>
        finiteQubitPerfectPairingDyckPrefixProfile P.1))
    (l : {P // P ∈ S} →₀ ℂ)
    (hl : (Finsupp.linearCombination ℂ
      (fun P : {P // P ∈ S} => finiteQubitPerfectPairingSinglet P.1) l) = 0) :
    l = 0 := by
  classical
  by_cases hsupp : l.support.Nonempty
  · let profiles : Finset (Fin (2 * k + 1) → Nat) :=
      l.support.image
        (fun P : {P // P ∈ S} =>
          finiteQubitPerfectPairingDyckPrefixProfile P.1)
    have hprofiles_nonempty : profiles.Nonempty := by
      rcases hsupp with ⟨P, hP⟩
      exact ⟨finiteQubitPerfectPairingDyckPrefixProfile P.1,
        Finset.mem_image.mpr ⟨P, hP, rfl⟩⟩
    obtain ⟨q, hqmem, hqmax⟩ :=
      finiteQubitProfile_exists_componentwise_maximal_finset
        profiles hprofiles_nonempty
    obtain ⟨Q, hQsupport, hQprofile⟩ :=
      Finset.mem_image.mp hqmem
    have hQcoeff : l Q ≠ 0 :=
      Finsupp.mem_support_iff.mp hQsupport
    have hQsinglet :
        finiteQubitPerfectPairingSinglet Q.1
          (finiteQubitPerfectPairingDyckWord Q.1) ≠ 0 :=
      finiteQubitPerfectPairingSinglet_DyckWord_ne_zero Q.1
    have hterm_zero :
        ∀ P ∈ l.support, P ≠ Q →
          l P * finiteQubitPerfectPairingSinglet P.1
            (finiteQubitPerfectPairingDyckWord Q.1) = 0 := by
      intro P hP hPQ
      by_cases hval :
          finiteQubitPerfectPairingSinglet P.1
            (finiteQubitPerfectPairingDyckWord Q.1) = 0
      · simp [hval]
      · have hdominates :=
          finiteQubitPerfectPairingSinglet_nonzero_implies_DyckLE
            P.1 Q.1 hval
        have hq_le_p : ∀ t : Fin (2 * k + 1),
            q t ≤ finiteQubitPerfectPairingDyckPrefixProfile P.1 t := by
          intro t
          rw [← hQprofile]
          exact hdominates t
        have hp_le_q : ∀ t : Fin (2 * k + 1),
            finiteQubitPerfectPairingDyckPrefixProfile P.1 t ≤ q t :=
          hqmax
            (finiteQubitPerfectPairingDyckPrefixProfile P.1)
            (Finset.mem_image.mpr ⟨P, hP, rfl⟩)
            hq_le_p
        have hprofile_eq :
            finiteQubitPerfectPairingDyckPrefixProfile P.1 =
              finiteQubitPerfectPairingDyckPrefixProfile Q.1 := by
          funext t
          exact Nat.le_antisymm
            (by simpa [hQprofile] using hp_le_q t)
            (by simpa [hQprofile] using hq_le_p t)
        have hsame : P = Q := hprofiles hprofile_eq
        exact (hPQ hsame).elim
    have hcoord :
        (Finsupp.linearCombination ℂ
          (fun P : {P // P ∈ S} =>
            finiteQubitPerfectPairingSinglet P.1) l)
          (finiteQubitPerfectPairingDyckWord Q.1) = 0 := by
      have h := congrArg
        (fun v : (FiniteQubitBitString (2 * k) → ℂ) =>
          v (finiteQubitPerfectPairingDyckWord Q.1)) hl
      simpa using h
    have hsum :
        (∑ P ∈ l.support,
          l P * finiteQubitPerfectPairingSinglet P.1
            (finiteQubitPerfectPairingDyckWord Q.1)) = 0 := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum,
        smul_eq_mul] using hcoord
    have hcollapse :
        (∑ P ∈ l.support,
          l P * finiteQubitPerfectPairingSinglet P.1
            (finiteQubitPerfectPairingDyckWord Q.1)) =
          l Q * finiteQubitPerfectPairingSinglet Q.1
            (finiteQubitPerfectPairingDyckWord Q.1) := by
      exact Finset.sum_eq_single_of_mem Q hQsupport
        (by
          intro P hP hPQ
          exact hterm_zero P hP hPQ)
    rw [hcollapse] at hsum
    exact False.elim ((mul_ne_zero hQcoeff hQsinglet) hsum)
  · have hempty : l.support = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hsupp
    apply Finsupp.ext
    intro P
    apply Classical.byContradiction
    intro hP
    have hmem : P ∈ l.support :=
      Finsupp.mem_support_iff.mpr hP
    simpa [hempty] using hmem

/-- Paired singlets whose Dyck-prefix profiles are pairwise distinct
are linearly independent; no noncrossing hypothesis is needed. -/
theorem finiteQubitPerfectPairingSinglet_linearIndependent_of_profiles_injective
    {k : Nat} (S : Finset (FiniteQubitPerfectPairing k))
    (hprofiles : Function.Injective
      (fun P : {P // P ∈ S} =>
        finiteQubitPerfectPairingDyckPrefixProfile P.1)) :
    LinearIndependent ℂ
      (fun P : {P // P ∈ S} =>
        finiteQubitPerfectPairingSinglet P.1) := by
  classical
  intro l₁ l₂ h
  have hdiff :
      (Finsupp.linearCombination ℂ
        (fun P : {P // P ∈ S} => finiteQubitPerfectPairingSinglet P.1)
        (l₁ - l₂)) = 0 := by
    rw [map_sub, h]
    simp
  exact sub_eq_zero.mp
    (finiteQubitPerfectPairingSinglet_relation_zero_of_profiles_injective
      S hprofiles (l₁ - l₂) hdiff)



/-! ### Finite Dyck-word type and Catalan cardinality

The two symbols of `DyckWord` encode the requested bits by
`U = 0` and `D = 1`. Its defining fields impose equal total
counts and the prefix inequality. The existing
`finiteQubitDyckWord` predicate above is the corresponding
`Fin (2*k) → Fin 2` formulation.
-/

/-- Dyck words of semilength k, encoded as binary words of length 2k
with k zeros, k ones, and the prefix condition #1 ≤ #0. -/
def finiteQubitDyckWordType (k : Nat) :=
  {w : DyckWord // w.semilength = k}

noncomputable instance finiteQubitDyckWordTypeFintype (k : Nat) :
    Fintype (finiteQubitDyckWordType k) := by
  change Fintype {w : DyckWord // w.semilength = k}
  infer_instance

/-- The number of length-2k Dyck words is the kth Catalan number. -/
theorem finiteQubitDyckWordType_card (k : Nat) :
    Fintype.card (finiteQubitDyckWordType k) = catalan k := by
  change Fintype.card {w : DyckWord // w.semilength = k} = catalan k
  exact DyckWord.card_dyckWord_semilength_eq_catalan k

/-- The Dyck-word count in the explicit central-binomial form. -/
theorem finiteQubitDyckWordType_card_eq_centralBinom_div (k : Nat) :
    Fintype.card (finiteQubitDyckWordType k) =
      Nat.centralBinom k / (k + 1) := by
  rw [finiteQubitDyckWordType_card, catalan_eq_centralBinom_div]

/-- The Catalan cardinality is the reflection-principle difference
C(2k,k) - C(2k,k+1). -/
theorem finiteQubitDyckWordType_card_eq_choose_sub (k : Nat) :
    Fintype.card (finiteQubitDyckWordType k) =
      Nat.choose (2 * k) k - Nat.choose (2 * k) (k + 1) := by
  have hcat :
      (k + 1) * catalan k = Nat.choose (2 * k) k := by
    simpa [Nat.centralBinom] using
      succ_mul_catalan_eq_centralBinom k
  have hchoose :
      Nat.choose (2 * k) (k + 1) * (k + 1) =
        Nat.choose (2 * k) k * k := by
    have h := Nat.choose_succ_right_eq (2 * k) k
    simpa [show 2 * k - k = k by omega] using h
  have hmul :
      (k + 1) * (k * catalan k) =
        (k + 1) * Nat.choose (2 * k) (k + 1) := by
    calc
      (k + 1) * (k * catalan k) =
          k * ((k + 1) * catalan k) := by ring
      _ = k * Nat.choose (2 * k) k := by rw [hcat]
      _ = Nat.choose (2 * k) (k + 1) * (k + 1) := by
        simpa [Nat.mul_comm] using hchoose.symm
      _ = (k + 1) * Nat.choose (2 * k) (k + 1) := by
        rw [Nat.mul_comm]
  have hmul_cancel := Nat.mul_left_cancel (by omega) hmul
  have hsub :
      Nat.choose (2 * k) k - Nat.choose (2 * k) (k + 1) =
        catalan k := by
    have hsum :
        Nat.choose (2 * k) k = k * catalan k + catalan k := by
      calc
        Nat.choose (2 * k) k = (k + 1) * catalan k := hcat.symm
        _ = k * catalan k + catalan k := by rw [Nat.succ_mul]
    omega
  rw [finiteQubitDyckWordType_card, hsub]


/-! ### First-return endpoint of a Dyck word

Mathlib's `DyckWord.firstReturn` gives the first index at which the
prefix beginning at the initial `U` returns to equal numbers of
`U` and `D`. This is the outermost matching right endpoint in the
stack interpretation. The recursive matching of the interior and
exterior subwords is a subsequent step.
-/

/-- The right endpoint matched with the initial left endpoint of a
nonempty Dyck word, given by its first return. -/
def finiteQubitDyckWordOuterRightEndpoint (w : DyckWord) : Nat :=
  w.firstReturn

/-- The outer right endpoint is a valid position and is strictly
to the right of the initial left endpoint. -/
theorem finiteQubitDyckWordOuterRightEndpoint_bounds
    (w : DyckWord) (hw : w ≠ 0) :
    0 < finiteQubitDyckWordOuterRightEndpoint w ∧
      finiteQubitDyckWordOuterRightEndpoint w < w.toList.length := by
  exact ⟨DyckWord.firstReturn_pos hw,
    DyckWord.firstReturn_lt_length hw⟩

/-- The prefix ending at the outer right endpoint is balanced. -/
theorem finiteQubitDyckWordOuterRightEndpoint_balanced
    (w : DyckWord) (hw : w ≠ 0) :
    (w.toList.take (finiteQubitDyckWordOuterRightEndpoint w + 1)).count DyckStep.U =
      (w.toList.take (finiteQubitDyckWordOuterRightEndpoint w + 1)).count DyckStep.D := by
  exact DyckWord.count_take_firstReturn_add_one (p := w) hw

/-- No earlier nonempty prefix has returned to balance; its number
of U steps is strictly greater than its number of D steps. -/
theorem finiteQubitDyckWordOuterRightEndpoint_minimal
    (w : DyckWord) {i : Nat}
    (hi : i < finiteQubitDyckWordOuterRightEndpoint w) :
    (w.toList.take (i + 1)).count DyckStep.D <
      (w.toList.take (i + 1)).count DyckStep.U := by
  exact DyckWord.count_D_lt_count_U_of_lt_firstReturn (p := w) hi

/-- The initial position of a nonempty Dyck word is the left endpoint
(U) of the outermost matched pair. -/
theorem finiteQubitDyckWord_outer_left_endpoint
    (w : DyckWord) (hw : w ≠ 0) :
    w.toList.head (DyckWord.toList_ne_nil.mpr hw) = DyckStep.U := by
  exact DyckWord.head_eq_U w (DyckWord.toList_ne_nil.mpr hw)


/-! ### Recursive first-return decomposition of Dyck words

Mathlib's first-return decomposition splits a nonempty Dyck word as
`U`, an interior Dyck word, `D`, and an exterior Dyck word.
The interior and exterior are themselves Dyck words; both have
strictly smaller semilength. This is the recursive structural basis
for the eventual noncrossing matching construction.
-/

/-- The Dyck word strictly inside the initial pair determined by the
first return. -/
def finiteQubitDyckWordInsidePart (w : DyckWord) : DyckWord :=
  w.insidePart

/-- The Dyck word strictly after the initial pair determined by the
first return. -/
def finiteQubitDyckWordOutsidePart (w : DyckWord) : DyckWord :=
  w.outsidePart

/-- The first-return decomposition: a nonempty Dyck word is the
nesting of its interior part followed by its exterior part. -/
theorem finiteQubitDyckWord_firstReturn_decomposition
    (w : DyckWord) (hw : w ≠ 0) :
    (finiteQubitDyckWordInsidePart w).nest +
        finiteQubitDyckWordOutsidePart w = w := by
  exact DyckWord.nest_insidePart_add_outsidePart hw

/-- On the underlying step lists, the decomposition is
`U ++ interior ++ D ++ exterior`. -/
local notation "U" => DyckStep.U
local notation "D" => DyckStep.D

theorem finiteQubitDyckWord_firstReturn_list_decomposition
    (w : DyckWord) (hw : w ≠ 0) :
    [U] ++ (finiteQubitDyckWordInsidePart w).toList ++ [D] ++
        (finiteQubitDyckWordOutsidePart w).toList = w.toList := by
  have h := congrArg DyckWord.toList
    (finiteQubitDyckWord_firstReturn_decomposition w hw)
  change
    (finiteQubitDyckWordInsidePart w).nest.toList ++
      (finiteQubitDyckWordOutsidePart w).toList = w.toList at h
  simpa [DyckWord.nest, List.append_assoc] using h

/-- The semilengths of the interior and exterior parts add to the
original semilength minus the outer pair. -/
theorem finiteQubitDyckWord_firstReturn_semilength
    (w : DyckWord) (hw : w ≠ 0) :
    (finiteQubitDyckWordInsidePart w).semilength +
        (finiteQubitDyckWordOutsidePart w).semilength + 1 =
      w.semilength := by
  exact DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hw

/-- The interior part has strictly smaller semilength. -/
theorem finiteQubitDyckWord_insidePart_semilength_lt
    (w : DyckWord) (hw : w ≠ 0) :
    (finiteQubitDyckWordInsidePart w).semilength < w.semilength := by
  exact DyckWord.semilength_insidePart_lt hw

/-- The exterior part has strictly smaller semilength. -/
theorem finiteQubitDyckWord_outsidePart_semilength_lt
    (w : DyckWord) (hw : w ≠ 0) :
    (finiteQubitDyckWordOutsidePart w).semilength < w.semilength := by
  exact DyckWord.semilength_outsidePart_lt hw


/-! ### Strongly recursive pairing plan for Dyck words

This inductive plan records the recursive matching structure without
yet choosing concrete finite-index labels. A nonempty word contributes
its outer pair, and its interior and exterior are recursively planned.
The next construction step can turn these nested plans into a partner
involution on finite indices.
-/

/-- A recursive plan for the noncrossing matching encoded by a Dyck
word. The `pair` constructor records the outer pair and plans for its
interior and exterior Dyck words. -/
inductive FiniteQubitDyckPairingPlan : DyckWord → Type
  | empty : FiniteQubitDyckPairingPlan 0
  | pair {w : DyckWord} (hw : w ≠ 0)
      (inside :
        FiniteQubitDyckPairingPlan
          (finiteQubitDyckWordInsidePart w))
      (outside :
        FiniteQubitDyckPairingPlan
          (finiteQubitDyckWordOutsidePart w)) :
      FiniteQubitDyckPairingPlan w

/-- Every Dyck word admits a recursive first-return pairing plan.
The proof is by strong induction on semilength, using the strict
semilength decrease of both pieces. This is a structural plan; it
does not yet assert a concrete finite-index partner map. -/
theorem finiteQubitDyckWord_exists_pairingPlan
    (w : DyckWord) : Nonempty (FiniteQubitDyckPairingPlan w) := by
  have hmain : ∀ n : Nat, ∀ v : DyckWord,
      v.semilength = n →
        Nonempty (FiniteQubitDyckPairingPlan v) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro v hv
        by_cases hzero : v = 0
        · subst v
          exact ⟨FiniteQubitDyckPairingPlan.empty⟩
        · have hinsize :
              (finiteQubitDyckWordInsidePart v).semilength < n := by
              rw [← hv]
              exact finiteQubitDyckWord_insidePart_semilength_lt v hzero
          have houtsize :
              (finiteQubitDyckWordOutsidePart v).semilength < n := by
              rw [← hv]
              exact finiteQubitDyckWord_outsidePart_semilength_lt v hzero
          obtain ⟨hin⟩ := ih _ hinsize
            (finiteQubitDyckWordInsidePart v) rfl
          obtain ⟨hout⟩ := ih _ houtsize
            (finiteQubitDyckWordOutsidePart v) rfl
          exact ⟨FiniteQubitDyckPairingPlan.pair hzero hin hout⟩
  exact hmain w.semilength w rfl

 
/-! ### Concrete recursive list of matching pairs

The plan can now be read as a list of natural-number endpoint pairs.
The outer pair is (0, firstReturn); the interior plan is shifted by
one position, and the exterior plan is shifted past the interior and
the closing D. The list is expressed in local word coordinates; the
next step is to package its endpoints as Fin indices and prove the
partition/involution properties.
-/

/-- Shift both endpoints of every pair by a fixed natural offset. -/
def finiteQubitDyckPairingShiftPairs (d : Nat)
    (ps : List (Nat × Nat)) : List (Nat × Nat) :=
  ps.map (fun p => (p.1 + d, p.2 + d))

/-- The ordered endpoint pairs recursively specified by a pairing
plan, in the coordinate system of the whole Dyck word. -/
def FiniteQubitDyckPairingPlan.pairs :
    {w : DyckWord} → FiniteQubitDyckPairingPlan w →
      List (Nat × Nat)
  | _, .empty => []
  | w, .pair _ inside outside =>
      let insideWord := finiteQubitDyckWordInsidePart w
      let outsideWord := finiteQubitDyckWordOutsidePart w
      [(0, insideWord.toList.length + 1)] ++
        finiteQubitDyckPairingShiftPairs 1
          (FiniteQubitDyckPairingPlan.pairs inside) ++
        finiteQubitDyckPairingShiftPairs
          (insideWord.toList.length + 2)
          (FiniteQubitDyckPairingPlan.pairs outside)

/-- The outermost first-return pair is present in the pair list
generated by every nonempty pairing plan. -/
theorem finiteQubitDyckPairingPlan_outer_pair_mem
    {w : DyckWord} (hw : w ≠ 0)
    (p : FiniteQubitDyckPairingPlan w) :
    (0, (finiteQubitDyckWordInsidePart w).toList.length + 1)
      ∈ p.pairs := by
  cases p with
  | empty =>
      exact (hw rfl).elim
  | pair h inside outside =>
      simp [FiniteQubitDyckPairingPlan.pairs,
        finiteQubitDyckPairingShiftPairs]


/-! ### Size and endpoint bounds for the recursive pair list

These lemmas certify that the recursive list has exactly one pair
per semilength unit and that every endpoint lies in the coordinate
interval occupied by the word. They do not yet prove disjointness of
the endpoints.
-/

/-- The recursive pair list contains exactly one pair per matched
U-D pair of the Dyck word. -/
theorem finiteQubitDyckPairingPlan_pairs_length
    {w : DyckWord} (p : FiniteQubitDyckPairingPlan w) :
    p.pairs.length = w.semilength := by
  induction p with
  | empty =>
      simp [FiniteQubitDyckPairingPlan.pairs]
  | @pair w hw inside outside ihInside ihOutside =>
      have hsemi :=
        finiteQubitDyckWord_firstReturn_semilength w hw
      simp [FiniteQubitDyckPairingPlan.pairs,
        finiteQubitDyckPairingShiftPairs, ihInside, ihOutside]
      omega

/-- Every endpoint in the pair list is a valid position of the
underlying Dyck word. -/
theorem finiteQubitDyckPairingPlan_pairs_endpoint_lt_length
    {w : DyckWord} (p : FiniteQubitDyckPairingPlan w) :
    ∀ q ∈ p.pairs,
      q.1 < w.toList.length ∧ q.2 < w.toList.length := by
  induction p with
  | empty =>
      simp [FiniteQubitDyckPairingPlan.pairs]
  | @pair w hw inside outside ihInside ihOutside =>
      have hlen :=
        congrArg List.length
          (finiteQubitDyckWord_firstReturn_list_decomposition
            w hw)
      simp only [List.length_append, List.length_cons,
        List.length_nil] at hlen
      let insideWord := finiteQubitDyckWordInsidePart w
      let outsideWord := finiteQubitDyckWordOutsidePart w
      have hparts :
          w.toList.length =
            insideWord.toList.length + outsideWord.toList.length + 2 := by
        simp only [insideWord, outsideWord] at hlen ⊢
        omega
      intro q hq
      change q ∈ [(0, (finiteQubitDyckWordInsidePart w).toList.length + 1)] ++
        ((inside.pairs.map (fun r => (r.1 + 1, r.2 + 1))) ++
        (outside.pairs.map
          (fun r => (r.1 + (insideWord.toList.length + 2),
            r.2 + (insideWord.toList.length + 2))))) at hq
      rcases List.mem_append.mp hq with houter | hrest
      · have hqeq : q = (0, insideWord.toList.length + 1) :=
          List.mem_singleton.mp houter
        subst q
        constructor <;> simp <;> omega
      · rcases List.mem_append.mp hrest with hinside | houtside
        · obtain ⟨r, hr, hqr⟩ := List.mem_map.mp hinside
          have hrange := ihInside r hr
          rcases hrange with ⟨hr1, hr2⟩
          have hq1 : q.1 = r.1 + 1 :=
            (congrArg Prod.fst hqr).symm
          have hq2 : q.2 = r.2 + 1 :=
            (congrArg Prod.snd hqr).symm
          constructor
          · rw [hq1]
            omega
          · rw [hq2]
            omega
        · obtain ⟨r, hr, hqr⟩ := List.mem_map.mp houtside
          have hrange := ihOutside r hr
          rcases hrange with ⟨hr1, hr2⟩
          have hq1 : q.1 =
              r.1 + (insideWord.toList.length + 2) :=
            (congrArg Prod.fst hqr).symm
          have hq2 : q.2 =
              r.2 + (insideWord.toList.length + 2) :=
            (congrArg Prod.snd hqr).symm
          have hbound1 :
              r.1 + (insideWord.toList.length + 2) < w.toList.length := by
            rw [hparts]
            have hr1' : r.1 < outsideWord.toList.length := by
              simpa [outsideWord] using hr1
            omega
          have hbound2 :
              r.2 + (insideWord.toList.length + 2) < w.toList.length := by
            rw [hparts]
            have hr2' : r.2 < outsideWord.toList.length := by
              simpa [outsideWord] using hr2
            omega
          constructor
          · rw [hq1]
            exact hbound1
          · rw [hq2]
            exact hbound2


/-! ### Total number of endpoints in the recursive pair list

Each pair contributes its two endpoints to the flattened endpoint list.
The following count uses the already established pair-list length.
This addition is source-level work and remains UNVERIFIED until the
user's Lean 4.19.0 / Mathlib 4.19.0 build.
-/

/-- Flatten the ordered pair list into the list of all endpoints,
retaining multiplicity. -/
def FiniteQubitDyckPairingPlan.endpoints
    {w : DyckWord} (p : FiniteQubitDyckPairingPlan w) : List Nat :=
  p.pairs.flatMap (fun q => [q.1, q.2])

/-- The endpoint list has twice as many entries as the semilength.
This counts multiplicity; distinctness of endpoints is a separate
property not asserted here. UNVERIFIED: pending the user's build. -/
theorem finiteQubitDyckPairingPlan_endpoints_length
    {w : DyckWord} (p : FiniteQubitDyckPairingPlan w) :
    p.endpoints.length = 2 * w.semilength := by
  have hlen : ∀ ps : List (Nat × Nat),
      (ps.flatMap (fun q => [q.1, q.2])).length = 2 * ps.length := by
    intro ps
    induction ps with
    | nil => simp
    | cons q qs ih =>
        simp only [List.flatMap_cons, List.length_append,
          List.length_cons, List.length_nil]
        omega
  calc
    p.endpoints.length = 2 * p.pairs.length := by
      simpa [FiniteQubitDyckPairingPlan.endpoints] using hlen p.pairs
    _ = 2 * w.semilength := by
      rw [finiteQubitDyckPairingPlan_pairs_length]


/-! ### Disjointness of the recursively shifted endpoint lists

The interior endpoints are shifted by one and lie strictly before
the outer closing endpoint. The exterior endpoints are shifted past
the interior word and the closing endpoint. Thus the two recursive
endpoint lists occupy disjoint intervals. This is source-level work
and remains UNVERIFIED until the user's Lean 4.19.0 / Mathlib 4.19.0
build.
-/

/-- Every endpoint of a recursive plan is below the length of its
Dyck word. -/
theorem finiteQubitDyckPairingPlan_endpoints_lt_length
    {w : DyckWord} (p : FiniteQubitDyckPairingPlan w) :
    ∀ x ∈ p.endpoints, x < w.toList.length := by
  intro x hx
  rcases List.mem_flatMap.mp hx with ⟨q, hq, hxq⟩
  have hq' :=
    finiteQubitDyckPairingPlan_pairs_endpoint_lt_length p q hq
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at hxq
  rcases hxq with hleft | hright
  · rw [hleft]
    exact hq'.1
  · rw [hright]
    exact hq'.2

/-- After their prescribed shifts, the interior and exterior
endpoint lists are disjoint. The interior endpoints are at most the
interior word length, while every exterior endpoint is at least two
more than that length. UNVERIFIED: pending the user's build. -/
theorem finiteQubitDyckPairingPlan_inside_outside_endpoints_disjoint
    {w : DyckWord} (hw : w ≠ 0)
    (inside : FiniteQubitDyckPairingPlan
      (finiteQubitDyckWordInsidePart w))
    (outside : FiniteQubitDyckPairingPlan
      (finiteQubitDyckWordOutsidePart w)) :
    ∀ x,
      x ∈ inside.endpoints.map (fun a => a + 1) →
      x ∉ outside.endpoints.map
        (fun a => a +
          (finiteQubitDyckWordInsidePart w).toList.length + 2) := by
  intro x hxIn hxOut
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hxIn
  obtain ⟨b, hb, hbx⟩ := List.mem_map.mp hxOut
  have haBound :=
    finiteQubitDyckPairingPlan_endpoints_lt_length inside a ha
  omega


/-! ### Duplicate-free endpoint list

The proof uses induction on the recursive pairing plan. The induction
hypotheses give duplicate-free endpoint lists for the interior and
exterior. Injective shifts preserve that property; the interval bounds
and the interior/exterior disjointness lemma separate the two lists
and the outer pair. UNVERIFIED: pending the user's Lean build.
-/

/-- An injective map preserves duplicate-freeness of a list. -/
theorem finiteQubitList_nodup_map_of_injective
    {alpha beta : Type} {f : alpha -> beta} :
    Function.Injective f -> forall xs : List alpha,
      xs.Nodup -> (xs.map f).Nodup := by
  intro hf xs hxs
  induction xs with
  | nil =>
      simp
  | cons a xs ih =>
      rcases List.nodup_cons.mp hxs with ⟨ha, hxs⟩
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hxs⟩
      intro hmem
      obtain ⟨b, hb, hEq⟩ := List.mem_map.mp hmem
      apply ha
      have hab : a = b := hf hEq.symm
      exact hab ▸ hb

/-- Concatenating two duplicate-free lists with disjoint membership
preserves duplicate-freeness. -/
theorem finiteQubitList_nodup_append_of_disjoint
    {alpha : Type} {xs ys : List alpha}
    (hxs : xs.Nodup) (hys : ys.Nodup)
    (hdis : forall a, a ∈ xs -> a ∉ ys) :
    (xs ++ ys).Nodup := by
  induction xs with
  | nil =>
      exact hys
  | cons a xs ih =>
      simp only [List.nodup_cons] at hxs
      change (a :: (xs ++ ys)).Nodup
      simp only [List.nodup_cons]
      rcases hxs with ⟨ha, hxs⟩
      have hdis' : ∀ x, x ∈ xs → x ∉ ys := by
        intro x hx
        exact hdis x (by simp [hx])
      refine ⟨?_, ih hxs hdis'⟩
      intro hmem
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact ha hmem
      · exact hdis a (by simp) hmem

/-- The complete endpoint list of every recursive Dyck pairing plan
contains each position exactly once. UNVERIFIED: pending the user's
Lean 4.19.0 / Mathlib 4.19.0 build. -/
theorem finiteQubitDyckPairingPlan_endpoints_nodup
    {w : DyckWord} (p : FiniteQubitDyckPairingPlan w) :
    p.endpoints.Nodup := by
  induction p with
  | empty =>
      simp [FiniteQubitDyckPairingPlan.endpoints,
        FiniteQubitDyckPairingPlan.pairs]
  | @pair w hw inside outside ihInside ihOutside =>
      let insideWord := finiteQubitDyckWordInsidePart w
      let outsideWord := finiteQubitDyckWordOutsidePart w
      let L := insideWord.toList.length
      have hInsideBound :
          forall a, a ∈ inside.endpoints ->
            a < insideWord.toList.length :=
        finiteQubitDyckPairingPlan_endpoints_lt_length inside
      have hOutsideBound :
          forall b, b ∈ outside.endpoints ->
            b < outsideWord.toList.length :=
        finiteQubitDyckPairingPlan_endpoints_lt_length outside
      have hInsideShift :
          (inside.endpoints.map (fun a => a + 1)).Nodup := by
        apply finiteQubitList_nodup_map_of_injective
          (f := fun a : Nat => a + 1)
        · intro a b hab
          change a + 1 = b + 1 at hab
          exact Nat.add_right_cancel hab
        · exact ihInside
      have hOutsideShift :
          (outside.endpoints.map (fun a => a + L + 2)).Nodup := by
        apply finiteQubitList_nodup_map_of_injective
          (f := fun a : Nat => a + L + 2)
        · intro a b hab
          change a + L + 2 = b + L + 2 at hab
          have hab' : a + (L + 2) = b + (L + 2) := by
            simpa [Nat.add_assoc] using hab
          exact Nat.add_right_cancel hab'
        · exact ihOutside
      have hInnerOuterDisjoint :
          forall x, x ∈ inside.endpoints.map (fun a => a + 1) ->
            x ∉ outside.endpoints.map (fun a => a + L + 2) := by
        intro x hxIn hxOut
        simpa [insideWord, L] using
          finiteQubitDyckPairingPlan_inside_outside_endpoints_disjoint
            hw inside outside x hxIn hxOut
      have hInnerOuter :
          (inside.endpoints.map (fun a => a + 1) ++
            outside.endpoints.map (fun a => a + L + 2)).Nodup :=
        finiteQubitList_nodup_append_of_disjoint
          hInsideShift hOutsideShift hInnerOuterDisjoint
      have hOuterDisjoint :
          forall x, x ∈ [0, L + 1] ->
            x ∉ (inside.endpoints.map (fun a => a + 1) ++
              outside.endpoints.map (fun a => a + L + 2)) := by
        intro x hxOuter hxRest
        have hxOuter' : x = 0 ∨ x = L + 1 := by
          simpa using hxOuter
        rcases hxOuter' with hzero | hlast
        · subst x
          rcases List.mem_append.mp hxRest with hIn | hOut
          · obtain ⟨a, ha, hax⟩ := List.mem_map.mp hIn
            have hbound := hInsideBound a ha
            omega
          · obtain ⟨b, hb, hbx⟩ := List.mem_map.mp hOut
            have hbound := hOutsideBound b hb
            omega
        · subst x
          rcases List.mem_append.mp hxRest with hIn | hOut
          · obtain ⟨a, ha, hax⟩ := List.mem_map.mp hIn
            have hbound := hInsideBound a ha
            omega
          · obtain ⟨b, hb, hbx⟩ := List.mem_map.mp hOut
            have hbound := hOutsideBound b hb
            omega
      have hAll :
          ([0, L + 1] ++
            (inside.endpoints.map (fun a => a + 1) ++
              outside.endpoints.map (fun a => a + L + 2))).Nodup := by
        exact finiteQubitList_nodup_append_of_disjoint
          (by simp) hInnerOuter hOuterDisjoint
      have hdecomp :
          (FiniteQubitDyckPairingPlan.pair hw inside outside).endpoints =
            [0, L + 1] ++
              (inside.endpoints.map (fun a => a + 1) ++
                outside.endpoints.map (fun a => a + L + 2)) := by
        simp [FiniteQubitDyckPairingPlan.endpoints,
          FiniteQubitDyckPairingPlan.pairs,
          finiteQubitDyckPairingShiftPairs, insideWord, L,
          List.flatMap_append, List.flatMap_map, List.flatMap,
          List.map_append, List.map_map, List.map_cons, List.map_nil,
          Function.comp_def, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      rw [hdecomp]
      exact hAll


/-! ### Exhaustiveness of the endpoint list

Together with duplicate-freeness and the endpoint bounds, the length
calculation shows that the endpoint list contains every position in
the interval of length twice the semilength. This is the finite
partition statement needed before defining the partner involution.
UNVERIFIED: pending the user's Lean 4.19.0 / Mathlib 4.19.0 build.
-/

/-- The finite set of endpoints is exactly the full interval of
positions of the Dyck word. UNVERIFIED: pending the user's build. -/
theorem finiteQubitDyckPairingPlan_endpoints_toFinset
    {w : DyckWord} (p : FiniteQubitDyckPairingPlan w) :
    p.endpoints.toFinset = Finset.range (2 * w.semilength) := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [List.mem_toFinset] at hx
    exact Finset.mem_range.mpr
      (by
        have hbound := finiteQubitDyckPairingPlan_endpoints_lt_length p x hx
        -- A Dyck word has twice its semilength many steps.
        have hword : w.toList.length = 2 * w.semilength := by
          simpa using
            (DyckWord.two_mul_semilength_eq_length (p := w)).symm
        omega)
  · rw [Finset.card_range]
    rw [← finiteQubitDyckPairingPlan_endpoints_length p]
    exact le_of_eq (List.toFinset_card_of_nodup
      (finiteQubitDyckPairingPlan_endpoints_nodup p)).symm

/-- Every index in the interval [0, 2k) occurs in the endpoint list.
Since the endpoint list is Nodup, it occurs exactly once.
UNVERIFIED: pending the user's build. -/
theorem finiteQubitDyckPairingPlan_every_index_once
    {w : DyckWord} (p : FiniteQubitDyckPairingPlan w)
    (i : Nat) (hi : i < 2 * w.semilength) :
    ∃! x, x ∈ p.endpoints ∧ x = i := by
  have hmem : i ∈ p.endpoints := by
    have hset := finiteQubitDyckPairingPlan_endpoints_toFinset p
    have : i ∈ p.endpoints.toFinset := by
      rw [hset]
      exact Finset.mem_range.mpr hi
    simpa only [List.mem_toFinset] using this
  refine ⟨i, ⟨hmem, rfl⟩, ?_⟩
  intro x hx
  exact hx.2


/-! ### A chosen partner for every finite position

Every position occurs as an endpoint of a unique occurrence in the
flattened endpoint list. Choosing a pair containing that position
therefore gives its other endpoint. The definition below uses
classical choice. The existence and endpoint characterization are
source-level work; the involution laws remain a subsequent proof
obligation. UNVERIFIED: pending the user's Lean 4.19.0 / Mathlib 4.19.0
build.
-/

/-- A pair contains a position when the position is one of its
two endpoints. -/
def finiteQubitDyckPairContains
    (q : Nat × Nat) (i : Nat) : Prop :=
  q.1 = i ∨ q.2 = i

/-- Every position in the interval is contained in at least one
pair of the recursive pairing plan. -/
theorem finiteQubitDyckPairingPlan_exists_pair_containing
    {w : DyckWord} (p : FiniteQubitDyckPairingPlan w)
    (i : Nat) (hi : i < 2 * w.semilength) :
    ∃ q, q ∈ p.pairs ∧ finiteQubitDyckPairContains q i := by
  have hmem : i ∈ p.endpoints := by
    have hset := finiteQubitDyckPairingPlan_endpoints_toFinset p
    have hmem' : i ∈ p.endpoints.toFinset := by
      rw [hset]
      exact Finset.mem_range.mpr hi
    simpa only [List.mem_toFinset] using hmem'
  obtain ⟨q, hq, hqi⟩ := List.mem_flatMap.mp hmem
  refine ⟨q, hq, ?_⟩
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at hqi
  rcases hqi with hleft | hright
  · exact Or.inl hleft.symm
  · exact Or.inr hright.symm

/-- Every recursively constructed pair is oriented from its smaller
endpoint to its larger endpoint. UNVERIFIED: pending the user's build. -/
theorem finiteQubitDyckPairingPlan_pairs_ordered
    {w : DyckWord} (p : FiniteQubitDyckPairingPlan w) :
    ∀ q ∈ p.pairs, q.1 < q.2 := by
  induction p with
  | empty =>
      simp [FiniteQubitDyckPairingPlan.pairs]
  | @pair w hw inside outside ihInside ihOutside =>
      let insideWord := finiteQubitDyckWordInsidePart w
      let L := insideWord.toList.length
      intro q hq
      change q ∈ [(0, L + 1)] ++
        ((inside.pairs.map (fun r => (r.1 + 1, r.2 + 1))) ++
        (outside.pairs.map (fun r => (r.1 + (L + 2), r.2 + (L + 2))))) at hq
      rcases List.mem_append.mp hq with houter | hrest
      · have hqeq : q = (0, L + 1) := List.mem_singleton.mp houter
        subst q
        simp
      · rcases List.mem_append.mp hrest with hinside | houtside
        · obtain ⟨r, hr, hqr⟩ := List.mem_map.mp hinside
          have hord := ihInside r hr
          have hleft : q.1 = r.1 + 1 :=
            (congrArg Prod.fst hqr).symm
          have hright : q.2 = r.2 + 1 :=
            (congrArg Prod.snd hqr).symm
          rw [hleft, hright]
          omega
        · obtain ⟨r, hr, hqr⟩ := List.mem_map.mp houtside
          have hord := ihOutside r hr
          have hleft : q.1 = r.1 + (L + 2) :=
            (congrArg Prod.fst hqr).symm
          have hright : q.2 = r.2 + (L + 2) :=
            (congrArg Prod.snd hqr).symm
          rw [hleft, hright]
          omega


/-- A classically selected pair containing the given position. -/
noncomputable def finiteQubitDyckPairingPlan_chosenPair
    {w : DyckWord} (p : FiniteQubitDyckPairingPlan w)
    (i : Fin (2 * w.semilength)) : Nat × Nat :=
  Classical.choose
    (finiteQubitDyckPairingPlan_exists_pair_containing
      p i.1 i.2)

/-- The selected pair really occurs in the plan and contains i. -/
theorem finiteQubitDyckPairingPlan_chosenPair_spec
    {w : DyckWord} (p : FiniteQubitDyckPairingPlan w)
    (i : Fin (2 * w.semilength)) :
    finiteQubitDyckPairingPlan_chosenPair p i ∈ p.pairs ∧
      finiteQubitDyckPairContains
        (finiteQubitDyckPairingPlan_chosenPair p i) i.1 :=
  Classical.choose_spec
    (finiteQubitDyckPairingPlan_exists_pair_containing
      p i.1 i.2)

/-- The partner of i is the other endpoint of its selected pair.
The selected pair is oriented as in the recursive pair list. -/
noncomputable def finiteQubitDyckPairingPlan_partner
    {w : DyckWord} (p : FiniteQubitDyckPairingPlan w)
    (i : Fin (2 * w.semilength)) : Fin (2 * w.semilength) :=
  let q := finiteQubitDyckPairingPlan_chosenPair p i
  ⟨if q.1 = i.1 then q.2 else q.1,
    by
      have hq := finiteQubitDyckPairingPlan_chosenPair_spec p i
      have hbound :=
        finiteQubitDyckPairingPlan_pairs_endpoint_lt_length p q hq.1
      have hword :
          w.toList.length = 2 * w.semilength := by
        simpa using
          (DyckWord.two_mul_semilength_eq_length (p := w)).symm
      have hord := finiteQubitDyckPairingPlan_pairs_ordered p q hq.1
      have hlt : (if q.1 = i.1 then q.2 else q.1) < 2 * w.semilength := by
        rcases hq.2 with hleft | hright
        · rw [if_pos hleft]
          simpa [← hword] using hbound.2
        · have hneq : q.1 ≠ i.1 := by
            intro heq
            rw [heq, hright] at hord
            omega
          rw [if_neg hneq]
          simpa [← hword] using hbound.1
      exact hlt⟩

/-- The selected partner is precisely the opposite endpoint of the
selected pair. UNVERIFIED: pending the user's build. -/
theorem finiteQubitDyckPairingPlan_partner_is_other_endpoint
    {w : DyckWord} (p : FiniteQubitDyckPairingPlan w)
    (i : Fin (2 * w.semilength)) :
    let q := finiteQubitDyckPairingPlan_chosenPair p i
    (q.1 = i.1 ∧
      (finiteQubitDyckPairingPlan_partner p i).1 = q.2) ∨
    (q.2 = i.1 ∧
      (finiteQubitDyckPairingPlan_partner p i).1 = q.1) := by
  dsimp [finiteQubitDyckPairingPlan_partner]
  have hq := finiteQubitDyckPairingPlan_chosenPair_spec p i
  have hord :=
    finiteQubitDyckPairingPlan_pairs_ordered p
      (finiteQubitDyckPairingPlan_chosenPair p i) hq.1
  rcases hq.2 with hleft | hright
  · left
    exact ⟨hleft, by simp [hleft]⟩
  · right
    have hneq :
        (finiteQubitDyckPairingPlan_chosenPair p i).1 ≠ i.1 := by
      intro heq
      rw [heq, hright] at hord
      omega
    exact ⟨hright, by
      simp [finiteQubitDyckPairingPlan_partner, hneq]⟩


/-- The chosen partner is never the original position, since every
pair in the plan has strictly increasing endpoints. -/
theorem finiteQubitDyckPairingPlan_partner_ne_self
    {w : DyckWord} (p : FiniteQubitDyckPairingPlan w)
    (i : Fin (2 * w.semilength)) :
    (finiteQubitDyckPairingPlan_partner p i).1 ≠ i.1 := by
  let q := finiteQubitDyckPairingPlan_chosenPair p i
  have hqmem := (finiteQubitDyckPairingPlan_chosenPair_spec p i).1
  have hord := finiteQubitDyckPairingPlan_pairs_ordered p q hqmem
  have hother :=
    finiteQubitDyckPairingPlan_partner_is_other_endpoint p i
  dsimp [q] at hother
  rcases hother with ⟨hleft, hpartner⟩ | ⟨hright, hpartner⟩
  · intro h
    have hq2 : q.2 = i.1 := hpartner.symm.trans h
    rw [hleft, hq2] at hord
    omega
  · intro h
    have hq1 : q.1 = i.1 := hpartner.symm.trans h
    rw [hq1, hright] at hord
    omega

/-! ### Uniqueness of the pair containing an endpoint

The endpoint list is duplicate-free. Its flattened-pair representation
therefore prevents two distinct pair entries from sharing an endpoint.
-/

/-- In a duplicate-free flatMap, an element cannot come from two
different source entries. -/
theorem finiteQubitList_mem_flatMap_unique
    {α β : Type*} (xs : List α) (f : α → List β)
    (hn : (xs.flatMap f).Nodup)
    {a b : α} (ha : a ∈ xs) (hb : b ∈ xs)
    {x : β} (hxa : x ∈ f a) (hxb : x ∈ f b) :
    a = b := by
  induction xs generalizing a b x with
  | nil =>
      simp at ha
  | cons c cs ih =>
      simp only [List.mem_cons] at ha hb
      have happend : (f c ++ cs.flatMap f).Nodup := by
        simpa [List.flatMap_cons] using hn
      rcases List.nodup_append.mp happend with
        ⟨_hhead, htail, hdisjoint⟩
      rcases ha with hac | hac
      · subst a
        rcases hb with hbc | hbc
        · subst b
          rfl
        · have hleft : x ∈ f c := hxa
          have hright : x ∈ cs.flatMap f :=
            List.mem_flatMap.mpr ⟨b, hbc, hxb⟩
          exact False.elim (hdisjoint hleft hright)
      · rcases hb with hbc | hbc
        · subst b
          have hleft : x ∈ f c := hxb
          have hright : x ∈ cs.flatMap f :=
            List.mem_flatMap.mpr ⟨a, hac, hxa⟩
          exact False.elim (hdisjoint hleft hright)
        · exact ih htail hac hbc hxa hxb

/-- Any two pairs in the plan that contain the same endpoint are
equal. This follows from Nodup of the complete endpoint list. -/
theorem finiteQubitDyckPairingPlan_pair_containing_unique
    {w : DyckWord} (p : FiniteQubitDyckPairingPlan w)
    {q r : Nat × Nat}
    (hq : q ∈ p.pairs) (hr : r ∈ p.pairs)
    {i : Nat}
    (hqi : finiteQubitDyckPairContains q i)
    (hri : finiteQubitDyckPairContains r i) :
    q = r := by
  have hflat :
      (p.pairs.flatMap (fun s => [s.1, s.2])).Nodup := by
    simpa [FiniteQubitDyckPairingPlan.endpoints] using
      finiteQubitDyckPairingPlan_endpoints_nodup p
  apply finiteQubitList_mem_flatMap_unique
    (xs := p.pairs) (f := fun s => [s.1, s.2]) hflat hq hr
  · simpa [finiteQubitDyckPairContains, eq_comm] using hqi
  · simpa [finiteQubitDyckPairContains, eq_comm] using hri

/-- The partner operation is an involution: applying it twice returns
the original endpoint. Uniqueness of the pair containing an endpoint
identifies the second selected pair with the first one. -/
theorem finiteQubitDyckPairingPlan_partner_involutive
    {w : DyckWord} (p : FiniteQubitDyckPairingPlan w)
    (i : Fin (2 * w.semilength)) :
    finiteQubitDyckPairingPlan_partner p
      (finiteQubitDyckPairingPlan_partner p i) = i := by
  let q := finiteQubitDyckPairingPlan_chosenPair p i
  let j := finiteQubitDyckPairingPlan_partner p i
  have hqmem : q ∈ p.pairs :=
    (finiteQubitDyckPairingPlan_chosenPair_spec p i).1
  have hqj : finiteQubitDyckPairContains q j.1 := by
    have hother :=
      finiteQubitDyckPairingPlan_partner_is_other_endpoint p i
    dsimp [j, q] at hother ⊢
    rcases hother with ⟨_hleft, hj⟩ | ⟨_hright, hj⟩
    · exact Or.inr hj.symm
    · exact Or.inl hj.symm
  have hchosen :
      finiteQubitDyckPairingPlan_chosenPair p j = q :=
    finiteQubitDyckPairingPlan_pair_containing_unique
      p
      (finiteQubitDyckPairingPlan_chosenPair_spec p j).1
      hqmem
      (finiteQubitDyckPairingPlan_chosenPair_spec p j).2
      hqj
  have hord := finiteQubitDyckPairingPlan_pairs_ordered p q hqmem
  have hother :=
    finiteQubitDyckPairingPlan_partner_is_other_endpoint p i
  apply Fin.ext
  rcases hother with ⟨hleft, hj⟩ | ⟨hright, hj⟩
  · have hneq : q.1 ≠ j.1 := by
      intro heq
      rw [hj] at heq
      exact (Nat.ne_of_lt hord) heq
    change
      (if (finiteQubitDyckPairingPlan_chosenPair p j).1 = j.1
        then (finiteQubitDyckPairingPlan_chosenPair p j).2
        else (finiteQubitDyckPairingPlan_chosenPair p j).1) = i.1
    rw [hchosen]
    rw [if_neg hneq]
    exact hleft
  · have hq1j : q.1 = j.1 := hj.symm
    change
      (if (finiteQubitDyckPairingPlan_chosenPair p j).1 = j.1
        then (finiteQubitDyckPairingPlan_chosenPair p j).2
        else (finiteQubitDyckPairingPlan_chosenPair p j).1) = i.1
    rw [hchosen]
    rw [if_pos hq1j]
    exact hright


/-! ### Noncrossing property of the recursively constructed pairing

The recursive first-return construction places all interior pairs strictly
inside the outer pair, all exterior pairs strictly after it, and separates
the interior and exterior intervals. The following theorem records the
resulting noncrossing property. UNVERIFIED: pending the user's Lean build.
-/

/-- Two ordered endpoint pairs cross when their endpoints strictly
interleave in either order. -/
def finiteQubitDyckPairs_cross
    (q r : Nat × Nat) : Prop :=
  (q.1 < r.1 ∧ r.1 < q.2 ∧ q.2 < r.2) ∨
  (r.1 < q.1 ∧ q.1 < r.2 ∧ r.2 < q.2)

/-- The pairs in a recursive Dyck pairing plan are noncrossing.
UNVERIFIED: pending the user's Lean 4.19.0 / Mathlib 4.19.0 build. -/
theorem finiteQubitDyckPairingPlan_pairs_noncrossing
    {w : DyckWord} (p : FiniteQubitDyckPairingPlan w) :
    ∀ q ∈ p.pairs, ∀ r ∈ p.pairs,
      ¬ finiteQubitDyckPairs_cross q r := by
  induction p with
  | empty =>
      simp [FiniteQubitDyckPairingPlan.pairs]
  | @pair w hw inside outside ihInside ihOutside =>
      let insideWord := finiteQubitDyckWordInsidePart w
      let outsideWord := finiteQubitDyckWordOutsidePart w
      let L := insideWord.toList.length
      have hInsideBound :
          ∀ a ∈ inside.pairs,
            a.1 < insideWord.toList.length ∧
              a.2 < insideWord.toList.length :=
        finiteQubitDyckPairingPlan_pairs_endpoint_lt_length inside
      have hOutsideBound :
          ∀ b ∈ outside.pairs,
            b.1 < outsideWord.toList.length ∧
              b.2 < outsideWord.toList.length :=
        finiteQubitDyckPairingPlan_pairs_endpoint_lt_length outside
      intro q hq r hr
      have hqCases :
          q = (0, L + 1) ∨
            (∃ a ∈ inside.pairs,
              (a.1 + 1, a.2 + 1) = q) ∨
            (∃ b ∈ outside.pairs,
              (b.1 + (L + 2), b.2 + (L + 2)) = q) := by
        change q ∈ [(0, L + 1)] ++
          ((inside.pairs.map (fun a => (a.1 + 1, a.2 + 1))) ++
          (outside.pairs.map (fun b =>
            (b.1 + (L + 2), b.2 + (L + 2))))) at hq
        rcases List.mem_append.mp hq with houter | hrest
        · exact Or.inl (List.mem_singleton.mp houter)
        · rcases List.mem_append.mp hrest with hinside | houtside
          · obtain ⟨a, ha, hqa⟩ := List.mem_map.mp hinside
            exact Or.inr (Or.inl ⟨a, ha, hqa⟩)
          · obtain ⟨b, hb, hqb⟩ := List.mem_map.mp houtside
            exact Or.inr (Or.inr ⟨b, hb, hqb⟩)
      have hrCases :
          r = (0, L + 1) ∨
            (∃ a ∈ inside.pairs,
              (a.1 + 1, a.2 + 1) = r) ∨
            (∃ b ∈ outside.pairs,
              (b.1 + (L + 2), b.2 + (L + 2)) = r) := by
        change r ∈ [(0, L + 1)] ++
          ((inside.pairs.map (fun a => (a.1 + 1, a.2 + 1))) ++
          (outside.pairs.map (fun b =>
            (b.1 + (L + 2), b.2 + (L + 2))))) at hr
        rcases List.mem_append.mp hr with houter | hrest
        · exact Or.inl (List.mem_singleton.mp houter)
        · rcases List.mem_append.mp hrest with hinside | houtside
          · obtain ⟨a, ha, hqa⟩ := List.mem_map.mp hinside
            exact Or.inr (Or.inl ⟨a, ha, hqa⟩)
          · obtain ⟨b, hb, hqb⟩ := List.mem_map.mp houtside
            exact Or.inr (Or.inr ⟨b, hb, hqb⟩)
      rcases hqCases with hqOuter | hqInside | hqOutside
      · rcases hrCases with hrOuter | hrInside | hrOutside
        · subst q
          subst r
          simp [finiteQubitDyckPairs_cross]
        · obtain ⟨a, ha, hqa⟩ := hrInside
          have hb := hInsideBound a ha
          rw [hqOuter, ← hqa]
          simp only [finiteQubitDyckPairs_cross]
          dsimp [insideWord, L] at *
          omega
        · obtain ⟨b, hb, hqb⟩ := hrOutside
          have hbound := hOutsideBound b hb
          rw [hqOuter, ← hqb]
          simp only [finiteQubitDyckPairs_cross]
          dsimp [insideWord, L] at *
          omega
      · obtain ⟨a, ha, hqa⟩ := hqInside
        have hboundA := hInsideBound a ha
        rcases hrCases with hrOuter | hrInside | hrOutside
        · rw [← hqa, hrOuter]
          simp only [finiteQubitDyckPairs_cross]
          dsimp [insideWord, L] at *
          omega
        · obtain ⟨b, hb, hqb⟩ := hrInside
          have hcross := ihInside a ha b hb
          rw [← hqa, ← hqb]
          simp only [finiteQubitDyckPairs_cross] at hcross ⊢
          omega
        · obtain ⟨b, hb, hqb⟩ := hrOutside
          have hboundB := hOutsideBound b hb
          rw [← hqa, ← hqb]
          simp only [finiteQubitDyckPairs_cross]
          dsimp [insideWord, L] at *
          omega
      · obtain ⟨a, ha, hqa⟩ := hqOutside
        have hboundA := hOutsideBound a ha
        rcases hrCases with hrOuter | hrInside | hrOutside
        · rw [← hqa, hrOuter]
          simp only [finiteQubitDyckPairs_cross]
          dsimp [insideWord, L] at *
          omega
        · obtain ⟨b, hb, hqb⟩ := hrInside
          have hboundB := hInsideBound b hb
          rw [← hqa, ← hqb]
          simp only [finiteQubitDyckPairs_cross]
          dsimp [insideWord, L] at *
          omega
        · obtain ⟨b, hb, hqb⟩ := hrOutside
          have hcross := ihOutside a ha b hb
          rw [← hqa, ← hqb]
          simp only [finiteQubitDyckPairs_cross] at hcross ⊢
          omega



/-! ### Left endpoints and the U-positions of a Dyck word

The positions of a chosen step are computed directly from the underlying
list. The recursive pairing's left endpoints are then identified with
the positions of U steps by induction on the pairing plan.
UNVERIFIED: pending the user's Lean 4.19.0 / Mathlib 4.19.0 build.
-/

/-- Positions of a fixed symbol in a list, with a supplied initial
offset. -/
def finiteQubitListPositionsOf {α : Type*} [DecidableEq α]
    (a : α) (offset : Nat) : List α → List Nat
  | [] => []
  | b :: bs =>
      (if b = a then [offset] else []) ++
        finiteQubitListPositionsOf a (offset + 1) bs

/-- Shifting the initial offset shifts every recorded position. -/
theorem finiteQubitListPositionsOf_shift
    {α : Type*} [DecidableEq α] (a : α) (offset : Nat)
    (xs : List α) :
    finiteQubitListPositionsOf a offset xs =
      (finiteQubitListPositionsOf a 0 xs).map (fun i => i + offset) := by
  induction xs generalizing offset with
  | nil => rfl
  | cons b bs ih =>
      simp only [finiteQubitListPositionsOf]
      rw [ih (offset + 1), ih 1]
      by_cases h : b = a <;>
        simp [h, List.map_map, Function.comp_def,
          Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

 /-- Every recorded position is strictly before the end of its source list. -/
theorem finiteQubitListPositionsOf_lt_offset_add_length
    (a : DyckStep) (offset : Nat) (l : List DyckStep)
    (n : Nat) (hn : n ∈ finiteQubitListPositionsOf a offset l) :
    n < offset + l.length := by
  induction l generalizing offset n with
  | nil =>
      simp [finiteQubitListPositionsOf] at hn
  | cons b bs ih =>
      by_cases h : b = a
      · have hsplit :
            n = offset ∨
              n ∈ finiteQubitListPositionsOf a (offset + 1) bs := by
          simpa [finiteQubitListPositionsOf, h,
            List.mem_append, List.mem_singleton] using hn
        rcases hsplit with hhead | htail
        · rw [hhead]
          simp
        · have hbound := ih (offset + 1) n htail
          simp only [List.length_cons]
          omega
      · have htail :
            n ∈ finiteQubitListPositionsOf a (offset + 1) bs := by
          simpa [finiteQubitListPositionsOf, h] using hn
        have hbound := ih (offset + 1) n htail
        simp only [List.length_cons]
        omega

/-- Positions in an append split into the positions in the first
list and the shifted positions in the second list. -/
theorem finiteQubitListPositionsOf_append
    {α : Type*} [DecidableEq α] (a : α) (offset : Nat)
    (xs ys : List α) :
    finiteQubitListPositionsOf a offset (xs ++ ys) =
      finiteQubitListPositionsOf a offset xs ++
        finiteQubitListPositionsOf a (offset + xs.length) ys := by
  induction xs generalizing offset with
  | nil => simp [finiteQubitListPositionsOf]
  | cons b bs ih =>
      change
        (if b = a then [offset] else []) ++
          finiteQubitListPositionsOf a (offset + 1) (bs ++ ys) =
        ((if b = a then [offset] else []) ++
          finiteQubitListPositionsOf a (offset + 1) bs) ++
          finiteQubitListPositionsOf a (offset + (bs.length + 1)) ys
      rw [ih (offset + 1)]
      simp [List.append_assoc, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm]

/-- The positions of U steps in a Dyck word, in increasing list order. -/
def finiteQubitDyckWordUPositions (w : DyckWord) : List Nat :=
  finiteQubitListPositionsOf DyckStep.U 0 w.toList

 /-- Every position recorded from a list is at least its initial offset. -/
theorem finiteQubitListPositionsOf_ge_offset
    (a : DyckStep) (offset : Nat) (l : List DyckStep)
    (n : Nat) (hn : n ∈ finiteQubitListPositionsOf a offset l) :
    offset ≤ n := by
  induction l generalizing offset n with
  | nil =>
      cases hn
  | cons b bs ih =>
      by_cases h : b = a
      · have hmem :
            n = offset ∨
              n ∈ finiteQubitListPositionsOf a (offset + 1) bs := by
          simpa [finiteQubitListPositionsOf, h,
            List.mem_append, List.mem_singleton] using hn
        rcases hmem with rfl | htail
        · omega
        · exact le_trans (by omega) (ih (offset + 1) n htail)
      · have htail :
            n ∈ finiteQubitListPositionsOf a (offset + 1) bs := by
          simpa [finiteQubitListPositionsOf, h] using hn
        exact le_trans (by omega) (ih (offset + 1) n htail)

/-- Membership in the positions of a symbol is equivalent to
the list entry at that position being the symbol. -/
theorem mem_positionsOf_iff
    (a : DyckStep) (offset : Nat) (l : List DyckStep)
    (i : Nat) (hi : i < l.length) :
    offset + i ∈ finiteQubitListPositionsOf a offset l ↔
      l[i] = a := by
  induction l generalizing offset i with
  | nil =>
      simp at hi
  | cons b bs ih =>
      cases i with
      | zero =>
          constructor
          · intro hmem
            by_cases h : b = a
            · exact h
            · have hsplit := List.mem_append.mp hmem
              rcases hsplit with hhead | htail
              · simp [h] at hhead
              · have hge :=
                  finiteQubitListPositionsOf_ge_offset a (offset + 1)
                    bs offset htail
                omega
          · intro hba
            simp at hba
            subst b
            simp [finiteQubitListPositionsOf]
      | succ i =>
          have hi' : i < bs.length := by
            simp at hi
            omega
          have hnot :
              offset + Nat.succ i ∉
                (if b = a then [offset] else []) := by
            by_cases h : b = a
            · simp [h]
            · simp [h]
          have htail :
              offset + Nat.succ i ∈
                finiteQubitListPositionsOf a (offset + 1) bs ↔
              bs[i] = a := by
            simpa [Nat.add_assoc, Nat.add_comm 1 i] using
              (ih (offset + 1) i hi')
          simpa [finiteQubitListPositionsOf, hnot] using htail

/-- A position is recorded among the U-positions exactly when the
corresponding list entry is U. -/
theorem finiteQubitDyckWord_mem_UPositions_iff
    (w : DyckWord) (i : Nat) (hi : i < w.toList.length) :
    i ∈ finiteQubitDyckWordUPositions w ↔
      w.toList[i] = DyckStep.U := by
  simpa [finiteQubitDyckWordUPositions] using
    (mem_positionsOf_iff DyckStep.U 0 w.toList i hi)

/-- A Dyck word is determined by its set of U-positions when its

semilength is fixed. -/
theorem finiteQubitDyckWord_eq_of_UPositions_eq
    (w v : DyckWord) (hsemi : w.semilength = v.semilength)
    (hU : ∀ n, n ∈ finiteQubitDyckWordUPositions w ↔
      n ∈ finiteQubitDyckWordUPositions v) :
    w = v := by
  ext1
  apply List.ext_get
  · have hw := DyckWord.two_mul_semilength_eq_length (p := w)
    have hv := DyckWord.two_mul_semilength_eq_length (p := v)
    omega
  · intro i hiw hiv
    have hmem := hU i
    have hwU := finiteQubitDyckWord_mem_UPositions_iff w i hiw
    have hvU := finiteQubitDyckWord_mem_UPositions_iff v i hiv
    have hstep :
        w.toList[i] = DyckStep.U ↔
          v.toList[i] = DyckStep.U :=
      hwU.symm.trans (hmem.trans hvU)
    cases hleft : w.toList[i] <;>
      cases hright : v.toList[i] <;>
      simp_all


/-- The left endpoints of the recursively constructed pairing are
exactly the positions occupied by U in the original Dyck word.
The proof follows the first-return decomposition: the outer left
endpoint is position 0, the interior positions shift by one, and
the exterior positions shift past the interior and the closing D.
UNVERIFIED: pending the user's Lean 4.19.0 / Mathlib 4.19.0 build. -/
theorem finiteQubitDyckPairingPlan_left_endpoints_eq_uPositions
    {w : DyckWord} (p : FiniteQubitDyckPairingPlan w) :
    p.pairs.map Prod.fst = finiteQubitDyckWordUPositions w := by
  induction p with
  | empty =>
      simp [FiniteQubitDyckPairingPlan.pairs,
        finiteQubitDyckWordUPositions,
        finiteQubitListPositionsOf]
  | @pair w hw inside outside ihInside ihOutside =>
      let insideWord := finiteQubitDyckWordInsidePart w
      let outsideWord := finiteQubitDyckWordOutsidePart w
      have hdecomp :=
        finiteQubitDyckWord_firstReturn_list_decomposition
            w hw
      rw [finiteQubitDyckWordUPositions, ← hdecomp]
      simp only [FiniteQubitDyckPairingPlan.pairs,
        finiteQubitDyckPairingShiftPairs, List.map_append,
        List.map_cons, List.map_nil, Prod.fst]
      simp only [finiteQubitDyckWordUPositions] at ihInside ihOutside
      have hmapInside :
          List.map Prod.fst
              (List.map (fun r => (r.1 + 1, r.2 + 1)) inside.pairs) =
            List.map (fun n => n + 1)
              (List.map Prod.fst inside.pairs) := by
        simp [List.map_map, Function.comp_def]
      have hmapOutside :
          List.map Prod.fst
              (List.map (fun r =>
                (r.1 + (insideWord.toList.length + 2),
                 r.2 + (insideWord.toList.length + 2))) outside.pairs) =
            List.map (fun n => n + (insideWord.toList.length + 2))
              (List.map Prod.fst outside.pairs) := by
        simp [List.map_map, Function.comp_def]
      rw [hmapInside, hmapOutside, ihInside, ihOutside]
      rw [finiteQubitListPositionsOf_append]
      rw [finiteQubitListPositionsOf_append]
      rw [finiteQubitListPositionsOf_append]
      -- Target the two shifted sublists explicitly.  An unqualified rw
      -- can select the leading singleton's offset-zero occurrence instead.
      simp only [Nat.zero_add, Nat.add_assoc]
      rw [← finiteQubitListPositionsOf_shift
        DyckStep.U 1 insideWord.toList]
      rw [← finiteQubitListPositionsOf_shift
        DyckStep.U (insideWord.toList.length + 2) outsideWord.toList]
      simp [insideWord, outsideWord, finiteQubitListPositionsOf,
        List.map_map, Function.comp_def, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm]



/-! ### Catalan-sized independent singlet families

This packages the established profile-injectivity criterion together
with the Catalan cardinality of Dyck words. It is an intermediate
basis step: a later construction must instantiate the finite set of
perfect pairings from the recursive Dyck pairing plans and prove the
profile map injective for that set.
UNVERIFIED: pending the user's Lean 4.19.0 / Mathlib 4.19.0 build.
-/

/-- A finite family of noncrossing perfect-pairing singlets with
pairwise distinct Dyck-prefix profiles is linearly independent.
If its cardinality is Catalan, its size agrees with the number of
Dyck words of semilength k.
UNVERIFIED: pending the user's build. -/
theorem finiteQubitPerfectPairingSinglet_catalan_sized_independent
    {k : Nat} (S : Finset (FiniteQubitPerfectPairing k))
    (hprofiles : Function.Injective
      (fun P : {P // P ∈ S} =>
        finiteQubitPerfectPairingDyckPrefixProfile P.1))
    (hcard : S.card = catalan k) :
    LinearIndependent ℂ
        (fun P : {P // P ∈ S} =>
          finiteQubitPerfectPairingSinglet P.1) ∧
      S.card = Fintype.card (finiteQubitDyckWordType k) := by
  constructor
  · exact
      finiteQubitPerfectPairingSinglet_linearIndependent_of_profiles_injective
        S hprofiles
  · rw [hcard, finiteQubitDyckWordType_card]



/-! ### The endpoint-list index equivalence

The flattened endpoint list is duplicate-free and enumerates the whole
interval of positions. Its list index therefore gives a bijection from
the ordered slots (pair number, then endpoint orientation) to sites.
The even/odd decomposition of a slot is exactly the standard equivalence
`Fin k × Fin 2 ≃ Fin (2*k)`.

UNVERIFIED: source-level construction only; pending the user's Lean
4.19.0 / Mathlib 4.19.0 build.
-/

/-- Read the endpoint at a given list index, as a finite site index. -/
def finiteQubitDyckPairingPlan_endpointAt
    {w : DyckWord} (p : FiniteQubitDyckPairingPlan w)
    (i : Fin (2 * w.semilength)) : Fin (2 * w.semilength) :=
  ⟨p.endpoints[i.1]'(by
    rw [finiteQubitDyckPairingPlan_endpoints_length]
    exact i.2),
    by
      have hmem : p.endpoints[i.1]'(by
          rw [finiteQubitDyckPairingPlan_endpoints_length]
          exact i.2) ∈ p.endpoints := List.get_mem _ _
      have hbound :=
        finiteQubitDyckPairingPlan_endpoints_lt_length p _ hmem
      have hword :
          w.toList.length = 2 * w.semilength := by
        simpa using
          (DyckWord.two_mul_semilength_eq_length (p := w)).symm
      omega⟩

/-- The endpoint-at-index map is injective because the endpoint list
has no repeated entries. -/
theorem finiteQubitDyckPairingPlan_endpointAt_injective
    {w : DyckWord} (p : FiniteQubitDyckPairingPlan w) :
    Function.Injective (finiteQubitDyckPairingPlan_endpointAt p) := by
  intro i j hij
  apply Fin.ext
  have hget :
      p.endpoints[i.1]'(by
        rw [finiteQubitDyckPairingPlan_endpoints_length]
        exact i.2) =
      p.endpoints[j.1]'(by
        rw [finiteQubitDyckPairingPlan_endpoints_length]
        exact j.2) := congrArg Fin.val hij
  have hnodup := finiteQubitDyckPairingPlan_endpoints_nodup p
  -- NoDup makes the indexed endpoint values injective.
  exact (hnodup.getElem_inj_iff).mp hget

/-- The endpoint-at-index map is surjective: its domain and codomain
are finite sets of the same cardinality, so injectivity suffices. -/
theorem finiteQubitDyckPairingPlan_endpointAt_surjective
    {w : DyckWord} (p : FiniteQubitDyckPairingPlan w) :
    Function.Surjective (finiteQubitDyckPairingPlan_endpointAt p) := by
  exact (Finite.injective_iff_surjective).mp
    (finiteQubitDyckPairingPlan_endpointAt_injective p)

/-- The endpoint list induces a permutation of the 2k sites. -/
noncomputable def finiteQubitDyckPairingPlan_endpointIndexEquiv
    {w : DyckWord} (p : FiniteQubitDyckPairingPlan w) :
    Fin (2 * w.semilength) ≃ Fin (2 * w.semilength) :=
  Equiv.ofBijective
    (finiteQubitDyckPairingPlan_endpointAt p)
    ⟨finiteQubitDyckPairingPlan_endpointAt_injective p,
      finiteQubitDyckPairingPlan_endpointAt_surjective p⟩

/-! ### Pair-list indices versus endpoint-list indices

The standard pair index (j,0) selects slot 2*j in the flattened endpoint
list. This lemma makes the correspondence with the j-th pair's left
endpoint explicit. UNVERIFIED: pending the user's Lean 4.19.0 /
Mathlib 4.19.0 build.
-/

/-- At an even slot, the flattened list of ordered pairs contains the
left endpoint of the pair with half that index. -/
theorem finiteQubitList_flatMap_pair_left_getElem
    (xs : List (Nat × Nat)) :
    ∀ j (hj : j < xs.length),
      (xs.flatMap (fun q => [q.1, q.2]))[2 * j]'(by
        have hlen : ∀ ys : List (Nat × Nat),
            (ys.flatMap (fun q => [q.1, q.2])).length =
              2 * ys.length := by
          intro ys
          induction ys with
          | nil => simp
          | cons q qs ih =>
              simp only [List.flatMap_cons, List.length_append,
                List.length_cons, List.length_nil]
              omega
        rw [hlen]
        omega) = (xs[j]'hj).1 := by
  induction xs with
  | nil =>
      intro j hj
      simp at hj
  | cons q qs ih =>
      intro j hj
      cases j with
      | zero =>
          simp
      | succ j =>
          have hj' : j < qs.length := by
            simp only [List.length_cons] at hj
            omega
          simpa [List.flatMap, Nat.mul_succ] using ih j hj'

/-- Convert a recursive Dyck pairing plan into the labelled perfect
pairing structure. Pair numbers follow the pair-list order, and the
second coordinate selects the first (left) or second (right) endpoint.
The standard pairing-index equivalence sends (j,b) to the flattened
list slot 2*j+b; the endpoint-list equivalence then sends that slot
to its actual site.

UNVERIFIED: pending the user's Lean 4.19.0 / Mathlib 4.19.0 build.
-/
noncomputable def finiteQubitDyckPairingPlan_toPerfectPairing
    {w : DyckWord} (p : FiniteQubitDyckPairingPlan w) :
    FiniteQubitPerfectPairing w.semilength where
  indexEquiv :=
    (finiteQubitPairingIndexEquiv w.semilength).trans
      (finiteQubitDyckPairingPlan_endpointIndexEquiv p)

/-- The converted pairing's index equivalence sends pair number j
with left-endpoint orientation to the left endpoint of the j-th pair
in the recursive pair list. This is the exact index correspondence
needed to transfer the plan's left-endpoint theorem.
UNVERIFIED: pending the user's Lean 4.19.0 / Mathlib 4.19.0 build. -/
theorem finiteQubitDyckPairingPlan_toPerfectPairing_indexEquiv_left
    {w : DyckWord} (p : FiniteQubitDyckPairingPlan w)
    (j : Fin w.semilength) :
    ((finiteQubitDyckPairingPlan_toPerfectPairing p).indexEquiv
        (j, (0 : Fin 2))).val =
      (p.pairs[j.val]'(by
        rw [finiteQubitDyckPairingPlan_pairs_length]
        exact j.isLt)).1 := by
  change
    (finiteQubitDyckPairingPlan_endpointAt p
      (finiteQubitPairingIndexEquiv w.semilength
        (j, (0 : Fin 2)))).val = _
  rw [finiteQubitPairingIndexEquiv_apply]
  simp only [finiteQubitDyckPairingPlan_endpointAt]
  have hslot : 2 * j.val < p.endpoints.length := by
    rw [finiteQubitDyckPairingPlan_endpoints_length]
    omega
  simpa [FiniteQubitDyckPairingPlan.endpoints] using
    finiteQubitList_flatMap_pair_left_getElem p.pairs j.val
      (by
        rw [finiteQubitDyckPairingPlan_pairs_length]
        exact j.isLt)

/-! ### Right endpoint index correspondence -/

/-- At an odd slot, the flattened list of ordered pairs contains the
right endpoint of the pair with half that index. -/
theorem finiteQubitList_flatMap_pair_right_getElem
    (xs : List (Nat × Nat)) :
    ∀ j (hj : j < xs.length),
      (xs.flatMap (fun q => [q.1, q.2]))[2 * j + 1]'(by
        have hlen : ∀ ys : List (Nat × Nat),
            (ys.flatMap (fun q => [q.1, q.2])).length =
              2 * ys.length := by
          intro ys
          induction ys with
          | nil => simp
          | cons q qs ih =>
              simp only [List.flatMap_cons, List.length_append,
                List.length_cons, List.length_nil]
              omega
        rw [hlen]
        omega) = (xs[j]'hj).2 := by
  induction xs with
  | nil =>
      intro j hj
      simp at hj
  | cons q qs ih =>
      intro j hj
      cases j with
      | zero =>
          simp
      | succ j =>
          have hj' : j < qs.length := by
            simp only [List.length_cons] at hj
            omega
          simpa [List.flatMap, Nat.mul_succ, Nat.add_assoc] using
            ih j hj'

/-- The converted pairing's index equivalence sends pair number j
with right-endpoint orientation to the right endpoint of the j-th
pair in the recursive pair list. UNVERIFIED: pending the user's build. -/
theorem finiteQubitDyckPairingPlan_toPerfectPairing_indexEquiv_right
    {w : DyckWord} (p : FiniteQubitDyckPairingPlan w)
    (j : Fin w.semilength) :
    ((finiteQubitDyckPairingPlan_toPerfectPairing p).indexEquiv
        (j, (1 : Fin 2))).val =
      (p.pairs[j.val]'(by
        rw [finiteQubitDyckPairingPlan_pairs_length]
        exact j.isLt)).2 := by
  change
    (finiteQubitDyckPairingPlan_endpointAt p
      (finiteQubitPairingIndexEquiv w.semilength
        (j, (1 : Fin 2)))).val = _
  rw [finiteQubitPairingIndexEquiv_apply]
  simp only [finiteQubitDyckPairingPlan_endpointAt]
  simpa [FiniteQubitDyckPairingPlan.endpoints, Nat.add_comm] using
    finiteQubitList_flatMap_pair_right_getElem p.pairs j.val
      (by
        rw [finiteQubitDyckPairingPlan_pairs_length]
        exact j.isLt)


/-! ### Partner compatibility of the converted pairing

The endpoint-index equivalence does not merely enumerate the sites:
it preserves the pair structure. This lemma identifies the partner
chosen by the recursive plan with the partner induced by the final
labelled perfect pairing.
UNVERIFIED: pending the user's Lean 4.19.0 / Mathlib 4.19.0 build.
-/

/-- The partner involution of the converted perfect pairing agrees
with the recursively selected partner at every site. -/
theorem finiteQubitDyckPairingPlan_toPerfectPairing_partner_eq
    {w : DyckWord} (p : FiniteQubitDyckPairingPlan w)
    (i : Fin (2 * w.semilength)) :
    finiteQubitDyckPairingPlan_partner p i =
      finiteQubitPerfectPairingPartner
        (finiteQubitDyckPairingPlan_toPerfectPairing p) i := by
  classical
  let P := finiteQubitDyckPairingPlan_toPerfectPairing p
  rcases hslot : P.indexEquiv.symm i with ⟨j, b⟩
  have hi : P.indexEquiv (j, b) = i := by
    simpa [hslot] using P.indexEquiv.apply_symm_apply i
  let r := p.pairs[j.val]'(by
    rw [finiteQubitDyckPairingPlan_pairs_length]
    exact j.isLt)
  have hr : r ∈ p.pairs := List.get_mem _ _
  have hq := finiteQubitDyckPairingPlan_chosenPair_spec p i
  have hcontains : finiteQubitDyckPairContains r i.val := by
    fin_cases b
    · left
      have hleft :=
        finiteQubitDyckPairingPlan_toPerfectPairing_indexEquiv_left p j
      exact hleft.symm.trans (congrArg Fin.val hi)
    · right
      have hright :=
        finiteQubitDyckPairingPlan_toPerfectPairing_indexEquiv_right p j
      exact hright.symm.trans (congrArg Fin.val hi)
  have hqr :
      finiteQubitDyckPairingPlan_chosenPair p i = r :=
    finiteQubitDyckPairingPlan_pair_containing_unique
      p hq.1 hr hq.2 hcontains
  apply Fin.ext
  fin_cases b
  · have hleft :
        r.1 = i.val := by
      have hidx :=
        finiteQubitDyckPairingPlan_toPerfectPairing_indexEquiv_left p j
      exact hidx.symm.trans (congrArg Fin.val hi)
    have hplan :
        (finiteQubitDyckPairingPlan_partner p i).val = r.2 := by
      simp [finiteQubitDyckPairingPlan_partner, hqr, hleft]
    have hfinal :
        (finiteQubitPerfectPairingPartner P i).val =
          (P.indexEquiv (j, (1 : Fin 2))).val := by
      rw [← hi]
      simp [finiteQubitPerfectPairingPartner, P]
    have hright :=
      finiteQubitDyckPairingPlan_toPerfectPairing_indexEquiv_right p j
    exact hplan.trans (hright.symm.trans hfinal.symm)
  · have hright :
        r.2 = i.val := by
      have hidx :=
        finiteQubitDyckPairingPlan_toPerfectPairing_indexEquiv_right p j
      exact hidx.symm.trans (congrArg Fin.val hi)
    have hplan :
        (finiteQubitDyckPairingPlan_partner p i).val = r.1 := by
      have hne : r.1 ≠ i.val := by
        intro heq
        have hord := finiteQubitDyckPairingPlan_pairs_ordered p r hr
        rw [heq, hright] at hord
        omega
      simp [finiteQubitDyckPairingPlan_partner, hqr, hne]
    have hfinal :
        (finiteQubitPerfectPairingPartner P i).val =
          (P.indexEquiv (j, (0 : Fin 2))).val := by
      rw [← hi]
      simp [finiteQubitPerfectPairingPartner, P]
    have hleft :=
      finiteQubitDyckPairingPlan_toPerfectPairing_indexEquiv_left p j
    exact hplan.trans (hleft.symm.trans hfinal.symm)

/-- The first site in a nonempty recursive Dyck pairing plan is
paired with the closing site of the first-return decomposition. Thus
the outer partner is the first-return endpoint (in the local word
coordinates). This is the first concrete stack-recovery step.
UNVERIFIED: pending the user's Lean 4.19.0 / Mathlib 4.19.0 build. -/
theorem finiteQubitDyckPairingPlan_zero_partner_eq_firstReturn
    {w : DyckWord} (p : FiniteQubitDyckPairingPlan w)
    (hw : w ≠ 0) :
    (finiteQubitDyckPairingPlan_partner p
      (⟨0, by
        have hlen := DyckWord.two_mul_semilength_eq_length (p := w)
        have hlength : 0 < w.toList.length :=
          List.length_pos_iff.mpr (DyckWord.toList_ne_nil.mpr hw)
        have hpos := DyckWord.firstReturn_pos hw
        omega⟩ : Fin (2 * w.semilength))).val =
      (finiteQubitDyckWordInsidePart w).toList.length + 1 := by
  let i : Fin (2 * w.semilength) := ⟨0, by
    have hlen := DyckWord.two_mul_semilength_eq_length (p := w)
    have hlength : 0 < w.toList.length :=
      List.length_pos_iff.mpr (DyckWord.toList_ne_nil.mpr hw)
    have hpos := DyckWord.firstReturn_pos hw
    omega⟩
  let q : Nat × Nat :=
    (0, (finiteQubitDyckWordInsidePart w).toList.length + 1)
  have hqmem : q ∈ p.pairs := by
    simpa [q] using finiteQubitDyckPairingPlan_outer_pair_mem hw p
  have hqcontains : finiteQubitDyckPairContains q 0 := by
    simp [q, finiteQubitDyckPairContains]
  have hchosen := finiteQubitDyckPairingPlan_chosenPair_spec p i
  have hchosenContains :
      finiteQubitDyckPairContains
        (finiteQubitDyckPairingPlan_chosenPair p i) 0 := by
    simpa [i, finiteQubitDyckPairContains] using hchosen.2
  have hpair :
      finiteQubitDyckPairingPlan_chosenPair p i = q :=
    finiteQubitDyckPairingPlan_pair_containing_unique
      p hchosen.1 hqmem hchosenContains hqcontains
  have hother :=
    finiteQubitDyckPairingPlan_partner_is_other_endpoint p i
  rw [hpair] at hother
  rcases hother with ⟨_, hpartner⟩ | ⟨hright, hpartner⟩
  · simpa [i, q] using hpartner
  · have hi0 : i.val = 0 := rfl
    have hpos : 0 < q.2 := by
      simp [q]
    omega

/-- The final perfect pairing obtained from a recursive Dyck plan is
noncrossing. The recursive pair-list theorem rules out interleaving
pairs, and partner compatibility transfers that property to the
finite-index involution.
UNVERIFIED: pending the user's Lean 4.19.0 / Mathlib 4.19.0 build. -/
theorem finiteQubitDyckPairingPlan_toPerfectPairing_noncrossing
    {w : DyckWord} (p : FiniteQubitDyckPairingPlan w) :
    finiteQubitPerfectPairingNoncrossing
      (finiteQubitDyckPairingPlan_toPerfectPairing p) := by
  intro hcross
  rcases hcross with ⟨i, j, hij, hji, hpij⟩
  let q := finiteQubitDyckPairingPlan_chosenPair p i
  let r := finiteQubitDyckPairingPlan_chosenPair p j
  have hqmem :=
    (finiteQubitDyckPairingPlan_chosenPair_spec p i).1
  have hrmem :=
    (finiteQubitDyckPairingPlan_chosenPair_spec p j).1
  have hqother :=
    finiteQubitDyckPairingPlan_partner_is_other_endpoint p i
  have hrother :=
    finiteQubitDyckPairingPlan_partner_is_other_endpoint p j
  have hqord := finiteQubitDyckPairingPlan_pairs_ordered p q hqmem
  have hrord := finiteQubitDyckPairingPlan_pairs_ordered p r hrmem
  have hpi :=
    finiteQubitDyckPairingPlan_toPerfectPairing_partner_eq p i
  have hpj :=
    finiteQubitDyckPairingPlan_toPerfectPairing_partner_eq p j
  have hpartner_i_gt :
      i.val < (finiteQubitDyckPairingPlan_partner p i).val := by
    have hFin : i < finiteQubitPerfectPairingPartner
        (finiteQubitDyckPairingPlan_toPerfectPairing p) i :=
      lt_trans hij hji
    exact Fin.lt_iff_val_lt_val.mp (by simpa [hpi] using hFin)
  have hpartner_j_gt :
      j.val < (finiteQubitDyckPairingPlan_partner p j).val := by
    have hFin : j < finiteQubitPerfectPairingPartner
        (finiteQubitDyckPairingPlan_toPerfectPairing p) j :=
      lt_trans hji hpij
    exact Fin.lt_iff_val_lt_val.mp (by simpa [hpj] using hFin)
  have hqleft : q.1 = i.val := by
    rcases hqother with ⟨hl, ho⟩ | ⟨hr, ho⟩
    · exact hl
    · have hbad : q.1 < q.2 := hqord
      have hbad' : q.1 < i.val := by
        rw [hr] at hbad
        exact hbad
      have hpartner' : i.val < q.1 := by
        rw [ho] at hpartner_i_gt
        exact hpartner_i_gt
      omega
  have hrleft : r.1 = j.val := by
    rcases hrother with ⟨hl, ho⟩ | ⟨hr, ho⟩
    · exact hl
    · have hbad : r.1 < r.2 := hrord
      have hbad' : r.1 < j.val := by
        rw [hr] at hbad
        exact hbad
      have hpartner' : j.val < r.1 := by
        rw [ho] at hpartner_j_gt
        exact hpartner_j_gt
      omega
  have hqright :
      q.2 = (finiteQubitDyckPairingPlan_partner p i).val := by
    rcases hqother with ⟨_, ho⟩ | ⟨hr, ho⟩
    · exact ho.symm
    · have hbad : q.1 < q.2 := hqord
      rw [hqleft, hr] at hbad
      omega
  have hrright :
      r.2 = (finiteQubitDyckPairingPlan_partner p j).val := by
    rcases hrother with ⟨_, ho⟩ | ⟨hr, ho⟩
    · exact ho.symm
    · have hbad : r.1 < r.2 := hrord
      rw [hrleft, hr] at hbad
      omega
  apply finiteQubitDyckPairingPlan_pairs_noncrossing p q hqmem r hrmem
  simp only [finiteQubitDyckPairs_cross]
  left
  refine ⟨?_, ?_, ?_⟩
  · simpa [hqleft, hrleft] using Fin.lt_iff_val_lt_val.mp hij
  · simpa [hrleft, hqright, hpi] using Fin.lt_iff_val_lt_val.mp hji
  · simpa [hqright, hrright, hpi, hpj] using Fin.lt_iff_val_lt_val.mp hpij


/-! ### The finite image of all recursive Dyck pairing plans

Choose one recursive plan for each Dyck word of semilength k and collect
the resulting perfect pairings as a finite set. The choice is harmless
for defining the image family; injectivity of this map is the remaining
step needed to identify its cardinality with the Catalan number.
UNVERIFIED: pending the user's Lean 4.19.0 / Mathlib 4.19.0 build.
-/

/-- A chosen recursive pairing-plan image, indexed by a Dyck word
of semilength k. -/
noncomputable def finiteQubitDyckWordType_toPerfectPairing
    (k : Nat) (w : finiteQubitDyckWordType k) :
    FiniteQubitPerfectPairing k :=
  cast (congrArg FiniteQubitPerfectPairing w.2)
    (finiteQubitDyckPairingPlan_toPerfectPairing
      (Classical.choice (finiteQubitDyckWord_exists_pairingPlan w.1)))

/-- The finite set S of perfect pairings obtained as the image of all
Dyck words of semilength k under the chosen recursive pairing plan. -/
noncomputable def finiteQubitDyckPlanPairingSet
    (k : Nat) : Finset (FiniteQubitPerfectPairing k) := by
  classical
  exact Finset.univ.image (finiteQubitDyckWordType_toPerfectPairing k)

/-- If the chosen recursive plan map is injective, its image set has
exactly Catalan k elements. This isolates the remaining injectivity
obligation from the already established Dyck-word count.
UNVERIFIED: pending the user's Lean 4.19.0 / Mathlib 4.19.0 build. -/
theorem finiteQubitDyckPlanPairingSet_card
    (k : Nat)
    (hinj : Function.Injective
      (finiteQubitDyckWordType_toPerfectPairing k)) :
    (finiteQubitDyckPlanPairingSet k).card = catalan k := by
  classical
  unfold finiteQubitDyckPlanPairingSet
  rw [Finset.card_image_iff.mpr (by
    intro a ha b hb hab
    exact hinj hab)]
  exact finiteQubitDyckWordType_card k


/-! ### Left endpoints of the converted pairing -/

/-- The set of left endpoints of the converted perfect pairing is
exactly the set of U-positions of the original Dyck word. This follows
from the even/odd endpoint-index correspondence, the ordered-pair
property, and the plan's left-endpoint/U-position theorem.
UNVERIFIED: pending the user's Lean 4.19.0 / Mathlib 4.19.0 build. -/
theorem finiteQubitDyckPairingPlan_toPerfectPairing_leftEndpoints_eq_uPositions
    {w : DyckWord} (p : FiniteQubitDyckPairingPlan w) :
    Set.range
        (fun j : Fin w.semilength =>
          (finiteQubitDyckPairingPlan_toPerfectPairing p).indexEquiv
            (j, (0 : Fin 2))) =
      {i : Fin (2 * w.semilength) |
        i.val ∈ finiteQubitDyckWordUPositions w} := by
  classical
  ext i
  constructor
  · rintro ⟨j, hji⟩
    have hleft :=
      finiteQubitDyckPairingPlan_toPerfectPairing_indexEquiv_left p j
    have hmem :
        (p.pairs[j.val]'(by
          rw [finiteQubitDyckPairingPlan_pairs_length]
          exact j.isLt)).1 ∈ p.pairs.map Prod.fst := by
      exact List.mem_map.mpr ⟨
        p.pairs[j.val]'(by
          rw [finiteQubitDyckPairingPlan_pairs_length]
          exact j.isLt),
        List.get_mem _ _, rfl⟩
    have hu := finiteQubitDyckPairingPlan_left_endpoints_eq_uPositions p
    have hmem' :
        ((finiteQubitDyckPairingPlan_toPerfectPairing p).indexEquiv
          (j, (0 : Fin 2))).val ∈ finiteQubitDyckWordUPositions w := by
      rw [hleft]
      rw [← hu]
      exact hmem
    have hjiVal :
        ((finiteQubitDyckPairingPlan_toPerfectPairing p).indexEquiv
          (j, (0 : Fin 2))).val = i.val :=
      congrArg Fin.val hji
    change i.val ∈ finiteQubitDyckWordUPositions w
    rw [← hjiVal]
    exact hmem'
  · intro hi
    have hu := finiteQubitDyckPairingPlan_left_endpoints_eq_uPositions p
    have hpair : i.val ∈ p.pairs.map Prod.fst := by
      rw [hu]
      exact hi
    obtain ⟨q, hq, hqi⟩ := List.mem_map.mp hpair
    obtain ⟨n, hqget⟩ := List.mem_iff_get.mp hq
    let j : Fin w.semilength :=
      ⟨n.1, by
        rw [← finiteQubitDyckPairingPlan_pairs_length]
        exact n.2⟩
    have hleft :=
      finiteQubitDyckPairingPlan_toPerfectPairing_indexEquiv_left p j
    have hget' : (p.pairs.get n).1 = i.val := by
      rw [← hqget] at hqi
      exact hqi
    have hleftVal :
        ((finiteQubitDyckPairingPlan_toPerfectPairing p).indexEquiv
          (j, (0 : Fin 2))).val = (p.pairs.get n).1 := by
      simpa [j] using hleft
    refine ⟨j, ?_⟩
    apply Fin.ext
    exact hleftVal.trans hget'


/-! ### Left endpoints of the chosen Dyck-word image

The recursive plan is selected noncomputably for each Dyck word.  This
wrapper transports the already proved plan-level left-endpoint theorem
to that chosen map.  It is the combinatorial input for the subsequent
prefix-profile count comparison.
UNVERIFIED: pending the user's Lean 4.19.0 / Mathlib 4.19.0 build.
-/

/-- The left endpoints of the chosen pairing attached to a Dyck word
are precisely the U-positions of that word. -/
theorem finiteQubitDyckWordType_toPerfectPairing_leftEndpoints_eq_uPositions
    (k : Nat) (w : finiteQubitDyckWordType k) :
    Set.range
        (fun j : Fin k =>
          (finiteQubitDyckWordType_toPerfectPairing k w).indexEquiv
            (j, (0 : Fin 2))) =
      {i : Fin (2 * k) |
        i.val ∈ finiteQubitDyckWordUPositions w.1} := by
  obtain ⟨w, hw⟩ := w
  subst hw
  classical
  let p : FiniteQubitDyckPairingPlan w :=
    Classical.choice (finiteQubitDyckWord_exists_pairingPlan w)
  have hleft :=
    finiteQubitDyckPairingPlan_toPerfectPairing_leftEndpoints_eq_uPositions p
  simpa [p, finiteQubitDyckWordType_toPerfectPairing] using hleft


/-- The chosen Dyck-word-to-pairing map is injective: equality of
pairings gives equality of their left-endpoint sets, hence equality of
the source words' U-position sets.
UNVERIFIED: pending the user's Lean 4.19.0 / Mathlib 4.19.0 build. -/
theorem finiteQubitDyckWordType_toPerfectPairing_injective
    (k : Nat) :
    Function.Injective (finiteQubitDyckWordType_toPerfectPairing k) := by
  intro w v hp
  have hleft :
      Set.range
          (fun j : Fin k =>
            (finiteQubitDyckWordType_toPerfectPairing k w).indexEquiv
              (j, (0 : Fin 2))) =
        Set.range
          (fun j : Fin k =>
            (finiteQubitDyckWordType_toPerfectPairing k v).indexEquiv
              (j, (0 : Fin 2))) := by
    rw [hp]
  have hU :
      ∀ n, n ∈ finiteQubitDyckWordUPositions w.1 ↔
        n ∈ finiteQubitDyckWordUPositions v.1 := by
    intro n
    constructor
    · intro hn
      have hnBound :
          n < w.1.toList.length := by
        simpa using
          (finiteQubitListPositionsOf_lt_offset_add_length
            DyckStep.U 0 w.1.toList n
            (by simpa [finiteQubitDyckWordUPositions] using hn))
      have hlen := DyckWord.two_mul_semilength_eq_length (p := w.1)
      have hnFin : n < 2 * k := by
        rw [w.2] at hlen
        omega
      have hmem :
          (⟨n, hnFin⟩ : Fin (2 * k)) ∈
            {i : Fin (2 * k) |
              i.val ∈ finiteQubitDyckWordUPositions w.1} := hn
      rw [← finiteQubitDyckWordType_toPerfectPairing_leftEndpoints_eq_uPositions
        k w] at hmem
      rw [hleft] at hmem
      rw [finiteQubitDyckWordType_toPerfectPairing_leftEndpoints_eq_uPositions
        k v] at hmem
      exact hmem
    · intro hn
      have hnBound :
          n < v.1.toList.length := by
        simpa using
          (finiteQubitListPositionsOf_lt_offset_add_length
            DyckStep.U 0 v.1.toList n
            (by simpa [finiteQubitDyckWordUPositions] using hn))
      have hlen := DyckWord.two_mul_semilength_eq_length (p := v.1)
      have hnFin : n < 2 * k := by
        rw [v.2] at hlen
        omega
      have hmem :
          (⟨n, hnFin⟩ : Fin (2 * k)) ∈
            {i : Fin (2 * k) |
              i.val ∈ finiteQubitDyckWordUPositions v.1} := hn
      rw [← finiteQubitDyckWordType_toPerfectPairing_leftEndpoints_eq_uPositions
        k v] at hmem
      rw [← hleft] at hmem
      rw [finiteQubitDyckWordType_toPerfectPairing_leftEndpoints_eq_uPositions
        k w] at hmem
      exact hmem
  exact Subtype.ext
    (finiteQubitDyckWord_eq_of_UPositions_eq w.1 v.1
      (w.2.trans v.2.symm) hU)

/-- In the recursively selected pairing, the partner-defined
left endpoints are exactly the U-positions of the source Dyck word. -/
theorem finiteQubitDyckWordType_toPerfectPairing_partner_left_iff
    (k : Nat) (w : finiteQubitDyckWordType k)
    (i : Fin (2 * k)) :
    i < finiteQubitPerfectPairingPartner
        (finiteQubitDyckWordType_toPerfectPairing k w) i ↔
      i.val ∈ finiteQubitDyckWordUPositions w.1 := by
  obtain ⟨word, hword⟩ := w
  subst hword
  classical
  let p : FiniteQubitDyckPairingPlan word :=
    Classical.choice (finiteQubitDyckWord_exists_pairingPlan word)
  let P := finiteQubitDyckWordType_toPerfectPairing word.semilength ⟨word, rfl⟩
  let q := P.indexEquiv.symm i
  have hi : P.indexEquiv q = i := P.indexEquiv.apply_symm_apply i
  rcases q with ⟨j, b⟩
  have hleft := finiteQubitDyckPairingPlan_toPerfectPairing_indexEquiv_left p j
  have hright := finiteQubitDyckPairingPlan_toPerfectPairing_indexEquiv_right p j
  have hordered := finiteQubitDyckPairingPlan_pairs_ordered p
  have hpair := hordered _
    (List.get_mem p.pairs ⟨j.val, by
      rw [finiteQubitDyckPairingPlan_pairs_length]
      exact j.isLt⟩)
  have hP : P = finiteQubitDyckPairingPlan_toPerfectPairing p := rfl
  have hlt :
      (P.indexEquiv (j, (0 : Fin 2))).val <
        (P.indexEquiv (j, (1 : Fin 2))).val := by
    rw [hP, hleft, hright]
    exact hpair
  have hset :
      Set.range (fun l : Fin word.semilength =>
        P.indexEquiv (l, (0 : Fin 2))) =
        {x : Fin (2 * word.semilength) |
          x.val ∈ finiteQubitDyckWordUPositions word} := by
    simpa [P, finiteQubitDyckWordType_toPerfectPairing] using
      finiteQubitDyckWordType_toPerfectPairing_leftEndpoints_eq_uPositions
        word.semilength ⟨word, rfl⟩
  have hright_notU :
      (P.indexEquiv (j, (1 : Fin 2))).val ∉
        finiteQubitDyckWordUPositions word := by
    intro hu
    have hmem : P.indexEquiv (j, (1 : Fin 2)) ∈
        Set.range (fun l : Fin word.semilength => P.indexEquiv (l, (0 : Fin 2))) := by
      have hmem : P.indexEquiv (j, (1 : Fin 2)) ∈
          {x : Fin (2 * word.semilength) |
            x.val ∈ finiteQubitDyckWordUPositions word} := by
        exact hu
      exact hset.symm ▸ hmem
    obtain ⟨l, hl⟩ := hmem
    have heq :
        P.indexEquiv (j, (1 : Fin 2)) =
          P.indexEquiv (l, (0 : Fin 2)) := hl.symm
    have hcoord := P.indexEquiv.injective heq
    have hbits : (1 : Fin 2) = 0 := congrArg Prod.snd hcoord
    norm_num at hbits
  have hpartner0 :
      finiteQubitPerfectPairingPartner P
          (P.indexEquiv (j, (0 : Fin 2))) =
        P.indexEquiv (j, (1 : Fin 2)) := by
    simp [finiteQubitPerfectPairingPartner]
  have hpartner1 :
      finiteQubitPerfectPairingPartner P
          (P.indexEquiv (j, (1 : Fin 2))) =
        P.indexEquiv (j, (0 : Fin 2)) := by
    simp [finiteQubitPerfectPairingPartner]
  have hUleft :
      (P.indexEquiv (j, (0 : Fin 2))).val ∈
        finiteQubitDyckWordUPositions word := by
    have hmem : P.indexEquiv (j, (0 : Fin 2)) ∈
        {x : Fin (2 * word.semilength) |
          x.val ∈ finiteQubitDyckWordUPositions word} :=
      hset ▸ ⟨j, rfl⟩
    exact hmem
  fin_cases b
  · have hi0 : i = P.indexEquiv (j, (0 : Fin 2)) := hi.symm
    subst i
    show
      P.indexEquiv (j, (0 : Fin 2)) <
        finiteQubitPerfectPairingPartner P
          (P.indexEquiv (j, (0 : Fin 2))) ↔
      (P.indexEquiv (j, (0 : Fin 2))).val ∈
        finiteQubitDyckWordUPositions word
    rw [hpartner0]
    constructor
    · intro _
      exact hUleft
    · intro _
      exact Fin.lt_iff_val_lt_val.mpr hlt
  · have hi1 : i = P.indexEquiv (j, (1 : Fin 2)) := hi.symm
    subst i
    show
      P.indexEquiv (j, (1 : Fin 2)) <
        finiteQubitPerfectPairingPartner P
          (P.indexEquiv (j, (1 : Fin 2))) ↔
      (P.indexEquiv (j, (1 : Fin 2))).val ∈
        finiteQubitDyckWordUPositions word
    rw [hpartner1]
    constructor
    · intro h
      exact False.elim (not_lt_of_ge (le_of_lt hlt)
        (Fin.lt_iff_val_lt_val.mp h))
    · intro hu
      exact False.elim (hright_notU hu)

/-- The prefix-profile map is injective on the concrete image family.
For each member of the image, choose a Dyck-word representative;
profile equality identifies the left endpoints, hence the U-positions
and representative words, and therefore the represented pairings.
UNVERIFIED: pending the user's Lean 4.19.0 / Mathlib 4.19.0 build. -/
theorem finiteQubitDyckPlanPairingSet_profile_injective
    (k : Nat) :
    Function.Injective
      (fun P : {P // P ∈ finiteQubitDyckPlanPairingSet k} =>
        finiteQubitPerfectPairingDyckPrefixProfile P.1) := by
  classical
  intro P Q hprofile
  obtain ⟨P, hP⟩ := P
  obtain ⟨Q, hQ⟩ := Q
  obtain ⟨w, hw, hPw⟩ := Finset.mem_image.mp hP
  obtain ⟨v, hv, hQv⟩ := Finset.mem_image.mp hQ
  have hleft :=
    finiteQubitPerfectPairing_leftEndpoints_eq_of_profile_eq P Q hprofile
  have hleft' : ∀ i : Fin (2 * k),
      i < finiteQubitPerfectPairingPartner P i ↔
        i < finiteQubitPerfectPairingPartner Q i := by
    intro i
    exact Set.ext_iff.mp hleft i
  have hleft'' := hleft'
  rw [← hPw, ← hQv] at hleft''
  have hU :
      ∀ n, n ∈ finiteQubitDyckWordUPositions w.1 ↔
        n ∈ finiteQubitDyckWordUPositions v.1 := by
    intro n
    constructor
    · intro hn
      have hnBound :
          n < w.1.toList.length := by
        simpa using
          (finiteQubitListPositionsOf_lt_offset_add_length
            DyckStep.U 0 w.1.toList n
            (by simpa [finiteQubitDyckWordUPositions] using hn))
      have hlen := DyckWord.two_mul_semilength_eq_length (p := w.1)
      have hnFin : n < 2 * k := by
        rw [w.2] at hlen
        omega
      have hn' := (finiteQubitDyckWordType_toPerfectPairing_partner_left_iff
        k w ⟨n, hnFin⟩).mpr hn
      have hq := (hleft'' (⟨n, hnFin⟩ : Fin (2 * k))).mp hn'
      exact (finiteQubitDyckWordType_toPerfectPairing_partner_left_iff
        k v ⟨n, hnFin⟩).mp hq
    · intro hn
      have hnBound :
          n < v.1.toList.length := by
        simpa using
          (finiteQubitListPositionsOf_lt_offset_add_length
            DyckStep.U 0 v.1.toList n
            (by simpa [finiteQubitDyckWordUPositions] using hn))
      have hlen := DyckWord.two_mul_semilength_eq_length (p := v.1)
      have hnFin : n < 2 * k := by
        rw [v.2] at hlen
        omega
      have hn' := (finiteQubitDyckWordType_toPerfectPairing_partner_left_iff
        k v ⟨n, hnFin⟩).mpr hn
      have hq := (hleft'' (⟨n, hnFin⟩ : Fin (2 * k))).mpr hn'
      exact (finiteQubitDyckWordType_toPerfectPairing_partner_left_iff
        k w ⟨n, hnFin⟩).mp hq
  have hwv : w = v :=
    Subtype.ext (finiteQubitDyckWord_eq_of_UPositions_eq
      w.1 v.1 (w.2.trans v.2.symm) hU)
  have hpair :
      finiteQubitDyckWordType_toPerfectPairing k w =
        finiteQubitDyckWordType_toPerfectPairing k v :=
    congrArg (finiteQubitDyckWordType_toPerfectPairing k) hwv
  exact Subtype.ext (hPw.symm.trans (hpair.trans hQv))


/-- The chosen pairing associated with any Dyck word is noncrossing.
This transports the plan-level noncrossing theorem through the
noncomputable choice and the semilength cast. -/
theorem finiteQubitDyckWordType_toPerfectPairing_noncrossing
    (k : Nat) (w : finiteQubitDyckWordType k) :
    finiteQubitPerfectPairingNoncrossing
      (finiteQubitDyckWordType_toPerfectPairing k w) := by
  obtain ⟨word, hword⟩ := w
  subst hword
  classical
  let p : FiniteQubitDyckPairingPlan word :=
    Classical.choice (finiteQubitDyckWord_exists_pairingPlan word)
  have hnc :=
    finiteQubitDyckPairingPlan_toPerfectPairing_noncrossing p
  simpa [finiteQubitDyckWordType_toPerfectPairing, p] using hnc

/-- Every member of the concrete Dyck-plan image family is
noncrossing. -/
theorem finiteQubitDyckPlanPairingSet_noncrossing
    (k : Nat) :
    ∀ P ∈ finiteQubitDyckPlanPairingSet k,
      finiteQubitPerfectPairingNoncrossing P := by
  classical
  intro P hP
  obtain ⟨w, hw, hPw⟩ := Finset.mem_image.mp hP
  rw [← hPw]
  exact finiteQubitDyckWordType_toPerfectPairing_noncrossing k w



/-! ### Catalan count versus the concrete invariant-subspace dimension

The dimension calculation for the middle-weight infinitesimal-invariant
subspace and the Catalan enumeration of Dyck words now meet in one
explicit equality. This is the dimension half of the desired basis
argument; it does not by itself construct or identify the Catalan family
of pairings. UNVERIFIED: pending the user's Lean 4.19.0 / Mathlib 4.19.0
build.
-/

/-- The number of Dyck words of semilength k equals the dimension of
the middle-weight infinitesimal-invariant subspace. -/
theorem finiteQubitDyckWordType_card_eq_middleInvariant_finrank
    (k : Nat) (hk : 0 < k) :
    Fintype.card (finiteQubitDyckWordType k) =
      Module.finrank ℂ
        (finiteQubitMiddleWeightInfinitesimalInvariantSubspace k) := by
  rw [finiteQubitDyckWordType_card_eq_choose_sub,
    finiteQubitMiddleWeightInfinitesimalInvariant_finrank k hk]

/-- Conditional completion criterion for a concrete finite family:
once its members have distinct prefix profiles and its cardinality is
Catalan, the existing triangular-independence theorem gives linear
independence and the family has exactly the dimension of the invariant
subspace. The Dyck-plan-to-family injectivity and profile identification
are separate obligations, so this theorem does not claim that those
hypotheses have already been discharged.
UNVERIFIED: pending the user's build. -/
theorem finiteQubitPerfectPairingSinglet_catalan_family_dimension
    {k : Nat} (hk : 0 < k)
    (S : Finset (FiniteQubitPerfectPairing k))
    (hprofiles : Function.Injective
      (fun P : {P // P ∈ S} =>
        finiteQubitPerfectPairingDyckPrefixProfile P.1))
    (hcard : S.card = catalan k) :
    LinearIndependent ℂ
        (fun P : {P // P ∈ S} =>
          finiteQubitPerfectPairingSinglet P.1) ∧
      S.card =
        Module.finrank ℂ
          (finiteQubitMiddleWeightInfinitesimalInvariantSubspace k) := by
  constructor
  · exact
      finiteQubitPerfectPairingSinglet_linearIndependent_of_profiles_injective
        S hprofiles
  · calc
      S.card = catalan k := hcard
      _ = Fintype.card (finiteQubitDyckWordType k) := by
        rw [finiteQubitDyckWordType_card]
      _ = Module.finrank ℂ
          (finiteQubitMiddleWeightInfinitesimalInvariantSubspace k) :=
        finiteQubitDyckWordType_card_eq_middleInvariant_finrank k hk


/-- Every finite perfect-pairing singlet lies in the middle-weight
infinitesimal-invariant subspace: it is annihilated by E, F, and H.
This packages the three separately proved finite ladder identities
as one subspace-membership theorem. It does not assert a Catalan basis
classification or an infinite-dimensional representation result. -/
theorem finiteQubitPerfectPairingSinglet_mem_middleWeightInfinitesimalInvariant
    {k : Nat} (P : FiniteQubitPerfectPairing k) :
    ⟨finiteQubitPerfectPairingSinglet P,
      finiteQubitPerfectPairingSinglet_mem_middleWeight P⟩ ∈
      finiteQubitMiddleWeightInfinitesimalInvariantSubspace k := by
  change finiteQubitLadderE (2 * k)
      (finiteQubitPerfectPairingSinglet P) = 0 ∧
    finiteQubitLadderF (2 * k)
      (finiteQubitPerfectPairingSinglet P) = 0 ∧
    finiteQubitLadderH (2 * k)
      (finiteQubitPerfectPairingSinglet P) = 0
  exact ⟨finiteQubitLadderE_perfectPairingSinglet P,
    finiteQubitLadderF_perfectPairingSinglet P,
    finiteQubitLadderH_perfectPairingSinglet P⟩


attribute [irreducible] finiteQubitMiddleWeightInfinitesimalInvariantSubspace

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in

/-- The two conditions for the noncrossing singlet family indexed by
a finite set S to be a basis of the middle-weight infinitesimal-invariant
subspace: linear independence and spanning. The hypotheses explicitly
retain the two obligations not yet discharged for the concrete recursive
Dyck-plan image: profile injectivity and Catalan cardinality of that image.
The statement concerns the finite common kernel of E, F, and H, not the
group-fixed subspace. -/
theorem finiteQubitPerfectPairingSinglet_basis_of_catalan
    {k : Nat} (hk : 0 < k)
    (S : Finset (FiniteQubitPerfectPairing k))
    (hnc : ∀ P ∈ S, finiteQubitPerfectPairingNoncrossing P)
    (hprofiles : Function.Injective
      (fun P : {P // P ∈ S} =>
        finiteQubitPerfectPairingDyckPrefixProfile P.1))
    (hcard : S.card = catalan k) :
    (let v : {P // P ∈ S} →
        finiteQubitMiddleWeightInfinitesimalInvariantSubspace k := fun P =>
      ⟨⟨finiteQubitPerfectPairingSinglet P.1,
          finiteQubitPerfectPairingSinglet_mem_middleWeight P.1⟩,
        finiteQubitPerfectPairingSinglet_mem_middleWeightInfinitesimalInvariant
          P.1⟩
     LinearIndependent ℂ v ∧
       Submodule.span ℂ (Set.range v) = ⊤) := by
  classical
  let v : {P // P ∈ S} →
      finiteQubitMiddleWeightInfinitesimalInvariantSubspace k := fun P =>
    ⟨⟨finiteQubitPerfectPairingSinglet P.1,
        finiteQubitPerfectPairingSinglet_mem_middleWeight P.1⟩,
      finiteQubitPerfectPairingSinglet_mem_middleWeightInfinitesimalInvariant
        P.1⟩
  let incl :
      finiteQubitMiddleWeightInfinitesimalInvariantSubspace k →ₗ[ℂ] (FiniteQubitBitString (2 * k) → ℂ) :=
    (finiteQubitWeightSubspace (2 * k) k).subtype.comp (finiteQubitMiddleWeightInfinitesimalInvariantSubspace k).subtype
  have hli0 :=
    finiteQubitPerfectPairingSinglet_linearIndependent_of_profiles_injective
      S hprofiles
  have hli : LinearIndependent ℂ v :=
    LinearIndependent.of_comp incl (by
      simpa [v, incl, Function.comp_def,
        Submodule.subtype_apply] using hli0)
  have hspan : Submodule.span ℂ (Set.range v) = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      (K := ℂ)
      (V := finiteQubitMiddleWeightInfinitesimalInvariantSubspace k)
      (S := Submodule.span ℂ (Set.range v))
      (calc
        Module.finrank ℂ (Submodule.span ℂ (Set.range v)) =
            Fintype.card {P // P ∈ S} := finrank_span_eq_card hli
        _ = S.card := by simp
        _ = catalan k := hcard
        _ = Fintype.card (finiteQubitDyckWordType k) := by
          rw [finiteQubitDyckWordType_card]
        _ = Module.finrank ℂ (finiteQubitMiddleWeightInfinitesimalInvariantSubspace k) :=
          finiteQubitDyckWordType_card_eq_middleInvariant_finrank k hk)
  exact ⟨hli, hspan⟩


/-- The concrete Dyck-plan image family has singlets which form a
basis (linear independence and spanning) of the finite middle-weight
E/F/H infinitesimal-invariant subspace. Its noncrossing property,
profile injectivity, and Catalan cardinality are all discharged by
the concrete construction. This is not a claim about the full
group-fixed subspace; integration from the Lie algebra action is
separate. -/
theorem finiteQubitDyckPlanPairingSet_singlet_basis
    (k : Nat) (hk : 0 < k) :
    (let S := finiteQubitDyckPlanPairingSet k
     let v : {P // P ∈ S} →
        finiteQubitMiddleWeightInfinitesimalInvariantSubspace k := fun P =>
       ⟨⟨finiteQubitPerfectPairingSinglet P.1,
           finiteQubitPerfectPairingSinglet_mem_middleWeight P.1⟩,
         finiteQubitPerfectPairingSinglet_mem_middleWeightInfinitesimalInvariant
           P.1⟩
     LinearIndependent ℂ v ∧
       Submodule.span ℂ (Set.range v) = ⊤) := by
  let S := finiteQubitDyckPlanPairingSet k
  have hinj :
      Function.Injective (finiteQubitDyckWordType_toPerfectPairing k) :=
    finiteQubitDyckWordType_toPerfectPairing_injective k
  have hcard : S.card = catalan k :=
    finiteQubitDyckPlanPairingSet_card k hinj
  exact finiteQubitPerfectPairingSinglet_basis_of_catalan
    hk S (finiteQubitDyckPlanPairingSet_noncrossing k)
    (finiteQubitDyckPlanPairingSet_profile_injective k) hcard



/-- Site relabelling commutes with the componentwise diagonal SU(2)
action. The finite sum is reindexed by the induced permutation of
computational-basis bit strings, while the product of local matrix
coefficients is invariant under the corresponding permutation of sites. -/
theorem finiteQubitDiagonalSU2Matrix_mulVec_siteRelabel
    {n : ℕ} (e : Fin n ≃ Fin n) (W : FiniteQubitSU2)
    (v : FiniteQubitBitString n → ℂ) :
    Matrix.mulVec (finiteQubitDiagonalSU2Matrix n W)
        (finiteQubitVectorRelabel e v) =
      finiteQubitVectorRelabel e
        (Matrix.mulVec (finiteQubitDiagonalSU2Matrix n W) v) := by
  classical
  let rEquiv : FiniteQubitBitString n ≃ FiniteQubitBitString n :=
    { toFun := finiteQubitSiteRelabel e
      invFun := finiteQubitSiteRelabel e.symm
      left_inv := by
        intro x
        funext i
        simp [finiteQubitSiteRelabel]
      right_inv := by
        intro x
        funext i
        simp [finiteQubitSiteRelabel] }
  ext x
  simp only [Matrix.mulVec, finiteQubitDiagonalSU2Matrix,
    finiteQubitVectorRelabel, finiteQubitSiteRelabel]
  calc
    (∑ y : FiniteQubitBitString n,
        (∏ i : Fin n,
          (W : Matrix (Fin 2) (Fin 2) ℂ) (x i) (y i)) *
          v (finiteQubitSiteRelabel e y)) =
      ∑ z : FiniteQubitBitString n,
        (∏ i : Fin n,
          (W : Matrix (Fin 2) (Fin 2) ℂ) (x (e i)) (z i)) *
          v z := by
        apply Fintype.sum_equiv rEquiv
        intro y
        have hprod :
            (∏ i : Fin n,
              (W : Matrix (Fin 2) (Fin 2) ℂ) (x i) (y i)) =
            ∏ i : Fin n,
              (W : Matrix (Fin 2) (Fin 2) ℂ) (x (e i)) (y (e i)) := by
          exact Fintype.prod_equiv e.symm
            (fun i : Fin n =>
              (W : Matrix (Fin 2) (Fin 2) ℂ) (x i) (y i))
            (fun i : Fin n =>
              (W : Matrix (Fin 2) (Fin 2) ℂ) (x (e i)) (y (e i)))
            (by intro i; simp)
        change
          (∏ i : Fin n,
            (W : Matrix (Fin 2) (Fin 2) ℂ) (x i) (y i)) *
            v (finiteQubitSiteRelabel e y) =
          (∏ i : Fin n,
            (W : Matrix (Fin 2) (Fin 2) ℂ) (x (e i))
              (finiteQubitSiteRelabel e y i)) *
            v (finiteQubitSiteRelabel e y)
        rw [hprod]
        rfl

/-- Every oriented finite perfect-pairing singlet is invariant under
the componentwise diagonal SU(2) action. This follows by transporting
the standard adjacent-pairing invariance through the explicit finite
site permutation; it does not assert that the full group-fixed
subspace equals the E/F/H common kernel. -/
theorem finiteQubitPerfectPairingSinglet_invariant
    {k : ℕ} (P : FiniteQubitPerfectPairing k)
    (W : FiniteQubitSU2) :
    Matrix.mulVec (finiteQubitDiagonalSU2Matrix (2 * k) W)
        (finiteQubitPerfectPairingSinglet P) =
      finiteQubitPerfectPairingSinglet P := by
  have hrepr :
      finiteQubitPerfectPairingSinglet P =
        finiteQubitVectorRelabel
          (finiteQubitPerfectPairingSiteEquiv P)
          (finiteQubitStandardPairingSinglet k) := by
    funext x
    exact finiteQubitPerfectPairingSinglet_eq_relabelled_standard P x
  rw [hrepr,
    finiteQubitDiagonalSU2Matrix_mulVec_siteRelabel
      (finiteQubitPerfectPairingSiteEquiv P) W
      (finiteQubitStandardPairingSinglet k),
    finiteQubitStandardPairingSinglet_invariant k W]


/-- Every vector in the finite middle-weight E/F/H common kernel is
fixed by every element of the componentwise diagonal finite SU(2)
action. The concrete Dyck-plan singlet family is a basis of this
kernel, and each basis singlet is group-invariant. This proves the
Lie-algebra-kernel-to-group-fixed implication in this finite
coordinate representation; it makes no infinite-dimensional claim. -/
theorem finiteQubitMiddleWeightInfinitesimalInvariantSubspace_diagonalSU2_fixed
    (k : Nat) (hk : 0 < k) (W : FiniteQubitSU2)
    (z : finiteQubitMiddleWeightInfinitesimalInvariantSubspace k) :
    Matrix.mulVec (finiteQubitDiagonalSU2Matrix (2 * k) W)
        ((finiteQubitWeightSubspace (2 * k) k).subtype
          ((finiteQubitMiddleWeightInfinitesimalInvariantSubspace k).subtype z)) =
      ((finiteQubitWeightSubspace (2 * k) k).subtype
        ((finiteQubitMiddleWeightInfinitesimalInvariantSubspace k).subtype z)) := by
  classical
  let S := finiteQubitDyckPlanPairingSet k
  let v : {P // P ∈ S} →
      finiteQubitMiddleWeightInfinitesimalInvariantSubspace k := fun P =>
    ⟨⟨finiteQubitPerfectPairingSinglet P.1,
        finiteQubitPerfectPairingSinglet_mem_middleWeight P.1⟩,
      finiteQubitPerfectPairingSinglet_mem_middleWeightInfinitesimalInvariant
        P.1⟩
  let incl :
      finiteQubitMiddleWeightInfinitesimalInvariantSubspace k →ₗ[ℂ]
        (FiniteQubitBitString (2 * k) → ℂ) :=
    (finiteQubitWeightSubspace (2 * k) k).subtype.comp
      (finiteQubitMiddleWeightInfinitesimalInvariantSubspace k).subtype
  have hspan : Submodule.span ℂ (Set.range v) = ⊤ := by
    simpa [S, v] using
      (finiteQubitDyckPlanPairingSet_singlet_basis k hk).2
  have hz : z ∈ Submodule.span ℂ (Set.range v) := by
    rw [hspan]
    simp
  have hfixed : ∀ x : finiteQubitMiddleWeightInfinitesimalInvariantSubspace k,
      x ∈ Submodule.span ℂ (Set.range v) →
        Matrix.mulVec (finiteQubitDiagonalSU2Matrix (2 * k) W) (incl x) =
          incl x := by
    intro x hx
    refine Submodule.span_induction (p := fun x _ =>
      Matrix.mulVec (finiteQubitDiagonalSU2Matrix (2 * k) W) (incl x) =
        incl x) ?_ ?_ ?_ ?_ hx
    · intro y hy
      rcases hy with ⟨P, rfl⟩
      simpa [incl, v] using
        finiteQubitPerfectPairingSinglet_invariant P.1 W
    · simp [incl]
    · intro a b _ _ ha hb
      change Matrix.mulVec (finiteQubitDiagonalSU2Matrix (2 * k) W)
          (incl a + incl b) = incl a + incl b
      rw [Matrix.mulVec_add, ha, hb]
    · intro c a _ ha
      change Matrix.mulVec (finiteQubitDiagonalSU2Matrix (2 * k) W)
          (c • incl a) = c • incl a
      rw [Matrix.mulVec_smul, ha]
  simpa [incl] using hfixed z hz

end CRPCRD
