module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic

@[expose] public section

/-!
# Spec-Gate for *Boolean promise CSPs in degrees four and five*

This module defines the human-auditable mathematical statements of all main theorems,
propositions, lemmas, and corollaries in
*Boolean promise CSPs in degrees four and five: tensor lifting and layered hardness*
(Qian Peng and Peiwei Wu), with zero internal proof dependencies.

## Explicit External Interfaces (Zero Custom Axioms)
Every theorem in this project compiles purely inside the Lean 4 kernel with no proof gaps,
no custom axioms, and no native evaluation escapes, keeping `#print axioms` strictly within
`[propext, Classical.choice, Quot.sound]`.

Two published external inputs are represented explicitly as `Prop` hypotheses rather than
axioms:
1. `DisjointSubtensorARHyp s` (for tensor orders `s ≥ 3`): the qualitative combination of
   Karam (*Adv. Combin.* 2026:10, Theorems 1.4 & 1.7) and Milićević (*GAFA* 2019,
   Theorem 3) over `𝔽₂` — namely, high essential partition rank in the coordinate basis
   supplies `s` pairwise disjoint bounded-size coordinate sets on whose spans analytic
   rank exceeds any prescribed threshold. At `s = 2`, `DisjointSubtensorARHyp 2` is proved
   unconditionally inside this formalization.
2. `BGWZDecisionHyp` and `BanakhKozikHardnessHyp` (used only for the complexity-theory
   corollaries in `CorDecisionDichotomyStmt`): Brakensiek–Guruswami–Wrochna–Živný
   (*SICOMP* 2020, Theorem 5.1) and Banakh–Kozik (*LICS* 2024, Theorem 3.1). The pure
   algebraic layered-choice corollaries (`CorDecisionDeg4AlgStmt`,
   `CorDecisionDeg5SmallAlgStmt`) do not use these complexity interfaces.
-/

namespace PCSP45.SpecGate

/-! ## 1. Boolean Cube, Polynomials over 𝔽₂, Minors, and Widths -/

/-- The `n`-dimensional Boolean cube `𝔽₂^n`. -/
abbrev Cube (n : ℕ) : Type := Fin n → Bool

/-- An `n`-ary Boolean operation `𝔽₂^n → 𝔽₂`. -/
abbrev BoolOp (n : ℕ) : Type := Cube n → Bool

/-- Zero vector `0 ∈ 𝔽₂^n`. -/
def vZero {n : ℕ} : Cube n := fun _ => false

/-- All-ones vector `o = 1_n ∈ 𝔽₂^n`. -/
def vOne {n : ℕ} : Cube n := fun _ => true

/-- Componentwise XOR (addition in `𝔽₂^n`). -/
def vAdd {n : ℕ} (x y : Cube n) : Cube n := fun i => xor (x i) (y i)

/-- Standard basis vector `e_i ∈ 𝔽₂^n`. -/
def stdBasis {n : ℕ} (i : Fin n) : Cube n := fun j => decide (j = i)

/-- Indicator vector of a subset `S ⊆ Fin n`. -/
def indSet {n : ℕ} (S : Finset (Fin n)) : Cube n := fun i => decide (i ∈ S)

/-- Parity sum (XOR) of a Boolean function over a finite set. -/
def finsetXor {α : Type*} (s : Finset α) (f : α → Bool) : Bool :=
  decide ((s.filter (fun a => f a = true)).card % 2 = 1)

/-- Dot product over `𝔽₂`. -/
def dotF2 {n : ℕ} (u v : Cube n) : Bool :=
  finsetXor Finset.univ (fun i => u i && v i)

/-- Hamming weight of `x ∈ 𝔽₂^n`. -/
def wt {n : ℕ} (x : Cube n) : ℕ :=
  (Finset.univ.filter (fun i => x i = true)).card

/-- A Boolean map `A : 𝔽₂^n → 𝔽₂^m` is `𝔽₂`-linear if it preserves XOR (hence also `0`). -/
def IsLinearMap {n m : ℕ} (A : Cube n → Cube m) : Prop :=
  ∀ x y : Cube n, A (vAdd x y) = vAdd (A x) (A y)

/-- Elementary symmetric Boolean polynomial `e_j(x) = ∑_{|S|=j} ∏_{i∈S} x_i ≡ C(wt x, j) mod 2`. -/
def elemSym (j : ℕ) {n : ℕ} (x : Cube n) : Bool :=
  decide (Nat.choose (wt x) j % 2 = 1)

/-- Minor substitution `f^π(y) = f(y_{π(0)}, ..., y_{π(n-1)})`. -/
def minor {n p : ℕ} (f : BoolOp n) (π : Fin n → Fin p) : BoolOp p :=
  fun y => f (fun i => y (π i))

/-- An operation is pinned if `f(0) = 0` and `f(1) = 1`. -/
def IsPinned {n : ℕ} (f : BoolOp n) : Prop :=
  f vZero = false ∧ f vOne = true

/-- An operation is symmetric if its value depends only on the Hamming weight. -/
def IsSymmetric {n : ℕ} (f : BoolOp n) : Prop :=
  ∀ x y : Cube n, wt x = wt y → f x = f y

/-- Weight in the first block `{i : i.val < m'}` of `Fin (m' + n')`. -/
def leftBlockWt (m' n' : ℕ) (x : Cube (m' + n')) : ℕ :=
  (Finset.univ.filter (fun i : Fin (m' + n') => i.val < m' ∧ x i = true)).card

/-- Weight in the second block `{i : m' ≤ i.val}` of `Fin (m' + n')`. -/
def rightBlockWt (m' n' : ℕ) (x : Cube (m' + n')) : ℕ :=
  (Finset.univ.filter (fun i : Fin (m' + n') => m' ≤ i.val ∧ x i = true)).card

/-- Two-block symmetry on blocks of sizes `m'` and `n'`. -/
def IsTwoBlockSym (m' n' : ℕ) (f : BoolOp (m' + n')) : Prop :=
  ∀ x y : Cube (m' + n'),
    leftBlockWt m' n' x = leftBlockWt m' n' y →
    rightBlockWt m' n' x = rightBlockWt m' n' y →
    f x = f y

/-- Weight in the size-`k` block of `Fin (2 * k + 1)`. -/
def widthLeftWt (k : ℕ) (x : Cube (2 * k + 1)) : ℕ :=
  (Finset.univ.filter (fun i : Fin (2 * k + 1) => i.val < k ∧ x i = true)).card

/-- Weight in the size-`(k + 1)` block of `Fin (2 * k + 1)`. -/
def widthRightWt (k : ℕ) (x : Cube (2 * k + 1)) : ℕ :=
  (Finset.univ.filter (fun i : Fin (2 * k + 1) => k ≤ i.val ∧ x i = true)).card

/-- Width-`k` block symmetry on `2k + 1` variables (blocks of sizes `k` and `k + 1`). -/
def IsBlockSym (k : ℕ) (f : BoolOp (2 * k + 1)) : Prop :=
  ∀ x y : Cube (2 * k + 1),
    widthLeftWt k x = widthLeftWt k y →
    widthRightWt k x = widthRightWt k y →
    f x = f y

/-- An arity-indexed family of Boolean operations. -/
abbrev OpFamily : Type := ∀ n : ℕ, BoolOp n → Prop

/-- A minion is a family of operations of positive arity closed under all minor maps. -/
def IsMinion (ℱ : OpFamily) : Prop :=
  (∀ n f, ℱ n f → 1 ≤ n) ∧
  (∀ n p f (π : Fin n → Fin p), 1 ≤ p → ℱ n f → ℱ p (minor f π))

/-- A family has width `k` if some operation in it has a width-`k` block-symmetric minor. -/
def HasWidth (k : ℕ) (ℱ : OpFamily) : Prop :=
  ∃ (n : ℕ) (f : BoolOp n), ℱ n f ∧
    ∃ π : Fin n → Fin (2 * k + 1), IsBlockSym k (minor f π)

/-- A family misses width `k` if no operation in it admits a width-`k` minor. -/
def MissesWidth (k : ℕ) (ℱ : OpFamily) : Prop :=
  ¬ HasWidth k ℱ

/-- A finite Boolean promise template `Γ = (A, B)` with homomorphism `A → B`. -/
structure BoolTemplate where
  numRels : ℕ
  arity : Fin numRels → ℕ
  strong : (r : Fin numRels) → Set (Fin (arity r) → Bool)
  weak : (r : Fin numRels) → Set (Fin (arity r) → Bool)
  hom : ∃ h : Bool → Bool, ∀ r x, x ∈ strong r → (fun j => h (x j)) ∈ weak r

/-- `f` is an `n`-ary polymorphism of `Γ` (`n ≥ 1`). -/
def IsPol (Γ : BoolTemplate) {n : ℕ} (f : BoolOp n) : Prop :=
  1 ≤ n ∧ ∀ (r : Fin Γ.numRels) (M : Fin n → Fin (Γ.arity r) → Bool),
    (∀ i, M i ∈ Γ.strong r) → (fun j => f (fun i => M i j)) ∈ Γ.weak r

/-- The polymorphism minion `Pol(Γ)`. -/
def Pol (Γ : BoolTemplate) : OpFamily := fun _ f => IsPol Γ f

/-- `Pol(Γ)` is always a minion. -/
theorem pol_isMinion (Γ : BoolTemplate) : IsMinion (Pol Γ) := by
  refine ⟨fun _ _ hf => hf.1, fun n p f π hp hf => ⟨hp, ?_⟩⟩
  intro r M hM
  exact hf.2 r (fun i => M (π i)) (fun i => hM (π i))

/-! ## 2. Algebraic Degree, Polars, and Tensor Ranks over 𝔽₂ -/

/-- Möbius / ANF coefficient of the monomial `∏_{i ∈ S} x_i` in the unique squarefree
polynomial over `𝔽₂` representing `f`. -/
def anfCoeff {n : ℕ} (f : BoolOp n) (S : Finset (Fin n)) : Bool :=
  finsetXor S.powerset (fun T => f (indSet T))

/-- `f` has algebraic degree at most `d` over `𝔽₂`. -/
def HasDegLe (d : ℕ) {n : ℕ} (f : BoolOp n) : Prop :=
  ∀ S : Finset (Fin n), anfCoeff f S = true → S.card ≤ d

/-- `f` has exact algebraic degree `d` over `𝔽₂`. -/
def HasExactDeg (d : ℕ) {n : ℕ} (f : BoolOp n) : Prop :=
  HasDegLe d f ∧ ∃ S : Finset (Fin n), S.card = d ∧ anfCoeff f S = true

/-- Raw discrete derivative `Δ_h f(x) = f(x + h) + f(x)`. -/
def rawDiff {n : ℕ} (h : Cube n) (f : BoolOp n) : BoolOp n :=
  fun x => xor (f (vAdd x h)) (f x)

/-- Normalized complement derivative `∂f(x) = f(o + x) + f(x) + f(o)`. -/
def normCompDeriv {n : ℕ} (f : BoolOp n) : BoolOp n :=
  fun x => xor (xor (f (vAdd vOne x)) (f x)) (f vOne)

/-- Iterated discrete derivative `Δ_{h_0} ⋯ Δ_{h_{s-1}} f`. -/
def iterDiff {n : ℕ} : (s : ℕ) → (Fin s → Cube n) → BoolOp n → BoolOp n
  | 0, _, f => f
  | s + 1, hs, f => rawDiff (hs 0) (iterDiff s (fun i => hs i.succ) f)

/-- Order-`s` top polar `d_s f(h_0, ..., h_{s-1}) = (Δ_{h_0} ⋯ Δ_{h_{s-1}} f)(0)`. -/
def polar {n : ℕ} (s : ℕ) (f : BoolOp n) (hs : Fin s → Cube n) : Bool :=
  iterDiff s hs f vZero

/-- An order-`s` form `T : ∏_{ν : Fin s} 𝔽₂^{dims ν} → 𝔽₂` is multilinear over `𝔽₂`. -/
def IsMultilinearForm {s : ℕ} {dims : Fin s → ℕ}
    (T : ((ν : Fin s) → Cube (dims ν)) → Bool) : Prop :=
  ∀ (ν : Fin s) (x : (μ : Fin s) → Cube (dims μ)) (u v : Cube (dims ν)),
    T (Function.update x ν (vAdd u v)) =
      xor (T (Function.update x ν u)) (T (Function.update x ν v))

/-- Symmetry of a homogeneous-dimension order-`s` form `T : (𝔽₂^n)^s → 𝔽₂`. -/
def IsSymmetricForm {s n : ℕ} (T : (Fin s → Cube n) → Bool) : Prop :=
  ∀ (σ : Equiv.Perm (Fin s)) (x : Fin s → Cube n), T (fun ν => x (σ ν)) = T x

/-- Alternating property: `T(x) = 0` whenever two arguments coincide. -/
def IsAlternatingForm {s n : ℕ} (T : (Fin s → Cube n) → Bool) : Prop :=
  ∀ (x : Fin s → Cube n) (i j : Fin s), i ≠ j → x i = x j → T x = false

/-- `F` depends only on the modes in `I`. -/
def DependsOnlyOn {s : ℕ} {dims : Fin s → ℕ} (I : Finset (Fin s))
    (F : ((ν : Fin s) → Cube (dims ν)) → Bool) : Prop :=
  ∀ x y, (∀ ν ∈ I, x ν = y ν) → F x = F y

/-- `F` is a multilinear form on the modes in `I` (independent of modes outside `I`). -/
def IsMultilinearOn {s : ℕ} {dims : Fin s → ℕ} (I : Finset (Fin s))
    (F : ((ν : Fin s) → Cube (dims ν)) → Bool) : Prop :=
  DependsOnlyOn I F ∧
  ∀ (ν : Fin s), ν ∈ I → ∀ (x : (μ : Fin s) → Cube (dims μ)) (u v : Cube (dims ν)),
    F (Function.update x ν (vAdd u v)) =
      xor (F (Function.update x ν u)) (F (Function.update x ν v))

/-- A partition-rank-one term is a product of two multilinear forms on a nontrivial
bipartition `(I, Iᶜ)` of the `s` modes. -/
def IsPartitionRankOne {s : ℕ} {dims : Fin s → ℕ}
    (P : ((ν : Fin s) → Cube (dims ν)) → Bool) : Prop :=
  ∃ I : Finset (Fin s), I.Nonempty ∧ I ≠ Finset.univ ∧
    ∃ A B, IsMultilinearOn I A ∧ IsMultilinearOn (Finset.univ \ I) B ∧
      ∀ x, P x = (A x && B x)

/-- Partition rank at most `r` (for `s = 3` this is slice rank; for `s = 2`, matrix rank). -/
def HasPartitionRankLe {s : ℕ} {dims : Fin s → ℕ} (r : ℕ)
    (T : ((ν : Fin s) → Cube (dims ν)) → Bool) : Prop :=
  ∃ P : Fin r → ((ν : Fin s) → Cube (dims ν)) → Bool,
    (∀ j, IsPartitionRankOne (P j)) ∧
    ∀ x, T x = finsetXor Finset.univ (fun j => P j x)

/-- Slice rank at most `r` for trilinear forms (definitionally equal to partition rank in order 3). -/
abbrev HasSliceRankLe {dims : Fin 3 → ℕ} (r : ℕ)
    (T : ((ν : Fin 3) → Cube (dims ν)) → Bool) : Prop :=
  HasPartitionRankLe r T

/-- Essential partition rank at most `r` in the coordinate basis: there exists a
(possibly nonsymmetric) multilinear completion `R` of partition rank `≤ r` agreeing with `T`
on all tuples of pairwise distinct standard basis vectors. -/
def HasEssentialPRLe {s n : ℕ} (r : ℕ) (T : (Fin s → Cube n) → Bool) : Prop :=
  ∃ R : (Fin s → Cube n) → Bool,
    IsMultilinearForm R ∧ HasPartitionRankLe r R ∧
    ∀ idx : Fin s → Fin n, Function.Injective idx →
      R (fun ν => stdBasis (idx ν)) = T (fun ν => stdBasis (idx ν))

/-- Sign `(-1)^b ∈ {1, -1}` in `ℤ`. -/
def boolSign (b : Bool) : ℤ := if b then -1 else 1

/-- Unnormalized bias sum `∑_{x} (-1)^{T(x)} ∈ ℤ`. -/
def tensorBiasSum {s : ℕ} {dims : Fin s → ℕ}
    (T : ((ν : Fin s) → Cube (dims ν)) → Bool) : ℤ :=
  ∑ x : (ν : Fin s) → Cube (dims ν), boolSign (T x)

/-- Analytic rank strictly greater than `A`, i.e., `2^A · E[(-1)^T] < 1`. -/
def HasAnalyticRankGt {s : ℕ} {dims : Fin s → ℕ} (A : ℕ)
    (T : ((ν : Fin s) → Cube (dims ν)) → Bool) : Prop :=
  (2 : ℤ) ^ A * tensorBiasSum T < (2 : ℤ) ^ (∑ ν : Fin s, dims ν)

/-- Restrict an order-`s` form `T` on `(𝔽₂^n)^s` along coordinate embeddings `emb`. -/
def restrictTensor {s n : ℕ} (T : (Fin s → Cube n) → Bool)
    {sz : Fin s → ℕ} (emb : (ν : Fin s) → Fin (sz ν) → Fin n) :
    ((ν : Fin s) → Cube (sz ν)) → Bool :=
  fun x => T (fun ν i =>
    finsetXor Finset.univ (fun j : Fin (sz ν) => if emb ν j = i then x ν j else false))

/-- **External Published Tensor-Rank Interface** (Karam *Adv. Combin.* 2026:10,
Theorems 1.4 & 1.7 + Milićević *GAFA* 2019, Theorem 3, qualitative form over `𝔽₂`):
high essential partition rank in order `s` yields `s` pairwise disjoint bounded-size
coordinate sets on whose spans analytic rank exceeds `A`.
Note: At `s = 2`, `DisjointSubtensorARHyp 2` is proved unconditionally in `PCSP45`. -/
def DisjointSubtensorARHyp (s : ℕ) : Prop :=
  ∀ A : ℕ, ∃ R F : ℕ, ∀ (n : ℕ) (T : (Fin s → Cube n) → Bool),
    IsMultilinearForm T →
    (∀ r < R, ¬ HasEssentialPRLe r T) →
    ∃ (sz : Fin s → ℕ) (emb : (ν : Fin s) → Fin (sz ν) → Fin n),
      (∀ ν, sz ν ≤ F) ∧
      (∀ ν, Function.Injective (emb ν)) ∧
      (∀ ν₁ ν₂, ν₁ ≠ ν₂ → ∀ j₁ j₂, emb ν₁ j₁ ≠ emb ν₂ j₂) ∧
      HasAnalyticRankGt A (restrictTensor T emb)

/-! ## 3. Coordinate Lists, Layered Chains, and Factor Presentations -/

/-- A coordinate list assignment on Boolean operations. -/
abbrev CoordLists : Type := ∀ n : ℕ, BoolOp n → Finset (Fin n)

/-- An ordinary minor chain of `L` arrows inside `ℱ`. -/
structure MinorChain (ℱ : OpFamily) (L : ℕ) where
  arity : Fin (L + 1) → ℕ
  op : (i : Fin (L + 1)) → BoolOp (arity i)
  mem : ∀ i, ℱ (arity i) (op i)
  step : (i : Fin L) → Fin (arity i.castSucc) → Fin (arity i.succ)
  minor_eq : ∀ i, minor (op i.castSucc) (step i) = op i.succ

/-- Adjacent overlap along a minor chain with respect to coordinate lists `I`. -/
def HasAdjacentOverlap {ℱ : OpFamily} {L : ℕ} (I : CoordLists) (ch : MinorChain ℱ L) : Prop :=
  ∃ i : Fin L, ∃ a ∈ I (ch.arity i.castSucc) (ch.op i.castSucc),
    ch.step i a ∈ I (ch.arity i.succ) (ch.op i.succ)

/-- Bounded coordinate lists of size `≤ B` with adjacent overlap on every chain of `L` arrows. -/
def HasBoundedAdjacentOverlap (ℱ : OpFamily) (B L : ℕ) : Prop :=
  ∃ I : CoordLists,
    (∀ n f, ℱ n f → (I n f).card ≤ B) ∧
    (∀ ch : MinorChain ℱ L, HasAdjacentOverlap I ch)

/-- Ordinary one-arrow choice with list bound `B`. -/
def HasOrdinaryOneArrowChoice (ℱ : OpFamily) (B : ℕ) : Prop :=
  ∃ I : CoordLists,
    (∀ n f, ℱ n f → (I n f).card ≤ B) ∧
    ∀ n p f g (π : Fin n → Fin p), ℱ n f → ℱ p g → minor f π = g →
      ∃ a ∈ I n f, π a ∈ I p g

/-- Injective one-arrow choice with list bound `B`. -/
def HasInjectiveOneArrowChoice (ℱ : OpFamily) (B : ℕ) : Prop :=
  ∃ I : CoordLists,
    (∀ n f, ℱ n f → (I n f).card ≤ B) ∧
    ∀ n p f g (π : Fin n → Fin p), ℱ n f → ℱ p g → minor f π = g →
      Set.InjOn π (I n f : Set (Fin n)) →
      ∃ a ∈ I n f, π a ∈ I p g

/-- `f` is a Boolean function of at most `m` classical polynomials of degree at most `d`. -/
def HasBoundedDegFactors (d m : ℕ) {n : ℕ} (f : BoolOp n) : Prop :=
  ∃ (P : Fin m → BoolOp n) (dec : (Fin m → Bool) → Bool),
    (∀ j, HasDegLe d (P j)) ∧ ∀ x, f x = dec (fun j => P j x)

/-- `f` reads a weighted sum in an abelian `2`-group of order `≤ Gord`, together with
at most `m` classical polynomials of degree at most `3`, through an arbitrary decoder. -/
def HasMixedGroupCubicPresentation (Gord m : ℕ) {n : ℕ} (f : BoolOp n) : Prop :=
  ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G),
    (∃ e : ℕ, Fintype.card G = 2 ^ e) ∧ Fintype.card G ≤ Gord ∧
    ∃ (w : Fin n → G) (P : Fin m → BoolOp n) (dec : G → (Fin m → Bool) → Bool),
      (∀ j, HasDegLe 3 (P j)) ∧
      ∀ x : Cube n, f x = dec (∑ i : Fin n, if x i then w i else 0) (fun j => P j x)

/-- `h` is an `S`-avoiding minor of `f`: a substitution sending `S` to a free default `t`
produces `h(y)` for both values of `t`. -/
def IsSAvoidingMinor {n p : ℕ} (f : BoolOp n) (S : Finset (Fin n)) (h : BoolOp p) : Prop :=
  1 ≤ p ∧ ∃ π : Fin n → Option (Fin p),
    (∀ i ∈ S, π i = none) ∧
    ∀ (y : Cube p) (t : Bool),
      f (fun i => match π i with | some j => y j | none => t) = h y

/-- Avoiding-minor hierarchy `𝒟_j` at list budget `B`. -/
def InAvoidLevel (B : ℕ) : ℕ → ∀ {n : ℕ}, BoolOp n → Prop
  | 0, _, _ => False
  | j + 1, _, f => ∃ S : Finset (Fin _), S.card ≤ B ∧
      ∀ (p : ℕ) (h : BoolOp p), IsSAvoidingMinor f S h → InAvoidLevel B j h

/-! ## 4. Main Theorem Statements (Sections 1–6) -/

/-- **Theorem 1.1** (`th:cubic`, Coordinate lists from cubic factors):
Fix `m` and `k ≥ 2`. Any minion missing width `k` whose operations are Boolean functions
of at most `m` classical cubics admits uniform `B, L` (depending only on `m, k`) with
adjacent overlap on every ordinary chain of `L` arrows. -/
def ThCubicStmt : Prop :=
  DisjointSubtensorARHyp 3 →
  ∀ (m k : ℕ), 2 ≤ k →
    ∃ B L : ℕ, ∀ (ℱ : OpFamily),
      IsMinion ℱ → MissesWidth k ℱ →
      (∀ n f, ℱ n f → HasBoundedDegFactors 3 m f) →
      HasBoundedAdjacentOverlap ℱ B L

/-- **Theorem 1.2(1)** (`th:mixed`, Mixed `2`-group and cubic factors):
Fix `k ≥ 2`, a `2`-group order bound `Gord`, and a cubic count `m`. Any minion missing
width `k` whose operations have mixed `2`-group + cubic presentations has uniform
bounded lists with adjacent overlap on every chain of `L` arrows. -/
def ThMixedGroupCubicStmt : Prop :=
  DisjointSubtensorARHyp 3 →
  ∀ (Gord m k : ℕ), 2 ≤ k →
    ∃ B L : ℕ, ∀ (ℱ : OpFamily),
      IsMinion ℱ → MissesWidth k ℱ →
      (∀ n f, ℱ n f → HasMixedGroupCubicPresentation Gord m f) →
      HasBoundedAdjacentOverlap ℱ B L

/-- **Theorem 1.2(2)** (`th:mixed`, Degree at most five at missing width two or three):
Fix `k ∈ {2, 3}`. Any minion of Boolean operations of degree at most five missing width
`k` has uniform bounded lists with adjacent overlap on every chain of `L` arrows. -/
def ThMixedDeg5SmallWidthStmt : Prop :=
  DisjointSubtensorARHyp 3 → DisjointSubtensorARHyp 4 →
  ∀ k : ℕ, (k = 2 ∨ k = 3) →
    ∃ B L : ℕ, ∀ (ℱ : OpFamily),
      IsMinion ℱ → MissesWidth k ℱ →
      (∀ n f, ℱ n f → HasDegLe 5 f) →
      HasBoundedAdjacentOverlap ℱ B L

/-- **Corollary 1.3 (Algebraic Core, Degree ≤ 4)**:
Any finite Boolean promise template whose polymorphisms have degree at most four and miss
some width `k ≥ 2` admits bounded coordinate lists with adjacent overlap on every chain of
length `L` (depending only on `k`). -/
def CorDecisionDeg4AlgStmt : Prop :=
  DisjointSubtensorARHyp 3 →
  ∀ k : ℕ, 2 ≤ k →
    ∃ B L : ℕ, ∀ Γ : BoolTemplate,
      (∀ n f, Pol Γ n f → HasDegLe 4 f) →
      MissesWidth k (Pol Γ) →
      HasBoundedAdjacentOverlap (Pol Γ) B L

/-- **Corollary 1.3 (Algebraic Core, Degree ≤ 5 at width 2 or 3)**:
Any finite Boolean promise template whose polymorphisms have degree at most five and miss
width `2` or `3` admits bounded coordinate lists with adjacent overlap. -/
def CorDecisionDeg5SmallAlgStmt : Prop :=
  DisjointSubtensorARHyp 3 → DisjointSubtensorARHyp 4 →
  ∀ k : ℕ, (k = 2 ∨ k = 3) →
    ∃ B L : ℕ, ∀ Γ : BoolTemplate,
      (∀ n f, Pol Γ n f → HasDegLe 5 f) →
      MissesWidth k (Pol Γ) →
      HasBoundedAdjacentOverlap (Pol Γ) B L

/-- External complexity-theoretic characterization of `BLP + AIP` (Brakensiek–Guruswami–
Wrochna–Živný, *SICOMP* 2020, Theorem 5.1). -/
def BGWZDecisionHyp (DecidedByBLPAIP : BoolTemplate → Prop) : Prop :=
  ∀ Γ : BoolTemplate, DecidedByBLPAIP Γ ↔ ∀ k : ℕ, 1 ≤ k → HasWidth k (Pol Γ)

/-- External complexity-theoretic hardness transfer from ordinary layered adjacent overlap
(Banakh–Kozik, *LICS* 2024, Theorem 3.1). -/
def BanakhKozikHardnessHyp (IsNPHard : BoolTemplate → Prop) : Prop :=
  ∀ Γ : BoolTemplate, (∃ B L : ℕ, HasBoundedAdjacentOverlap (Pol Γ) B L) → IsNPHard Γ

/-- **Corollary 1.3** (`cor:decision`, Full decision dichotomy given BGWZ and Banakh–Kozik):
For every finite Boolean promise template `Γ`:
- if all polymorphisms have degree `≤ 4`, or uniform cubic factors, or uniform mixed
  `2`-group + cubic factors, then `BLP + AIP` decides `PCSP(Γ)` when every width occurs,
  and any missing width `k ≥ 2` gives NP-hardness (in particular, `DecidedByBLPAIP Γ ∨ IsNPHard Γ`);
- if all polymorphisms have degree `≤ 5`, then `BLP + AIP` decides the all-widths case and
  missing width `2` or `3` gives NP-hardness. -/
def CorDecisionDichotomyStmt : Prop :=
  DisjointSubtensorARHyp 3 → DisjointSubtensorARHyp 4 →
  ∀ (DecidedByBLPAIP IsNPHard : BoolTemplate → Prop),
    BGWZDecisionHyp DecidedByBLPAIP →
    BanakhKozikHardnessHyp IsNPHard →
    ∀ Γ : BoolTemplate,
      (((∀ n f, Pol Γ n f → HasDegLe 4 f) ∨
        (∃ m, ∀ n f, Pol Γ n f → HasBoundedDegFactors 3 m f) ∨
        (∃ Gord m, ∀ n f, Pol Γ n f → HasMixedGroupCubicPresentation Gord m f)) →
          (DecidedByBLPAIP Γ ↔ ∀ k : ℕ, 1 ≤ k → HasWidth k (Pol Γ)) ∧
          ((∃ k : ℕ, 2 ≤ k ∧ MissesWidth k (Pol Γ)) → IsNPHard Γ) ∧
          (DecidedByBLPAIP Γ ∨ IsNPHard Γ)) ∧
      ((∀ n f, Pol Γ n f → HasDegLe 5 f) →
          (DecidedByBLPAIP Γ ↔ ∀ k : ℕ, 1 ≤ k → HasWidth k (Pol Γ)) ∧
          ((MissesWidth 2 (Pol Γ) ∨ MissesWidth 3 (Pol Γ)) → IsNPHard Γ))

/-- **Proposition 2.1** (`prop:quartic-arrow`):
There is a finite missing-width-four Boolean promise template whose polymorphisms all have
degree at most four and fail ordinary one-arrow choice. (100% unconditional.) -/
def PropQuarticArrowStmt : Prop :=
  ∃ Γ : BoolTemplate,
    MissesWidth 4 (Pol Γ) ∧
    (∀ n f, Pol Γ n f → HasDegLe 4 f) ∧
    (∀ B : ℕ, ¬ HasOrdinaryOneArrowChoice (Pol Γ) B)

/-- **Lemma 3.1** (`lem:21`, Alternating cubic polars):
For any symmetric alternating trilinear form `T` over `𝔽₂`, `sr(T) ≤ 21 · epr(T)`.
(100% unconditional.) -/
def LemAlternatingCubicPolarStmt : Prop :=
  ∀ (n a : ℕ) (T : (Fin 3 → Cube n) → Bool),
    IsMultilinearForm T → IsSymmetricForm T → IsAlternatingForm T →
    HasEssentialPRLe a T → HasSliceRankLe (21 * a) T

/-- **Theorem 3.2** (`th:lift`, Simultaneous lifting in every order `s ≥ 2`):
Given `DisjointSubtensorARHyp s` (which is proved unconditionally at `s = 2`), sufficiently
high joint essential partition rank of `V_1, ..., V_t` allows realizing any normalized
complement-invariant degree-`≤ s` table changes `E_h` while keeping all lower readings
`F_i` unchanged. -/
def ThSimultaneousLiftStmt (s : ℕ) : Prop :=
  2 ≤ s → DisjointSubtensorARHyp s →
  ∀ (p a t : ℕ), 1 ≤ p →
    ∃ R : ℕ, ∀ (n : ℕ)
      (F : Fin a → BoolOp n) (V : Fin t → BoolOp n),
      (∀ i, HasDegLe (s - 1) (F i)) →
      (∀ h, V h vZero = false ∧ HasDegLe s (V h)) →
      (∀ lam : Fin t → Bool, (∃ h, lam h = true) →
        ∀ r < R, ¬ HasEssentialPRLe r (fun xs =>
          finsetXor Finset.univ (fun h => lam h && polar s (V h) xs))) →
      ∀ (π₀ : Fin n → Fin p) (E : Fin t → BoolOp p),
        (∀ h, HasDegLe s (E h) ∧ E h vZero = false ∧ ∀ y, E h (vAdd y vOne) = E h y) →
        ∃ π : Fin n → Fin p,
          (∀ i, minor (F i) π = minor (F i) π₀) ∧
          (∀ h y, minor (V h) π y = xor (minor (V h) π₀ y) (E h y))

/-- Quartic decomposition (3) of Theorem 5.1:
`H(x) = C(x) + e_4(Ax) + ∑_{ν=1}^b G_ν(x) H_ν(x)` with `deg C ≤ 3` and positive-degree
product factors of degree sum `≤ 4`. -/
def HasQuarticDecomp (b : ℕ) {n : ℕ} (H : BoolOp n) : Prop :=
  ∃ (C : BoolOp n) (m : ℕ) (A : Fin m → Cube n)
    (G P : Fin b → BoolOp n) (dG dP : Fin b → ℕ),
    HasDegLe 3 C ∧
    (∀ ν, 1 ≤ dG ν ∧ 1 ≤ dP ν ∧ dG ν + dP ν ≤ 4 ∧
      HasDegLe (dG ν) (G ν) ∧ HasDegLe (dP ν) (P ν)) ∧
    ∀ x : Cube n,
      H x = xor (xor (C x) (elemSym 4 (fun j => dotF2 (A j) x)))
        (finsetXor Finset.univ (fun ν => G ν x && P ν x))

/-- **Theorem 5.1** (`th:quartic`, Quartic structure):
For Boolean quartics `H`, bounded `epr(d_4 H)`, bounded `pr(d_4 H)`, and a decomposition
`H(x) = C(x) + e_4(Ax) + ∑_{ν=1}^b G_ν(x) H_ν(x)` are uniformly equivalent.
(100% unconditional — uses only order-2 Schur complement!) -/
def ThQuarticStructureStmt : Prop :=
  (∀ R : ℕ, ∃ R' : ℕ, ∀ (n : ℕ) (H : BoolOp n),
    HasDegLe 4 H → HasEssentialPRLe R (polar 4 H) → HasPartitionRankLe R' (polar 4 H)) ∧
  (∀ R : ℕ, ∀ (n : ℕ) (H : BoolOp n),
    HasDegLe 4 H → HasPartitionRankLe R (polar 4 H) → HasEssentialPRLe R (polar 4 H)) ∧
  (∀ R : ℕ, ∃ b : ℕ, ∀ (n : ℕ) (H : BoolOp n),
    HasDegLe 4 H → HasEssentialPRLe R (polar 4 H) → HasQuarticDecomp b H) ∧
  (∀ b : ℕ, ∀ (n : ℕ) (H : BoolOp n),
    HasQuarticDecomp b H → HasPartitionRankLe (3 + 6 * b) (polar 4 H))

/-- Symmetric binary off-diagonal bilinear form of a mod-4 upper-triangular quadratic array `c`. -/
def carryBinForm {n : ℕ} (c : Fin n → Fin n → ZMod 4) : (Fin 2 → Cube n) → Bool :=
  fun xs =>
    finsetXor Finset.univ (fun p : Fin n × Fin n =>
      decide (p.1 ≠ p.2) &&
      decide ((if p.1 < p.2 then c p.1 p.2 else c p.2 p.1).val % 2 = 1) &&
      xs 0 p.1 && xs 1 p.2)

/-- Integer quadratic sum `∑_{i < j} c_{ij} x_i x_j mod 4`. -/
def carryQuadSum {n : ℕ} (c : Fin n → Fin n → ZMod 4) (x : Cube n) : ZMod 4 :=
  ∑ i : Fin n, ∑ j : Fin n,
    if i < j ∧ x i = true ∧ x j = true then c i j else 0

/-- Cyclic linear weight `∑_i u_i x_i mod 8`. -/
def cyclicLinMod8 {n : ℕ} (u : Cube n) (x : Cube n) : ZMod 8 :=
  ∑ i : Fin n, if u i = true ∧ x i = true then (1 : ZMod 8) else 0

/-- **Lemma 5.2** (`lem:carry`, Eliminating a low-rank carry):
1. If the binary off-diagonal matrix `(c_{ij} mod 2)_{i ≠ j}` has a completion of matrix
   rank `≤ a`, then `∑_{i<j} c_{ij} x_i x_j mod 4` is a function of at most `a + a * (a - 1) / 2`
   cyclic linear readings (mod 8) plus twice a binary quadratic.
2. If its zero-diagonal (alternating) completion has matrix rank `≤ 2s`, at most `3s`
   cyclic linear readings suffice. (100% unconditional.) -/
def LemEliminateCarryStmt : Prop :=
  (∀ (n a : ℕ) (c : Fin n → Fin n → ZMod 4),
    HasEssentialPRLe a (carryBinForm c) →
    ∃ (K : ℕ) (u : Fin K → Cube n) (dec : (Fin K → ZMod 8) → ZMod 4) (Q : BoolOp n),
      K ≤ a + a * (a - 1) / 2 ∧ HasDegLe 2 Q ∧
      ∀ x : Cube n,
        carryQuadSum c x = dec (fun k => cyclicLinMod8 (u k) x) +
          (if Q x then (2 : ZMod 4) else 0)) ∧
  (∀ (n s : ℕ) (c : Fin n → Fin n → ZMod 4),
    HasPartitionRankLe (2 * s) (carryBinForm c) →
    ∃ (K : ℕ) (u : Fin K → Cube n) (dec : (Fin K → ZMod 8) → ZMod 4) (Q : BoolOp n),
      K ≤ 3 * s ∧ HasDegLe 2 Q ∧
      ∀ x : Cube n,
        carryQuadSum c x = dec (fun k => cyclicLinMod8 (u k) x) +
          (if Q x then (2 : ZMod 4) else 0))

/-- **Lemma 6.1** (`lem:avoid`, Hierarchy of avoiding minors):
If a minor-closed class of pinned operations of degree `≤ d` is contained in `𝒟_L` at
budget `B`, it admits bounded coordinate lists (bound depending only on `d, B, L`) with
adjacent overlap on every ordinary chain of `L` arrows. (100% unconditional.) -/
def LemAvoidHierarchyStmt : Prop :=
  ∀ (d B L : ℕ), ∃ B' : ℕ, ∀ (ℱ : OpFamily),
    IsMinion ℱ →
    (∀ n f, ℱ n f → IsPinned f ∧ HasDegLe d f ∧ InAvoidLevel B L f) →
    HasBoundedAdjacentOverlap ℱ B' L

/-! ## 5. Concrete Quintics, Mixed Example, Anchor Obstruction, and Transport (Sections 7–8) -/

/-- `Q_N = z + e_3(x) + e_5(x)` on `N + 1` variables (`z = x_0`, ordinary = `x_1, ..., x_N`). -/
def quinticQ (N : ℕ) : BoolOp (N + 1) :=
  fun x => xor (x 0) (xor (elemSym 3 (fun i => x i.succ)) (elemSym 5 (fun i => x i.succ)))

/-- Common minor closure of `{Q_N : N ≡ 4 mod 8}`. -/
def QuinticQFamily : OpFamily :=
  fun p g => 1 ≤ p ∧ ∃ N : ℕ, N % 8 = 4 ∧ ∃ π : Fin (N + 1) → Fin p, minor (quinticQ N) π = g

/-- **Proposition 7.1** (`prop:q`):
For `N ≡ 4 mod 8`, `Q_N` is pinned, has degree 5 for `N ≥ 12`, has first missing width 3
(has width 2 and misses width 3), and its minor closure satisfies ordinary one-arrow choice
with list size at most 18. (100% unconditional.) -/
def PropQuinticQStmt : Prop :=
  (∀ N : ℕ, N % 8 = 4 →
    IsPinned (quinticQ N) ∧
    (12 ≤ N → HasExactDeg 5 (quinticQ N)) ∧
    (∃ π : Fin (N + 1) → Fin 5, IsBlockSym 2 (minor (quinticQ N) π)) ∧
    (∀ π : Fin (N + 1) → Fin 7, ¬ IsBlockSym 3 (minor (quinticQ N) π))) ∧
  HasOrdinaryOneArrowChoice QuinticQFamily 18

/-- `P_N = z + e_2(x) + e_5(x)` on `N + 1` variables (`z = x_0`, ordinary = `x_1, ..., x_N`). -/
def quinticP (N : ℕ) : BoolOp (N + 1) :=
  fun x => xor (x 0) (xor (elemSym 2 (fun i => x i.succ)) (elemSym 5 (fun i => x i.succ)))

/-- Common minor closure of `{P_N : N ≡ 7 mod 8}`. -/
def QuinticPFamily : OpFamily :=
  fun p g => 1 ≤ p ∧ ∃ N : ℕ, N % 8 = 7 ∧ ∃ π : Fin (N + 1) → Fin p, minor (quinticP N) π = g

/-- **Proposition 7.2** (`prop:p`):
For `N ≡ 7 mod 8`, `P_N` is a pinned quintic with no minor symmetric on two blocks each of
size `≥ 5`; for `N ≥ 23` its first missing width is 5 (widths 1..4 occur). On the common
minor closure, 4 ordinary arrows suffice for adjacent overlap, while bounded lists fail
even injective one-arrow choice. (100% unconditional.) -/
def PropQuinticPStmt : Prop :=
  (∀ N : ℕ, N % 8 = 7 →
    IsPinned (quinticP N) ∧
    HasExactDeg 5 (quinticP N) ∧
    (∀ m' n' : ℕ, 5 ≤ m' → 5 ≤ n' →
      ∀ π : Fin (N + 1) → Fin (m' + n'), ¬ IsTwoBlockSym m' n' (minor (quinticP N) π)) ∧
    (23 ≤ N → ∀ k : ℕ, 1 ≤ k → k ≤ 4 →
      ∃ π : Fin (N + 1) → Fin (2 * k + 1), IsBlockSym k (minor (quinticP N) π))) ∧
  (∃ B : ℕ, HasBoundedAdjacentOverlap QuinticPFamily B 4) ∧
  (∀ B : ℕ, ¬ HasInjectiveOneArrowChoice QuinticPFamily B)

/-- Arity of the mixed quintic `B_{N, m}` in Proposition 7.3:
`(N + 1)` clock bits + `2` gates `(a, b)` + `2m` matching bits + `3m` cubic bits + `4m` quartic bits. -/
def mixedBArity (N m : ℕ) : ℕ := (N + 1) + 2 + 2 * m + 3 * m + 4 * m

/-- Matching reading `R_m = ∑_{i=0}^{m-1} u_i v_i mod 4` on `2m` bits. -/
def matchingSum (m : ℕ) (x : Cube (2 * m)) : ZMod 4 :=
  ∑ i : Fin m,
    if x ⟨2 * i.val, by omega⟩ = true ∧ x ⟨2 * i.val + 1, by omega⟩ = true then 1 else 0

/-- Binary off-diagonal bilinear form of `R_m` on `2m` bits. -/
def matchingBinForm (m : ℕ) : (Fin 2 → Cube (2 * m)) → Bool :=
  fun xs => finsetXor Finset.univ (fun i : Fin m =>
    xor (xs 0 ⟨2 * i.val, by omega⟩ && xs 1 ⟨2 * i.val + 1, by omega⟩)
        (xs 0 ⟨2 * i.val + 1, by omega⟩ && xs 1 ⟨2 * i.val, by omega⟩))

/-- Disjoint cubic sum `C_m = ∑_{i=0}^{m-1} x_{3i} x_{3i+1} x_{3i+2}` on `3m` bits. -/
def disjointCubicSum (m : ℕ) : BoolOp (3 * m) :=
  fun x => finsetXor Finset.univ (fun i : Fin m =>
    x ⟨3 * i.val, by omega⟩ && x ⟨3 * i.val + 1, by omega⟩ && x ⟨3 * i.val + 2, by omega⟩)

/-- Disjoint quartic sum `F_m = ∑_{i=0}^{m-1} x_{4i} x_{4i+1} x_{4i+2} x_{4i+3}` on `4m` bits. -/
def disjointQuarticSum (m : ℕ) : BoolOp (4 * m) :=
  fun x => finsetXor Finset.univ (fun i : Fin m =>
    x ⟨4 * i.val, by omega⟩ && x ⟨4 * i.val + 1, by omega⟩ &&
    x ⟨4 * i.val + 2, by omega⟩ && x ⟨4 * i.val + 3, by omega⟩)

/-- The mixed quintic `B_{N, m} = P_N + (a + b)[b_1(R_m) + C_m + F_m]` of Proposition 7.3. -/
def mixedB (N m : ℕ) : BoolOp (mixedBArity N m) :=
  fun x =>
    let pVal := quinticP N (fun i => x ⟨i.val, by unfold mixedBArity; omega⟩)
    let a := x ⟨N + 1, by unfold mixedBArity; omega⟩
    let b := x ⟨N + 2, by unfold mixedBArity; omega⟩
    let rBits : Cube (2 * m) := fun i => x ⟨(N + 1) + 2 + i.val, by unfold mixedBArity; omega⟩
    let cBits : Cube (3 * m) := fun i => x ⟨(N + 1) + 2 + 2 * m + i.val, by unfold mixedBArity; omega⟩
    let fBits : Cube (4 * m) := fun i => x ⟨(N + 1) + 2 + 2 * m + 3 * m + i.val, by unfold mixedBArity; omega⟩
    let b1R : Bool := decide ((matchingSum m rBits).val / 2 % 2 = 1)
    xor pVal (xor a b && xor (xor b1R (disjointCubicSum m cBits)) (disjointQuarticSum m fBits))

/-- Common minor closure of `{B_{N, m} : N ≡ 7 mod 8, 4 ∣ m, 4 ≤ m}`. -/
def MixedBFamily : OpFamily :=
  fun p g => 1 ≤ p ∧ ∃ N m : ℕ, N % 8 = 7 ∧ 4 ∣ m ∧ 4 ≤ m ∧
    ∃ π : Fin (mixedBArity N m) → Fin p, minor (mixedB N m) π = g

/-- **Proposition 7.3** (`prop:twenty`):
For `N ≡ 7 mod 8`, `4 ∣ m`, `m ≥ 4`, `B_{N,m}` is a pinned quintic missing width 20, its
three nonlinear readings have unbounded essential ranks at `s = 2, 3, 4`, and the common
minor closure defeats injective one-arrow choice while lying in a uniform `𝒟_L`.
(100% unconditional.) -/
def PropMixedTwentyStmt : Prop :=
  (∀ N m : ℕ, N % 8 = 7 → 4 ∣ m → 4 ≤ m →
    IsPinned (mixedB N m) ∧
    HasExactDeg 5 (mixedB N m) ∧
    (∀ π : Fin (mixedBArity N m) → Fin 41, ¬ IsBlockSym 20 (minor (mixedB N m) π))) ∧
  (∀ R : ℕ, ∃ m : ℕ, 4 ∣ m ∧ 4 ≤ m ∧
    (∀ r < R, ¬ HasEssentialPRLe r (matchingBinForm m)) ∧
    (∀ r < R, ¬ HasEssentialPRLe r (polar 3 (disjointCubicSum m))) ∧
    (∀ r < R, ¬ HasEssentialPRLe r (polar 4 (disjointQuarticSum m)))) ∧
  (∀ B : ℕ, ¬ HasInjectiveOneArrowChoice MixedBFamily B) ∧
  (∃ B L : ℕ, ∀ n f, MixedBFamily n f → InAvoidLevel B L f)

/-- Anchored matching `R_*(u, x) = u x_0 + ∑_{i=0}^{m-1} x_{2i+1} x_{2i+2} mod 4`. -/
def anchoredMatching (m : ℕ) (u : Bool) (x : Cube (1 + 2 * m)) : ZMod 4 :=
  (if u = true ∧ x ⟨0, by omega⟩ = true then (1 : ZMod 4) else 0) +
  ∑ i : Fin m,
    if x ⟨1 + 2 * i.val, by omega⟩ = true ∧ x ⟨2 + 2 * i.val, by omega⟩ = true
    then (1 : ZMod 4) else 0

/-- Ordinary binary off-diagonal bilinear form of `R_*`. -/
def anchoredMatchingBinForm (m : ℕ) : (Fin 2 → Cube (1 + 2 * m)) → Bool :=
  fun xs => finsetXor Finset.univ (fun i : Fin m =>
    xor (xs 0 ⟨1 + 2 * i.val, by omega⟩ && xs 1 ⟨2 + 2 * i.val, by omega⟩)
        (xs 0 ⟨2 + 2 * i.val, by omega⟩ && xs 1 ⟨1 + 2 * i.val, by omega⟩))

/-- Symmetry of a `ZMod 4`-valued table on `r` bits. -/
def IsSymmetricZ4 {r : ℕ} (f : Cube r → ZMod 4) : Prop :=
  ∀ x y : Cube r, wt x = wt y → f x = f y

/-- Two-block symmetry of a `ZMod 4`-valued table on `(m', n')` bits. -/
def IsTwoBlockSymZ4 (m' n' : ℕ) (f : Cube (m' + n') → ZMod 4) : Prop :=
  ∀ x y : Cube (m' + n'),
    leftBlockWt m' n' x = leftBlockWt m' n' y →
    rightBlockWt m' n' x = rightBlockWt m' n' y →
    f x = f y

/-- **Theorem 8.1** (`th:wall`, The anchored matching):
1. Its ordinary binary matrix has essential rank at least `m`.
2. After any ordinary substitution `π`, no symmetric complement-respecting Boolean anchor
   `t` makes the mod-4 table symmetric on an odd number `r ≥ 5` of slots.
3. For two blocks `(m', n')` with `m' ≥ 4` and `n' ≥ 2`, if `π` maps coordinate `0` into
   the `m'`-block, no two-block-symmetric complement-respecting anchor makes the table
   two-block-symmetric. (100% unconditional.) -/
def ThAnchoredMatchingStmt : Prop :=
  (∀ m : ℕ, ∀ r < m, ¬ HasEssentialPRLe r (anchoredMatchingBinForm m)) ∧
  (∀ (m r : ℕ), 5 ≤ r → r % 2 = 1 →
    ∀ (π : Fin (1 + 2 * m) → Fin r) (t : BoolOp r),
      IsSymmetric t → (∀ y, t (vAdd y vOne) = !(t y)) →
      ¬ IsSymmetricZ4 (fun y => anchoredMatching m (t y) (fun i => y (π i)))) ∧
  (∀ (m m' n' : ℕ), 4 ≤ m' → 2 ≤ n' →
    ∀ (π : Fin (1 + 2 * m) → Fin (m' + n')) (t : BoolOp (m' + n')),
      (π ⟨0, by omega⟩).val < m' →
      IsTwoBlockSym m' n' t → (∀ y, t (vAdd y vOne) = !(t y)) →
      ¬ IsTwoBlockSymZ4 m' n' (fun y => anchoredMatching m (t y) (fun i => y (π i))))

/-- **Proposition 8.2** (`prop:shift`, Translation-commuting transport):
For any degree `s ≥ 1`, given a pin-preserving linear map `A : 𝔽₂^n → 𝔽₂^n` (`n ≥ 1`),
a lower factor `G` and substituted factor `G'` commuting with the formal complement action
`τ_formal`, preserving pins, and agreeing on `Fix(A)`, any private degree-`≤ s` slot `F`
whose substituted derivative has degree `≤ s - 1` extends to `F'` of degree `≤ s` preserving
pins, `Fix(A)`, and the formal derivative rule. (100% unconditional.) -/
def PropTranslationTransportStmt : Prop :=
  ∀ (n s k : ℕ), 1 ≤ n → 1 ≤ s →
    ∀ (A : Cube n → Cube n)
      (G G' : Fin k → BoolOp n) (τ_formal : (Fin k → Bool) → (Fin k → Bool))
      (F : BoolOp n) (dF_expr : (Fin k → Bool) → Bool),
      IsLinearMap A → A vOne = vOne →
      HasDegLe s F →
      (∀ x, (fun j => G j (vAdd vOne x)) = τ_formal (fun j => G j x)) →
      (∀ x, (fun j => G' j (vAdd vOne x)) = τ_formal (fun j => G' j x)) →
      (∀ j, G' j vZero = G j vZero ∧ G' j vOne = G j vOne) →
      (∀ x, A x = x → ∀ j, G' j x = G j x) →
      (∀ x, normCompDeriv F x = dF_expr (fun j => G j x)) →
      (∀ v, dF_expr (τ_formal v) = dF_expr v) →
      HasDegLe (s - 1) (fun x => dF_expr (fun j => G' j x)) →
      ∃ F' : BoolOp n,
        HasDegLe s F' ∧
        F' vZero = F vZero ∧ F' vOne = F vOne ∧
        (∀ x, normCompDeriv F' x = dF_expr (fun j => G' j x)) ∧
        (∀ x, A x = x → F' x = F x)

end PCSP45.SpecGate
