module

public import PCSP45.SpecGate
public import PCSP45.Contracts
public import PCSP45.F2Core

@[expose] public section

/-!
# Section 4.1: Subspace Partition Rank and Lemma 4.1 (`lem:odd`)

This module develops basic subspace-rank helpers and proves Lemma 4.1 (`lem_short_odd_covector`):
for a closed cubic presentation `(W, Q, C)` of an operation `P` with no symmetric `r`-ary minor
(`r ≥ 3` odd), sufficiently high quadratic and cubic ranks on `W^⊥` force a short odd covector
in `W`.
-/

namespace PCSP45.CubicFactors

open PCSP45.SpecGate PCSP45.Contracts PCSP45.F2Core

/-! ## 1. Subspace Partition Rank and Linear-Combination Polars -/

/-- An order-`s` form `T` has partition rank at most `r` on the kernel of `A` if some
partition-rank-`≤ r` form agrees with `T` on `(ker A)^s`. -/
def HasSubspacePRLe {s n : ℕ} (A : List (Cube n)) (r : ℕ)
    (T : (Fin s → Cube n) → Bool) : Prop :=
  ∃ R : (Fin s → Cube n) → Bool,
    HasPartitionRankLe r R ∧ ∀ xs, (∀ ν, ker A (xs ν)) → T xs = R xs

/-- Boolean linear combination of a tuple of Boolean operations. -/
def combBoolOp {m n : ℕ} (F : Fin m → BoolOp n) (c : Fin m → Bool) : BoolOp n :=
  fun x => finsetXor Finset.univ (fun i => c i && F i x)

/-- Linear combination of quadratic polars `∑_i λ_i B_{Q_i}`. -/
def combPolar2 {j n : ℕ} (Q : Fin j → BoolOp n) (lam : Fin j → Bool) :
    (Fin 2 → Cube n) → Bool :=
  fun xs => finsetXor Finset.univ (fun i => lam i && polar 2 (Q i) xs)

/-- Linear combination of cubic polars `∑_h μ_h d_3 C_h`. -/
def combPolar3 {t n : ℕ} (C : Fin t → BoolOp n) (mu : Fin t → Bool) :
    (Fin 3 → Cube n) → Bool :=
  fun xs => finsetXor Finset.univ (fun h => mu h && polar 3 (C h) xs)

/-- Support of a binary vector `u : Cube n` as a `Finset (Fin n)`. -/
def vecSupp {n : ℕ} (u : Cube n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => u i = true)

theorem card_vecSupp {n : ℕ} (u : Cube n) : (vecSupp u).card = wt u := rfl

theorem mem_vecSupp {n : ℕ} {u : Cube n} {i : Fin n} :
    i ∈ vecSupp u ↔ u i = true := by
  simp [vecSupp]

theorem hasDegLe_combBoolOp {d m n : ℕ} {F : Fin m → BoolOp n}
    (hF : ∀ i, HasDegLe d (F i)) (c : Fin m → Bool) :
    HasDegLe d (combBoolOp F c) := by
  apply degree_finsetXor
  intro i _
  cases hc : c i
  · simpa [hc] using (degree_const (m := n) (d := d) false)
  · simpa [hc] using hF i

theorem combBoolOp_vZero {m n : ℕ} {F : Fin m → BoolOp n}
    (h0 : ∀ i, F i vZero = false) (c : Fin m → Bool) :
    combBoolOp F c vZero = false := by
  simp [combBoolOp, h0]

theorem polar_finsetXor {α : Type*} {s n : ℕ} (hs : 1 ≤ s) (S : Finset α)
    (F : α → BoolOp n) (xs : Fin s → Cube n) :
    polar s (fun x => finsetXor S (fun a => F a x)) xs =
      finsetXor S (fun a => polar s (F a) xs) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [finsetXor_empty]
    exact polar_eq_false_of_deg_lt (degree_const (m := n) (d := 0) false) (by omega) xs
  | insert a S ha ih =>
    have heq : (fun x => finsetXor (insert a S) (fun b => F b x)) =
        fun x => xor (F a x) (finsetXor S (fun b => F b x)) := by
      funext x
      exact finsetXor_insert ha (fun b => F b x)
    rw [heq, polar_add, ih, finsetXor_insert ha]

theorem polar_combBoolOp {s m n : ℕ} (hs : 1 ≤ s) (F : Fin m → BoolOp n)
    (c : Fin m → Bool) (xs : Fin s → Cube n) :
    polar s (combBoolOp F c) xs =
      finsetXor Finset.univ (fun i => c i && polar s (F i) xs) := by
  unfold combBoolOp
  rw [polar_finsetXor hs Finset.univ (fun i x => c i && F i x) xs]
  apply finsetXor_congr rfl
  intro i _
  cases hc : c i
  · simp only [Bool.false_and]
    exact polar_eq_false_of_deg_lt (degree_const (m := n) (d := 0) false) (by omega) xs
  · simp

theorem polar2_combBoolOp {j n : ℕ} (Q : Fin j → BoolOp n) (lam : Fin j → Bool) :
    polar 2 (combBoolOp Q lam) = combPolar2 Q lam :=
  funext fun xs => polar_combBoolOp (by decide) Q lam xs

theorem polar3_combBoolOp {t n : ℕ} (C : Fin t → BoolOp n) (mu : Fin t → Bool) :
    polar 3 (combBoolOp C mu) = combPolar3 C mu :=
  funext fun xs => polar_combBoolOp (by decide) C mu xs

theorem hasSubspacePRLe_mono_rank {s n r₁ r₂ : ℕ} (hs : 2 ≤ s) (hle : r₁ ≤ r₂)
    {A : List (Cube n)} {T : (Fin s → Cube n) → Bool}
    (h : HasSubspacePRLe A r₁ T) : HasSubspacePRLe A r₂ T := by
  rcases h with ⟨R, hR, hag⟩
  exact ⟨R, partitionRank_mono hs hle hR, hag⟩

theorem hasSubspacePRLe_of_global {s n r : ℕ} {A : List (Cube n)}
    {T : (Fin s → Cube n) → Bool} (h : HasPartitionRankLe r T) :
    HasSubspacePRLe A r T :=
  ⟨T, h, fun _ _ => rfl⟩

theorem hasSubspacePRLe_mono_ker {s n r : ℕ} {A B : List (Cube n)}
    {T : (Fin s → Cube n) → Bool} (hsub : ∀ x, ker B x → ker A x)
    (h : HasSubspacePRLe A r T) : HasSubspacePRLe B r T := by
  rcases h with ⟨R, hR, hag⟩
  exact ⟨R, hR, fun xs hxs => hag xs (fun ν => hsub _ (hxs ν))⟩

theorem hasSubspacePRLe_iff_ker {s n r : ℕ} {A B : List (Cube n)}
    {T : (Fin s → Cube n) → Bool} (hker : ker A = ker B) :
    HasSubspacePRLe A r T ↔ HasSubspacePRLe B r T :=
  ⟨hasSubspacePRLe_mono_ker (fun x hx => by rwa [hker]),
   hasSubspacePRLe_mono_ker (fun x hx => by rwa [← hker])⟩

theorem hasSubspacePRLe_iff_pullback {s k n r : ℕ} {A : List (Cube n)}
    {T : (Fin s → Cube n) → Bool} {φ : Cube k → Cube n}
    (hφ : IsLinearMap φ) (hmem : ∀ u, ker A (φ u)) (honto : ∀ x, ker A x → ∃ u, φ u = x) :
    HasSubspacePRLe A r T ↔ HasPartitionRankLe r (pullbackForm φ T) := by
  constructor
  · rintro ⟨R, hR, hag⟩
    have heq : pullbackForm φ T = pullbackForm φ R := by
      funext xs
      exact hag (fun ν => φ (xs ν)) (fun ν => hmem (xs ν))
    rw [heq]
    exact partitionRank_linear_comp hR (A := fun _ => φ) (fun _ => hφ)
  · intro hpr
    obtain ⟨_, _, P, _, _, _, hP, hPker, hPfix, _, _⟩ := ker_projection A
    choose w hw using fun i : Fin n => honto (P (stdBasis i)) (hPker _)
    let ψ : Cube n → Cube k := linSum w
    have hψ_lin : IsLinearMap ψ := linSum_add w
    have hφψ : ∀ x : Cube n, φ (ψ x) = P x := by
      intro x
      funext j
      have h1 : φ (linSum w x) j = dotF2 (fun i => φ (w i) j) x :=
        linSum_apply (fun u => φ u j) (fun u v => congrFun (hφ u v) j) w x
      have h2 : (fun i => φ (w i) j) = (fun i => P (stdBasis i) j) :=
        funext fun i => congrFun (hw i) j
      have h3 : dotF2 (fun i => P (stdBasis i) j) x = P x j :=
        linear_coordinates (fun u => P u j) (fun u v => congrFun (hP u v) j) x
      exact h1.trans (h2 ▸ h3)
    refine ⟨pullbackForm ψ (pullbackForm φ T),
      partitionRank_linear_comp hpr (A := fun _ => ψ) (fun _ => hψ_lin), ?_⟩
    intro xs hxs
    change T xs = T (fun ν => φ (ψ (xs ν)))
    congr 1
    funext ν
    rw [hφψ (xs ν), hPfix (xs ν) (hxs ν)]

theorem hasSubspacePRLe_append_drop {s n r : ℕ} (hs : 2 ≤ s)
    {A B : List (Cube n)} {T : (Fin s → Cube n) → Bool} (hT : IsMultilinearForm T)
    (h : HasSubspacePRLe (A ++ B) r T) :
    HasSubspacePRLe B (r + s * A.length) T := by
  obtain ⟨_, _, P, _, _, _, hP, hPker, hPfix, _, _⟩ := ker_projection B
  have honto : ∀ x, ker B x → ∃ u, P u = x := fun x hx => ⟨x, hPfix x hx⟩
  rw [hasSubspacePRLe_iff_pullback hP hPker honto]
  rcases h with ⟨R, hR, hag⟩
  have hTP : IsMultilinearForm (pullbackForm P T) :=
    multilinear_linear_comp hT (A := fun _ => P) (fun _ => hP)
  have hRP : HasPartitionRankLe r (pullbackForm P R) :=
    partitionRank_linear_comp hR (A := fun _ => P) (fun _ => hP)
  apply subspace_restriction_rank_drop hs hTP (A.map (dualMap P)) (by simp) hRP
  intro xs hxs
  apply hag (fun ν => P (xs ν))
  intro ν
  rw [ker_append]
  refine ⟨?_, hPker (xs ν)⟩
  have hker := ker_dualMap P hP A
  exact (congrFun hker (xs ν)).mp (hxs ν)

theorem hasSubspacePRLe_pullback_linear {s m n r : ℕ} {A : List (Cube n)}
    {T : (Fin s → Cube n) → Bool} (J : Cube m → Cube n) (hJ : IsLinearMap J)
    (h : HasSubspacePRLe A r T) :
    HasSubspacePRLe (A.map (dualMap J)) r (pullbackForm J T) := by
  rcases h with ⟨R, hR, hag⟩
  refine ⟨pullbackForm J R, partitionRank_linear_comp hR (A := fun _ => J) (fun _ => hJ), ?_⟩
  intro xs hxs
  apply hag (fun ν => J (xs ν))
  intro ν
  exact (congrFun (ker_dualMap J hJ A) (xs ν)).mp (hxs ν)

/-! ## 2. Quadratic Identities and Normalized Complement Derivatives -/

theorem polar2_eq_xor {n : ℕ} (q : BoolOp n) (x y : Cube n) :
    polar 2 q ![x, y] =
      xor (xor (q (vAdd x y)) (q x)) (xor (q y) (q vZero)) := by
  change rawDiff x (rawDiff y q) vZero = _
  simp only [rawDiff, zero_vAdd]

theorem quad_vAdd {n : ℕ} {q : BoolOp n} (hq0 : q vZero = false) (x y : Cube n) :
    q (vAdd x y) = xor (xor (q x) (q y)) (polar 2 q ![x, y]) := by
  have h := polar2_eq_xor q x y
  rw [hq0, Bool.xor_false] at h
  rw [h]
  generalize q (vAdd x y) = a, q x = b, q y = c
  cases a <;> cases b <;> cases c <;> rfl

theorem normCompDeriv_quad_eq_polar2 {n : ℕ} {q : BoolOp n} (hq0 : q vZero = false)
    (x : Cube n) : normCompDeriv q x = polar 2 q ![vOne, x] := by
  have h := polar2_eq_xor q vOne x
  rw [hq0, Bool.xor_false] at h
  rw [h, normCompDeriv]
  generalize q (vAdd vOne x) = a, q x = b, q vOne = c
  cases a <;> cases b <;> cases c <;> rfl

theorem normCompDeriv_quad_linear {n : ℕ} {q : BoolOp n} (hq0 : q vZero = false)
    (hq : HasDegLe 2 q) :
    ∀ x y : Cube n, normCompDeriv q (vAdd x y) = xor (normCompDeriv q x) (normCompDeriv q y) := by
  intro x y
  rw [normCompDeriv_quad_eq_polar2 hq0, normCompDeriv_quad_eq_polar2 hq0,
    normCompDeriv_quad_eq_polar2 hq0]
  have hm := polar_isMultilinear 2 q hq 1 ![vOne, x] x y
  have hu : ∀ z : Cube n, Function.update (![vOne, x] : Fin 2 → Cube n) 1 z = ![vOne, z] := by
    intro z; funext i; fin_cases i <;> rfl
  simpa only [hu] using hm

theorem exists_quad_polar_covector {n : ℕ} {q : BoolOp n} (hq0 : q vZero = false)
    (hq : HasDegLe 2 q) :
    ∃ u : Cube n, ∀ x : Cube n, normCompDeriv q x = dotF2 u x := by
  refine ⟨fun i => normCompDeriv q (stdBasis i), fun x => ?_⟩
  exact (linear_coordinates (normCompDeriv q) (normCompDeriv_quad_linear hq0 hq) x).symm

theorem normCompDeriv_vOne {n : ℕ} (f : BoolOp n) (hf0 : f vZero = false) :
    normCompDeriv f vOne = false := by
  simp [normCompDeriv, hf0]

theorem normCompDeriv_vZero {n : ℕ} (f : BoolOp n) (hf0 : f vZero = false) :
    normCompDeriv f vZero = false := by
  simp [normCompDeriv, hf0]

theorem normCompDeriv_minor {n p : ℕ} (f : BoolOp n) (π : Fin n → Fin p) (y : Cube p) :
    normCompDeriv (minor f π) y = normCompDeriv f (pullback π y) := by
  rfl

theorem polar_translate {s n : ℕ} {f : BoolOp n} (hf : HasDegLe s f) (u : Cube n)
    (xs : Fin s → Cube n) :
    polar s (fun x => f (vAdd u x)) xs = polar s f xs := by
  have hcomm : ∀ (k : ℕ) (hs : Fin k → Cube n) (g : BoolOp n) (x : Cube n),
      iterDiff k hs (fun z => g (vAdd u z)) x = iterDiff k hs g (vAdd u x) := by
    intro k
    induction k with
    | zero => intro _ _ _; rfl
    | succ k ih =>
      intro hs g x
      simp only [iterDiff, rawDiff]
      rw [ih, ih, vAdd_assoc]
  unfold polar
  rw [hcomm s xs f vZero, vAdd_zero]
  exact iterDiff_eq_polar xs hf u

/-! ## 3. Lemma 4.1 (`lem:odd`): Short Odd Covector -/

/-- If `W = span(L)` contains no odd covector of weight at most `B`, then for any `S` of size
at most `B`, the linear system `x|_S = 0, W(x) = W(o)` is consistent. -/
theorem exists_consistent_outside {w n B : ℕ} (L : Fin w → Cube n)
    (hno : ∀ α : Cube n, InSpan (List.ofFn L) α → dotF2 α vOne = true → B < wt α)
    (S : Finset (Fin n)) (hS : S.card ≤ B) :
    ∃ x0 : Cube n, (∀ i ∈ S, x0 i = false) ∧ ∀ a : Fin w, dotF2 (L a) x0 = dotF2 (L a) vOne := by
  classical
  let Φ : Cube n → Cube w := fun z a => dotF2 (L a) (zeroOnSet S z)
  have hΦ_lin : IsLinearMap Φ := fun x y => by
    funext a
    simp only [Φ, zeroOnSet_linear S x y, dotF2_add_right, vAdd]
  let K : Cube w → Prop := fun v => ∃ z : Cube n, Φ z = v
  have hK0 : K vZero := ⟨vZero, funext fun a => by
    simp only [Φ, isLinearMap_zero (zeroOnSet_linear S), dotF2_zero_right, vZero]⟩
  have hKadd : ∀ u v, K u → K v → K (vAdd u v) := by
    rintro u v ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨vAdd x y, hΦ_lin x y⟩
  let target : Cube w := fun a => dotF2 (L a) vOne
  by_cases hmem : K target
  · rcases hmem with ⟨z, hz⟩
    refine ⟨zeroOnSet S z, fun i hi => by simp [zeroOnSet, hi], fun a => congrFun hz a⟩
  · exfalso
    obtain ⟨c, hhit, hann⟩ := separating_form K hK0 hKadd hmem
    let α : Cube n := linSum L c
    have hα_span : InSpan (List.ofFn L) α := by
      intro x hx
      rw [dotF2_linSum]
      have h0 : (fun i : Fin w => dotF2 (L i) x) = vZero :=
        funext fun i => hx (L i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
      rw [h0, dotF2_zero_left]
    have hα_odd : dotF2 α vOne = true := by
      rw [dotF2_linSum, dotF2_comm]
      exact hhit
    have hα_supp : ∀ i : Fin n, i ∉ S → α i = false := by
      intro i hi
      have hz := hann (Φ (stdBasis i)) ⟨stdBasis i, rfl⟩
      have hzero : zeroOnSet S (stdBasis i) = stdBasis i := by
        funext j
        by_cases hj : j = i
        · subst j; simp [zeroOnSet, hi]
        · by_cases hjS : j ∈ S <;> simp [zeroOnSet, stdBasis, hj, hjS]
      have h1 : dotF2 c (Φ (stdBasis i)) = dotF2 α (stdBasis i) := by
        rw [dotF2_linSum, dotF2_comm]
        simp only [Φ, hzero]
      rw [h1, dotF2_stdBasis_right] at hz
      exact hz
    have hwt : wt α ≤ S.card := by
      unfold wt
      apply Finset.card_le_card
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_contra hni
      have := hα_supp i hni
      simp_all
    have hlt := hno α hα_span hα_odd
    omega

/-- Fourier indicator identity on `Cube j`: summing `boolSign (dotF2 lam (vAdd u v))`
over `lam : Cube j` gives `2^j` if `u = v` and `0` otherwise. -/
private theorem cube_indicator_fourier {j : ℕ} (u v : Cube j) :
    (∑ lam : Cube j, boolSign (dotF2 lam (vAdd u v))) =
      if u = v then (2 : ℤ) ^ j else 0 := by
  have h := char_orthogonality (vAdd u v)
  rw [sumI_eq_univ_sum] at h
  have heq : (vAdd u v = vZero) ↔ u = v := by
    constructor
    · intro hz
      have h1 := congrArg (fun z => vAdd z v) hz
      simpa only [vAdd_cancel_right, zero_vAdd] using h1
    · rintro rfl; exact vAdd_self u
  rw [h]
  simp only [heq]

/-- Given a consistent shift `x0` outside `S` (`|S| ≤ B`) and quadratic polar rank `≥ 2B + 2j + 2`
on `W^⊥`, there is a sparse point `x` supported outside `S` with `wt x ≤ w + 2j`,
`W(x) = W(o)`, and `Q(x) = Q(o)`. -/
private theorem exists_sparse_point_outside {w j n B : ℕ}
    (L : Fin w → Cube n) (Q : Fin j → BoolOp n)
    (hQ : ∀ i, Q i vZero = false ∧ HasDegLe 2 (Q i))
    (hR2 : ∀ lam : Fin j → Bool, (∃ i, lam i = true) →
      ∀ rk < 2 * B + 2 * j + 2, ¬ HasSubspacePRLe (List.ofFn L) rk (combPolar2 Q lam))
    (S : Finset (Fin n)) (hS : S.card ≤ B)
    (x0 : Cube n) (hx0_S : ∀ i ∈ S, x0 i = false)
    (hx0_L : ∀ a, dotF2 (L a) x0 = dotF2 (L a) vOne) :
    ∃ x : Cube n,
      (∀ i ∈ S, x i = false) ∧ wt x ≤ w + 2 * j ∧
      (∀ a, dotF2 (L a) x = dotF2 (L a) vOne) ∧
      (∀ i, Q i x = Q i vOne) := by
  classical
  let seqs : List (Cube n) := S.toList.map stdBasis
  have hseqs_len : seqs.length = S.card := by simp [seqs]
  have hker_seqs : ∀ z : Cube n, ker seqs z ↔ ∀ i ∈ S, z i = false := by
    intro z
    constructor
    · intro hz i hi
      have h := hz (stdBasis i) (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi, rfl⟩)
      simpa using h
    · intro hz a ha
      rcases List.mem_map.mp ha with ⟨i, hi, rfl⟩
      simpa using hz i (Finset.mem_toList.mp hi)
  obtain ⟨_, _, P, _, _, _, hP_lin, hP_ker, hP_fix, _, _⟩ :=
    ker_projection (seqs ++ List.ofFn L)
  have hP_onto : ∀ z, ker (seqs ++ List.ofFn L) z → ∃ u, P u = z := fun z hz => ⟨z, hP_fix z hz⟩
  -- Step 1: Find SOME u : Cube n such that Q i (vAdd x0 (P u)) = Q i vOne for all i.
  have hex_u : ∃ u : Cube n, ∀ i : Fin j, Q i (vAdd x0 (P u)) = Q i vOne := by
    let targetQ : Cube j := fun i => Q i vOne
    let valQ (u : Cube n) : Cube j := fun i => Q i (vAdd x0 (P u))
    let total : ℤ := ∑ u : Cube n, ∑ lam : Cube j, boolSign (dotF2 lam (vAdd (valQ u) targetQ))
    have htotal_eq : total = (2 : ℤ) ^ j *
        (Finset.univ.filter (fun u : Cube n => valQ u = targetQ)).card := by
      unfold total
      have hinner : ∀ u : Cube n,
          (∑ lam : Cube j, boolSign (dotF2 lam (vAdd (valQ u) targetQ))) =
            if valQ u = targetQ then (2 : ℤ) ^ j else 0 :=
        fun u => cube_indicator_fourier (valQ u) targetQ
      simp_rw [hinner]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    -- Show total > 0 by bounding every nonzero character lam ≠ vZero.
    have hchar_bound : ∀ lam : Cube j, lam ≠ vZero →
        (2 : ℤ) ^ (j + 1) * |∑ u : Cube n, boolSign (dotF2 lam (vAdd (valQ u) targetQ))| ≤
          (2 : ℤ) ^ n := by
      intro lam hlam
      have hlive : ∃ i, lam i = true := by
        by_contra hnone
        apply hlam; funext i
        cases hi : lam i <;> simp_all [vZero]
      let q_lam : BoolOp n := fun u => combBoolOp Q lam (vAdd x0 (P u))
      have hq_deg : HasDegLe 2 q_lam := by
        have hd : HasDegLe 2 (combBoolOp Q lam) := hasDegLe_combBoolOp (fun i => (hQ i).2) lam
        have htr : HasDegLe 2 (fun z => combBoolOp Q lam (vAdd x0 z)) := by
          have heq : (fun z => combBoolOp Q lam (vAdd x0 z)) =
              (fun z => combBoolOp Q lam (vAdd z x0)) := funext fun z => by rw [vAdd_comm]
          rw [heq]
          exact degree_translate hd x0
        exact degree_linear_comp htr P hP_lin
      have hq_polar : polar 2 q_lam = pullbackForm P (combPolar2 Q lam) := by
        funext xs
        calc
          polar 2 q_lam xs = polar 2 (fun z => combBoolOp Q lam (vAdd x0 z)) (fun ν => P (xs ν)) :=
            polar_linear_comp hP_lin (fun z => combBoolOp Q lam (vAdd x0 z)) xs
          _ = polar 2 (combBoolOp Q lam) (fun ν => P (xs ν)) :=
            polar_translate (hasDegLe_combBoolOp (fun i => (hQ i).2) lam) x0 _
          _ = pullbackForm P (combPolar2 Q lam) xs := by
            rw [polar2_combBoolOp]; rfl
      have hrank : ∀ rk < 2 * j + 2, ¬ HasPartitionRankLe rk (polar 2 q_lam) := by
        intro rk hrk hpr
        rw [hq_polar] at hpr
        have hsub : HasSubspacePRLe (seqs ++ List.ofFn L) rk (combPolar2 Q lam) :=
          (hasSubspacePRLe_iff_pullback hP_lin hP_ker hP_onto).mpr hpr
        have hmT : IsMultilinearForm (combPolar2 Q lam) := by
          rw [← polar2_combBoolOp]
          exact polar_isMultilinear 2 _ (hasDegLe_combBoolOp (fun i => (hQ i).2) lam)
        have hdrop := hasSubspacePRLe_append_drop (by decide : 2 ≤ 2) hmT hsub
        rw [hseqs_len] at hdrop
        exact hR2 lam hlive (rk + 2 * S.card) (by omega) hdrop
      have hbias := quadratic_polar_bias_bound hq_deg hrank
      have hsign_eq : ∀ u : Cube n,
          boolSign (dotF2 lam (vAdd (valQ u) targetQ)) =
            boolSign (dotF2 lam targetQ) * boolSign (q_lam u) := by
        intro u
        rw [dotF2_add_right, Bool.xor_comm, boolSign_xor]
        congr 2
      have hsum_eq : (∑ u : Cube n, boolSign (dotF2 lam (vAdd (valQ u) targetQ))) =
          boolSign (dotF2 lam targetQ) * (∑ u : Cube n, boolSign (q_lam u)) := by
        simp_rw [hsign_eq, ← Finset.mul_sum]
      have habs : |∑ u : Cube n, boolSign (dotF2 lam (vAdd (valQ u) targetQ))| =
          |∑ u : Cube n, boolSign (q_lam u)| := by
        rw [hsum_eq, abs_mul]
        have hpm : |boolSign (dotF2 lam targetQ)| = 1 := by
          cases dotF2 lam targetQ <;> decide
        rw [hpm, one_mul]
      rw [habs]
      have hsq : ((2 : ℤ) ^ (j + 1) * |∑ u : Cube n, boolSign (q_lam u)|) ^ 2 ≤
          ((2 : ℤ) ^ n) ^ 2 := by
        rw [mul_pow, sq_abs, ← pow_mul, ← pow_mul]
        simpa only [show (j + 1) * 2 = 2 * j + 2 by omega, show n * 2 = 2 * n by omega] using hbias
      nlinarith [pow_nonneg (by decide : (0 : ℤ) ≤ 2) (j + 1),
        pow_nonneg (by decide : (0 : ℤ) ≤ 2) n, abs_nonneg (∑ u : Cube n, boolSign (q_lam u))]
    have htotal_pos : 0 < total := by
      have hswap : total = ∑ lam : Cube j, ∑ u : Cube n,
          boolSign (dotF2 lam (vAdd (valQ u) targetQ)) := Finset.sum_comm
      let nz : Finset (Cube j) := Finset.univ.erase vZero
      have hsplit : total = (2 : ℤ) ^ n +
          ∑ lam ∈ nz, ∑ u : Cube n, boolSign (dotF2 lam (vAdd (valQ u) targetQ)) := by
        rw [hswap, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ vZero)]
        congr 1
        simp only [dotF2_zero_left, boolSign, Bool.false_eq_true, ↓reduceIte,
          Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
          Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, mul_one]
        norm_cast
      have herr : (2 : ℤ) ^ (j + 1) *
          |∑ lam ∈ nz, ∑ u : Cube n, boolSign (dotF2 lam (vAdd (valQ u) targetQ))| ≤
          (nz.card : ℤ) * (2 : ℤ) ^ n := by
        calc
          (2 : ℤ) ^ (j + 1) * |∑ lam ∈ nz, _|
              ≤ (2 : ℤ) ^ (j + 1) * ∑ lam ∈ nz, |∑ u : Cube n, _| := by
                apply mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
                exact pow_nonneg (by decide) _
          _ = ∑ lam ∈ nz, (2 : ℤ) ^ (j + 1) * |∑ u : Cube n, _| := Finset.mul_sum ..
          _ ≤ ∑ _lam ∈ nz, (2 : ℤ) ^ n := Finset.sum_le_sum fun lam hlam =>
                hchar_bound lam (Finset.mem_erase.mp hlam).1
          _ = (nz.card : ℤ) * (2 : ℤ) ^ n := by rw [Finset.sum_const, nsmul_eq_mul]
      have hnz_card : (nz.card : ℤ) < (2 : ℤ) ^ (j + 1) := by
        have hc : nz.card = 2 ^ j - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
          simp
        have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
        have hlt : 2 ^ j - 1 < 2 ^ (j + 1) := by
          rw [Nat.pow_succ]; omega
        exact_mod_cast (hc.symm ▸ hlt)
      have h2n_pos : (0 : ℤ) < (2 : ℤ) ^ n := pow_pos (by decide) n
      have h2j1_pos : (0 : ℤ) < (2 : ℤ) ^ (j + 1) := pow_pos (by decide) (j + 1)
      have hstrict : (2 : ℤ) ^ (j + 1) *
          |∑ lam ∈ nz, ∑ u : Cube n, boolSign (dotF2 lam (vAdd (valQ u) targetQ))| <
          (2 : ℤ) ^ (j + 1) * (2 : ℤ) ^ n :=
        lt_of_le_of_lt herr (mul_lt_mul_of_pos_right hnz_card h2n_pos)
      have hlt_abs : |∑ lam ∈ nz, ∑ u : Cube n, boolSign (dotF2 lam (vAdd (valQ u) targetQ))| <
          (2 : ℤ) ^ n := by nlinarith
      have hneg := neg_le_of_abs_le (le_of_lt hlt_abs)
      linarith [abs_nonneg (∑ lam ∈ nz, ∑ u : Cube n, boolSign (dotF2 lam (vAdd (valQ u) targetQ))),
        neg_abs_le (∑ lam ∈ nz, ∑ u : Cube n, boolSign (dotF2 lam (vAdd (valQ u) targetQ)))]
    rw [htotal_eq] at htotal_pos
    have hcard_pos : 0 < (Finset.univ.filter (fun u : Cube n => valQ u = targetQ)).card := by
      by_contra h0
      have hc0 : (Finset.univ.filter (fun u : Cube n => valQ u = targetQ)).card = 0 := by omega
      rw [hc0] at htotal_pos
      simp at htotal_pos
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hcard_pos
    exact ⟨u, fun i => congrFun (Finset.mem_filter.mp hu).2 i⟩
  -- Step 2: Use sparse nonvanishing on zeroOnSet S to obtain weight ≤ w + 2 * j.
  rcases hex_u with ⟨u, hu⟩
  let y : Cube n := vAdd x0 (P u)
  have hy_S : ∀ i ∈ S, y i = false := by
    intro i hi
    have hPu : P u i = false := (hker_seqs (P u)).mp ((ker_append _ _ _).mp (hP_ker u)).1 i hi
    simp [y, vAdd, hx0_S i hi, hPu]
  have hy_zero : zeroOnSet S y = y := by
    funext i
    by_cases hi : i ∈ S
    · simp [zeroOnSet, hi, hy_S i hi]
    · simp [zeroOnSet, hi]
  have hy_L : ∀ a, dotF2 (L a) y = dotF2 (L a) vOne := by
    intro a
    have hPu : dotF2 (L a) (P u) = false :=
      ((ker_append _ _ _).mp (hP_ker u)).2 (L a) (List.mem_ofFn.mpr ⟨a, rfl⟩)
    simp [y, dotF2_add_right, hx0_L a, hPu]
  let indL (a : Fin w) (z : Cube n) : Bool :=
    xor (dotF2 (L a) (zeroOnSet S z)) (!(dotF2 (L a) vOne))
  let indQ (i : Fin j) (z : Cube n) : Bool :=
    xor (Q i (zeroOnSet S z)) (!(Q i vOne))
  let ind (z : Cube n) : Bool :=
    finsetProd Finset.univ (fun a => indL a z) && finsetProd Finset.univ (fun i => indQ i z)
  have hindL_deg : ∀ a, HasDegLe 1 (indL a) := fun a =>
    degree_add
      (degree_linear_comp (degree_linear_bit (dotF2_add_right (L a))) (zeroOnSet S) (zeroOnSet_linear S))
      (degree_const _)
  have hindQ_deg : ∀ i, HasDegLe 2 (indQ i) := fun i =>
    degree_add (degree_linear_comp (hQ i).2 (zeroOnSet S) (zeroOnSet_linear S)) (degree_const _)
  have hind_deg : HasDegLe (w + 2 * j) ind := by
    have h1 := degree_finsetProd Finset.univ indL (fun _ => 1) (fun a _ => hindL_deg a)
    have h2 := degree_finsetProd Finset.univ indQ (fun _ => 2) (fun i _ => hindQ_deg i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1 h2
    have hmul : HasDegLe (w + 2 * j) (mulF (fun z => finsetProd Finset.univ (fun a => indL a z))
        (fun z => finsetProd Finset.univ (fun i => indQ i z))) := by
      simpa only [Nat.mul_comm j 2] using degree_mul h1 h2
    exact hmul
  have hind_iff : ∀ z : Cube n, ind z = true ↔
      (∀ a, dotF2 (L a) (zeroOnSet S z) = dotF2 (L a) vOne) ∧
      (∀ i, Q i (zeroOnSet S z) = Q i vOne) := by
    intro z
    have hxorb : ∀ a b : Bool, (a ^^ !b) = true ↔ a = b := by decide
    simp only [ind, Bool.and_eq_true, finsetProd, decide_eq_true_eq, Finset.mem_univ,
      forall_const, indL, indQ, hxorb]
  have hind_y : ind y = true := (hind_iff y).mpr ⟨fun a => by rw [hy_zero, hy_L a],
    fun i => by rw [hy_zero, hu i]⟩
  obtain ⟨z, hz_ind, hz_wt⟩ := anf_sparse_nonvanishing hind_deg ⟨y, hind_y⟩
  obtain ⟨hz_L, hz_Q⟩ := (hind_iff z).mp hz_ind
  refine ⟨zeroOnSet S z, fun i hi => by simp [zeroOnSet, hi], ?_, hz_L, hz_Q⟩
  exact (wt_mono (fun i hi => by
    by_cases hS' : i ∈ S
    · simp [zeroOnSet, hS'] at hi
    · simpa [zeroOnSet, hS'] using hi)).trans hz_wt

/-- Choose `T` pairwise disjoint vectors supported outside each other, each with weight
`≤ w + 2j` and agreeing with `vOne` on `L` and `Q`. -/
private theorem exists_disjoint_points {w j n B : ℕ}
    (L : Fin w → Cube n) (Q : Fin j → BoolOp n)
    (hQ : ∀ i, Q i vZero = false ∧ HasDegLe 2 (Q i))
    (hR2 : ∀ lam : Fin j → Bool, (∃ i, lam i = true) →
      ∀ rk < 2 * B + 2 * j + 2, ¬ HasSubspacePRLe (List.ofFn L) rk (combPolar2 Q lam))
    (hno : ∀ α : Cube n, InSpan (List.ofFn L) α → dotF2 α vOne = true → B < wt α)
    (T : ℕ) (hB : (T - 1) * (w + 2 * j) ≤ B) :
    ∃ v : Fin T → Cube n,
      (∀ a b : Fin T, a ≠ b → ∀ idx : Fin n, ¬ (v a idx = true ∧ v b idx = true)) ∧
      (∀ a : Fin T, wt (v a) ≤ w + 2 * j) ∧
      (∀ a : Fin T, ∀ b : Fin w, dotF2 (L b) (v a) = dotF2 (L b) vOne) ∧
      (∀ a : Fin T, ∀ i : Fin j, Q i (v a) = Q i vOne) := by
  classical
  have aux : ∀ m : ℕ, m ≤ T →
      ∃ v : Fin m → Cube n,
        (∀ a b : Fin m, a ≠ b → ∀ idx : Fin n, ¬ (v a idx = true ∧ v b idx = true)) ∧
        (∀ a : Fin m, wt (v a) ≤ w + 2 * j) ∧
        (∀ a : Fin m, ∀ b : Fin w, dotF2 (L b) (v a) = dotF2 (L b) vOne) ∧
        (∀ a : Fin m, ∀ i : Fin j, Q i (v a) = Q i vOne) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
    | succ m ih =>
      intro hm
      obtain ⟨v, hdisj, hwt, hL, hQv⟩ := ih (by omega)
      let S : Finset (Fin n) := Finset.univ.biUnion (fun a : Fin m => vecSupp (v a))
      have hS_card : S.card ≤ B := by
        have h1 : S.card ≤ ∑ a : Fin m, (vecSupp (v a)).card := Finset.card_biUnion_le
        have h2 : (∑ a : Fin m, (vecSupp (v a)).card) ≤ ∑ _a : Fin m, (w + 2 * j) :=
          Finset.sum_le_sum fun a _ => by rw [card_vecSupp]; exact hwt a
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
        have hm' : m ≤ T - 1 := by omega
        exact h1.trans (h2.trans ((Nat.mul_le_mul_right _ hm').trans hB))
      obtain ⟨x0, hx0_S, hx0_L⟩ := exists_consistent_outside L hno S hS_card
      obtain ⟨x, hx_S, hx_wt, hx_L, hx_Q⟩ :=
        exists_sparse_point_outside L Q hQ hR2 S hS_card x0 hx0_S hx0_L
      refine ⟨Fin.snoc v x, ?_, ?_, ?_, ?_⟩
      · intro a b hab idx
        revert hab
        refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b
        · intro hab; exact absurd rfl hab
        · intro _
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          rintro ⟨hx1, hvb⟩
          have hiS : idx ∈ S := Finset.mem_biUnion.mpr ⟨b', Finset.mem_univ _, mem_vecSupp.mpr hvb⟩
          have := hx_S idx hiS
          simp_all
        · intro _
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          rintro ⟨hva, hx1⟩
          have hiS : idx ∈ S := Finset.mem_biUnion.mpr ⟨a', Finset.mem_univ _, mem_vecSupp.mpr hva⟩
          have := hx_S idx hiS
          simp_all
        · intro hab
          simp only [Fin.snoc_castSucc]
          exact hdisj a' b' (fun h => hab (congrArg Fin.castSucc h)) idx
      · intro a
        refine Fin.lastCases ?_ (fun a' => ?_) a
        · simpa using hx_wt
        · simpa using hwt a'
      · intro a b
        refine Fin.lastCases ?_ (fun a' => ?_) a
        · simpa using hx_L b
        · simpa using hL a' b
      · intro a i
        refine Fin.lastCases ?_ (fun a' => ?_) a
        · simpa using hx_Q i
        · simpa using hQv a' i
  exact aux T le_rfl

/-- XOR sum of a finset of vectors in `Cube n`. -/
private def vecSum {α : Type*} {n : ℕ} (S : Finset α) (v : α → Cube n) : Cube n :=
  fun idx => finsetXor S (fun a => v a idx)

private theorem vecSum_empty {α : Type*} {n : ℕ} (v : α → Cube n) :
    vecSum (∅ : Finset α) v = vZero := by
  funext idx; simp [vecSum, vZero]

private theorem vecSum_insert {α : Type*} [DecidableEq α] {n : ℕ} {S : Finset α} {a : α}
    (ha : a ∉ S) (v : α → Cube n) :
    vecSum (insert a S) v = vAdd (v a) (vecSum S v) := by
  funext idx; exact finsetXor_insert ha (fun b => v b idx)

private theorem dotF2_vecSum {α : Type*} {n : ℕ} (u : Cube n) (S : Finset α) (v : α → Cube n) :
    dotF2 u (vecSum S v) = finsetXor S (fun a => dotF2 u (v a)) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [vecSum_empty, dotF2_zero_right, finsetXor_empty]
  | insert a S ha ih => rw [vecSum_insert ha, dotF2_add_right, ih, finsetXor_insert ha]

private theorem polar2_vecSum_right {α : Type*} {n : ℕ} {q : BoolOp n} (hq : HasDegLe 2 q)
    (u : Cube n) (S : Finset α) (v : α → Cube n) :
    polar 2 q ![u, vecSum S v] = finsetXor S (fun a => polar 2 q ![u, v a]) := by
  classical
  have hm := polar_isMultilinear 2 q hq
  induction S using Finset.induction_on with
  | empty =>
    rw [vecSum_empty, finsetXor_empty]
    exact multilinear_zero_at hm (i := 1) rfl
  | insert a S ha ih =>
    rw [vecSum_insert ha, finsetXor_insert ha]
    have hadd := hm 1 ![u, v a] (v a) (vecSum S v)
    have hu : ∀ z : Cube n, Function.update (![u, v a] : Fin 2 → Cube n) 1 z = ![u, z] := by
      intro z; funext i; fin_cases i <;> rfl
    simp only [hu] at hadd
    rw [hadd, ih]

private theorem finsetXor_const {α : Type*} (S : Finset α) (b : Bool) :
    finsetXor S (fun _ => b) = (decide (S.card % 2 = 1) && b) := by
  cases b
  · simp
  · simp [finsetXor]

private theorem choose2_succ_mod2 (k : ℕ) :
    decide (Nat.choose (k + 1) 2 % 2 = 1) =
      xor (decide (Nat.choose k 2 % 2 = 1)) (decide (k % 2 = 1)) := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_mod]
  have ha : Nat.choose k 2 % 2 = 0 ∨ Nat.choose k 2 % 2 = 1 := by omega
  have hb : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases ha with h1 | h1 <;> rcases hb with h2 | h2 <;> simp [h1, h2]

private theorem quad_vecSum_clique {α : Type*} [DecidableEq α] {n : ℕ}
    {q : BoolOp n} (hq0 : q vZero = false) (hq : HasDegLe 2 q)
    (v : α → Cube n) (uQ bCol : Bool)
    (hval : ∀ a, q (v a) = uQ)
    (hpair : ∀ a b, a ≠ b → polar 2 q ![v a, v b] = bCol)
    (S : Finset α) :
    q (vecSum S v) =
      xor (decide (S.card % 2 = 1) && uQ) (decide (Nat.choose S.card 2 % 2 = 1) && bCol) := by
  induction S using Finset.induction_on with
  | empty => simp [vecSum_empty, hq0]
  | insert a S ha ih =>
    rw [vecSum_insert ha, quad_vAdd hq0, hval a, ih, polar2_vecSum_right hq]
    have hpol : finsetXor S (fun b => polar 2 q ![v a, v b]) =
        (decide (S.card % 2 = 1) && bCol) := by
      have hc : finsetXor S (fun b => polar 2 q ![v a, v b]) = finsetXor S (fun _ => bCol) :=
        finsetXor_congr rfl fun b hb => hpair a b (fun h => ha (h ▸ hb))
      rw [hc, finsetXor_const]
    rw [hpol, Finset.card_insert_of_notMem ha, choose2_succ_mod2 S.card]
    have hpar : decide ((S.card + 1) % 2 = 1) = !(decide (S.card % 2 = 1)) := by
      have h : S.card % 2 = 0 ∨ S.card % 2 = 1 := by omega
      rcases h with h0 | h1
      · have : (S.card + 1) % 2 = 1 := by omega
        simp [h0, this]
      · have : (S.card + 1) % 2 = 0 := by omega
        simp [h1, this]
    rw [hpar]
    generalize decide (S.card % 2 = 1) = p, decide (Nat.choose S.card 2 % 2 = 1) = c
    cases p <;> cases c <;> cases uQ <;> cases bCol <;> rfl

private theorem choose2_mod2_eq_mod4 (m : ℕ) :
    decide (Nat.choose m 2 % 2 = 1) = decide (m % 4 = 2 ∨ m % 4 = 3) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [choose2_succ_mod2, ih]
    have hrem : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
    rcases hrem with h | h | h | h
    · have h1 : (m + 1) % 4 = 1 := by omega
      have h2 : m % 2 = 0 := by omega
      simp [h, h1, h2]
    · have h1 : (m + 1) % 4 = 2 := by omega
      have h2 : m % 2 = 1 := by omega
      simp [h, h1, h2]
    · have h1 : (m + 1) % 4 = 3 := by omega
      have h2 : m % 2 = 0 := by omega
      simp [h, h1, h2]
    · have h1 : (m + 1) % 4 = 0 := by omega
      have h2 : m % 2 = 1 := by omega
      simp [h, h1, h2]

private theorem choose2_complement_mod2 {e r k : ℕ} (her : (e * r) % 4 = 1) (hk : k ≤ r) :
    decide (Nat.choose (e * (r - k)) 2 % 2 = 1) = decide (Nat.choose (e * k) 2 % 2 = 1) := by
  rw [choose2_mod2_eq_mod4, choose2_mod2_eq_mod4]
  have hsum : e * (r - k) + e * k = e * r := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hk]
  have hmod : (e * (r - k) % 4 + e * k % 4) % 4 = 1 := by
    rw [← Nat.add_mod, hsum, her]
  have ha : e * (r - k) % 4 = 0 ∨ e * (r - k) % 4 = 1 ∨ e * (r - k) % 4 = 2 ∨ e * (r - k) % 4 = 3 := by omega
  have hb : e * k % 4 = 0 ∨ e * k % 4 = 1 ∨ e * k % 4 = 2 ∨ e * k % 4 = 3 := by omega
  rcases ha with h1 | h1 | h1 | h1 <;> rcases hb with h2 | h2 | h2 | h2 <;> simp_all

private theorem parity_complement_mod2 {e r k : ℕ} (her : (e * r) % 4 = 1) (hk : k ≤ r) :
    xor true (decide (e * (r - k) % 2 = 1)) = decide (e * k % 2 = 1) := by
  have hsum : e * (r - k) + e * k = e * r := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hk]
  have hodd : (e * r) % 2 = 1 := by omega
  have ha : e * (r - k) % 2 = 0 ∨ e * (r - k) % 2 = 1 := by omega
  have hb : e * k % 2 = 0 ∨ e * k % 2 = 1 := by omega
  rcases ha with h1 | h1 <;> rcases hb with h2 | h2 <;> (try omega) <;> simp [h1, h2]

private theorem parityOp_complement_odd {r : ℕ} (hodd : r % 2 = 1) (y : Cube r) :
    parityOp r (vAdd y vOne) = !(parityOp r y) := by
  rw [parityOp_eq_dotF2_vOne, parityOp_eq_dotF2_vOne, dotF2_add_right]
  have h1 : dotF2 (vOne : Cube r) vOne = true := by
    simp [dotF2, vOne, finsetXor, hodd]
  rw [h1]
  cases dotF2 vOne y <;> rfl

/-- **Lemma 4.1 (`lem:odd`, Short odd covector)**:
Fix `w, j, t` and odd `r ≥ 3`, assuming `DisjointSubtensorARHyp 3`. There exist uniform
`B, R2, R3` depending only on `(w, j, t, r)` such that any closed cubic presentation
`(W, Q, C)` of an operation `P` with no symmetric `r`-ary minor whose quadratic and cubic
polars have rank `≥ R2` and slice rank `≥ R3` on `W^⊥` contains an odd covector `α ∈ W`
with `wt α ≤ B`. -/
theorem lem_short_odd_covector (hAR3 : DisjointSubtensorARHyp 3)
    (w j t r : ℕ) (hr3 : 3 ≤ r) (hrodd : r % 2 = 1) :
    ∃ B R2 R3 : ℕ, ∀ (n : ℕ) (P : BoolOp n) (pres : ClosedCubicPres w j t P),
      (∀ π : Fin n → Fin r, ¬ IsSymmetric (minor P π)) →
      (∀ lam : Fin j → Bool, (∃ i, lam i = true) →
        ∀ rk < R2, ¬ HasSubspacePRLe (List.ofFn pres.L) rk (combPolar2 pres.Q lam)) →
      (∀ mu : Fin t → Bool, (∃ h, mu h = true) →
        ∀ rk < R3, ¬ HasSubspacePRLe (List.ofFn pres.L) rk (combPolar3 pres.C mu)) →
      ∃ α : Cube n, InSpan (List.ofFn pres.L) α ∧ dotF2 α vOne = true ∧ wt α ≤ B := by
  classical
  let e : ℕ := if r % 4 = 1 then 1 else 3
  have her : (e * r) % 4 = 1 := by
    dsimp [e]
    split <;> omega
  obtain ⟨T, hRamsey⟩ := ramsey_multicolor_clique (2 ^ j) (e * (r - 1))
  let B : ℕ := (T - 1) * (w + 2 * j)
  let R2 : ℕ := 2 * B + 2 * j + 2
  obtain ⟨Rlift, hLift⟩ := th_simultaneous_lift 3 (by decide) hAR3 r (w + j) t (by omega)
  let R3 : ℕ := 21 * Rlift
  refine ⟨B, R2, R3, ?_⟩
  intro n P pres hnosym hR2 hR3
  by_contra hnone
  have hno : ∀ α : Cube n, InSpan (List.ofFn pres.L) α → dotF2 α vOne = true → B < wt α := by
    intro α hspan hodd
    by_contra hle
    exact hnone ⟨α, hspan, hodd, by omega⟩
  -- Step 1: Construct a substitution π₀ making all linear and quadratic minors symmetric.
  have hsym_lower : ∃ π₀ : Fin n → Fin r,
      (∀ a : Fin w, IsSymmetric (minor (fun x => dotF2 (pres.L a) x) π₀)) ∧
      (∀ i : Fin j, IsSymmetric (minor (pres.Q i) π₀)) := by
    let uW : Cube w := fun a => dotF2 (pres.L a) vOne
    let uQ : Cube j := fun i => pres.Q i vOne
    by_cases hu0 : uW = vZero ∧ uQ = vZero
    · -- All pin readings vanish: collapse every coordinate to slot 0.
      let π₀ : Fin n → Fin r := fun _ => ⟨0, by omega⟩
      refine ⟨π₀, ?_, ?_⟩
      · intro a x y _
        have hconst : ∀ z : Cube r, minor (fun v => dotF2 (pres.L a) v) π₀ z = false := by
          intro z
          cases hz : z ⟨0, by omega⟩
          · have harg : pullback π₀ z = vZero := funext fun _ => hz
            change dotF2 (pres.L a) (pullback π₀ z) = false
            rw [harg, dotF2_zero_right]
          · have harg : pullback π₀ z = vOne := funext fun _ => hz
            change dotF2 (pres.L a) (pullback π₀ z) = false
            rw [harg]
            exact congrFun hu0.1 a
        rw [hconst x, hconst y]
      · intro i x y _
        have hconst : ∀ z : Cube r, minor (pres.Q i) π₀ z = false := by
          intro z
          cases hz : z ⟨0, by omega⟩
          · have harg : pullback π₀ z = vZero := funext fun _ => hz
            change pres.Q i (pullback π₀ z) = false
            rw [harg, (pres.Q_norm i).1]
          · have harg : pullback π₀ z = vOne := funext fun _ => hz
            change pres.Q i (pullback π₀ z) = false
            rw [harg]
            exact congrFun hu0.2 i
        rw [hconst x, hconst y]
    · -- Choose T pairwise disjoint supports matching (uW, uQ) and apply Ramsey.
      obtain ⟨v, hdisj, _, hvL, hvQ⟩ :=
        exists_disjoint_points pres.L pres.Q pres.Q_norm hR2 hno T le_rfl
      let enc : Cube j ≃ Fin (2 ^ j) :=
        Fintype.equivFinOfCardEq (by simp : Fintype.card (Cube j) = 2 ^ j)
      let color : Fin T → Fin T → Fin (2 ^ j) :=
        fun a b => enc (fun i => polar 2 (pres.Q i) ![v a, v b])
      obtain ⟨bEnc, clq, hmono, hclq⟩ := hRamsey color
      let bCol : Cube j := enc.symm bEnc
      let wVec : Fin (e * (r - 1)) → Cube n := fun m => v (clq m)
      have hw_disj : ∀ a b : Fin (e * (r - 1)), a ≠ b →
          ∀ idx : Fin n, ¬ (wVec a idx = true ∧ wVec b idx = true) :=
        fun a b hab => hdisj (clq a) (clq b) (fun h => hab (hmono.injective h))
      have hw_pair : ∀ (i : Fin j) (a b : Fin (e * (r - 1))), a ≠ b →
          polar 2 (pres.Q i) ![wVec a, wVec b] = bCol i := by
        intro i a b hab
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · have h := congrArg enc.symm (hclq a b hlt)
          simp only [color, Equiv.symm_apply_apply] at h
          exact congrFun h i
        · have h := congrArg enc.symm (hclq b a hgt)
          simp only [color, Equiv.symm_apply_apply] at h
          have hsym := polar_isSymmetric 2 (pres.Q i) (Equiv.swap (0 : Fin 2) 1) ![wVec b, wVec a]
          have hsw : (fun ν : Fin 2 => (![wVec b, wVec a] : Fin 2 → Cube n) (Equiv.swap 0 1 ν)) =
              ![wVec a, wVec b] := by
            funext ν; fin_cases ν <;> rfl
          rw [hsw] at hsym
          exact hsym.trans (congrFun h i)
      -- Every ∂Q_i vanishes on each wVec m because wVec m matches vOne on L.
      have hw_dQ : ∀ (i : Fin j) (m : Fin (e * (r - 1))),
          normCompDeriv (pres.Q i) (wVec m) = false := by
        intro i m
        obtain ⟨c, hc⟩ := pres.Q_closed i
        have h1 := normCompDeriv_vOne (pres.Q i) (pres.Q_norm i).1
        rw [hc (wVec m)]
        rw [hc vOne] at h1
        have heq : finsetXor Finset.univ (fun a => c a && dotF2 (pres.L a) (wVec m)) =
            finsetXor Finset.univ (fun a => c a && dotF2 (pres.L a) vOne) :=
          finsetXor_congr rfl fun a _ => by rw [hvL (clq m) a]
        exact heq.trans h1
      -- Build π₀ putting e clique supports in each of the first r - 1 slots, rest in last slot.
      have hdiv_lt : ∀ m : Fin (e * (r - 1)), m.val / e < r := by
        intro m
        have hlt2 : m.val / e < r - 1 := Nat.div_lt_of_lt_mul m.isLt
        omega
      let bucketOf (m : Fin (e * (r - 1))) : Fin r := ⟨m.val / e, hdiv_lt m⟩
      let slotOf (idx : Fin n) : Fin r :=
        if h : ∃ m : Fin (e * (r - 1)), wVec m idx = true then
          bucketOf h.choose
        else
          ⟨r - 1, by omega⟩
      -- Characterization of pullback slotOf y when y (last) = false.
      have hpull_false : ∀ (y : Cube r), y ⟨r - 1, by omega⟩ = false →
          pullback slotOf y =
            vecSum (Finset.univ.filter (fun m : Fin (e * (r - 1)) =>
              y (bucketOf m) = true)) wVec := by
        intro y hy_last
        funext idx
        change y (slotOf idx) = finsetXor _ (fun m => wVec m idx)
        by_cases hex : ∃ m : Fin (e * (r - 1)), wVec m idx = true
        · let m0 := hex.choose
          have hm0 : wVec m0 idx = true := hex.choose_spec
          have hslot : slotOf idx = bucketOf m0 := by simp [slotOf, hex, m0]
          rw [hslot]
          have hunique : ∀ m : Fin (e * (r - 1)), wVec m idx = true → m = m0 := by
            intro m hm
            by_contra hne
            exact hw_disj m m0 hne idx ⟨hm, hm0⟩
          cases hy0 : y (bucketOf m0)
          · symm
            have hall : ∀ m ∈ Finset.univ.filter (fun m : Fin (e * (r - 1)) =>
                y (bucketOf m) = true), wVec m idx = false := by
              intro m hm
              cases hwm : wVec m idx with
              | false => rfl
              | true =>
                have := hunique m hwm
                subst this
                have := (Finset.mem_filter.mp hm).2
                simp_all
            exact (finsetXor_congr rfl hall).trans (finsetXor_false _)
          · symm
            have hfilt : (Finset.univ.filter (fun m : Fin (e * (r - 1)) =>
                y (bucketOf m) = true)).filter (fun m => wVec m idx = true) = {m0} := by
              ext m
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · rintro ⟨_, hm⟩; exact hunique m hm
              · rintro rfl; exact ⟨hy0, hm0⟩
            simp [finsetXor, hfilt]
        · have hslot : slotOf idx = ⟨r - 1, by omega⟩ := by simp [slotOf, hex]
          rw [hslot, hy_last]
          symm
          have hall : ∀ m ∈ Finset.univ.filter (fun m : Fin (e * (r - 1)) =>
              y (bucketOf m) = true), wVec m idx = false := by
            intro m _
            cases hwm : wVec m idx with
            | false => rfl
            | true => exact absurd ⟨m, hwm⟩ hex
          exact (finsetXor_congr rfl hall).trans (finsetXor_false _)
      -- Cardinality of the active clique indices when y (last) = false.
      have hcard_active : ∀ (y : Cube r), y ⟨r - 1, by omega⟩ = false →
          (Finset.univ.filter (fun m : Fin (e * (r - 1)) =>
            y (bucketOf m) = true)).card = e * wt y := by
        intro y hy_last
        have he0 : 0 < e := by dsimp [e]; split <;> omega
        let S_r : Finset (Fin r) := Finset.univ.filter (fun i : Fin r => y i = true)
        let S_act : Finset (Fin (e * (r - 1))) :=
          Finset.univ.filter (fun m : Fin (e * (r - 1)) => y (bucketOf m) = true)
        have hbij : S_act.card = (S_r ×ˢ (Finset.univ : Finset (Fin e))).card := by
          refine Finset.card_bij
            (fun m _ => (bucketOf m, ⟨m.val % e, Nat.mod_lt _ he0⟩))
            ?_ ?_ ?_
          · intro m hm
            simp only [Finset.mem_product, Finset.mem_univ, and_true, S_r,
              Finset.mem_filter, true_and]
            exact (Finset.mem_filter.mp hm).2
          · intro a _ b _ hab
            have h1 : a.val / e = b.val / e := congrArg (fun p => p.1.val) hab
            have h2 : a.val % e = b.val % e := congrArg (fun p => p.2.val) hab
            exact Fin.ext (by
              rw [← Nat.div_add_mod a.val e, ← Nat.div_add_mod b.val e, h1, h2])
          · rintro ⟨i, k⟩ hik
            simp only [Finset.mem_product, Finset.mem_univ, and_true, S_r,
              Finset.mem_filter, true_and] at hik
            have hilt : i.val < r - 1 := by
              have hne : i ≠ ⟨r - 1, by omega⟩ := fun h => by rw [h] at hik; simp_all
              have := i.isLt
              have : i.val ≠ r - 1 := fun h => hne (Fin.ext h)
              omega
            have hlt_prod : i.val * e + k.val < e * (r - 1) := by
              have hk := k.isLt
              calc i.val * e + k.val < i.val * e + e := Nat.add_lt_add_left hk _
                _ = (i.val + 1) * e := by ring
                _ ≤ (r - 1) * e := Nat.mul_le_mul_right e hilt
                _ = e * (r - 1) := Nat.mul_comm _ _
            refine ⟨⟨i.val * e + k.val, hlt_prod⟩, ?_, ?_⟩
            · simp only [S_act, Finset.mem_filter, Finset.mem_univ, true_and, bucketOf]
              have hdiv : (i.val * e + k.val) / e = i.val := by
                rw [Nat.mul_comm, Nat.mul_add_div he0, Nat.div_eq_of_lt k.isLt, add_zero]
              simpa [hdiv] using hik
            · apply Prod.ext
              · apply Fin.ext
                simp only [bucketOf]
                rw [Nat.mul_comm, Nat.mul_add_div he0, Nat.div_eq_of_lt k.isLt, add_zero]
              · apply Fin.ext
                simp only
                rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
        rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
        rfl
      -- Weight of complement vAdd vOne y equals r - wt y.
      have hwt_comp : ∀ y : Cube r, wt (vAdd vOne y) = r - wt y := by
        intro y
        have hdisj_y : Disjoint (Finset.univ.filter (fun i : Fin r => y i = true))
            (Finset.univ.filter (fun i : Fin r => vAdd vOne y i = true)) := by
          rw [Finset.disjoint_left]
          intro i h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, vAdd, vOne] at h1 h2
          simp [h1] at h2
        have hunion : (Finset.univ.filter (fun i : Fin r => y i = true)) ∪
            (Finset.univ.filter (fun i : Fin r => vAdd vOne y i = true)) = Finset.univ := by
          ext i
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, vAdd, vOne,
            iff_true]
          cases hy : y i <;> simp [hy]
        have hsum := Finset.card_union_of_disjoint hdisj_y
        rw [hunion, Finset.card_univ, Fintype.card_fin] at hsum
        unfold wt
        omega
      have hwt_le : ∀ y : Cube r, wt y ≤ r := fun y => by
        calc wt y ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_filter_le _ _
          _ = r := by simp
      -- Evaluate linear and quadratic minors in terms of wt y alone!
      have hL_eval : ∀ (a : Fin w) (y : Cube r),
          minor (fun x => dotF2 (pres.L a) x) slotOf y =
            (decide (e * wt y % 2 = 1) && uW a) := by
        intro a y
        change dotF2 (pres.L a) (pullback slotOf y) = _
        cases hyl : y ⟨r - 1, by omega⟩
        · rw [hpull_false y hyl, dotF2_vecSum,
            finsetXor_congr rfl (fun m _ => hvL (clq m) a),
            finsetXor_const, hcard_active y hyl]
        · have hyl' : vAdd vOne y ⟨r - 1, by omega⟩ = false := by
            simp [vAdd, vOne, hyl]
          have hpb : pullback slotOf y = vAdd vOne (pullback slotOf (vAdd vOne y)) := by
            funext idx
            simp [pullback, vAdd, vOne]
          rw [hpb, dotF2_add_right, hpull_false _ hyl', dotF2_vecSum,
            finsetXor_congr rfl (fun m _ => hvL (clq m) a),
            finsetXor_const, hcard_active _ hyl', hwt_comp y]
          have hpar := parity_complement_mod2 her (hwt_le y)
          change xor (uW a) (decide (e * (r - wt y) % 2 = 1) && uW a) = _
          rw [← hpar]
          cases decide (e * (r - wt y) % 2 = 1) <;> cases uW a <;> rfl
      have hQ_eval : ∀ (i : Fin j) (y : Cube r),
          minor (pres.Q i) slotOf y =
            xor (decide (e * wt y % 2 = 1) && uQ i)
                (decide (Nat.choose (e * wt y) 2 % 2 = 1) && bCol i) := by
        intro i y
        change pres.Q i (pullback slotOf y) = _
        cases hyl : y ⟨r - 1, by omega⟩
        · rw [hpull_false y hyl,
            quad_vecSum_clique (pres.Q_norm i).1 (pres.Q_norm i).2 wVec (uQ i) (bCol i)
              (fun m => hvQ (clq m) i) (hw_pair i),
            hcard_active y hyl]
        · have hyl' : vAdd vOne y ⟨r - 1, by omega⟩ = false := by
            simp [vAdd, vOne, hyl]
          have hpb : pullback slotOf y = vAdd vOne (pullback slotOf (vAdd vOne y)) := by
            funext idx
            simp [pullback, vAdd, vOne]
          rw [hpb]
          let S_act := Finset.univ.filter (fun m : Fin (e * (r - 1)) =>
            vAdd vOne y (bucketOf m) = true)
          have hpb2 : pullback slotOf (vAdd vOne y) = vecSum S_act wVec := hpull_false _ hyl'
          rw [hpb2]
          -- Show normCompDeriv (pres.Q i) (vecSum S_act wVec) = false.
          have hdQ0 : normCompDeriv (pres.Q i) (vecSum S_act wVec) = false := by
            obtain ⟨u, hu⟩ := exists_quad_polar_covector (pres.Q_norm i).1 (pres.Q_norm i).2
            rw [hu, dotF2_vecSum]
            exact (finsetXor_congr rfl fun m _ => (hu (wVec m)).symm.trans (hw_dQ i m)).trans
              (finsetXor_false _)
          have hshift : pres.Q i (vAdd vOne (vecSum S_act wVec)) =
              xor (uQ i) (pres.Q i (vecSum S_act wVec)) := by
            unfold normCompDeriv at hdQ0
            change pres.Q i (vAdd vOne (vecSum S_act wVec)) =
              xor (pres.Q i vOne) (pres.Q i (vecSum S_act wVec))
            have hbool : ∀ a b c : Bool, xor (xor a b) c = false → a = xor c b := by decide
            exact hbool _ _ _ hdQ0
          rw [hshift,
            quad_vecSum_clique (pres.Q_norm i).1 (pres.Q_norm i).2 wVec (uQ i) (bCol i)
              (fun m => hvQ (clq m) i) (hw_pair i),
            hcard_active _ hyl', hwt_comp y,
            choose2_complement_mod2 her (hwt_le y)]
          have hpar := parity_complement_mod2 her (hwt_le y)
          rw [← hpar]
          generalize decide (e * (r - wt y) % 2 = 1) = p,
            decide (Nat.choose (e * wt y) 2 % 2 = 1) = c
          cases p <;> cases c <;> cases uQ i <;> cases bCol i <;> rfl
      refine ⟨slotOf, ?_, ?_⟩
      · intro a x y hwt
        rw [hL_eval a x, hL_eval a y, hwt]
      · intro i x y hwt
        rw [hQ_eval i x, hQ_eval i y, hwt]
  -- Step 2: Lift all cubics simultaneously via Theorem 3.2 (th_simultaneous_lift 3).
  obtain ⟨π₀, hL_sym, hQ_sym⟩ := hsym_lower
  let F : Fin (w + j) → BoolOp n :=
    Fin.append (fun a x => dotF2 (pres.L a) x) pres.Q
  have hF_deg : ∀ idx : Fin (w + j), HasDegLe 2 (F idx) := by
    intro idx
    refine Fin.addCases (fun a => ?_) (fun i => ?_) idx
    · simp only [F, Fin.append_left]
      exact degree_mono (degree_linear_bit (dotF2_add_right (pres.L a))) (by decide)
    · simp only [F, Fin.append_right]
      exact (pres.Q_norm i).2
  have hC_epr : ∀ mu : Fin t → Bool, (∃ h, mu h = true) →
      ∀ rk < Rlift, ¬ HasEssentialPRLe rk (combPolar3 pres.C mu) := by
    intro mu hmu rk hrk hepr
    have hT_deg : HasDegLe 3 (combBoolOp pres.C mu) :=
      hasDegLe_combBoolOp (fun h => (pres.C_norm h).2) mu
    have hT_ml : IsMultilinearForm (combPolar3 pres.C mu) := by
      rw [← polar3_combBoolOp]
      exact polar_isMultilinear 3 _ hT_deg
    have hT_sym : IsSymmetricForm (combPolar3 pres.C mu) := by
      rw [← polar3_combBoolOp]
      exact polar_isSymmetric 3 _
    have hT_alt : IsAlternatingForm (combPolar3 pres.C mu) := by
      rw [← polar3_combBoolOp]
      exact polar_isAlternating 3 _ (by decide)
    have hsr : HasSliceRankLe (21 * rk) (combPolar3 pres.C mu) :=
      lem_alternating_cubic_polar n rk (combPolar3 pres.C mu) hT_ml hT_sym hT_alt hepr
    exact hR3 mu hmu (21 * rk) (by omega) (hasSubspacePRLe_of_global hsr)
  let g (h : Fin t) : BoolOp r := rawDiff vOne (minor (pres.C h) π₀)
  let targetC (h : Fin t) : BoolOp r := fun y => parityOp r y && g h y
  let E (h : Fin t) : BoolOp r := fun y => xor (minor (pres.C h) π₀ y) (targetC h y)
  have hg_sym : ∀ h : Fin t, IsSymmetric (g h) := by
    intro h x y hwt
    obtain ⟨a, D, _, hCcl⟩ := pres.C_closed h
    have hrel : ∀ z : Cube r,
        g h z = xor (normCompDeriv (pres.C h) (pullback π₀ z)) (pres.C h vOne) := by
      intro z
      simp only [g, rawDiff, normCompDeriv, minor]
      have hpb : (fun i => vAdd z vOne (π₀ i)) = vAdd vOne (pullback π₀ z) := by
        funext i; simp [pullback, vAdd, vOne, Bool.xor_comm]
      have hpb2 : (fun i => z (π₀ i)) = pullback π₀ z := rfl
      rw [hpb, hpb2]
      generalize pres.C h (vAdd vOne (pullback π₀ z)) = u,
        pres.C h (pullback π₀ z) = v, pres.C h vOne = c
      cases u <;> cases v <;> cases c <;> rfl
    rw [hrel x, hrel y, hCcl (pullback π₀ x), hCcl (pullback π₀ y)]
    congr 1
    congr 1
    · apply finsetXor_congr rfl
      intro i _
      exact congrArg (a i && ·) (hQ_sym i x y hwt)
    · exact congrArg D (funext fun b => hL_sym b x y hwt)
  have hE_ok : ∀ h : Fin t,
      HasDegLe 3 (E h) ∧ E h vZero = false ∧ ∀ y, E h (vAdd y vOne) = E h y := by
    intro h
    have hCm_deg : HasDegLe 3 (minor (pres.C h) π₀) := degree_minor (pres.C_norm h).2 π₀
    have hg_deg : HasDegLe 2 (g h) := degree_rawDiff hCm_deg vOne
    have hpar_deg : HasDegLe 1 (parityOp r) := by
      have heq : parityOp r = fun y => dotF2 vOne y := funext parityOp_eq_dotF2_vOne
      rw [heq]
      exact degree_linear_bit (dotF2_add_right vOne)
    have ht_deg : HasDegLe 3 (targetC h) := by
      have hmul : HasDegLe 3 (mulF (parityOp r) (g h)) := by
        simpa only [show 1 + 2 = 3 by rfl] using degree_mul hpar_deg hg_deg
      exact hmul
    refine ⟨degree_add hCm_deg ht_deg, ?_, ?_⟩
    · simp [E, targetC, parityOp, wt, vZero, minor_vZero, (pres.C_norm h).1]
    · intro y
      have hg_inv : g h (vAdd y vOne) = g h y := by
        simp only [g, rawDiff, vAdd_cancel_right, Bool.xor_comm]
      have hpar_flip : parityOp r (vAdd y vOne) = !(parityOp r y) :=
        parityOp_complement_odd hrodd y
      have hdiff_c : minor (pres.C h) π₀ (vAdd y vOne) =
          xor (minor (pres.C h) π₀ y) (g h y) := by
        simp only [g, rawDiff]
        generalize minor (pres.C h) π₀ (vAdd y vOne) = u, minor (pres.C h) π₀ y = v
        cases u <;> cases v <;> rfl
      simp only [E, targetC, hdiff_c, hg_inv, hpar_flip]
      generalize minor (pres.C h) π₀ y = u, parityOp r y = p, g h y = q
      cases u <;> cases p <;> cases q <;> rfl
  obtain ⟨π, hπ_F, hπ_C⟩ := hLift n F pres.C hF_deg pres.C_norm hC_epr π₀ E hE_ok
  apply hnosym π
  intro x y hwt
  change P (pullback π x) = P (pullback π y)
  rw [pres.eval_eq (pullback π x), pres.eval_eq (pullback π y)]
  congr 1
  · funext a
    have hFa := congrFun (hπ_F (Fin.castAdd j a)) x
    have hFa' := congrFun (hπ_F (Fin.castAdd j a)) y
    simp only [F, Fin.append_left] at hFa hFa'
    change minor (fun z => dotF2 (pres.L a) z) π x = minor (fun z => dotF2 (pres.L a) z) π y
    rw [hFa, hFa']
    exact hL_sym a x y hwt
  · funext i
    have hFi := congrFun (hπ_F (Fin.natAdd w i)) x
    have hFi' := congrFun (hπ_F (Fin.natAdd w i)) y
    simp only [F, Fin.append_right] at hFi hFi'
    change minor (pres.Q i) π x = minor (pres.Q i) π y
    rw [hFi, hFi']
    exact hQ_sym i x y hwt
  · funext h
    change minor (pres.C h) π x = minor (pres.C h) π y
    rw [hπ_C h x, hπ_C h y]
    have hsimp : ∀ z : Cube r, xor (minor (pres.C h) π₀ z) (E h z) = targetC h z := by
      intro z
      simp only [E]
      generalize minor (pres.C h) π₀ z = u, targetC h z = v
      cases u <;> cases v <;> rfl
    rw [hsimp x, hsimp y]
    simp only [targetC, parityOp, hwt, hg_sym h x y hwt]

end PCSP45.CubicFactors
