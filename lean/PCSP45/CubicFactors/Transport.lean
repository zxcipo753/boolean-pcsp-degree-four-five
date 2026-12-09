module

public import PCSP45.SpecGate
public import PCSP45.Contracts
public import PCSP45.F2Core
public import PCSP45.CubicFactors.ShortOdd

@[expose] public section

/-!
# Section 4.2: Joint Surjectivity, Protected Regularization, and Lemma 4.2 (`lem:transport`)

This module proves Lemma 4.2 (`lem_transport`) completely unconditionally (using only
`F2Core.qualitative_milicevic_order3`, `F2Core.quadratic_polar_bias_bound`,
`F2Core.quadratic_elimination`, and `F2Core.cubic_slice_elimination`):
given a bounded initial closed presentation of `P` and a size bound `b` on competing
presentations, there exists a bounded reference linear space `V` such that every competitor
within bound `b` transports along any `o`-fixing, `V`-preserving linear map `A : 𝔽₂^n → 𝔽₂^n`
while preserving slot counts and agreeing on `Fix(A)`.
-/

namespace PCSP45.CubicFactors

open PCSP45.SpecGate PCSP45.Contracts PCSP45.F2Core

/-! ## 1. Linear Algebra Helpers (`Independent`, `linSum`, `Fin.succAbove`) -/

theorem finsetXor_succAbove {m : ℕ} (k : Fin (m + 1)) (f : Fin (m + 1) → Bool) :
    finsetXor Finset.univ f =
      xor (f k) (finsetXor Finset.univ (fun i : Fin m => f (k.succAbove i))) := by
  classical
  have h1 : (Finset.univ : Finset (Fin (m + 1))) = insert k (Finset.univ.erase k) :=
    (Finset.insert_erase (Finset.mem_univ k)).symm
  rw [h1, finsetXor_insert (Finset.notMem_erase k _)]
  congr 1
  have hcard : ((Finset.univ.erase k).filter (fun a => f a = true)).card =
      (Finset.univ.filter (fun i : Fin m => f (k.succAbove i) = true)).card := by
    refine (Finset.card_bij (fun i _ => k.succAbove i) ?_ ?_ ?_).symm
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and] at hi ⊢
      exact ⟨Fin.succAbove_ne k i, hi⟩
    · intro a _ b _ hab
      exact Fin.succAbove_right_injective hab
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at ha
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq ha.1
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.2⟩, rfl⟩
  simp only [finsetXor, hcard]

theorem finsetXor_append {a b : ℕ} (f : Fin a → Bool) (g : Fin b → Bool) :
    finsetXor Finset.univ (Fin.append f g) =
      xor (finsetXor Finset.univ f) (finsetXor Finset.univ g) := by
  classical
  let sL : Finset (Fin (a + b)) := Finset.univ.image (Fin.castAdd b)
  let sR : Finset (Fin (a + b)) := Finset.univ.image (Fin.natAdd a)
  have hdisj : Disjoint sL sR := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    rcases Finset.mem_image.mp hxL with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hxR with ⟨j, _, hj⟩
    have hv := congrArg Fin.val hj
    simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
    omega
  have hunion : (Finset.univ : Finset (Fin (a + b))) = sL ∪ sR := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_union, sL, sR, Finset.mem_image, true_and, true_iff]
    refine Fin.addCases (fun i => Or.inl ⟨i, rfl⟩) (fun j => Or.inr ⟨j, rfl⟩) x
  rw [hunion, finsetXor_union hdisj]
  congr 1
  · have hc : (sL.filter (fun x => Fin.append f g x = true)).card =
        (Finset.univ.filter (fun i : Fin a => f i = true)).card := by
      refine (Finset.card_bij (fun i _ => Fin.castAdd b i) ?_ ?_ ?_).symm
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, sL, Finset.mem_image] at hi ⊢
        exact ⟨⟨i, rfl⟩, by simpa [Fin.append_left] using hi⟩
      · intro i _ j _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro x hx
        simp only [Finset.mem_filter, sL, Finset.mem_image, Finset.mem_univ, true_and] at hx
        rcases hx with ⟨⟨i, rfl⟩, hfx⟩
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Fin.append_left] using hfx⟩, rfl⟩
    simp only [finsetXor, hc]
  · have hc : (sR.filter (fun x => Fin.append f g x = true)).card =
        (Finset.univ.filter (fun j : Fin b => g j = true)).card := by
      refine (Finset.card_bij (fun j _ => Fin.natAdd a j) ?_ ?_ ?_).symm
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, sR, Finset.mem_image] at hj ⊢
        exact ⟨⟨j, rfl⟩, by simpa [Fin.append_right] using hj⟩
      · intro i _ j _ h; exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
      · intro x hx
        simp only [Finset.mem_filter, sR, Finset.mem_image, Finset.mem_univ, true_and] at hx
        rcases hx with ⟨⟨j, rfl⟩, hgx⟩
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Fin.append_right] using hgx⟩, rfl⟩
    simp only [finsetXor, hc]

theorem independent_iff_linSum_inj {n : ℕ} {A : List (Cube n)} :
    Independent A ↔ ∀ s : Cube A.length, linSum A.get s = vZero → s = vZero := by
  constructor
  · intro hi s hs
    funext i
    by_contra hsi
    have htrue : s i = true := by cases h : s i <;> simp_all [vZero]
    obtain ⟨x, hx⟩ := independent_surjective hi (stdBasis i)
    have hdot : dotF2 (linSum A.get s) x = true := by
      rw [dotF2_linSum]
      have hsyn : (fun j : Fin A.length => dotF2 (A.get j) x) = syndrome A x := rfl
      rw [hsyn, hx, dotF2_stdBasis_left, htrue]
    rw [hs, dotF2_zero_left] at hdot
    exact Bool.noConfusion hdot
  · intro hinj
    apply independent_of_surjective
    intro target
    let K : Cube A.length → Prop := fun y => ∃ x : Cube n, syndrome A x = y
    have hK0 : K vZero := ⟨vZero, funext fun i => dotF2_zero_right _⟩
    have hKadd : ∀ u v, K u → K v → K (vAdd u v) := by
      rintro u v ⟨x, rfl⟩ ⟨y, rfl⟩
      exact ⟨vAdd x y, syndrome_add A x y⟩
    by_contra hnot
    obtain ⟨s, hhit, hann⟩ := separating_form K hK0 hKadd hnot
    have hlin0 : linSum A.get s = vZero := by
      funext j
      have h1 := hann (syndrome A (stdBasis j)) ⟨stdBasis j, rfl⟩
      rw [dotF2_comm] at h1
      have h2 : dotF2 (linSum A.get s) (stdBasis j) = dotF2 (syndrome A (stdBasis j)) s :=
        dotF2_linSum A.get s (stdBasis j)
      rw [← h2, dotF2_stdBasis_right] at h1
      exact h1
    have hs0 := hinj s hlin0
    rw [hs0, dotF2_zero_left] at hhit
    exact Bool.noConfusion hhit

theorem linSum_ofFn_eq {w n : ℕ} (L : Fin w → Cube n) (s : Cube w) :
    linSum L s = linSum (List.ofFn L).get (fun i => s (Fin.cast (List.length_ofFn (f := L)) i)) := by
  funext j
  have h1 := linSum_apply (fun v : Cube n => v j) (fun _ _ => rfl) L s
  have h2 := linSum_apply (fun v : Cube n => v j) (fun _ _ => rfl) (List.ofFn L).get
    (fun i => s (Fin.cast (List.length_ofFn (f := L)) i))
  change linSum L s j = linSum (List.ofFn L).get _ j
  rw [h1, h2]
  unfold dotF2
  let e : Fin w ≃ Fin (List.ofFn L).length := finCongr (List.length_ofFn (f := L)).symm
  exact finsetXor_equiv e (by intro a; simp) (fun i => by simp [e])

theorem independent_ofFn_linSum_ne_zero {w n : ℕ} {L : Fin w → Cube n}
    (hi : Independent (List.ofFn L)) {s : Cube w} (hs : s ≠ vZero) :
    linSum L s ≠ vZero := by
  intro h0
  rw [linSum_ofFn_eq] at h0
  have hs' := (independent_iff_linSum_inj.mp hi) _ h0
  apply hs
  funext i
  have h := congrFun hs' (Fin.cast (List.length_ofFn (f := L)).symm i)
  simpa [vZero] using h

/-- Extract a linearly independent basis `L'` from any list `L : Fin w → Cube n`, together with
a linear representation matrix expressing every `L a` in terms of `L'`. -/
theorem compress_rows {w n : ℕ} (L : Fin w → Cube n) :
    ∃ (w' : ℕ) (L' : Fin w' → Cube n) (M : Fin w → Cube w'),
      w' ≤ w ∧ Independent (List.ofFn L') ∧
      ker (List.ofFn L') = ker (List.ofFn L) ∧
      ∀ a : Fin w, L a = linSum L' (M a) := by
  obtain ⟨B, hBi, hBlen, hBker⟩ := kernel_basis (List.ofFn L)
  have hBofFn : List.ofFn B.get = B := List.ofFn_get B
  have hBlen' : B.length ≤ w := by simpa using hBlen
  have hrep : ∀ a : Fin w, ∃ s : Cube B.length, L a = linSum B.get s := by
    intro a
    apply span_representation hBi
    intro x hx
    rw [hBker] at hx
    exact hx (L a) (List.mem_ofFn.mpr ⟨a, rfl⟩)
  choose M hM using hrep
  exact ⟨B.length, B.get, M, hBlen', by rwa [hBofFn], by rwa [hBofFn], hM⟩

theorem dotF2_linSum_eq_finsetXor {w n : ℕ} (L : Fin w → Cube n) (s : Cube w) (x : Cube n) :
    dotF2 (linSum L s) x = finsetXor Finset.univ (fun a => s a && dotF2 (L a) x) := by
  rw [dotF2_linSum, dotF2_comm]
  rfl

theorem linSum_linSum {w1 w2 n : ℕ} (L : Fin w2 → Cube n) (M : Fin w1 → Cube w2)
    (c : Cube w1) :
    linSum (fun a => linSum L (M a)) c =
      linSum L (fun b => finsetXor Finset.univ (fun a => c a && M a b)) := by
  funext j
  have h1 : linSum (fun a => linSum L (M a)) c j =
      finsetXor Finset.univ (fun a => c a && linSum L (M a) j) := by
    rw [← dotF2_stdBasis_right (linSum (fun a => linSum L (M a)) c) j, dotF2_linSum_eq_finsetXor]
    exact finsetXor_congr rfl fun a _ => by rw [dotF2_stdBasis_right]
  have h2 : linSum L (fun b => finsetXor Finset.univ (fun a => c a && M a b)) j =
      finsetXor Finset.univ (fun b => finsetXor Finset.univ (fun a => c a && M a b) && L b j) := by
    rw [← dotF2_stdBasis_right (linSum L _) j, dotF2_linSum_eq_finsetXor]
    exact finsetXor_congr rfl fun b _ => by rw [dotF2_stdBasis_right]
  rw [h1, h2]
  have h3 : ∀ a : Fin w1, (c a && linSum L (M a) j) =
      finsetXor Finset.univ (fun b => c a && M a b && L b j) := by
    intro a
    have hL : linSum L (M a) j = finsetXor Finset.univ (fun b => M a b && L b j) := by
      rw [← dotF2_stdBasis_right (linSum L (M a)) j, dotF2_linSum_eq_finsetXor]
      exact finsetXor_congr rfl fun b _ => by rw [dotF2_stdBasis_right]
    rw [hL, ← finsetXor_and_const_left]
    exact finsetXor_congr rfl fun b _ => by rw [Bool.and_assoc]
  have h4 : ∀ b : Fin w2, (finsetXor Finset.univ (fun a => c a && M a b) && L b j) =
      finsetXor Finset.univ (fun a => c a && M a b && L b j) :=
    fun b => (finsetXor_and_const_right Finset.univ (fun a => c a && M a b) (L b j)).symm
  rw [finsetXor_congr rfl fun a _ => h3 a, finsetXor_congr rfl fun b _ => h4 b]
  exact finsetXor_comm Finset.univ Finset.univ _

theorem linSum_dualMap {w m n : ℕ} (A : Cube m → Cube n) (L : Fin w → Cube n) (s : Cube w) :
    dualMap A (linSum L s) = linSum (fun a => dualMap A (L a)) s := by
  funext i
  change dotF2 (linSum L s) (A (stdBasis i)) = linSum (fun a => dualMap A (L a)) s i
  rw [dotF2_linSum_eq_finsetXor, ← dotF2_stdBasis_right (linSum (fun a => dualMap A (L a)) s) i,
    dotF2_linSum_eq_finsetXor]
  exact finsetXor_congr rfl fun a _ => by
    rw [dotF2_stdBasis_right]; rfl

theorem dualMap_dualMap {m n : ℕ} {F : Cube n → Cube m} (hF : IsLinearMap F) :
    dualMap (dualMap F) = F := by
  funext u i
  change dotF2 u (dualMap F (stdBasis i)) = F u i
  rw [dotF2_comm, dotF2_dualMap F hF, dotF2_stdBasis_left]

/-! ## 2. Gowers `U^3` Bias Bound and Joint Surjectivity -/

theorem cubic_bias_pow8_le {n : ℕ} {f : BoolOp n} (hf : HasDegLe 3 f) :
    (∑ x : Cube n, boolSign (f x)) ^ 8 ≤ (2 : ℤ) ^ (5 * n) * tensorBiasSum (polar 3 f) := by
  classical
  have hcard : (Fintype.card (Cube n) : ℤ) = (2 : ℤ) ^ n := by
    simp
  have hstep : ∀ g : BoolOp n,
      (∑ x : Cube n, boolSign (g x)) ^ 2 =
        ∑ h : Cube n, ∑ x : Cube n, boolSign (rawDiff h g x) := by
    intro g
    have hb := bias_sq_derivatives g
    rw [biasSum_eq_univ_sum, sumI_eq_univ_sum] at hb
    simpa only [biasSum_eq_univ_sum] using hb
  -- Step 1 & 2: B^4 ≤ 2^n * ∑_{h1, h2} ∑_x (-1)^{Δ_{h2} Δ_{h1} f(x)}
  have hB2 : (∑ x : Cube n, boolSign (f x)) ^ 4 ≤
      (2 : ℤ) ^ n * ∑ p : Cube n × Cube n, ∑ x : Cube n, boolSign (rawDiff p.2 (rawDiff p.1 f) x) := by
    have hsq : ((∑ x : Cube n, boolSign (f x)) ^ 2) ^ 2 = (∑ x : Cube n, boolSign (f x)) ^ 4 := by ring
    rw [← hsq, hstep f]
    have hcs := finset_sq_sum_le Finset.univ (fun h1 : Cube n => ∑ x : Cube n, boolSign (rawDiff h1 f x))
    rw [Finset.card_univ, hcard] at hcs
    calc
      (∑ h1 : Cube n, ∑ x : Cube n, boolSign (rawDiff h1 f x)) ^ 2
          ≤ (2 : ℤ) ^ n * ∑ h1 : Cube n, (∑ x : Cube n, boolSign (rawDiff h1 f x)) ^ 2 := hcs
      _ = (2 : ℤ) ^ n * ∑ h1 : Cube n, ∑ h2 : Cube n, ∑ x : Cube n,
            boolSign (rawDiff h2 (rawDiff h1 f) x) := by
          congr 1
          exact Finset.sum_congr rfl fun h1 _ => hstep (rawDiff h1 f)
      _ = (2 : ℤ) ^ n * ∑ p : Cube n × Cube n, ∑ x : Cube n,
            boolSign (rawDiff p.2 (rawDiff p.1 f) x) := by
          rw [Fintype.sum_prod_type]
  -- Step 3: square again and apply Cauchy-Schwarz on Cube n × Cube n.
  have hB3 : (∑ x : Cube n, boolSign (f x)) ^ 8 ≤
      (2 : ℤ) ^ (4 * n) * ∑ p : Cube n × Cube n, ∑ h3 : Cube n,
        ∑ x : Cube n, boolSign (rawDiff h3 (rawDiff p.2 (rawDiff p.1 f)) x) := by
    have hnonneg : (0 : ℤ) ≤ (∑ x : Cube n, boolSign (f x)) ^ 4 := by
      have : (∑ x : Cube n, boolSign (f x)) ^ 4 = ((∑ x : Cube n, boolSign (f x)) ^ 2) ^ 2 := by ring
      rw [this]; exact sq_nonneg _
    have hsq2 : ((∑ x : Cube n, boolSign (f x)) ^ 4) ^ 2 ≤
        ((2 : ℤ) ^ n * ∑ p : Cube n × Cube n, ∑ x : Cube n,
          boolSign (rawDiff p.2 (rawDiff p.1 f) x)) ^ 2 :=
      pow_le_pow_left₀ hnonneg hB2 2
    have hlhs : ((∑ x : Cube n, boolSign (f x)) ^ 4) ^ 2 = (∑ x : Cube n, boolSign (f x)) ^ 8 := by ring
    rw [hlhs, mul_pow] at hsq2
    have hcs2 := finset_sq_sum_le Finset.univ
      (fun p : Cube n × Cube n => ∑ x : Cube n, boolSign (rawDiff p.2 (rawDiff p.1 f) x))
    have hcard2 : ((Finset.univ : Finset (Cube n × Cube n)).card : ℤ) = (2 : ℤ) ^ (2 * n) := by
      rw [Finset.card_univ, Fintype.card_prod, Nat.cast_mul, hcard, ← pow_add, two_mul]
    rw [hcard2] at hcs2
    have hpow2n : ((2 : ℤ) ^ n) ^ 2 = (2 : ℤ) ^ (2 * n) := by rw [← pow_mul, mul_comm]
    have hpow4n : (2 : ℤ) ^ (2 * n) * (2 : ℤ) ^ (2 * n) = (2 : ℤ) ^ (4 * n) := by
      rw [← pow_add]; congr 1; omega
    calc
      (∑ x : Cube n, boolSign (f x)) ^ 8
          ≤ ((2 : ℤ) ^ n) ^ 2 * ((2 : ℤ) ^ (2 * n) *
              ∑ p : Cube n × Cube n, (∑ x : Cube n, boolSign (rawDiff p.2 (rawDiff p.1 f) x)) ^ 2) :=
            hsq2.trans (mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _))
      _ = (2 : ℤ) ^ (4 * n) * ∑ p : Cube n × Cube n,
            (∑ x : Cube n, boolSign (rawDiff p.2 (rawDiff p.1 f) x)) ^ 2 := by
            rw [hpow2n, ← mul_assoc, hpow4n]
      _ = _ := by
            congr 1
            exact Finset.sum_congr rfl fun p _ => hstep (rawDiff p.2 (rawDiff p.1 f))
  -- Step 4: Collapse inner x-sum using constancy of third derivative, reindex to Fin 3 → Cube n.
  have hconst : ∀ (p : Cube n × Cube n) (h3 x : Cube n),
      rawDiff h3 (rawDiff p.2 (rawDiff p.1 f)) x = polar 3 f ![h3, p.2, p.1] := by
    intro p h3 x
    exact iterDiff_eq_polar ![h3, p.2, p.1] hf x
  have hinner : (∑ p : Cube n × Cube n, ∑ h3 : Cube n,
      ∑ x : Cube n, boolSign (rawDiff h3 (rawDiff p.2 (rawDiff p.1 f)) x)) =
      (2 : ℤ) ^ n * tensorBiasSum (polar 3 f) := by
    have hx : ∀ (p : Cube n × Cube n) (h3 : Cube n),
        (∑ x : Cube n, boolSign (rawDiff h3 (rawDiff p.2 (rawDiff p.1 f)) x)) =
          (2 : ℤ) ^ n * boolSign (polar 3 f ![h3, p.2, p.1]) := by
      intro p h3
      simp_rw [hconst p h3]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    simp_rw [hx, ← Finset.mul_sum]
    congr 1
    rw [← Fintype.sum_prod_type']
    let e : ((Cube n × Cube n) × Cube n) ≃ (Fin 3 → Cube n) := {
      toFun := fun q => ![q.2, q.1.2, q.1.1]
      invFun := fun xs => ((xs 2, xs 1), xs 0)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun xs => by funext i; fin_cases i <;> rfl
    }
    exact Fintype.sum_equiv e _ (fun xs => boolSign (polar 3 f xs)) (fun _ => rfl)
  rw [hinner, ← mul_assoc] at hB3
  have h5n : (2 : ℤ) ^ (4 * n) * (2 : ℤ) ^ n = (2 : ℤ) ^ (5 * n) := by
    rw [← pow_add]; congr 1; omega
  rwa [h5n] at hB3

/-- Unconditional Milićević slice-rank bound in order 3 (from `F2Core.qualitative_milicevic_order3`). -/
noncomputable def milBound3 (A : ℕ) : ℕ :=
  (qualitative_milicevic_order3 A).choose

theorem milBound3_spec (A : ℕ) {dims : Fin 3 → ℕ} {T : ((ν : Fin 3) → Cube (dims ν)) → Bool}
    (hT : IsMultilinearForm T) (har : ¬ HasAnalyticRankGt A T) :
    HasSliceRankLe (milBound3 A) T :=
  (qualitative_milicevic_order3 A).choose_spec dims T hT har

/-- Monotone rank threshold `g(v)` guaranteeing joint surjectivity at total slot count `v`. -/
noncomputable def surjThresh : ℕ → ℕ
  | 0 => max 2 (milBound3 8 + 1)
  | v + 1 => max (surjThresh v) (max (2 * (v + 2)) (milBound3 (8 * (v + 2)) + 1))

theorem surjThresh_mono : ∀ {a b : ℕ}, a ≤ b → surjThresh a ≤ surjThresh b := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (le_max_left _ _)

theorem two_mul_succ_le_surjThresh (v : ℕ) : 2 * (v + 1) ≤ surjThresh v := by
  cases v with
  | zero => exact le_max_left 2 _
  | succ v => exact (le_max_left _ _).trans (le_max_right _ _)

theorem milBound3_lt_surjThresh (v : ℕ) : milBound3 (8 * (v + 1)) < surjThresh v := by
  cases v with
  | zero =>
    change milBound3 8 < surjThresh 0
    have h : milBound3 8 + 1 ≤ surjThresh 0 := le_max_right 2 _
    omega
  | succ v =>
    change milBound3 (8 * (v + 2)) < surjThresh (v + 1)
    have h : milBound3 (8 * (v + 2)) + 1 ≤ surjThresh (v + 1) :=
      (le_max_right _ _).trans (le_max_right _ _)
    omega

private theorem cube_indicator_fourier' {k : ℕ} (u v : Cube k) :
    (∑ lam : Cube k, boolSign (dotF2 lam (vAdd u v))) =
      if u = v then (2 : ℤ) ^ k else 0 := by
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

/-- Joint surjectivity onto `Cube w × Cube j × Cube t` when `L` is independent and all nonzero
quadratic and cubic polar combinations exceed `surjThresh (w + j + t)`. -/
theorem joint_surjectivity {n w j t : ℕ}
    (L : Fin w → Cube n) (Q : Fin j → BoolOp n) (C : Fin t → BoolOp n)
    (hLind : Independent (List.ofFn L))
    (hQ : ∀ i, HasDegLe 2 (Q i))
    (hC : ∀ h, HasDegLe 3 (C h))
    (hQR : ∀ lam : Fin j → Bool, (∃ i, lam i = true) →
      ∀ r < surjThresh (w + j + t), ¬ HasPartitionRankLe r (combPolar2 Q lam))
    (hCR : ∀ mu : Fin t → Bool, (∃ h, mu h = true) →
      ∀ r < surjThresh (w + j + t), ¬ HasSliceRankLe r (combPolar3 C mu)) :
    ∀ (a0 : Cube w) (b0 : Cube j) (c0 : Cube t),
      ∃ x : Cube n,
        (fun a => dotF2 (L a) x) = a0 ∧
        (fun i => Q i x) = b0 ∧
        (fun h => C h x) = c0 := by
  classical
  intro a0 b0 c0
  let v : ℕ := w + j + t
  let evalL (x : Cube n) : Cube w := fun a => dotF2 (L a) x
  let evalQ (x : Cube n) : Cube j := fun i => Q i x
  let evalC (x : Cube n) : Cube t := fun h => C h x
  let phase (χ : Cube w × Cube j × Cube t) (x : Cube n) : Bool :=
    xor (xor (dotF2 χ.1 (evalL x)) (dotF2 χ.2.1 (evalQ x))) (dotF2 χ.2.2 (evalC x))
  let targetPhase (χ : Cube w × Cube j × Cube t) : Bool :=
    xor (xor (dotF2 χ.1 a0) (dotF2 χ.2.1 b0)) (dotF2 χ.2.2 c0)
  let charSum (χ : Cube w × Cube j × Cube t) : ℤ :=
    ∑ x : Cube n, boolSign (xor (phase χ x) (targetPhase χ))
  let total : ℤ := ∑ χ : Cube w × Cube j × Cube t, charSum χ
  -- Express total as 2^v * count of solutions.
  have htotal_eq : total = (2 : ℤ) ^ v *
      (Finset.univ.filter (fun x : Cube n =>
        evalL x = a0 ∧ evalQ x = b0 ∧ evalC x = c0)).card := by
    unfold total charSum
    rw [Finset.sum_comm]
    have hinner : ∀ x : Cube n,
        (∑ χ : Cube w × Cube j × Cube t, boolSign (xor (phase χ x) (targetPhase χ))) =
          if evalL x = a0 ∧ evalQ x = b0 ∧ evalC x = c0 then (2 : ℤ) ^ v else 0 := by
      intro x
      have hfactor : ∀ χ : Cube w × Cube j × Cube t,
          boolSign (xor (phase χ x) (targetPhase χ)) =
            boolSign (dotF2 χ.1 (vAdd (evalL x) a0)) *
            (boolSign (dotF2 χ.2.1 (vAdd (evalQ x) b0)) *
             boolSign (dotF2 χ.2.2 (vAdd (evalC x) c0))) := by
        intro ⟨α, lam, mu⟩
        simp only [phase, targetPhase, dotF2_add_right]
        have hrearr : ∀ p1 p2 p3 q1 q2 q3 : Bool,
            boolSign (xor (xor (xor p1 p2) p3) (xor (xor q1 q2) q3)) =
              boolSign (xor p1 q1) * (boolSign (xor p2 q2) * boolSign (xor p3 q3)) := by decide
        exact hrearr ..
      simp_rw [hfactor]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [cube_indicator_fourier', cube_indicator_fourier', cube_indicator_fourier']
      by_cases h1 : evalL x = a0 <;> by_cases h2 : evalQ x = b0 <;> by_cases h3 : evalC x = c0
      · simp only [h1, h2, h3, and_self, ↓reduceIte, v, pow_add, mul_assoc]
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]
    simp_rw [hinner]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Bound |charSum χ| for every nonzero χ.
  have hchar_bound : ∀ χ : Cube w × Cube j × Cube t, χ ≠ (vZero, vZero, vZero) →
      (2 : ℤ) ^ (v + 1) * |charSum χ| ≤ (2 : ℤ) ^ n := by
    rintro ⟨α, lam, mu⟩ hne
    have habs_eq : |charSum (α, lam, mu)| = |∑ x : Cube n, boolSign (phase (α, lam, mu) x)| := by
      unfold charSum
      have h1 : (∑ x : Cube n, boolSign (xor (phase (α, lam, mu) x) (targetPhase (α, lam, mu)))) =
          boolSign (targetPhase (α, lam, mu)) * ∑ x : Cube n, boolSign (phase (α, lam, mu) x) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by rw [boolSign_xor, mul_comm]
      rw [h1, abs_mul]
      have hpm : |boolSign (targetPhase (α, lam, mu))| = 1 := by
        cases targetPhase (α, lam, mu) <;> decide
      rw [hpm, one_mul]
    rw [habs_eq]
    have hL_deg : HasDegLe 1 (fun x : Cube n => dotF2 α (evalL x)) := by
      have heq : (fun x : Cube n => dotF2 α (evalL x)) = fun x => dotF2 (linSum L α) x :=
        funext fun x => (dotF2_comm α (evalL x)).trans (dotF2_linSum L α x).symm
      rw [heq]
      exact degree_linear_bit (dotF2_add_right _)
    by_cases hmu : mu = vZero
    · by_cases hlam : lam = vZero
      · -- Pure linear character: sum is 0 because L is independent and α ≠ 0.
        have hα : α ≠ vZero := fun h => hne (by rw [h, hlam, hmu])
        have hlin_ne : linSum L α ≠ vZero := independent_ofFn_linSum_ne_zero hLind hα
        have hphase_eq : phase (α, lam, mu) = fun x => dotF2 x (linSum L α) := by
          funext x
          simp only [phase, hlam, hmu, dotF2_zero_left, Bool.xor_false]
          rw [dotF2_comm, ← dotF2_linSum]
          exact dotF2_comm _ _
        have hzero : (∑ x : Cube n, boolSign (phase (α, lam, mu) x)) = 0 := by
          rw [hphase_eq]
          have h := char_orthogonality (linSum L α)
          rw [sumI_eq_univ_sum] at h
          simpa [hlin_ne] using h
        rw [hzero, abs_zero, mul_zero]
        exact pow_nonneg (by decide) _
      · -- Quadratic character: bias bounded via quadratic_polar_bias_bound.
        have hlive : ∃ i, lam i = true := by
          by_contra hnone; apply hlam; funext i; cases h : lam i <;> simp_all [vZero]
        have hph_eq : phase (α, lam, mu) =
            fun x => xor (dotF2 α (evalL x)) (combBoolOp Q lam x) := by
          funext x
          change xor (xor (dotF2 α (evalL x)) (dotF2 lam (evalQ x))) (dotF2 mu (evalC x)) = _
          rw [hmu, dotF2_zero_left, Bool.xor_false]
          rfl
        have hdeg2 : HasDegLe 2 (phase (α, lam, mu)) := by
          rw [hph_eq]
          exact degree_add (degree_mono hL_deg (by decide)) (hasDegLe_combBoolOp hQ lam)
        have hpol2 : polar 2 (phase (α, lam, mu)) = combPolar2 Q lam := by
          funext xs
          rw [hph_eq, polar_add, polar_eq_false_of_deg_lt hL_deg (by decide) xs, Bool.false_xor,
            polar2_combBoolOp]
        have hrank : ∀ rk < 2 * (v + 1), ¬ HasPartitionRankLe rk (polar 2 (phase (α, lam, mu))) := by
          intro rk hrk
          rw [hpol2]
          exact hQR lam hlive rk (lt_of_lt_of_le hrk (two_mul_succ_le_surjThresh v))
        have hbias := quadratic_polar_bias_bound hdeg2 hrank
        have hsq : ((2 : ℤ) ^ (v + 1) * |∑ x : Cube n, boolSign (phase (α, lam, mu) x)|) ^ 2 ≤
            ((2 : ℤ) ^ n) ^ 2 := by
          rw [mul_pow, sq_abs, ← pow_mul, ← pow_mul]
          simpa only [show (v + 1) * 2 = 2 * (v + 1) by omega,
            show n * 2 = 2 * n by omega] using hbias
        nlinarith [pow_nonneg (by decide : (0 : ℤ) ≤ 2) (v + 1),
          pow_nonneg (by decide : (0 : ℤ) ≤ 2) n,
          abs_nonneg (∑ x : Cube n, boolSign (phase (α, lam, mu) x))]
    · -- Cubic character: bias bounded via cubic_bias_pow8_le and qualitative_milicevic_order3.
      have hlive : ∃ h, mu h = true := by
        by_contra hnone; apply hmu; funext h; cases hh : mu h <;> simp_all [vZero]
      let low : BoolOp n := fun x => xor (dotF2 α (evalL x)) (combBoolOp Q lam x)
      have hlow_deg : HasDegLe 2 low :=
        degree_add (degree_mono hL_deg (by decide)) (hasDegLe_combBoolOp hQ lam)
      have hph_eq : phase (α, lam, mu) = fun x => xor (low x) (combBoolOp C mu x) := by
        funext x
        simp only [phase, low, combBoolOp, dotF2, evalQ, evalC]
      have hdeg3 : HasDegLe 3 (phase (α, lam, mu)) := by
        rw [hph_eq]
        exact degree_add (degree_mono hlow_deg (by decide)) (hasDegLe_combBoolOp hC mu)
      have hpol3 : polar 3 (phase (α, lam, mu)) = combPolar3 C mu := by
        funext xs
        rw [hph_eq, polar_add, polar_eq_false_of_deg_lt hlow_deg (by decide) xs, Bool.false_xor,
          polar3_combBoolOp]
      have har : HasAnalyticRankGt (8 * (v + 1)) (polar 3 (phase (α, lam, mu))) := by
        by_contra hnot
        have hsr := milBound3_spec (8 * (v + 1)) (polar_isMultilinear 3 _ hdeg3) hnot
        rw [hpol3] at hsr
        exact hCR mu hlive (milBound3 (8 * (v + 1))) (milBound3_lt_surjThresh v) hsr
      have hbias8 := cubic_bias_pow8_le hdeg3
      unfold HasAnalyticRankGt at har
      have hdims : (∑ _ : Fin 3, n) = 3 * n := by simp [Finset.sum_const, smul_eq_mul]
      rw [hdims] at har
      have hpow8 : ((2 : ℤ) ^ (v + 1) * |∑ x : Cube n, boolSign (phase (α, lam, mu) x)|) ^ 8 ≤
          ((2 : ℤ) ^ n) ^ 8 := by
        have h1 : (|∑ x : Cube n, boolSign (phase (α, lam, mu) x)|) ^ 8 =
            (∑ x : Cube n, boolSign (phase (α, lam, mu) x)) ^ 8 := by
          have : (8 : ℕ) = 2 * 4 := rfl
          rw [this, pow_mul, sq_abs, ← pow_mul]
        rw [mul_pow, h1, ← pow_mul, show (v + 1) * 8 = 8 * (v + 1) by omega]
        calc
          (2 : ℤ) ^ (8 * (v + 1)) * (∑ x : Cube n, boolSign (phase (α, lam, mu) x)) ^ 8
              ≤ (2 : ℤ) ^ (8 * (v + 1)) * ((2 : ℤ) ^ (5 * n) * tensorBiasSum (polar 3 (phase (α, lam, mu)))) :=
                mul_le_mul_of_nonneg_left hbias8 (pow_nonneg (by decide) _)
          _ = (2 : ℤ) ^ (5 * n) * ((2 : ℤ) ^ (8 * (v + 1)) * tensorBiasSum (polar 3 (phase (α, lam, mu)))) := by
                ring
          _ ≤ (2 : ℤ) ^ (5 * n) * (2 : ℤ) ^ (3 * n) :=
                mul_le_mul_of_nonneg_left (le_of_lt har) (pow_nonneg (by decide) _)
          _ = ((2 : ℤ) ^ n) ^ 8 := by
                rw [← pow_add, ← pow_mul]; congr 1; omega
      by_contra hgt
      push Not at hgt
      have hlt8 : ((2 : ℤ) ^ n) ^ 8 <
          ((2 : ℤ) ^ (v + 1) * |∑ x : Cube n, boolSign (phase (α, lam, mu) x)|) ^ 8 :=
        pow_lt_pow_left₀ hgt (pow_nonneg (by decide) _) (by decide)
      omega
  -- Conclude total > 0.
  have htotal_pos : 0 < total := by
    let zeroKey : Cube w × Cube j × Cube t := (vZero, vZero, vZero)
    let nz : Finset (Cube w × Cube j × Cube t) := Finset.univ.erase zeroKey
    have hsplit : total = (2 : ℤ) ^ n + ∑ χ ∈ nz, charSum χ := by
      unfold total
      rw [← Finset.add_sum_erase Finset.univ charSum (Finset.mem_univ zeroKey)]
      congr 1
      simp only [charSum, zeroKey, phase, targetPhase, dotF2_zero_left, Bool.xor_false, boolSign,
        Bool.false_eq_true, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
        Fintype.card_bool, Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, mul_one]
      norm_cast
    have herr : (2 : ℤ) ^ (v + 1) * |∑ χ ∈ nz, charSum χ| ≤ (nz.card : ℤ) * (2 : ℤ) ^ n := by
      calc
        (2 : ℤ) ^ (v + 1) * |∑ χ ∈ nz, charSum χ|
            ≤ (2 : ℤ) ^ (v + 1) * ∑ χ ∈ nz, |charSum χ| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg (by decide) _)
        _ = ∑ χ ∈ nz, (2 : ℤ) ^ (v + 1) * |charSum χ| := Finset.mul_sum ..
        _ ≤ ∑ _χ ∈ nz, (2 : ℤ) ^ n :=
              Finset.sum_le_sum fun χ hχ => hchar_bound χ (Finset.mem_erase.mp hχ).1
        _ = (nz.card : ℤ) * (2 : ℤ) ^ n := by rw [Finset.sum_const, nsmul_eq_mul]
    have hnz_card : (nz.card : ℤ) < (2 : ℤ) ^ (v + 1) := by
      have hc : nz.card = 2 ^ v - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_prod, Fintype.card_prod]
        simp [v, pow_add, mul_assoc]
      have hpos : 0 < 2 ^ v := Nat.two_pow_pos v
      have hlt : 2 ^ v - 1 < 2 ^ (v + 1) := by rw [Nat.pow_succ]; omega
      exact_mod_cast (hc.symm ▸ hlt)
    have h2n_pos : (0 : ℤ) < (2 : ℤ) ^ n := pow_pos (by decide) n
    have h2v1_pos : (0 : ℤ) < (2 : ℤ) ^ (v + 1) := pow_pos (by decide) (v + 1)
    have hstrict : (2 : ℤ) ^ (v + 1) * |∑ χ ∈ nz, charSum χ| < (2 : ℤ) ^ (v + 1) * (2 : ℤ) ^ n :=
      lt_of_le_of_lt herr (mul_lt_mul_of_pos_right hnz_card h2n_pos)
    have hlt_abs : |∑ χ ∈ nz, charSum χ| < (2 : ℤ) ^ n := by nlinarith
    linarith [neg_abs_le (∑ χ ∈ nz, charSum χ)]
  rw [htotal_eq] at htotal_pos
  have hcard_pos : 0 < (Finset.univ.filter (fun x : Cube n =>
      evalL x = a0 ∧ evalQ x = b0 ∧ evalC x = c0)).card := by
    by_contra h0
    have hc0 : (Finset.univ.filter (fun x : Cube n =>
        evalL x = a0 ∧ evalQ x = b0 ∧ evalC x = c0)).card = 0 := by omega
    rw [hc0] at htotal_pos
    simp at htotal_pos
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hcard_pos
  exact ⟨x, (Finset.mem_filter.mp hx).2⟩

/-! ## 3. Weighted-Degree Formal Expressions and Substitution Maps -/

/-- A formal weight-2 (quadratic) expression in `(w linears, j quadratics)`, normalized at 0. -/
structure QuadExpr (w j : ℕ) where
  qC : Fin j → Bool
  D : BoolOp w
  D_zero : D vZero = false
  D_deg : HasDegLe 2 D

def QuadExpr.evalFormal {w j : ℕ} (e : QuadExpr w j) (lv : Cube w) (qv : Cube j) : Bool :=
  xor (finsetXor Finset.univ (fun i => e.qC i && qv i)) (e.D lv)

def QuadExpr.evalOn {n w j : ℕ} (e : QuadExpr w j) (L : Fin w → Cube n)
    (Q : Fin j → BoolOp n) : BoolOp n :=
  fun x => e.evalFormal (fun a => dotF2 (L a) x) (fun i => Q i x)

theorem QuadExpr.evalOn_vZero {n w j : ℕ} (e : QuadExpr w j)
    (L : Fin w → Cube n) (Q : Fin j → BoolOp n) (hQ0 : ∀ i, Q i vZero = false) :
    e.evalOn L Q vZero = false := by
  have hL0 : (fun a : Fin w => dotF2 (L a) vZero) = vZero :=
    funext fun a => dotF2_zero_right (L a)
  rw [QuadExpr.evalOn, QuadExpr.evalFormal, hL0, e.D_zero]
  simp [hQ0]

theorem QuadExpr.evalOn_deg {n w j : ℕ} (e : QuadExpr w j)
    (L : Fin w → Cube n) (Q : Fin j → BoolOp n) (hQ : ∀ i, HasDegLe 2 (Q i)) :
    HasDegLe 2 (e.evalOn L Q) := by
  have h1 : HasDegLe 2 (combBoolOp Q e.qC) := hasDegLe_combBoolOp hQ e.qC
  have hL_lin : IsLinearMap (fun x : Cube n => fun a : Fin w => dotF2 (L a) x) :=
    fun x y => funext fun a => dotF2_add_right (L a) x y
  have h2 : HasDegLe 2 (fun x => e.D (fun a => dotF2 (L a) x)) :=
    degree_linear_comp e.D_deg _ hL_lin
  exact degree_add h1 h2

/-- A formal weight-3 (cubic) expression in `(w linears, j quadratics, t cubics)`, normalized at 0. -/
structure CubicExpr (w j t : ℕ) where
  cC : Fin t → Bool
  qM : Fin j → BoolOp w
  qM_deg : ∀ i, HasDegLe 1 (qM i)
  E : BoolOp w
  E_zero : E vZero = false
  E_deg : HasDegLe 3 E

def CubicExpr.evalFormal {w j t : ℕ} (e : CubicExpr w j t)
    (lv : Cube w) (qv : Cube j) (cv : Cube t) : Bool :=
  xor (xor (finsetXor Finset.univ (fun h => e.cC h && cv h))
           (finsetXor Finset.univ (fun i => e.qM i lv && qv i)))
      (e.E lv)

def CubicExpr.evalOn {n w j t : ℕ} (e : CubicExpr w j t)
    (L : Fin w → Cube n) (Q : Fin j → BoolOp n) (C : Fin t → BoolOp n) : BoolOp n :=
  fun x => e.evalFormal (fun a => dotF2 (L a) x) (fun i => Q i x) (fun h => C h x)

theorem CubicExpr.evalOn_vZero {n w j t : ℕ} (e : CubicExpr w j t)
    (L : Fin w → Cube n) (Q : Fin j → BoolOp n) (C : Fin t → BoolOp n)
    (hQ0 : ∀ i, Q i vZero = false) (hC0 : ∀ h, C h vZero = false) :
    e.evalOn L Q C vZero = false := by
  have hL0 : (fun a : Fin w => dotF2 (L a) vZero) = vZero :=
    funext fun a => dotF2_zero_right (L a)
  rw [CubicExpr.evalOn, CubicExpr.evalFormal, hL0, e.E_zero]
  simp [hQ0, hC0]

theorem CubicExpr.evalOn_deg {n w j t : ℕ} (e : CubicExpr w j t)
    (L : Fin w → Cube n) (Q : Fin j → BoolOp n) (C : Fin t → BoolOp n)
    (hQ : ∀ i, HasDegLe 2 (Q i)) (hC : ∀ h, HasDegLe 3 (C h)) :
    HasDegLe 3 (e.evalOn L Q C) := by
  have hL_lin : IsLinearMap (fun x : Cube n => fun a : Fin w => dotF2 (L a) x) :=
    fun x y => funext fun a => dotF2_add_right (L a) x y
  have h1 : HasDegLe 3 (combBoolOp C e.cC) := hasDegLe_combBoolOp hC e.cC
  have h2 : HasDegLe 3 (fun x => finsetXor Finset.univ
      (fun i => e.qM i (fun a => dotF2 (L a) x) && Q i x)) := by
    apply degree_finsetXor
    intro i _
    have hm1 : HasDegLe 1 (fun x => e.qM i (fun a => dotF2 (L a) x)) :=
      degree_linear_comp (e.qM_deg i) _ hL_lin
    exact degree_mul hm1 (hQ i)
  have h3 : HasDegLe 3 (fun x => e.E (fun a => dotF2 (L a) x)) :=
    degree_linear_comp e.E_deg _ hL_lin
  exact degree_add (degree_add h1 h2) h3

/-- Formal weighted-degree substitution `(w1, j1, t1) → (w2, j2, t2)`. -/
structure FormalSubst (w1 j1 t1 w2 j2 t2 : ℕ) where
  mapL : Fin w1 → Cube w2
  mapQ : Fin j1 → QuadExpr w2 j2
  mapC : Fin t1 → CubicExpr w2 j2 t2

def FormalSubst.evalL {w1 j1 t1 w2 j2 t2 : ℕ} (σ : FormalSubst w1 j1 t1 w2 j2 t2)
    (lv : Cube w2) : Cube w1 :=
  fun a => dotF2 (σ.mapL a) lv

def FormalSubst.evalQ {w1 j1 t1 w2 j2 t2 : ℕ} (σ : FormalSubst w1 j1 t1 w2 j2 t2)
    (lv : Cube w2) (qv : Cube j2) : Cube j1 :=
  fun i => (σ.mapQ i).evalFormal lv qv

def FormalSubst.evalC {w1 j1 t1 w2 j2 t2 : ℕ} (σ : FormalSubst w1 j1 t1 w2 j2 t2)
    (lv : Cube w2) (qv : Cube j2) (cv : Cube t2) : Cube t1 :=
  fun h => (σ.mapC h).evalFormal lv qv cv

theorem FormalSubst.evalL_linear {w1 j1 t1 w2 j2 t2 : ℕ}
    (σ : FormalSubst w1 j1 t1 w2 j2 t2) : IsLinearMap σ.evalL :=
  fun u v => funext fun a => dotF2_add_right (σ.mapL a) u v

/-- Pull back a `QuadExpr` along a `FormalSubst`. -/
def QuadExpr.subst {w1 j1 t1 w2 j2 t2 : ℕ}
    (σ : FormalSubst w1 j1 t1 w2 j2 t2) (e : QuadExpr w1 j1) : QuadExpr w2 j2 where
  qC := fun i2 => finsetXor Finset.univ (fun i1 => e.qC i1 && (σ.mapQ i1).qC i2)
  D := fun lv => xor (finsetXor Finset.univ (fun i1 => e.qC i1 && (σ.mapQ i1).D lv))
                     (e.D (σ.evalL lv))
  D_zero := by
    have h0 : σ.evalL vZero = vZero := isLinearMap_zero σ.evalL_linear
    simp [h0, e.D_zero, fun i1 => (σ.mapQ i1).D_zero]
  D_deg := by
    apply degree_add
    · apply degree_finsetXor
      intro i1 _
      cases h : e.qC i1
      · simpa [h] using (degree_const (m := w2) (d := 2) false)
      · simpa [h] using (σ.mapQ i1).D_deg
    · exact degree_linear_comp e.D_deg σ.evalL σ.evalL_linear

theorem QuadExpr.subst_evalFormal {w1 j1 t1 w2 j2 t2 : ℕ}
    (σ : FormalSubst w1 j1 t1 w2 j2 t2) (e : QuadExpr w1 j1)
    (lv : Cube w2) (qv : Cube j2) :
    (e.subst σ).evalFormal lv qv = e.evalFormal (σ.evalL lv) (σ.evalQ lv qv) := by
  simp only [QuadExpr.evalFormal, QuadExpr.subst, FormalSubst.evalQ]
  have h1 : finsetXor Finset.univ (fun i1 => e.qC i1 &&
      xor (finsetXor Finset.univ (fun i2 => (σ.mapQ i1).qC i2 && qv i2)) ((σ.mapQ i1).D lv)) =
      xor (finsetXor Finset.univ (fun i1 => e.qC i1 &&
            finsetXor Finset.univ (fun i2 => (σ.mapQ i1).qC i2 && qv i2)))
          (finsetXor Finset.univ (fun i1 => e.qC i1 && (σ.mapQ i1).D lv)) := by
    rw [← finsetXor_xor]
    exact finsetXor_congr rfl fun i1 _ => Bool.and_xor_distrib_left ..
  rw [h1]
  have h2 : finsetXor Finset.univ (fun i2 =>
      finsetXor Finset.univ (fun i1 => e.qC i1 && (σ.mapQ i1).qC i2) && qv i2) =
      finsetXor Finset.univ (fun i1 => e.qC i1 &&
        finsetXor Finset.univ (fun i2 => (σ.mapQ i1).qC i2 && qv i2)) := by
    have ha : ∀ i2 : Fin j2,
        (finsetXor Finset.univ (fun i1 => e.qC i1 && (σ.mapQ i1).qC i2) && qv i2) =
        finsetXor Finset.univ (fun i1 => e.qC i1 && (σ.mapQ i1).qC i2 && qv i2) :=
      fun i2 => (finsetXor_and_const_right Finset.univ (fun i1 => e.qC i1 && (σ.mapQ i1).qC i2) (qv i2)).symm
    have hb : ∀ i1 : Fin j1,
        (e.qC i1 && finsetXor Finset.univ (fun i2 => (σ.mapQ i1).qC i2 && qv i2)) =
        finsetXor Finset.univ (fun i2 => e.qC i1 && (σ.mapQ i1).qC i2 && qv i2) := by
      intro i1
      rw [← finsetXor_and_const_left]
      exact finsetXor_congr rfl fun i2 _ => by rw [Bool.and_assoc]
    rw [finsetXor_congr rfl fun i2 _ => ha i2, finsetXor_congr rfl fun i1 _ => hb i1]
    exact finsetXor_comm Finset.univ Finset.univ _
  rw [h2, Bool.xor_assoc]

/-- Pull back a `CubicExpr` along a `FormalSubst`. -/
def CubicExpr.subst {w1 j1 t1 w2 j2 t2 : ℕ}
    (σ : FormalSubst w1 j1 t1 w2 j2 t2) (e : CubicExpr w1 j1 t1) : CubicExpr w2 j2 t2 where
  cC := fun h2 => finsetXor Finset.univ (fun h1 => e.cC h1 && (σ.mapC h1).cC h2)
  qM := fun i2 lv =>
    xor (finsetXor Finset.univ (fun h1 => e.cC h1 && (σ.mapC h1).qM i2 lv))
        (finsetXor Finset.univ (fun i1 => e.qM i1 (σ.evalL lv) && (σ.mapQ i1).qC i2))
  qM_deg := by
    intro i2
    apply degree_add
    · apply degree_finsetXor
      intro h1 _
      cases h : e.cC h1
      · simpa [h] using (degree_const (m := w2) (d := 1) false)
      · simpa [h] using (σ.mapC h1).qM_deg i2
    · apply degree_finsetXor
      intro i1 _
      cases h : (σ.mapQ i1).qC i2
      · simpa [h] using (degree_const (m := w2) (d := 1) false)
      · simpa [h] using degree_linear_comp (e.qM_deg i1) σ.evalL σ.evalL_linear
  E := fun lv =>
    xor (xor (finsetXor Finset.univ (fun h1 => e.cC h1 && (σ.mapC h1).E lv))
             (finsetXor Finset.univ (fun i1 => e.qM i1 (σ.evalL lv) && (σ.mapQ i1).D lv)))
        (e.E (σ.evalL lv))
  E_zero := by
    have h0 : σ.evalL vZero = vZero := isLinearMap_zero σ.evalL_linear
    simp [h0, e.E_zero, fun h1 => (σ.mapC h1).E_zero, fun i1 => (σ.mapQ i1).D_zero]
  E_deg := by
    apply degree_add
    · apply degree_add
      · apply degree_finsetXor
        intro h1 _
        cases h : e.cC h1
        · simpa [h] using (degree_const (m := w2) (d := 3) false)
        · simpa [h] using (σ.mapC h1).E_deg
      · apply degree_finsetXor
        intro i1 _
        have h1 : HasDegLe 1 (fun lv => e.qM i1 (σ.evalL lv)) :=
          degree_linear_comp (e.qM_deg i1) σ.evalL σ.evalL_linear
        exact degree_mul h1 (σ.mapQ i1).D_deg
    · exact degree_linear_comp e.E_deg σ.evalL σ.evalL_linear

theorem CubicExpr.subst_evalFormal {w1 j1 t1 w2 j2 t2 : ℕ}
    (σ : FormalSubst w1 j1 t1 w2 j2 t2) (e : CubicExpr w1 j1 t1)
    (lv : Cube w2) (qv : Cube j2) (cv : Cube t2) :
    (e.subst σ).evalFormal lv qv cv =
      e.evalFormal (σ.evalL lv) (σ.evalQ lv qv) (σ.evalC lv qv cv) := by
  simp only [CubicExpr.evalFormal, QuadExpr.evalFormal, CubicExpr.subst, FormalSubst.evalQ, FormalSubst.evalC]
  -- Expand C part on RHS.
  have hC_exp : finsetXor Finset.univ (fun h1 => e.cC h1 &&
      xor (xor (finsetXor Finset.univ (fun h2 => (σ.mapC h1).cC h2 && cv h2))
               (finsetXor Finset.univ (fun i2 => (σ.mapC h1).qM i2 lv && qv i2)))
          ((σ.mapC h1).E lv)) =
      xor (xor (finsetXor Finset.univ (fun h1 => e.cC h1 &&
                  finsetXor Finset.univ (fun h2 => (σ.mapC h1).cC h2 && cv h2)))
               (finsetXor Finset.univ (fun h1 => e.cC h1 &&
                  finsetXor Finset.univ (fun i2 => (σ.mapC h1).qM i2 lv && qv i2))))
          (finsetXor Finset.univ (fun h1 => e.cC h1 && (σ.mapC h1).E lv)) := by
    rw [← finsetXor_xor, ← finsetXor_xor]
    exact finsetXor_congr rfl fun h1 _ => by
      rw [Bool.and_xor_distrib_left, Bool.and_xor_distrib_left]
  -- Expand Q part on RHS.
  have hQ_exp : finsetXor Finset.univ (fun i1 => e.qM i1 (σ.evalL lv) &&
      xor (finsetXor Finset.univ (fun i2 => (σ.mapQ i1).qC i2 && qv i2))
          ((σ.mapQ i1).D lv)) =
      xor (finsetXor Finset.univ (fun i1 => e.qM i1 (σ.evalL lv) &&
            finsetXor Finset.univ (fun i2 => (σ.mapQ i1).qC i2 && qv i2)))
          (finsetXor Finset.univ (fun i1 => e.qM i1 (σ.evalL lv) && (σ.mapQ i1).D lv)) := by
    rw [← finsetXor_xor]
    exact finsetXor_congr rfl fun i1 _ => Bool.and_xor_distrib_left ..
  -- Expand Q part on LHS.
  have hQL_exp : finsetXor Finset.univ (fun i2 =>
      xor (finsetXor Finset.univ (fun h1 => e.cC h1 && (σ.mapC h1).qM i2 lv))
          (finsetXor Finset.univ (fun i1 => e.qM i1 (σ.evalL lv) && (σ.mapQ i1).qC i2)) && qv i2) =
      xor (finsetXor Finset.univ (fun i2 =>
            finsetXor Finset.univ (fun h1 => e.cC h1 && (σ.mapC h1).qM i2 lv) && qv i2))
          (finsetXor Finset.univ (fun i2 =>
            finsetXor Finset.univ (fun i1 => e.qM i1 (σ.evalL lv) && (σ.mapQ i1).qC i2) && qv i2)) := by
    rw [← finsetXor_xor]
    exact finsetXor_congr rfl fun i2 _ => Bool.and_xor_distrib_right ..
  -- Commute the three double XOR sums.
  have hswap1 : finsetXor Finset.univ (fun h2 =>
      finsetXor Finset.univ (fun h1 => e.cC h1 && (σ.mapC h1).cC h2) && cv h2) =
      finsetXor Finset.univ (fun h1 => e.cC h1 &&
        finsetXor Finset.univ (fun h2 => (σ.mapC h1).cC h2 && cv h2)) := by
    have ha : ∀ h2, (finsetXor Finset.univ (fun h1 => e.cC h1 && (σ.mapC h1).cC h2) && cv h2) =
        finsetXor Finset.univ (fun h1 => e.cC h1 && (σ.mapC h1).cC h2 && cv h2) :=
      fun h2 => (finsetXor_and_const_right Finset.univ (fun h1 => e.cC h1 && (σ.mapC h1).cC h2) (cv h2)).symm
    have hb : ∀ h1, (e.cC h1 && finsetXor Finset.univ (fun h2 => (σ.mapC h1).cC h2 && cv h2)) =
        finsetXor Finset.univ (fun h2 => e.cC h1 && (σ.mapC h1).cC h2 && cv h2) := fun h1 => by
      rw [← finsetXor_and_const_left]
      exact finsetXor_congr rfl fun h2 _ => by rw [Bool.and_assoc]
    rw [finsetXor_congr rfl fun h2 _ => ha h2, finsetXor_congr rfl fun h1 _ => hb h1]
    exact finsetXor_comm Finset.univ Finset.univ _
  have hswap2 : finsetXor Finset.univ (fun i2 =>
      finsetXor Finset.univ (fun h1 => e.cC h1 && (σ.mapC h1).qM i2 lv) && qv i2) =
      finsetXor Finset.univ (fun h1 => e.cC h1 &&
        finsetXor Finset.univ (fun i2 => (σ.mapC h1).qM i2 lv && qv i2)) := by
    have ha : ∀ i2, (finsetXor Finset.univ (fun h1 => e.cC h1 && (σ.mapC h1).qM i2 lv) && qv i2) =
        finsetXor Finset.univ (fun h1 => e.cC h1 && (σ.mapC h1).qM i2 lv && qv i2) :=
      fun i2 => (finsetXor_and_const_right Finset.univ (fun h1 => e.cC h1 && (σ.mapC h1).qM i2 lv) (qv i2)).symm
    have hb : ∀ h1, (e.cC h1 && finsetXor Finset.univ (fun i2 => (σ.mapC h1).qM i2 lv && qv i2)) =
        finsetXor Finset.univ (fun i2 => e.cC h1 && (σ.mapC h1).qM i2 lv && qv i2) := fun h1 => by
      rw [← finsetXor_and_const_left]
      exact finsetXor_congr rfl fun i2 _ => by rw [Bool.and_assoc]
    rw [finsetXor_congr rfl fun i2 _ => ha i2, finsetXor_congr rfl fun h1 _ => hb h1]
    exact finsetXor_comm Finset.univ Finset.univ _
  have hswap3 : finsetXor Finset.univ (fun i2 =>
      finsetXor Finset.univ (fun i1 => e.qM i1 (σ.evalL lv) && (σ.mapQ i1).qC i2) && qv i2) =
      finsetXor Finset.univ (fun i1 => e.qM i1 (σ.evalL lv) &&
        finsetXor Finset.univ (fun i2 => (σ.mapQ i1).qC i2 && qv i2)) := by
    have ha : ∀ i2, (finsetXor Finset.univ (fun i1 => e.qM i1 (σ.evalL lv) && (σ.mapQ i1).qC i2) && qv i2) =
        finsetXor Finset.univ (fun i1 => e.qM i1 (σ.evalL lv) && (σ.mapQ i1).qC i2 && qv i2) :=
      fun i2 => (finsetXor_and_const_right Finset.univ (fun i1 => e.qM i1 (σ.evalL lv) && (σ.mapQ i1).qC i2) (qv i2)).symm
    have hb : ∀ i1, (e.qM i1 (σ.evalL lv) && finsetXor Finset.univ (fun i2 => (σ.mapQ i1).qC i2 && qv i2)) =
        finsetXor Finset.univ (fun i2 => e.qM i1 (σ.evalL lv) && (σ.mapQ i1).qC i2 && qv i2) := fun i1 => by
      rw [← finsetXor_and_const_left]
      exact finsetXor_congr rfl fun i2 _ => by rw [Bool.and_assoc]
    rw [finsetXor_congr rfl fun i2 _ => ha i2, finsetXor_congr rfl fun i1 _ => hb i1]
    exact finsetXor_comm Finset.univ Finset.univ _
  rw [hC_exp, hQ_exp, hQL_exp, hswap1, hswap2, hswap3]
  generalize finsetXor Finset.univ (fun h1 => e.cC h1 &&
      finsetXor Finset.univ (fun h2 => (σ.mapC h1).cC h2 && cv h2)) = x1
  generalize finsetXor Finset.univ (fun h1 => e.cC h1 &&
      finsetXor Finset.univ (fun i2 => (σ.mapC h1).qM i2 lv && qv i2)) = x2
  generalize finsetXor Finset.univ (fun h1 => e.cC h1 && (σ.mapC h1).E lv) = x3
  generalize finsetXor Finset.univ (fun i1 => e.qM i1 (σ.evalL lv) &&
      finsetXor Finset.univ (fun i2 => (σ.mapQ i1).qC i2 && qv i2)) = x4
  generalize finsetXor Finset.univ (fun i1 => e.qM i1 (σ.evalL lv) && (σ.mapQ i1).D lv) = x5
  generalize e.E (σ.evalL lv) = x6
  revert x1 x2 x3 x4 x5 x6
  decide

def FormalSubst.id (w j t : ℕ) : FormalSubst w j t w j t where
  mapL := stdBasis
  mapQ := fun i => {
    qC := stdBasis i
    D := fun _ => false
    D_zero := rfl
    D_deg := degree_const false
  }
  mapC := fun h => {
    cC := stdBasis h
    qM := fun _ _ => false
    qM_deg := fun _ => degree_const false
    E := fun _ => false
    E_zero := rfl
    E_deg := degree_const false
  }

def FormalSubst.comp {w1 j1 t1 w2 j2 t2 w3 j3 t3 : ℕ}
    (σ1 : FormalSubst w1 j1 t1 w2 j2 t2) (σ2 : FormalSubst w2 j2 t2 w3 j3 t3) :
    FormalSubst w1 j1 t1 w3 j3 t3 where
  mapL := fun a => fun c => finsetXor Finset.univ (fun b => σ1.mapL a b && σ2.mapL b c)
  mapQ := fun i => (σ1.mapQ i).subst σ2
  mapC := fun h => (σ1.mapC h).subst σ2

/-- Semantic agreement of a `FormalSubst` between two concrete tuples `(L1, Q1, C1)` and `(L2, Q2, C2)`. -/
def FormalSubst.Sound {n w1 j1 t1 w2 j2 t2 : ℕ}
    (σ : FormalSubst w1 j1 t1 w2 j2 t2)
    (L1 : Fin w1 → Cube n) (Q1 : Fin j1 → BoolOp n) (C1 : Fin t1 → BoolOp n)
    (L2 : Fin w2 → Cube n) (Q2 : Fin j2 → BoolOp n) (C2 : Fin t2 → BoolOp n) : Prop :=
  (∀ a, L1 a = linSum L2 (σ.mapL a)) ∧
  (∀ i x, Q1 i x = (σ.mapQ i).evalOn L2 Q2 x) ∧
  (∀ h x, C1 h x = (σ.mapC h).evalOn L2 Q2 C2 x)

theorem FormalSubst.sound_evalL {n w1 j1 t1 w2 j2 t2 : ℕ}
    {σ : FormalSubst w1 j1 t1 w2 j2 t2}
    {L1 : Fin w1 → Cube n} {Q1 : Fin j1 → BoolOp n} {C1 : Fin t1 → BoolOp n}
    {L2 : Fin w2 → Cube n} {Q2 : Fin j2 → BoolOp n} {C2 : Fin t2 → BoolOp n}
    (h : σ.Sound L1 Q1 C1 L2 Q2 C2) (x : Cube n) :
    σ.evalL (fun b => dotF2 (L2 b) x) = (fun a => dotF2 (L1 a) x) := by
  funext a
  rw [h.1 a, dotF2_linSum, dotF2_comm]
  rfl

theorem FormalSubst.sound_id {n w j t : ℕ}
    (L : Fin w → Cube n) (Q : Fin j → BoolOp n) (C : Fin t → BoolOp n) :
    (FormalSubst.id w j t).Sound L Q C L Q C := by
  refine ⟨fun a => ?_, fun i x => ?_, fun h x => ?_⟩
  · funext idx
    simp only [FormalSubst.id]
    rw [← dotF2_stdBasis_right (linSum L (stdBasis a)) idx, dotF2_linSum,
      dotF2_stdBasis_right, dotF2_stdBasis_right]
  · change Q i x = xor (dotF2 (stdBasis i) (fun l => Q l x)) false
    rw [dotF2_stdBasis_left, Bool.xor_false]
  · change C h x = xor (xor (dotF2 (stdBasis h) (fun r => C r x)) (finsetXor Finset.univ (fun _ => false))) false
    rw [dotF2_stdBasis_left, finsetXor_false, Bool.xor_false, Bool.xor_false]

theorem FormalSubst.sound_comp {n w1 j1 t1 w2 j2 t2 w3 j3 t3 : ℕ}
    {σ1 : FormalSubst w1 j1 t1 w2 j2 t2} {σ2 : FormalSubst w2 j2 t2 w3 j3 t3}
    {L1 : Fin w1 → Cube n} {Q1 : Fin j1 → BoolOp n} {C1 : Fin t1 → BoolOp n}
    {L2 : Fin w2 → Cube n} {Q2 : Fin j2 → BoolOp n} {C2 : Fin t2 → BoolOp n}
    {L3 : Fin w3 → Cube n} {Q3 : Fin j3 → BoolOp n} {C3 : Fin t3 → BoolOp n}
    (h1 : σ1.Sound L1 Q1 C1 L2 Q2 C2) (h2 : σ2.Sound L2 Q2 C2 L3 Q3 C3) :
    (σ1.comp σ2).Sound L1 Q1 C1 L3 Q3 C3 := by
  refine ⟨fun a => ?_, fun i x => ?_, fun h x => ?_⟩
  · rw [h1.1 a]
    have heq : L2 = (fun b => linSum L3 (σ2.mapL b)) := funext h2.1
    calc
      linSum L2 (σ1.mapL a) = linSum (fun b => linSum L3 (σ2.mapL b)) (σ1.mapL a) := by rw [← heq]
      _ = _ := linSum_linSum L3 σ2.mapL (σ1.mapL a)
  · simp only [FormalSubst.comp, QuadExpr.evalOn]
    rw [QuadExpr.subst_evalFormal, FormalSubst.sound_evalL h2 x]
    have hQeq : σ2.evalQ (fun c => dotF2 (L3 c) x) (fun i2 => Q3 i2 x) = (fun i2 => Q2 i2 x) :=
      funext fun i2 => (h2.2.1 i2 x).symm
    rw [hQeq]
    exact h1.2.1 i x
  · simp only [FormalSubst.comp, CubicExpr.evalOn]
    rw [CubicExpr.subst_evalFormal, FormalSubst.sound_evalL h2 x]
    have hQeq : σ2.evalQ (fun c => dotF2 (L3 c) x) (fun i2 => Q3 i2 x) = (fun i2 => Q2 i2 x) :=
      funext fun i2 => (h2.2.1 i2 x).symm
    have hCeq : σ2.evalC (fun c => dotF2 (L3 c) x) (fun i2 => Q3 i2 x) (fun h2' => C3 h2' x) =
        (fun h2' => C2 h2' x) := funext fun h2' => (h2.2.2 h2' x).symm
    rw [hQeq, hCeq]
    exact h1.2.2 h x

/-! ## 4. Split Closed Tuples, Primitive-Recursive Descent Bound, and Regularization -/

/-- A closed tuple `(L; Q1, Q2; C1, C2)` where `(Q1, C1)` are protected reference slots and
`(Q2, C2)` are eliminable private slots. -/
structure SplitTuple (n w j1 j2 t1 t2 : ℕ)
    (Q1 : Fin j1 → BoolOp n) (C1 : Fin t1 → BoolOp n) where
  L : Fin w → Cube n
  Q2 : Fin j2 → BoolOp n
  C2 : Fin t2 → BoolOp n
  L_ind : Independent (List.ofFn L)
  Q2_norm : ∀ i, Q2 i vZero = false ∧ HasDegLe 2 (Q2 i)
  C2_norm : ∀ h, C2 h vZero = false ∧ HasDegLe 3 (C2 h)
  Q1_closed : ∀ i, ∃ c : Fin w → Bool, ∀ x,
    normCompDeriv (Q1 i) x = finsetXor Finset.univ (fun a => c a && dotF2 (L a) x)
  Q2_closed : ∀ i, ∃ c : Fin w → Bool, ∀ x,
    normCompDeriv (Q2 i) x = finsetXor Finset.univ (fun a => c a && dotF2 (L a) x)
  C1_closed : ∀ h, ∃ e : QuadExpr w (j1 + j2), ∀ x,
    normCompDeriv (C1 h) x = e.evalOn L (Fin.append Q1 Q2) x
  C2_closed : ∀ h, ∃ e : QuadExpr w (j1 + j2), ∀ x,
    normCompDeriv (C2 h) x = e.evalOn L (Fin.append Q1 Q2) x

/-- Inner recursion for `maxSize` at cubic count `t + 1` given the bound `prev` at cubic count `t`. -/
def maxSizeStep (prev : ℕ → ℕ → ℕ) (thresh : ℕ → ℕ) (t : ℕ) : ℕ → ℕ → ℕ
  | 0, w =>
    let R := thresh (w + (t + 1))
    max (w + (t + 1)) (prev R (w + 2 * R))
  | j + 1, w =>
    let R := thresh (w + (j + 1) + (t + 1))
    max (w + (j + 1) + (t + 1))
      (max (maxSizeStep prev thresh t j (w + R)) (prev (j + 1 + R) (w + 2 * R)))

/-- Primitive-recursive bound on the maximum total size `w + j + t` reachable during
lexicographic `(t, j)` elimination with threshold function `thresh`. -/
def maxSize (thresh : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, 0, w => w
  | 0, j + 1, w =>
    let R := thresh (w + (j + 1))
    max (w + (j + 1)) (maxSize thresh 0 j (w + R))
  | t + 1, j, w => maxSizeStep (maxSize thresh t) thresh t j w

theorem maxSize_ge_sum (thresh : ℕ → ℕ) (t j w : ℕ) :
    w + j + t ≤ maxSize thresh t j w := by
  cases t with
  | zero =>
    cases j with
    | zero => simp [maxSize]
    | succ j =>
      simp only [maxSize, Nat.add_zero]
      exact le_max_left (α := ℕ) _ _
  | succ t =>
    cases j with
    | zero =>
      simp only [maxSize, maxSizeStep, Nat.add_zero]
      exact le_max_left (α := ℕ) _ _
    | succ j =>
      simp only [maxSize, maxSizeStep]
      exact le_max_left (α := ℕ) _ _

/-- Joint monotonicity of `maxSize` in `(j, w)` (proved cleanly by induction on `t` then `j`). -/
theorem maxSize_mono_jw {thresh : ℕ → ℕ} (hth : ∀ {a b}, a ≤ b → thresh a ≤ thresh b) :
    ∀ (t : ℕ) {j1 j2 w1 w2 : ℕ}, j1 ≤ j2 → w1 ≤ w2 →
      maxSize thresh t j1 w1 ≤ maxSize thresh t j2 w2 := by
  intro t
  induction t with
  | zero =>
    have h0w : ∀ (j : ℕ) {w1 w2 : ℕ}, w1 ≤ w2 →
        maxSize thresh 0 j w1 ≤ maxSize thresh 0 j w2 := by
      intro j
      induction j with
      | zero => intro w1 w2 hw; simpa [maxSize] using hw
      | succ j ih =>
        intro w1 w2 hw
        simp only [maxSize]
        exact max_le_max (by omega) (ih (Nat.add_le_add hw (hth (by omega))))
    intro j1 j2 w1 w2 hj hw
    induction hj generalizing w1 w2 with
    | refl => exact h0w j1 hw
    | @step m _ ih =>
      have h1 : maxSize thresh 0 j1 w1 ≤ maxSize thresh 0 m w2 := ih hw
      have h2 : maxSize thresh 0 m w2 ≤ maxSize thresh 0 m (w2 + thresh (w2 + (m + 1))) :=
        h0w m (Nat.le_add_right w2 _)
      simp only [maxSize]
      exact h1.trans (h2.trans (le_max_right (α := ℕ) _ _))
  | succ t iht =>
    have hstep_w : ∀ (j : ℕ) {w1 w2 : ℕ}, w1 ≤ w2 →
        maxSizeStep (maxSize thresh t) thresh t j w1 ≤
        maxSizeStep (maxSize thresh t) thresh t j w2 := by
      intro j
      induction j with
      | zero =>
        intro w1 w2 hw
        simp only [maxSizeStep]
        have hR : thresh (w1 + (t + 1)) ≤ thresh (w2 + (t + 1)) := hth (by omega)
        exact max_le_max (by omega) (iht hR (by omega))
      | succ j ihj =>
        intro w1 w2 hw
        simp only [maxSizeStep]
        have hR : thresh (w1 + (j + 1) + (t + 1)) ≤ thresh (w2 + (j + 1) + (t + 1)) := hth (by omega)
        exact max_le_max (by omega) (max_le_max (ihj (by omega)) (iht (by omega) (by omega)))
    intro j1 j2 w1 w2 hj hw
    induction hj generalizing w1 w2 with
    | refl => simpa only [maxSize] using hstep_w j1 hw
    | @step m _ ih =>
      have h1 : maxSize thresh (t + 1) j1 w1 ≤ maxSize thresh (t + 1) m w2 := ih hw
      have h2 : maxSize thresh (t + 1) m w2 ≤
          maxSizeStep (maxSize thresh t) thresh t m (w2 + thresh (w2 + (m + 1) + (t + 1))) := by
        simpa only [maxSize] using hstep_w m (Nat.le_add_right w2 _)
      simp only [maxSize, maxSizeStep] at h1 h2 ⊢
      exact h1.trans (h2.trans ((le_max_left (α := ℕ) _ _).trans (le_max_right (α := ℕ) _ _)))

theorem maxSize_mono_t {thresh : ℕ → ℕ} (hth : ∀ {a b}, a ≤ b → thresh a ≤ thresh b) :
    ∀ {t1 t2 j w : ℕ}, t1 ≤ t2 → maxSize thresh t1 j w ≤ maxSize thresh t2 j w := by
  intro t1 t2 j w ht
  induction ht with
  | refl => exact le_rfl
  | @step t _ ih =>
    apply ih.trans
    cases j with
    | zero =>
      simp only [maxSize, maxSizeStep]
      exact (maxSize_mono_jw hth t (Nat.zero_le _) (Nat.le_add_right w _)).trans
        (le_max_right (α := ℕ) _ _)
    | succ j =>
      simp only [maxSize, maxSizeStep]
      exact (maxSize_mono_jw hth t (Nat.le_add_right (j + 1) _) (Nat.le_add_right w _)).trans
        ((le_max_right (α := ℕ) _ _).trans (le_max_right (α := ℕ) _ _))

theorem maxSize_quad_step {thresh : ℕ → ℕ} (hth : ∀ {a b}, a ≤ b → thresh a ≤ thresh b)
    (t j w w' : ℕ) (hw' : w' ≤ w + thresh (w + (j + 1) + t)) :
    maxSize thresh t j w' ≤ maxSize thresh t (j + 1) w := by
  cases t with
  | zero =>
    have hw'' : w' ≤ w + thresh (w + (j + 1)) := by simpa using hw'
    simp only [maxSize]
    exact (maxSize_mono_jw hth 0 le_rfl hw'').trans (le_max_right (α := ℕ) _ _)
  | succ t =>
    have h1 := maxSize_mono_jw hth (t + 1) (j1 := j) (j2 := j) le_rfl hw'
    simp only [maxSize, maxSizeStep] at h1 ⊢
    exact h1.trans ((le_max_left (α := ℕ) _ _).trans (le_max_right (α := ℕ) _ _))

theorem maxSize_cubic_step {thresh : ℕ → ℕ} (hth : ∀ {a b}, a ≤ b → thresh a ≤ thresh b)
    (t j w j' w' : ℕ)
    (hj' : j' ≤ j + thresh (w + j + (t + 1)))
    (hw' : w' ≤ w + 2 * thresh (w + j + (t + 1))) :
    maxSize thresh t j' w' ≤ maxSize thresh (t + 1) j w := by
  cases j with
  | zero =>
    have hj'' : j' ≤ thresh (w + (t + 1)) := by simpa using hj'
    have hw'' : w' ≤ w + 2 * thresh (w + (t + 1)) := by simpa using hw'
    simp only [maxSize, maxSizeStep]
    exact (maxSize_mono_jw hth t hj'' hw'').trans (le_max_right (α := ℕ) _ _)
  | succ j =>
    simp only [maxSize, maxSizeStep]
    exact (maxSize_mono_jw hth t hj' hw').trans
      ((le_max_right (α := ℕ) _ _).trans (le_max_right (α := ℕ) _ _))

/-! ## 5. Single-Step Eliminations and Protected Regularization -/

/-- Variable `QuadExpr` picking out quadratic slot `i`. -/
def quadVar {w j : ℕ} (i : Fin j) : QuadExpr w j where
  qC := stdBasis i
  D := fun _ => false
  D_zero := rfl
  D_deg := degree_const false

/-- Variable `CubicExpr` picking out cubic slot `h`. -/
def cubicVar {w j t : ℕ} (h : Fin t) : CubicExpr w j t where
  cC := stdBasis h
  qM := fun _ _ => false
  qM_deg := fun _ => degree_const false
  E := fun _ => false
  E_zero := rfl
  E_deg := degree_const false

theorem quadVar_evalFormal {w j : ℕ} (i : Fin j) (lv : Cube w) (qv : Cube j) :
    (quadVar i).evalFormal lv qv = qv i := by
  change xor (dotF2 (stdBasis i) qv) false = qv i
  rw [dotF2_stdBasis_left, Bool.xor_false]

theorem cubicVar_evalFormal {w j t : ℕ} (h : Fin t) (lv : Cube w) (qv : Cube j) (cv : Cube t) :
    (cubicVar h).evalFormal lv qv cv = cv h := by
  change xor (xor (dotF2 (stdBasis h) cv) (finsetXor Finset.univ (fun _ => false))) false = cv h
  rw [dotF2_stdBasis_left, finsetXor_false, Bool.xor_false, Bool.xor_false]

/-- Lift a linear closure equation along a linear representation `L a = linSum L' (toL a)`. -/
private theorem lift_lin_closed {n w w' : ℕ} {f : BoolOp n}
    {L : Fin w → Cube n} {L' : Fin w' → Cube n} {toL : Fin w → Cube w'}
    (hL : ∀ a, L a = linSum L' (toL a))
    (hcl : ∃ c : Fin w → Bool, ∀ x, f x = finsetXor Finset.univ (fun a => c a && dotF2 (L a) x)) :
    ∃ c' : Fin w' → Bool, ∀ x, f x = finsetXor Finset.univ (fun b => c' b && dotF2 (L' b) x) := by
  rcases hcl with ⟨c, hc⟩
  refine ⟨fun b => finsetXor Finset.univ (fun a => c a && toL a b), fun x => ?_⟩
  rw [hc x]
  have h1 : ∀ a, (c a && dotF2 (L a) x) =
      finsetXor Finset.univ (fun b => c a && toL a b && dotF2 (L' b) x) := by
    intro a
    rw [hL a, dotF2_linSum_eq_finsetXor, ← finsetXor_and_const_left]
    exact finsetXor_congr rfl fun b _ => by rw [Bool.and_assoc]
  have h2 : ∀ b, (finsetXor Finset.univ (fun a => c a && toL a b) && dotF2 (L' b) x) =
      finsetXor Finset.univ (fun a => c a && toL a b && dotF2 (L' b) x) :=
    fun b => (finsetXor_and_const_right Finset.univ (fun a => c a && toL a b) (dotF2 (L' b) x)).symm
  rw [finsetXor_congr rfl fun a _ => h1 a, finsetXor_congr rfl fun b _ => h2 b]
  exact finsetXor_comm Finset.univ Finset.univ _

/-- Eliminate one private quadratic `Q2 k` when a linear combination involving it has polar rank `≤ r`. -/
private theorem elim_quad_split {n w j1 j2 t1 t2 r : ℕ}
    {Q1 : Fin j1 → BoolOp n} {C1 : Fin t1 → BoolOp n}
    (hQ1 : ∀ i, Q1 i vZero = false ∧ HasDegLe 2 (Q1 i))
    (tup : SplitTuple n w j1 (j2 + 1) t1 t2 Q1 C1)
    (lam : Fin (j1 + (j2 + 1)) → Bool) (k : Fin (j2 + 1))
    (hk : lam (Fin.natAdd j1 k) = true)
    (hr : HasPartitionRankLe r (combPolar2 (Fin.append Q1 tup.Q2) lam)) :
    ∃ (w' : ℕ) (tup' : SplitTuple n w' j1 j2 t1 t2 Q1 C1)
      (σ : FormalSubst w (j1 + (j2 + 1)) (t1 + t2) w' (j1 + j2) (t1 + t2)),
      w' ≤ w + (r + 1) ∧
      σ.Sound tup.L (Fin.append Q1 tup.Q2) (Fin.append C1 tup.C2)
              tup'.L (Fin.append Q1 tup'.Q2) (Fin.append C1 tup'.C2) := by
  let Qall := Fin.append Q1 tup.Q2
  have hQall : ∀ i, Qall i vZero = false ∧ HasDegLe 2 (Qall i) := fun i =>
    Fin.addCases (fun i1 => by simpa [Qall] using hQ1 i1)
      (fun i2 => by simpa [Qall] using tup.Q2_norm i2) i
  let q := combBoolOp Qall lam
  have hq0 : q vZero = false := combBoolOp_vZero (fun i => (hQall i).1) lam
  have hqdeg : HasDegLe 2 q := hasDegLe_combBoolOp (fun i => (hQall i).2) lam
  have hqpr : HasPartitionRankLe r (polar 2 q) := by rwa [polar2_combBoolOp]
  obtain ⟨M, q', hq'deg, hq'0, hq'eq⟩ := quadratic_elimination hqdeg hqpr
  have hq'zero : q' vZero = false := hq'0 hq0
  obtain ⟨w', L', Mall, hw'le, hL'ind, _, hMall⟩ := compress_rows (Fin.append tup.L M)
  let toL : Fin w → Cube w' := fun a => Mall (Fin.castAdd (r + 1) a)
  let toM : Fin (r + 1) → Cube w' := fun s => Mall (Fin.natAdd w s)
  have htoL : ∀ a, tup.L a = linSum L' (toL a) := fun a => by
    simpa [toL, Fin.append_left] using hMall (Fin.castAdd (r + 1) a)
  have htoM : ∀ s, M s = linSum L' (toM s) := fun s => by
    simpa [toM, Fin.append_right] using hMall (Fin.natAdd w s)
  let Q2' : Fin j2 → BoolOp n := fun i' => tup.Q2 (k.succAbove i')
  let toMLin : Cube w' → Cube (r + 1) := fun lv s => dotF2 (toM s) lv
  have htoMLin : IsLinearMap toMLin := fun u v => funext fun s => dotF2_add_right (toM s) u v
  let ek : QuadExpr w' (j1 + j2) := {
    qC := Fin.append (fun i1 => lam (Fin.castAdd (j2 + 1) i1))
                     (fun i' => lam (Fin.natAdd j1 (k.succAbove i')))
    D := fun lv => q' (toMLin lv)
    D_zero := by rw [isLinearMap_zero htoMLin, hq'zero]
    D_deg := degree_linear_comp hq'deg toMLin htoMLin
  }
  have hek_eval : ∀ x, tup.Q2 k x = ek.evalOn L' (Fin.append Q1 Q2') x := by
    intro x
    have hqx := hq'eq x
    have hMval : (fun s => dotF2 (M s) x) = toMLin (fun b => dotF2 (L' b) x) := by
      funext s
      rw [htoM s, dotF2_linSum, dotF2_comm]
    rw [hMval] at hqx
    have h1 : (fun i : Fin (j1 + (j2 + 1)) => lam i && Fin.append Q1 tup.Q2 i x) =
        Fin.append (fun i1 => lam (Fin.castAdd (j2 + 1) i1) && Q1 i1 x)
                   (fun i2 => lam (Fin.natAdd j1 i2) && tup.Q2 i2 x) := by
      funext i
      refine Fin.addCases (fun i1 => by simp) (fun i2 => by simp) i
    have h2 : (fun i : Fin (j1 + j2) => ek.qC i && Fin.append Q1 Q2' i x) =
        Fin.append (fun i1 => lam (Fin.castAdd (j2 + 1) i1) && Q1 i1 x)
                   (fun i' => lam (Fin.natAdd j1 (k.succAbove i')) && Q2' i' x) := by
      funext i
      refine Fin.addCases (fun i1 => by simp [ek]) (fun i' => by simp [ek]) i
    have hq_exp : q x = xor (tup.Q2 k x)
        (finsetXor Finset.univ (fun i => ek.qC i && Fin.append Q1 Q2' i x)) := by
      change finsetXor Finset.univ (fun i => lam i && Fin.append Q1 tup.Q2 i x) = _
      rw [h1, h2, finsetXor_append, finsetXor_append, finsetXor_succAbove k, hk, Bool.true_and]
      generalize finsetXor Finset.univ (fun i1 => lam (Fin.castAdd (j2 + 1) i1) && Q1 i1 x) = a
      generalize tup.Q2 k x = b
      generalize finsetXor Finset.univ (fun i' => lam (Fin.natAdd j1 (k.succAbove i')) && Q2' i' x) = c
      cases a <;> cases b <;> cases c <;> rfl
    rw [hq_exp] at hqx
    change tup.Q2 k x = xor (finsetXor Finset.univ (fun i => ek.qC i && Fin.append Q1 Q2' i x))
      (q' (toMLin (fun b => dotF2 (L' b) x)))
    have hbool : ∀ a b c : Bool, xor a b = c → a = xor b c := by decide
    exact hbool _ _ _ hqx
  let σ : FormalSubst w (j1 + (j2 + 1)) (t1 + t2) w' (j1 + j2) (t1 + t2) := {
    mapL := toL
    mapQ := Fin.addCases (fun i1 => quadVar (Fin.castAdd j2 i1))
      (Fin.succAboveCases k ek (fun i' => quadVar (Fin.natAdd j1 i')))
    mapC := fun h => cubicVar h
  }
  have hσ : σ.Sound tup.L (Fin.append Q1 tup.Q2) (Fin.append C1 tup.C2)
                    L' (Fin.append Q1 Q2') (Fin.append C1 tup.C2) := by
    refine ⟨htoL, ?_, ?_⟩
    · intro i x
      refine Fin.addCases (fun i1 => ?_) (fun i2 => ?_) i
      · simp [σ, QuadExpr.evalOn, quadVar_evalFormal]
      · refine Fin.succAboveCases k ?_ (fun i' => ?_) i2
        · simpa [σ] using hek_eval x
        · simp [σ, QuadExpr.evalOn, quadVar_evalFormal, Q2']
    · intro h x
      simp [σ, CubicExpr.evalOn, cubicVar_evalFormal]
  let tup' : SplitTuple n w' j1 j2 t1 t2 Q1 C1 := {
    L := L'
    Q2 := Q2'
    C2 := tup.C2
    L_ind := hL'ind
    Q2_norm := fun i' => tup.Q2_norm (k.succAbove i')
    C2_norm := tup.C2_norm
    Q1_closed := fun i => lift_lin_closed htoL (tup.Q1_closed i)
    Q2_closed := fun i' => lift_lin_closed htoL (tup.Q2_closed (k.succAbove i'))
    C1_closed := fun h => by
      obtain ⟨e, he⟩ := tup.C1_closed h
      refine ⟨e.subst σ, fun x => ?_⟩
      rw [he x]
      change e.evalFormal (fun a => dotF2 (tup.L a) x) (fun i => Fin.append Q1 tup.Q2 i x) = _
      rw [QuadExpr.evalOn, QuadExpr.subst_evalFormal, FormalSubst.sound_evalL hσ x]
      congr 1
      funext i
      exact hσ.2.1 i x
    C2_closed := fun h => by
      obtain ⟨e, he⟩ := tup.C2_closed h
      refine ⟨e.subst σ, fun x => ?_⟩
      rw [he x]
      change e.evalFormal (fun a => dotF2 (tup.L a) x) (fun i => Fin.append Q1 tup.Q2 i x) = _
      rw [QuadExpr.evalOn, QuadExpr.subst_evalFormal, FormalSubst.sound_evalL hσ x]
      congr 1
      funext i
      exact hσ.2.1 i x
  }
  exact ⟨w', tup', σ, hw'le, hσ⟩

/-- Eliminate one private cubic `C2 k` when a linear combination involving it has slice rank `≤ r`. -/
private theorem elim_cubic_split {n w j1 j2 t1 t2 r : ℕ}
    {Q1 : Fin j1 → BoolOp n} {C1 : Fin t1 → BoolOp n}
    (hC1 : ∀ h, C1 h vZero = false ∧ HasDegLe 3 (C1 h))
    (tup : SplitTuple n w j1 j2 t1 (t2 + 1) Q1 C1)
    (mu : Fin (t1 + (t2 + 1)) → Bool) (k : Fin (t2 + 1))
    (hk : mu (Fin.natAdd t1 k) = true)
    (hr : HasSliceRankLe r (combPolar3 (Fin.append C1 tup.C2) mu)) :
    ∃ (w' : ℕ) (tup' : SplitTuple n w' j1 (j2 + (r + 1)) t1 t2 Q1 C1)
      (σ : FormalSubst w (j1 + j2) (t1 + (t2 + 1)) w' (j1 + (j2 + (r + 1))) (t1 + t2)),
      w' ≤ w + (2 * r + 1) ∧
      σ.Sound tup.L (Fin.append Q1 tup.Q2) (Fin.append C1 tup.C2)
              tup'.L (Fin.append Q1 tup'.Q2) (Fin.append C1 tup'.C2) := by
  let Call := Fin.append C1 tup.C2
  have hCall : ∀ h, Call h vZero = false ∧ HasDegLe 3 (Call h) := fun h =>
    Fin.addCases (fun h1 => by simpa [Call] using hC1 h1)
      (fun h2 => by simpa [Call] using tup.C2_norm h2) h
  let c := combBoolOp Call mu
  have hc0 : c vZero = false := combBoolOp_vZero (fun h => (hCall h).1) mu
  have hcdeg : HasDegLe 3 c := hasDegLe_combBoolOp (fun h => (hCall h).2) mu
  have hcsr : HasSliceRankLe r (polar 3 c) := by rwa [polar3_combBoolOp]
  obtain ⟨q0, M, qs, hq0deg, hq0z, hqsdeg, hceq⟩ := cubic_slice_elimination hcdeg hcsr
  have hq0zero : q0 vZero = false := hq0z hc0
  let qNorm : Fin (r + 1) → BoolOp n :=
    Fin.cons q0 (fun s x => xor (qs s x) (qs s vZero))
  have hqNorm : ∀ u : Fin (r + 1), qNorm u vZero = false ∧ HasDegLe 2 (qNorm u) := by
    intro u
    refine Fin.cases ?_ (fun s => ?_) u
    · exact ⟨hq0zero, hq0deg⟩
    · exact ⟨by simp [qNorm], degree_add (hqsdeg s) (degree_const _)⟩
  choose uPol huPol using fun u : Fin (r + 1) =>
    exists_quad_polar_covector (hqNorm u).1 (hqNorm u).2
  obtain ⟨w', L', Mall, hw'le, hL'ind, _, hMall⟩ :=
    compress_rows (Fin.append tup.L (Fin.append M uPol))
  have hw'bound : w' ≤ w + (2 * r + 1) := by omega
  let toL : Fin w → Cube w' := fun a => Mall (Fin.castAdd (r + (r + 1)) a)
  let toM : Fin r → Cube w' := fun s => Mall (Fin.natAdd w (Fin.castAdd (r + 1) s))
  let toU : Fin (r + 1) → Cube w' := fun u => Mall (Fin.natAdd w (Fin.natAdd r u))
  have htoL : ∀ a, tup.L a = linSum L' (toL a) := fun a => by
    simpa [toL, Fin.append_left] using hMall (Fin.castAdd (r + (r + 1)) a)
  have htoM : ∀ s, M s = linSum L' (toM s) := fun s => by
    simpa [toM, Fin.append_right, Fin.append_left] using hMall (Fin.natAdd w (Fin.castAdd (r + 1) s))
  have htoU : ∀ u, uPol u = linSum L' (toU u) := fun u => by
    simpa [toU, Fin.append_right] using hMall (Fin.natAdd w (Fin.natAdd r u))
  let Q2' : Fin (j2 + (r + 1)) → BoolOp n := Fin.append tup.Q2 qNorm
  let C2' : Fin t2 → BoolOp n := fun h' => tup.C2 (k.succAbove h')
  -- Build the CubicExpr for tup.C2 k.
  let qM_k : Fin (j1 + (j2 + (r + 1))) → BoolOp w' :=
    Fin.addCases (fun _ _ => false)
      (Fin.addCases (fun _ _ => false)
        (Fin.cases (fun _ => true) (fun s lv => dotF2 (toM s) lv)))
  have hqM_k : ∀ i, HasDegLe 1 (qM_k i) := by
    intro i
    refine Fin.addCases (fun i1 => ?_) (fun i2 => ?_) i
    · simp only [qM_k, Fin.addCases_left]; exact degree_const false
    · refine Fin.addCases (fun i2a => ?_) (fun u => ?_) i2
      · simp only [qM_k, Fin.addCases_right, Fin.addCases_left]; exact degree_const false
      · refine Fin.cases ?_ (fun s => ?_) u
        · simp only [qM_k, Fin.addCases_right, Fin.cases_zero]; exact degree_const true
        · simp only [qM_k, Fin.addCases_right, Fin.cases_succ]
          exact degree_linear_bit (dotF2_add_right (toM s))
  let E_k : BoolOp w' := fun lv =>
    finsetXor Finset.univ (fun s : Fin r => qs s vZero && dotF2 (toM s) lv)
  have hE_k_zero : E_k vZero = false := by simp [E_k]
  have hE_k_deg : HasDegLe 3 E_k := by
    apply degree_finsetXor
    intro s _
    cases h : qs s vZero
    · simpa [h] using (degree_const (m := w') (d := 3) false)
    · simpa [h] using degree_mono (degree_linear_bit (dotF2_add_right (toM s))) (by decide)
  let ek : CubicExpr w' (j1 + (j2 + (r + 1))) (t1 + t2) := {
    cC := Fin.append (fun h1 => mu (Fin.castAdd (t2 + 1) h1))
                     (fun h' => mu (Fin.natAdd t1 (k.succAbove h')))
    qM := qM_k
    qM_deg := hqM_k
    E := E_k
    E_zero := hE_k_zero
    E_deg := hE_k_deg
  }
  have hek_eval : ∀ x, tup.C2 k x = ek.evalOn L' (Fin.append Q1 Q2') (Fin.append C1 C2') x := by
    intro x
    let lv : Cube w' := fun b => dotF2 (L' b) x
    have hMs : ∀ s : Fin r, dotF2 (M s) x = dotF2 (toM s) lv := fun s => by
      rw [htoM s, dotF2_linSum, dotF2_comm]
    have hc_rhs : c x = xor (finsetXor Finset.univ (fun i => qM_k i lv && Fin.append Q1 Q2' i x))
        (E_k lv) := by
      have hsplitQ : finsetXor Finset.univ (fun i => qM_k i lv && Fin.append Q1 Q2' i x) =
          xor (q0 x) (finsetXor Finset.univ (fun s : Fin r => dotF2 (toM s) lv && xor (qs s x) (qs s vZero))) := by
        have h1 : (fun i : Fin (j1 + (j2 + (r + 1))) => qM_k i lv && Fin.append Q1 Q2' i x) =
            Fin.append (fun _ => false)
              (Fin.append (fun _ => false)
                (Fin.cons (q0 x) (fun s => dotF2 (toM s) lv && xor (qs s x) (qs s vZero)))) := by
          funext i
          refine Fin.addCases (fun i1 => by simp [qM_k]) (fun i2 => ?_) i
          refine Fin.addCases (fun i2a => by simp [qM_k]) (fun u => ?_) i2
          refine Fin.cases ?_ (fun s => ?_) u
          · simp [qM_k, Q2', qNorm]
          · simp [qM_k, Q2', qNorm]
        rw [h1, finsetXor_append, finsetXor_false, Bool.false_xor,
            finsetXor_append, finsetXor_false, Bool.false_xor,
            finsetXor_succAbove 0]
        simp only [Fin.cons_zero]
        apply congrArg (xor (q0 x))
        apply finsetXor_congr rfl
        intro s _
        simp
      rw [hceq x, hsplitQ]
      have hdist : finsetXor Finset.univ (fun s : Fin r => dotF2 (M s) x && qs s x) =
          xor (finsetXor Finset.univ (fun s : Fin r => dotF2 (toM s) lv && xor (qs s x) (qs s vZero)))
              (E_k lv) := by
        unfold E_k
        rw [← finsetXor_xor]
        apply finsetXor_congr rfl
        intro s _
        rw [hMs s]
        generalize dotF2 (toM s) lv = a, qs s x = b, qs s vZero = d
        cases a <;> cases b <;> cases d <;> rfl
      rw [hdist, Bool.xor_assoc]
    have hc_lhs : c x = xor (tup.C2 k x)
        (finsetXor Finset.univ (fun h => ek.cC h && Fin.append C1 C2' h x)) := by
      change finsetXor Finset.univ (fun h => mu h && Fin.append C1 tup.C2 h x) = _
      have h1 : (fun h : Fin (t1 + (t2 + 1)) => mu h && Fin.append C1 tup.C2 h x) =
          Fin.append (fun h1 => mu (Fin.castAdd (t2 + 1) h1) && C1 h1 x)
                     (fun h2 => mu (Fin.natAdd t1 h2) && tup.C2 h2 x) := by
        funext h; refine Fin.addCases (fun h1 => by simp) (fun h2 => by simp) h
      have h2 : (fun h : Fin (t1 + t2) => ek.cC h && Fin.append C1 C2' h x) =
          Fin.append (fun h1 => mu (Fin.castAdd (t2 + 1) h1) && C1 h1 x)
                     (fun h' => mu (Fin.natAdd t1 (k.succAbove h')) && C2' h' x) := by
        funext h; refine Fin.addCases (fun h1 => by simp [ek]) (fun h' => by simp [ek]) h
      rw [h1, h2, finsetXor_append, finsetXor_append, finsetXor_succAbove k, hk, Bool.true_and]
      generalize finsetXor Finset.univ (fun h1 => mu (Fin.castAdd (t2 + 1) h1) && C1 h1 x) = a
      generalize tup.C2 k x = b
      generalize finsetXor Finset.univ (fun h' => mu (Fin.natAdd t1 (k.succAbove h')) && C2' h' x) = d
      cases a <;> cases b <;> cases d <;> rfl
    have heq := hc_lhs.symm.trans hc_rhs
    change tup.C2 k x = xor (xor (finsetXor Finset.univ (fun h => ek.cC h && Fin.append C1 C2' h x))
      (finsetXor Finset.univ (fun i => qM_k i lv && Fin.append Q1 Q2' i x))) (E_k lv)
    have hbool : ∀ a b d e : Bool, xor a b = xor d e → a = xor (xor b d) e := by decide
    exact hbool _ _ _ _ heq
  let embQ : Fin (j1 + j2) → Fin (j1 + (j2 + (r + 1))) :=
    Fin.addCases (fun i1 => Fin.castAdd (j2 + (r + 1)) i1)
                 (fun i2 => Fin.natAdd j1 (Fin.castAdd (r + 1) i2))
  let σ : FormalSubst w (j1 + j2) (t1 + (t2 + 1)) w' (j1 + (j2 + (r + 1))) (t1 + t2) := {
    mapL := toL
    mapQ := fun i => quadVar (embQ i)
    mapC := Fin.addCases (fun h1 => cubicVar (Fin.castAdd t2 h1))
      (Fin.succAboveCases k ek (fun h' => cubicVar (Fin.natAdd t1 h')))
  }
  have hσ : σ.Sound tup.L (Fin.append Q1 tup.Q2) (Fin.append C1 tup.C2)
                    L' (Fin.append Q1 Q2') (Fin.append C1 C2') := by
    refine ⟨htoL, ?_, ?_⟩
    · intro i x
      refine Fin.addCases (fun i1 => ?_) (fun i2 => ?_) i
      · simp [σ, embQ, QuadExpr.evalOn, quadVar_evalFormal]
      · simp [σ, embQ, QuadExpr.evalOn, quadVar_evalFormal, Q2']
    · intro h x
      refine Fin.addCases (fun h1 => ?_) (fun h2 => ?_) h
      · simp [σ, CubicExpr.evalOn, cubicVar_evalFormal]
      · refine Fin.succAboveCases k ?_ (fun h' => ?_) h2
        · simpa [σ] using hek_eval x
        · simp [σ, CubicExpr.evalOn, cubicVar_evalFormal, C2']
  let tup' : SplitTuple n w' j1 (j2 + (r + 1)) t1 t2 Q1 C1 := {
    L := L'
    Q2 := Q2'
    C2 := C2'
    L_ind := hL'ind
    Q2_norm := fun i => Fin.addCases (fun i2 => by simpa [Q2'] using tup.Q2_norm i2)
      (fun u => by simpa [Q2'] using hqNorm u) i
    C2_norm := fun h' => tup.C2_norm (k.succAbove h')
    Q1_closed := fun i => lift_lin_closed htoL (tup.Q1_closed i)
    Q2_closed := fun i => Fin.addCases
      (fun i2 => by simpa [Q2'] using lift_lin_closed htoL (tup.Q2_closed i2))
      (fun u => by
        refine ⟨toU u, fun x => ?_⟩
        simp only [Q2', Fin.append_right]
        rw [huPol u x, htoU u, dotF2_linSum_eq_finsetXor]) i
    C1_closed := fun h => by
      obtain ⟨e, he⟩ := tup.C1_closed h
      refine ⟨e.subst σ, fun x => ?_⟩
      rw [he x]
      change e.evalFormal (fun a => dotF2 (tup.L a) x) (fun i => Fin.append Q1 tup.Q2 i x) = _
      rw [QuadExpr.evalOn, QuadExpr.subst_evalFormal, FormalSubst.sound_evalL hσ x]
      congr 1
      funext i
      exact hσ.2.1 i x
    C2_closed := fun h' => by
      obtain ⟨e, he⟩ := tup.C2_closed (k.succAbove h')
      refine ⟨e.subst σ, fun x => ?_⟩
      rw [he x]
      change e.evalFormal (fun a => dotF2 (tup.L a) x) (fun i => Fin.append Q1 tup.Q2 i x) = _
      rw [QuadExpr.evalOn, QuadExpr.subst_evalFormal, FormalSubst.sound_evalL hσ x]
      congr 1
      funext i
      exact hσ.2.1 i x
  }
  exact ⟨w', tup', σ, hw'bound, hσ⟩

theorem finsetXor_add_zero {m : ℕ} (f : Fin (m + 0) → Bool) :
    finsetXor Finset.univ f = finsetXor Finset.univ (fun i : Fin m => f (Fin.castAdd 0 i)) := by
  have h : f = Fin.append (fun i : Fin m => f (Fin.castAdd 0 i)) Fin.elim0 := by
    funext i; refine Fin.addCases (fun i1 => by simp) (fun i2 => i2.elim0) i
  conv_lhs => rw [h]
  rw [finsetXor_append]
  have h0 : finsetXor Finset.univ (Fin.elim0 : Fin 0 → Bool) = false := by simp [finsetXor]
  rw [h0, Bool.xor_false]

theorem finsetXor_zero_add {m : ℕ} (f : Fin (0 + m) → Bool) :
    finsetXor Finset.univ f = finsetXor Finset.univ (fun i : Fin m => f (Fin.natAdd 0 i)) := by
  have h : f = Fin.append Fin.elim0 (fun i : Fin m => f (Fin.natAdd 0 i)) := by
    funext i; refine Fin.addCases (fun i1 => i1.elim0) (fun i2 => by simp) i
  conv_lhs => rw [h]
  rw [finsetXor_append]
  have h0 : finsetXor Finset.univ (Fin.elim0 : Fin 0 → Bool) = false := by simp [finsetXor]
  rw [h0, Bool.false_xor]

theorem normCompDeriv_shift {n : ℕ} (f : BoolOp n) (x : Cube n) :
    f (vAdd vOne x) = xor (xor (f x) (f vOne)) (normCompDeriv f x) := by
  unfold normCompDeriv
  generalize f (vAdd vOne x) = a, f x = b, f vOne = c
  cases a <;> cases b <;> cases c <;> rfl

/-- Regularize a `SplitTuple` down to global polar ranks exceeding `thresh (w' + j' + t')`,
never eliminating the protected `(Q1, C1)` slots. -/
private theorem regularizeSplit {n j1 t1 Rprot : ℕ}
    {thresh : ℕ → ℕ} (hth : ∀ {a b}, a ≤ b → thresh a ≤ thresh b)
    {Q1 : Fin j1 → BoolOp n} {C1 : Fin t1 → BoolOp n}
    (hQ1 : ∀ i, Q1 i vZero = false ∧ HasDegLe 2 (Q1 i))
    (hC1 : ∀ h, C1 h vZero = false ∧ HasDegLe 3 (C1 h))
    (hProtQ : ∀ lam : Fin j1 → Bool, (∃ i, lam i = true) →
      ∀ r < Rprot, ¬ HasPartitionRankLe r (combPolar2 Q1 lam))
    (hProtC : ∀ mu : Fin t1 → Bool, (∃ h, mu h = true) →
      ∀ r < Rprot, ¬ HasSliceRankLe r (combPolar3 C1 mu)) :
    ∀ (t2 j2 w : ℕ) (tup : SplitTuple n w j1 j2 t1 t2 Q1 C1),
      thresh (maxSize thresh (t1 + t2) (j1 + j2) w) ≤ Rprot →
      ∃ (w' j2' t2' : ℕ) (tup' : SplitTuple n w' j1 j2' t1 t2' Q1 C1)
        (σ : FormalSubst w (j1 + j2) (t1 + t2) w' (j1 + j2') (t1 + t2')),
        w' + (j1 + j2') + (t1 + t2') ≤ maxSize thresh (t1 + t2) (j1 + j2) w ∧
        σ.Sound tup.L (Fin.append Q1 tup.Q2) (Fin.append C1 tup.C2)
                tup'.L (Fin.append Q1 tup'.Q2) (Fin.append C1 tup'.C2) ∧
        (∀ lam : Fin (j1 + j2') → Bool, (∃ i, lam i = true) →
          ∀ r < thresh (w' + (j1 + j2') + (t1 + t2')),
            ¬ HasPartitionRankLe r (combPolar2 (Fin.append Q1 tup'.Q2) lam)) ∧
        (∀ mu : Fin (t1 + t2') → Bool, (∃ h, mu h = true) →
          ∀ r < thresh (w' + (j1 + j2') + (t1 + t2')),
            ¬ HasSliceRankLe r (combPolar3 (Fin.append C1 tup'.C2) mu)) := by
  classical
  intro t2
  induction t2 with
  | zero =>
    intro j2
    induction j2 with
    | zero =>
      intro w tup hbound
      let v := w + (j1 + 0) + (t1 + 0)
      have hv_le : thresh v ≤ Rprot :=
        (hth (maxSize_ge_sum thresh (t1 + 0) (j1 + 0) w)).trans hbound
      refine ⟨w, 0, 0, tup, FormalSubst.id w (j1 + 0) (t1 + 0),
        maxSize_ge_sum thresh (t1 + 0) (j1 + 0) w,
        FormalSubst.sound_id _ _ _, ?_, ?_⟩
      · intro lam hlam r hr hpr
        have h1 : combPolar2 (Fin.append Q1 tup.Q2) lam =
            combPolar2 Q1 (fun i => lam (Fin.castAdd 0 i)) := by
          funext xs
          unfold combPolar2
          rw [finsetXor_add_zero]
          exact finsetXor_congr rfl fun i _ => by rw [Fin.append_left]
        rw [h1] at hpr
        rcases hlam with ⟨i, hi⟩
        exact hProtQ _ ⟨⟨i.val, by omega⟩, by simpa using hi⟩ r (lt_of_lt_of_le hr hv_le) hpr
      · intro mu hmu r hr hsr
        have h1 : combPolar3 (Fin.append C1 tup.C2) mu =
            combPolar3 C1 (fun h => mu (Fin.castAdd 0 h)) := by
          funext xs
          unfold combPolar3
          rw [finsetXor_add_zero]
          exact finsetXor_congr rfl fun h _ => by rw [Fin.append_left]
        rw [h1] at hsr
        rcases hmu with ⟨h, hh⟩
        exact hProtC _ ⟨⟨h.val, by omega⟩, by simpa using hh⟩ r (lt_of_lt_of_le hr hv_le) hsr
    | succ j2 ihj =>
      intro w tup hbound
      let v := w + (j1 + (j2 + 1)) + (t1 + 0)
      have hv_le : thresh v ≤ Rprot :=
        (hth (maxSize_ge_sum thresh (t1 + 0) (j1 + (j2 + 1)) w)).trans hbound
      by_cases hQok : ∀ lam : Fin (j1 + (j2 + 1)) → Bool, (∃ i, lam i = true) →
          ∀ r < thresh v, ¬ HasPartitionRankLe r (combPolar2 (Fin.append Q1 tup.Q2) lam)
      · refine ⟨w, j2 + 1, 0, tup, FormalSubst.id w (j1 + (j2 + 1)) (t1 + 0),
          maxSize_ge_sum thresh (t1 + 0) (j1 + (j2 + 1)) w,
          FormalSubst.sound_id _ _ _, hQok, ?_⟩
        intro mu hmu r hr hsr
        have h1 : combPolar3 (Fin.append C1 tup.C2) mu =
            combPolar3 C1 (fun h => mu (Fin.castAdd 0 h)) := by
          funext xs
          unfold combPolar3
          rw [finsetXor_add_zero]
          exact finsetXor_congr rfl fun h _ => by rw [Fin.append_left]
        rw [h1] at hsr
        rcases hmu with ⟨h, hh⟩
        exact hProtC _ ⟨⟨h.val, by omega⟩, by simpa using hh⟩ r (lt_of_lt_of_le hr hv_le) hsr
      · push Not at hQok
        rcases hQok with ⟨lam, hlam, r, hr, hpr⟩
        -- Protected Q1 cannot fail, so lam must be nonzero on Q2.
        have hpiv : ∃ k : Fin (j2 + 1), lam (Fin.natAdd j1 k) = true := by
          by_contra hno
          push Not at hno
          have h1 : combPolar2 (Fin.append Q1 tup.Q2) lam =
              combPolar2 Q1 (fun i => lam (Fin.castAdd (j2 + 1) i)) := by
            funext xs
            unfold combPolar2
            have hfn : (fun i : Fin (j1 + (j2 + 1)) => lam i && polar 2 (Fin.append Q1 tup.Q2 i) xs) =
                Fin.append (fun i1 => lam (Fin.castAdd (j2 + 1) i1) && polar 2 (Q1 i1) xs)
                           (fun _ => false) := by
              funext i
              refine Fin.addCases (fun i1 => by simp) (fun i2 => by
                have h2 : lam (Fin.natAdd j1 i2) = false := by
                  cases h : lam (Fin.natAdd j1 i2)
                  · rfl
                  · exact absurd h (hno i2)
                simp [h2]) i
            rw [hfn, finsetXor_append, finsetXor_false, Bool.xor_false]
          rw [h1] at hpr
          rcases hlam with ⟨i, hi⟩
          have hl1 : ∃ i1 : Fin j1, lam (Fin.castAdd (j2 + 1) i1) = true := by
            refine Fin.addCases (fun i1 => fun hi1 => ⟨i1, hi1⟩)
              (fun i2 => fun hi2 => absurd hi2 (hno i2)) i hi
          exact hProtQ _ hl1 r (lt_of_lt_of_le hr hv_le) hpr
        rcases hpiv with ⟨k, hk⟩
        obtain ⟨w1, tup1, σ1, hw1, hσ1⟩ := elim_quad_split hQ1 tup lam k hk hpr
        have hstep_ms : maxSize thresh (t1 + 0) (j1 + j2) w1 ≤
            maxSize thresh (t1 + 0) (j1 + (j2 + 1)) w := by
          have hv_eq : thresh v = thresh (w + (j1 + j2 + 1) + (t1 + 0)) :=
            congrArg thresh (by dsimp [v]; omega)
          have hw1' : w1 ≤ w + thresh (w + (j1 + j2 + 1) + (t1 + 0)) := by omega
          simpa only [Nat.add_assoc] using maxSize_quad_step hth (t1 + 0) (j1 + j2) w w1 hw1'
        obtain ⟨w', j2', t2', tup', σ2, hsz, hσ2, hQR, hCR⟩ :=
          ihj w1 tup1 ((hth hstep_ms).trans hbound)
        exact ⟨w', j2', t2', tup', σ1.comp σ2, hsz.trans hstep_ms,
          FormalSubst.sound_comp hσ1 hσ2, hQR, hCR⟩
  | succ t2 iht =>
    intro j2
    induction j2 with
    | zero =>
      intro w tup hbound
      let v := w + (j1 + 0) + (t1 + (t2 + 1))
      have hv_le : thresh v ≤ Rprot :=
        (hth (maxSize_ge_sum thresh (t1 + (t2 + 1)) (j1 + 0) w)).trans hbound
      by_cases hCok : ∀ mu : Fin (t1 + (t2 + 1)) → Bool, (∃ h, mu h = true) →
          ∀ r < thresh v, ¬ HasSliceRankLe r (combPolar3 (Fin.append C1 tup.C2) mu)
      · refine ⟨w, 0, t2 + 1, tup, FormalSubst.id w (j1 + 0) (t1 + (t2 + 1)),
          maxSize_ge_sum thresh (t1 + (t2 + 1)) (j1 + 0) w,
          FormalSubst.sound_id _ _ _, ?_, hCok⟩
        intro lam hlam r hr hpr
        have h1 : combPolar2 (Fin.append Q1 tup.Q2) lam =
            combPolar2 Q1 (fun i => lam (Fin.castAdd 0 i)) := by
          funext xs
          unfold combPolar2
          rw [finsetXor_add_zero]
          exact finsetXor_congr rfl fun i _ => by rw [Fin.append_left]
        rw [h1] at hpr
        rcases hlam with ⟨i, hi⟩
        exact hProtQ _ ⟨⟨i.val, by omega⟩, by simpa using hi⟩ r (lt_of_lt_of_le hr hv_le) hpr
      · push Not at hCok
        rcases hCok with ⟨mu, hmu, r, hr, hsr⟩
        have hpiv : ∃ k : Fin (t2 + 1), mu (Fin.natAdd t1 k) = true := by
          by_contra hno
          push Not at hno
          have h1 : combPolar3 (Fin.append C1 tup.C2) mu =
              combPolar3 C1 (fun h => mu (Fin.castAdd (t2 + 1) h)) := by
            funext xs
            unfold combPolar3
            have hfn : (fun h : Fin (t1 + (t2 + 1)) => mu h && polar 3 (Fin.append C1 tup.C2 h) xs) =
                Fin.append (fun h1 => mu (Fin.castAdd (t2 + 1) h1) && polar 3 (C1 h1) xs)
                           (fun _ => false) := by
              funext h
              refine Fin.addCases (fun h1 => by simp) (fun h2 => by
                have h2' : mu (Fin.natAdd t1 h2) = false := by
                  cases hm : mu (Fin.natAdd t1 h2)
                  · rfl
                  · exact absurd hm (hno h2)
                simp [h2']) h
            rw [hfn, finsetXor_append, finsetXor_false, Bool.xor_false]
          rw [h1] at hsr
          rcases hmu with ⟨h, hh⟩
          have hl1 : ∃ h1 : Fin t1, mu (Fin.castAdd (t2 + 1) h1) = true :=
            Fin.addCases (fun h1 => fun hh1 => ⟨h1, hh1⟩)
              (fun h2 => fun hh2 => absurd hh2 (hno h2)) h hh
          exact hProtC _ hl1 r (lt_of_lt_of_le hr hv_le) hsr
        rcases hpiv with ⟨k, hk⟩
        obtain ⟨w1, tup1, σ1, hw1, hσ1⟩ := elim_cubic_split hC1 tup mu k hk hsr
        have hstep_ms : maxSize thresh (t1 + t2) (j1 + (0 + (r + 1))) w1 ≤
            maxSize thresh (t1 + (t2 + 1)) (j1 + 0) w := by
          have hv_eq : thresh v = thresh (w + (j1 + 0) + (t1 + t2 + 1)) :=
            congrArg thresh (by dsimp [v]; omega)
          have hj1' : j1 + (0 + (r + 1)) ≤ (j1 + 0) + thresh (w + (j1 + 0) + (t1 + t2 + 1)) := by omega
          have hw1' : w1 ≤ w + 2 * thresh (w + (j1 + 0) + (t1 + t2 + 1)) := by omega
          simpa only [Nat.add_assoc] using maxSize_cubic_step hth (t1 + t2) (j1 + 0) w _ w1 hj1' hw1'
        obtain ⟨w', j2', t2', tup', σ2, hsz, hσ2, hQR, hCR⟩ :=
          iht (0 + (r + 1)) w1 tup1 ((hth hstep_ms).trans hbound)
        exact ⟨w', j2', t2', tup', σ1.comp σ2, hsz.trans hstep_ms,
          FormalSubst.sound_comp hσ1 hσ2, hQR, hCR⟩
    | succ j2 ihj =>
      intro w tup hbound
      let v := w + (j1 + (j2 + 1)) + (t1 + (t2 + 1))
      have hv_le : thresh v ≤ Rprot :=
        (hth (maxSize_ge_sum thresh (t1 + (t2 + 1)) (j1 + (j2 + 1)) w)).trans hbound
      by_cases hQok : ∀ lam : Fin (j1 + (j2 + 1)) → Bool, (∃ i, lam i = true) →
          ∀ r < thresh v, ¬ HasPartitionRankLe r (combPolar2 (Fin.append Q1 tup.Q2) lam)
      · by_cases hCok : ∀ mu : Fin (t1 + (t2 + 1)) → Bool, (∃ h, mu h = true) →
            ∀ r < thresh v, ¬ HasSliceRankLe r (combPolar3 (Fin.append C1 tup.C2) mu)
        · exact ⟨w, j2 + 1, t2 + 1, tup, FormalSubst.id w (j1 + (j2 + 1)) (t1 + (t2 + 1)),
            maxSize_ge_sum thresh (t1 + (t2 + 1)) (j1 + (j2 + 1)) w,
            FormalSubst.sound_id _ _ _, hQok, hCok⟩
        · push Not at hCok
          rcases hCok with ⟨mu, hmu, r, hr, hsr⟩
          have hpiv : ∃ k : Fin (t2 + 1), mu (Fin.natAdd t1 k) = true := by
            by_contra hno
            push Not at hno
            have h1 : combPolar3 (Fin.append C1 tup.C2) mu =
                combPolar3 C1 (fun h => mu (Fin.castAdd (t2 + 1) h)) := by
              funext xs
              unfold combPolar3
              have hfn : (fun h : Fin (t1 + (t2 + 1)) => mu h && polar 3 (Fin.append C1 tup.C2 h) xs) =
                  Fin.append (fun h1 => mu (Fin.castAdd (t2 + 1) h1) && polar 3 (C1 h1) xs)
                             (fun _ => false) := by
                funext h
                refine Fin.addCases (fun h1 => by simp) (fun h2 => by
                  have h2' : mu (Fin.natAdd t1 h2) = false := by
                    cases hm : mu (Fin.natAdd t1 h2)
                    · rfl
                    · exact absurd hm (hno h2)
                  simp [h2']) h
              rw [hfn, finsetXor_append, finsetXor_false, Bool.xor_false]
            rw [h1] at hsr
            rcases hmu with ⟨h, hh⟩
            have hl1 : ∃ h1 : Fin t1, mu (Fin.castAdd (t2 + 1) h1) = true :=
              Fin.addCases (fun h1 => fun hh1 => ⟨h1, hh1⟩)
                (fun h2 => fun hh2 => absurd hh2 (hno h2)) h hh
            exact hProtC _ hl1 r (lt_of_lt_of_le hr hv_le) hsr
          rcases hpiv with ⟨k, hk⟩
          obtain ⟨w1, tup1, σ1, hw1, hσ1⟩ := elim_cubic_split hC1 tup mu k hk hsr
          have hstep_ms : maxSize thresh (t1 + t2) (j1 + (j2 + 1 + (r + 1))) w1 ≤
              maxSize thresh (t1 + (t2 + 1)) (j1 + (j2 + 1)) w := by
            have hv_eq : thresh v = thresh (w + (j1 + (j2 + 1)) + (t1 + t2 + 1)) :=
              congrArg thresh (by dsimp [v]; omega)
            have hj1' : j1 + (j2 + 1 + (r + 1)) ≤
                (j1 + (j2 + 1)) + thresh (w + (j1 + (j2 + 1)) + (t1 + t2 + 1)) := by omega
            have hw1' : w1 ≤ w + 2 * thresh (w + (j1 + (j2 + 1)) + (t1 + t2 + 1)) := by omega
            simpa only [Nat.add_assoc] using
              maxSize_cubic_step hth (t1 + t2) (j1 + (j2 + 1)) w _ w1 hj1' hw1'
          obtain ⟨w', j2', t2', tup', σ2, hsz, hσ2, hQR, hCR⟩ :=
            iht (j2 + 1 + (r + 1)) w1 tup1 ((hth hstep_ms).trans hbound)
          exact ⟨w', j2', t2', tup', σ1.comp σ2, hsz.trans hstep_ms,
            FormalSubst.sound_comp hσ1 hσ2, hQR, hCR⟩
      · push Not at hQok
        rcases hQok with ⟨lam, hlam, r, hr, hpr⟩
        have hpiv : ∃ k : Fin (j2 + 1), lam (Fin.natAdd j1 k) = true := by
          by_contra hno
          push Not at hno
          have h1 : combPolar2 (Fin.append Q1 tup.Q2) lam =
              combPolar2 Q1 (fun i => lam (Fin.castAdd (j2 + 1) i)) := by
            funext xs
            unfold combPolar2
            have hfn : (fun i : Fin (j1 + (j2 + 1)) => lam i && polar 2 (Fin.append Q1 tup.Q2 i) xs) =
                Fin.append (fun i1 => lam (Fin.castAdd (j2 + 1) i1) && polar 2 (Q1 i1) xs)
                           (fun _ => false) := by
              funext i
              refine Fin.addCases (fun i1 => by simp) (fun i2 => by
                have h2 : lam (Fin.natAdd j1 i2) = false := by
                  cases h : lam (Fin.natAdd j1 i2)
                  · rfl
                  · exact absurd h (hno i2)
                simp [h2]) i
            rw [hfn, finsetXor_append, finsetXor_false, Bool.xor_false]
          rw [h1] at hpr
          rcases hlam with ⟨i, hi⟩
          have hl1 : ∃ i1 : Fin j1, lam (Fin.castAdd (j2 + 1) i1) = true :=
            Fin.addCases (fun i1 => fun hi1 => ⟨i1, hi1⟩)
              (fun i2 => fun hi2 => absurd hi2 (hno i2)) i hi
          exact hProtQ _ hl1 r (lt_of_lt_of_le hr hv_le) hpr
        rcases hpiv with ⟨k, hk⟩
        obtain ⟨w1, tup1, σ1, hw1, hσ1⟩ := elim_quad_split hQ1 tup lam k hk hpr
        have hstep_ms : maxSize thresh (t1 + (t2 + 1)) (j1 + j2) w1 ≤
            maxSize thresh (t1 + (t2 + 1)) (j1 + (j2 + 1)) w := by
          have hv_eq : thresh v = thresh (w + (j1 + j2 + 1) + (t1 + (t2 + 1))) :=
            congrArg thresh (by dsimp [v]; omega)
          have hw1' : w1 ≤ w + thresh (w + (j1 + j2 + 1) + (t1 + (t2 + 1))) := by omega
          simpa only [Nat.add_assoc] using
            maxSize_quad_step hth (t1 + (t2 + 1)) (j1 + j2) w w1 hw1'
        obtain ⟨w', j2', t2', tup', σ2, hsz, hσ2, hQR, hCR⟩ :=
          ihj w1 tup1 ((hth hstep_ms).trans hbound)
        exact ⟨w', j2', t2', tup', σ1.comp σ2, hsz.trans hstep_ms,
          FormalSubst.sound_comp hσ1 hσ2, hQR, hCR⟩

/-! ## 6. Lemma 4.2 (`lem:transport`, 100% Unconditional) -/

/-- Convert `ClosedCubicPres.C_closed h` into a normalized `QuadExpr`. -/
private theorem closedCubicPres_C_quadExpr {n w j t : ℕ} {P : BoolOp n}
    (pres : ClosedCubicPres w j t P) (h : Fin t) :
    ∃ e : QuadExpr w j, ∀ x, normCompDeriv (pres.C h) x = e.evalOn pres.L pres.Q x := by
  obtain ⟨a, D, hDdeg, hDeq⟩ := pres.C_closed h
  have hD0 : D vZero = false := by
    have h0 := hDeq vZero
    have hL0 : (fun b : Fin w => dotF2 (pres.L b) vZero) = vZero :=
      funext fun b => dotF2_zero_right (pres.L b)
    rw [normCompDeriv_vZero (pres.C h) (pres.C_norm h).1, hL0] at h0
    simp only [fun i => (pres.Q_norm i).1, Bool.and_false, finsetXor_false, Bool.false_xor] at h0
    exact h0.symm
  exact ⟨⟨a, D, hD0, hDdeg⟩, hDeq⟩

/-- Monotone reference threshold `refThresh b v = surjThresh (maxSize surjThresh (v+b) (v+b) (v+b)) + 1`. -/
noncomputable def refThresh (b v : ℕ) : ℕ :=
  surjThresh (maxSize surjThresh (v + b) (v + b) (v + b)) + 1

theorem refThresh_mono (b : ℕ) : ∀ {v1 v2 : ℕ}, v1 ≤ v2 → refThresh b v1 ≤ refThresh b v2 := by
  intro v1 v2 hv
  unfold refThresh
  have h1 : maxSize surjThresh (v1 + b) (v1 + b) (v1 + b) ≤
      maxSize surjThresh (v2 + b) (v2 + b) (v2 + b) :=
    (maxSize_mono_jw surjThresh_mono (v1 + b) (by omega) (by omega)).trans
      (maxSize_mono_t surjThresh_mono (by omega))
  exact Nat.add_le_add_right (surjThresh_mono h1) 1

private theorem splice_xor_bool (a b c g e : Bool) :
    (((a ^^ ((!g) && e)) ^^ (b ^^ (g && e))) ^^ c) = (((a ^^ b) ^^ c) ^^ e) := by
  revert a b c g e
  decide

private theorem transport_from_ref {n wV jV tV b w j t : ℕ} (hn : 1 ≤ n)
    {P : BoolOp n}
    (V : Fin wV → Cube n) (Qstar : Fin jV → BoolOp n) (Cstar : Fin tV → BoolOp n)
    (hQstar_norm : ∀ i, Qstar i vZero = false ∧ HasDegLe 2 (Qstar i))
    (hCstar_norm : ∀ h, Cstar h vZero = false ∧ HasDegLe 3 (Cstar h))
    (hQstar_prot : ∀ lam : Fin jV → Bool, (∃ i, lam i = true) →
      ∀ r < refThresh b (wV + jV + tV), ¬ HasPartitionRankLe r (combPolar2 Qstar lam))
    (hCstar_prot : ∀ mu : Fin tV → Bool, (∃ h, mu h = true) →
      ∀ r < refThresh b (wV + jV + tV), ¬ HasSliceRankLe r (combPolar3 Cstar mu))
    (decRef : Cube wV → Cube jV → Cube tV → Bool)
    (hdecRef_eval : ∀ x : Cube n,
      P x = decRef (fun a => dotF2 (V a) x) (fun i => Qstar i x) (fun h => Cstar h x))
    (dQstar : Fin jV → Fin wV → Bool)
    (hdQstar : ∀ i x, normCompDeriv (Qstar i) x = finsetXor Finset.univ (fun a => dQstar i a && dotF2 (V a) x))
    (dCstar : Fin tV → QuadExpr wV jV)
    (hdCstar : ∀ h x, normCompDeriv (Cstar h) x = (dCstar h).evalOn V Qstar x)
    (hcomp_sz : w + j + t ≤ b)
    (comp : ClosedCubicPres w j t P) (A : Cube n → Cube n)
    (hA_lin : IsLinearMap A) (hA_one : A vOne = vOne)
    (hA_fixV : ∀ a : Fin wV, dualMap A (V a) = V a) :
    ∃ comp' : ClosedCubicPres w j t P,
      comp'.L = (fun a => dualMap A (comp.L a)) ∧
      (∀ x, A x = x →
        (∀ i, comp'.Q i x = comp.Q i x) ∧
        (∀ h, comp'.C h x = comp.C h x)) := by
  classical
  let vStar : ℕ := wV + jV + tV
  obtain ⟨wT0, T0, Mcomb, hwT0_le, hT0_ind, _, hMcomb⟩ :=
    compress_rows (Fin.append V comp.L)
  let vToT0 : Fin wV → Cube wT0 := fun a => Mcomb (Fin.castAdd w a)
  let wToT0 : Fin w → Cube wT0 := fun a => Mcomb (Fin.natAdd wV a)
  have hvToT0 : ∀ a, V a = linSum T0 (vToT0 a) := fun a => by
    simpa [vToT0, Fin.append_left] using hMcomb (Fin.castAdd w a)
  have hwToT0 : ∀ a, comp.L a = linSum T0 (wToT0 a) := fun a => by
    simpa [wToT0, Fin.append_right] using hMcomb (Fin.natAdd wV a)
  let embV0 : FormalSubst wV jV tV wT0 (jV + j) (tV + t) := {
    mapL := vToT0
    mapQ := fun i => quadVar (Fin.castAdd j i)
    mapC := fun h => cubicVar (Fin.castAdd t h)
  }
  let embW0 : FormalSubst w j t wT0 (jV + j) (tV + t) := {
    mapL := wToT0
    mapQ := fun i => quadVar (Fin.natAdd jV i)
    mapC := fun h => cubicVar (Fin.natAdd tV h)
  }
  have hembV0 : embV0.Sound V Qstar Cstar T0 (Fin.append Qstar comp.Q) (Fin.append Cstar comp.C) :=
    ⟨hvToT0, fun i x => by simp [embV0, QuadExpr.evalOn, quadVar_evalFormal],
     fun h x => by simp [embV0, CubicExpr.evalOn, cubicVar_evalFormal]⟩
  have hembW0 : embW0.Sound comp.L comp.Q comp.C T0 (Fin.append Qstar comp.Q) (Fin.append Cstar comp.C) :=
    ⟨hwToT0, fun i x => by simp [embW0, QuadExpr.evalOn, quadVar_evalFormal],
     fun h x => by simp [embW0, CubicExpr.evalOn, cubicVar_evalFormal]⟩
  let tupComb0 : SplitTuple n wT0 jV j tV t Qstar Cstar := {
    L := T0
    Q2 := comp.Q
    C2 := comp.C
    L_ind := hT0_ind
    Q2_norm := comp.Q_norm
    C2_norm := comp.C_norm
    Q1_closed := fun i => lift_lin_closed hvToT0 ⟨dQstar i, hdQstar i⟩
    Q2_closed := fun i => lift_lin_closed hwToT0 (comp.Q_closed i)
    C1_closed := fun h => by
      refine ⟨(dCstar h).subst embV0, fun x => ?_⟩
      rw [hdCstar h x]
      simp only [QuadExpr.evalOn, QuadExpr.subst_evalFormal, FormalSubst.sound_evalL hembV0 x]
      have hqv : embV0.evalQ (fun a => dotF2 (T0 a) x) (fun i => Fin.append Qstar comp.Q i x) =
          fun i => Qstar i x := funext fun i => (hembV0.2.1 i x).symm
      rw [hqv]
    C2_closed := fun h => by
      obtain ⟨e, he⟩ := closedCubicPres_C_quadExpr comp h
      refine ⟨e.subst embW0, fun x => ?_⟩
      rw [he x]
      simp only [QuadExpr.evalOn, QuadExpr.subst_evalFormal, FormalSubst.sound_evalL hembW0 x]
      have hqv : embW0.evalQ (fun a => dotF2 (T0 a) x) (fun i => Fin.append Qstar comp.Q i x) =
          fun i => comp.Q i x := funext fun i => (hembW0.2.1 i x).symm
      rw [hqv]
  }
  have hB_bound : surjThresh (maxSize surjThresh (tV + t) (jV + j) wT0) ≤ refThresh b vStar := by
    have hm : maxSize surjThresh (tV + t) (jV + j) wT0 ≤
        maxSize surjThresh (vStar + b) (vStar + b) (vStar + b) :=
      (maxSize_mono_jw surjThresh_mono (tV + t) (by omega) (by omega)).trans
        (maxSize_mono_t surjThresh_mono (by omega))
    exact (surjThresh_mono hm).trans (Nat.le_succ _)
  obtain ⟨wT, jY, tZ, tupF, σF, _, hσF, hFQR, hFCR⟩ :=
    regularizeSplit surjThresh_mono hQstar_norm hCstar_norm hQstar_prot hCstar_prot
      t j wT0 tupComb0 hB_bound
  let T : Fin wT → Cube n := tupF.L
  let Y : Fin jY → BoolOp n := tupF.Q2
  let Z : Fin tZ → BoolOp n := tupF.C2
  let Qall : Fin (jV + jY) → BoolOp n := Fin.append Qstar Y
  let Call : Fin (tV + tZ) → BoolOp n := Fin.append Cstar Z
  have hSurj : ∀ (lv : Cube wT) (qv : Cube (jV + jY)) (cv : Cube (tV + tZ)),
      ∃ x : Cube n,
        (fun a => dotF2 (T a) x) = lv ∧
        (fun i => Qall i x) = qv ∧
        (fun h => Call h x) = cv := by
    apply joint_surjectivity T Qall Call tupF.L_ind
    · intro i
      exact Fin.addCases (fun i1 => by simpa [Qall] using (hQstar_norm i1).2)
        (fun i2 => by simpa [Qall] using (tupF.Q2_norm i2).2) i
    · intro h
      exact Fin.addCases (fun h1 => by simpa [Call] using (hCstar_norm h1).2)
        (fun h2 => by simpa [Call] using (tupF.C2_norm h2).2) h
    · exact hFQR
    · exact hFCR
  let σV_F : FormalSubst wV jV tV wT (jV + jY) (tV + tZ) := embV0.comp σF
  let σW_F : FormalSubst w j t wT (jV + jY) (tV + tZ) := embW0.comp σF
  have hσVF : σV_F.Sound V Qstar Cstar T Qall Call := FormalSubst.sound_comp hembV0 hσF
  have hσWF : σW_F.Sound comp.L comp.Q comp.C T Qall Call := FormalSubst.sound_comp hembW0 hσF
  choose dY hdY using tupF.Q2_closed
  choose dZ hdZ using tupF.C2_closed
  let T' : Fin wT → Cube n := fun a => dualMap A (T a)
  let Y' : Fin jY → BoolOp n := fun i x => Y i (A x)
  let γ : BoolOp n := fun x => x ⟨0, by omega⟩
  let E_Z (h : Fin tZ) (x : Cube n) : Bool :=
    finsetXor Finset.univ (fun i : Fin jV => (dZ h).qC (Fin.castAdd jY i) && xor (Qstar i x) (Qstar i (A x)))
  let Z' : Fin tZ → BoolOp n := fun h x => xor (Z h (A x)) (γ x && E_Z h x)
  let Qall' : Fin (jV + jY) → BoolOp n := Fin.append Qstar Y'
  let Call' : Fin (tV + tZ) → BoolOp n := Fin.append Cstar Z'
  have hQall'_norm : ∀ i, Qall' i vZero = false ∧ HasDegLe 2 (Qall' i) := by
    intro i
    refine Fin.addCases (fun i1 => by simpa [Qall'] using hQstar_norm i1) (fun i2 => ?_) i
    simp only [Qall', Fin.append_right, Y', isLinearMap_zero hA_lin]
    exact ⟨(tupF.Q2_norm i2).1, degree_linear_comp (tupF.Q2_norm i2).2 A hA_lin⟩
  have hEZ_deg : ∀ h : Fin tZ, HasDegLe 2 (E_Z h) := by
    intro h
    apply degree_finsetXor
    intro i _
    cases hc : (dZ h).qC (Fin.castAdd jY i)
    · simpa [hc] using (degree_const (m := n) (d := 2) false)
    · have hadd : HasDegLe 2 (fun x => xor (Qstar i x) (Qstar i (A x))) :=
        degree_add (hQstar_norm i).2 (degree_linear_comp (hQstar_norm i).2 A hA_lin)
      simpa only [hc, Bool.true_and] using hadd
  have hEZ_zero : ∀ h : Fin tZ, E_Z h vZero = false := fun h => by
    simp [E_Z, isLinearMap_zero hA_lin]
  have hEZ_one : ∀ h : Fin tZ, E_Z h vOne = false := fun h => by
    simp [E_Z, hA_one]
  have hCall'_norm : ∀ h, Call' h vZero = false ∧ HasDegLe 3 (Call' h) := by
    intro h
    refine Fin.addCases (fun h1 => by simpa [Call'] using hCstar_norm h1) (fun h2 => ?_) h
    simp only [Call', Fin.append_right, Z', isLinearMap_zero hA_lin, hEZ_zero h2, Bool.and_false,
      Bool.xor_false]
    refine ⟨(tupF.C2_norm h2).1, ?_⟩
    have h1 : HasDegLe 3 (fun x => Z h2 (A x)) := degree_linear_comp (tupF.C2_norm h2).2 A hA_lin
    have h2' : HasDegLe 3 (mulF γ (E_Z h2)) := by
      simpa only [show 1 + 2 = 3 by rfl] using degree_mul (degree_coord ⟨0, by omega⟩) (hEZ_deg h2)
    exact degree_add h1 h2'
  have hV_inv : ∀ (a : Fin wV) (x : Cube n), dotF2 (V a) (A x) = dotF2 (V a) x := fun a x => by
    rw [← dotF2_dualMap A hA_lin (V a) x, hA_fixV a]
  have hV_from_T' : ∀ x : Cube n,
      σV_F.evalL (fun b => dotF2 (T' b) x) = (fun a => dotF2 (V a) x) := by
    intro x
    funext a
    change dotF2 (σV_F.mapL a) (fun b => dotF2 (dualMap A (T b)) x) = dotF2 (V a) x
    have h1 : (fun b => dotF2 (dualMap A (T b)) x) = (fun b => dotF2 (T b) (A x)) :=
      funext fun b => dotF2_dualMap A hA_lin (T b) x
    rw [h1]
    have h2 := congrFun (FormalSubst.sound_evalL hσVF (A x)) a
    exact h2.trans (hV_inv a x)
  have hQstar_d_inv : ∀ (i : Fin jV) (x : Cube n),
      normCompDeriv (Qstar i) (A x) = normCompDeriv (Qstar i) x := by
    intro i x
    rw [hdQstar i (A x), hdQstar i x]
    exact finsetXor_congr rfl fun a _ => by rw [hV_inv a x]
  have hEZ_comp_inv : ∀ (h : Fin tZ) (x : Cube n), E_Z h (vAdd vOne x) = E_Z h x := by
    intro h x
    unfold E_Z
    apply finsetXor_congr rfl
    intro i _
    congr 1
    have hAshift : A (vAdd vOne x) = vAdd vOne (A x) := by rw [hA_lin, hA_one]
    rw [hAshift, normCompDeriv_shift (Qstar i) x, normCompDeriv_shift (Qstar i) (A x),
      hQstar_d_inv i x]
    generalize Qstar i x = a, Qstar i (A x) = b, Qstar i vOne = c, normCompDeriv (Qstar i) x = d
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  let τL (lv : Cube wT) : Cube wT := fun b => xor (lv b) (dotF2 (T b) vOne)
  let τQ (lv : Cube wT) (qv : Cube (jV + jY)) : Cube (jV + jY) :=
    Fin.addCases
      (fun i1 => xor (xor (qv (Fin.castAdd jY i1)) (Qstar i1 vOne))
        (finsetXor Finset.univ (fun a => dQstar i1 a && σV_F.evalL lv a)))
      (fun i2 => xor (xor (qv (Fin.natAdd jV i2)) (Y i2 vOne))
        (finsetXor Finset.univ (fun b => dY i2 b && lv b)))
  let τC (lv : Cube wT) (qv : Cube (jV + jY)) (cv : Cube (tV + tZ)) : Cube (tV + tZ) :=
    Fin.addCases
      (fun h1 => xor (xor (cv (Fin.castAdd tZ h1)) (Cstar h1 vOne))
        ((dCstar h1).evalFormal (σV_F.evalL lv) (fun i => qv (Fin.castAdd jY i))))
      (fun h2 => xor (xor (cv (Fin.natAdd tV h2)) (Z h2 vOne))
        ((dZ h2).evalFormal lv qv))
  have hτ_orig : ∀ x : Cube n,
      (fun b => dotF2 (T b) (vAdd vOne x)) = τL (fun b => dotF2 (T b) x) ∧
      (fun i => Qall i (vAdd vOne x)) = τQ (fun b => dotF2 (T b) x) (fun i => Qall i x) ∧
      (fun h => Call h (vAdd vOne x)) =
        τC (fun b => dotF2 (T b) x) (fun i => Qall i x) (fun h => Call h x) := by
    intro x
    refine ⟨funext fun b => by simp [τL, dotF2_add_right, Bool.xor_comm], ?_, ?_⟩
    · funext i
      refine Fin.addCases (fun i1 => ?_) (fun i2 => ?_) i
      · simp only [Qall, τQ, Fin.addCases_left, Fin.append_left]
        rw [FormalSubst.sound_evalL hσVF x, normCompDeriv_shift (Qstar i1) x]
        exact congrArg (xor (xor (Qstar i1 x) (Qstar i1 vOne))) (hdQstar i1 x)
      · simp only [Qall, τQ, Fin.addCases_right, Fin.append_right]
        rw [normCompDeriv_shift (Y i2) x]
        exact congrArg (xor (xor (Y i2 x) (Y i2 vOne))) (hdY i2 x)
    · funext h
      refine Fin.addCases (fun h1 => ?_) (fun h2 => ?_) h
      · simp only [Call, τC, Fin.addCases_left, Fin.append_left]
        rw [FormalSubst.sound_evalL hσVF x]
        have hq1 : (fun i : Fin jV => Qall (Fin.castAdd jY i) x) = fun i => Qstar i x := by
          funext i; simp [Qall]
        rw [hq1, normCompDeriv_shift (Cstar h1) x]
        exact congrArg (xor (xor (Cstar h1 x) (Cstar h1 vOne))) (hdCstar h1 x)
      · simp only [Call, τC, Fin.addCases_right, Fin.append_right]
        rw [normCompDeriv_shift (Z h2) x]
        exact congrArg (xor (xor (Z h2 x) (Z h2 vOne))) (hdZ h2 x)
  have hτ_new : ∀ x : Cube n,
      (fun b => dotF2 (T' b) (vAdd vOne x)) = τL (fun b => dotF2 (T' b) x) ∧
      (fun i => Qall' i (vAdd vOne x)) = τQ (fun b => dotF2 (T' b) x) (fun i => Qall' i x) ∧
      (fun h => Call' h (vAdd vOne x)) =
        τC (fun b => dotF2 (T' b) x) (fun i => Qall' i x) (fun h => Call' h x) := by
    intro x
    have hAshift : A (vAdd vOne x) = vAdd vOne (A x) := by rw [hA_lin, hA_one]
    have hT'_eval : ∀ z : Cube n, (fun b => dotF2 (T' b) z) = (fun b => dotF2 (T b) (A z)) :=
      fun z => funext fun b => dotF2_dualMap A hA_lin (T b) z
    refine ⟨?_, ?_, ?_⟩
    · funext b
      simp only [τL, T', dotF2_dualMap A hA_lin, hAshift, dotF2_add_right, Bool.xor_comm]
    · funext i
      refine Fin.addCases (fun i1 => ?_) (fun i2 => ?_) i
      · simp only [Qall', τQ, Fin.addCases_left, Fin.append_left]
        rw [hV_from_T' x, normCompDeriv_shift (Qstar i1) x]
        exact congrArg (xor (xor (Qstar i1 x) (Qstar i1 vOne))) (hdQstar i1 x)
      · simp only [Qall', τQ, Fin.addCases_right, Fin.append_right, Y', hAshift]
        rw [normCompDeriv_shift (Y i2) (A x), hdY i2 (A x)]
        congr 1
        exact finsetXor_congr rfl fun b _ => by rw [dotF2_dualMap A hA_lin]
    · funext h
      refine Fin.addCases (fun h1 => ?_) (fun h2 => ?_) h
      · simp only [Call', τC, Fin.addCases_left, Fin.append_left]
        rw [hV_from_T' x]
        have hq1 : (fun i : Fin jV => Qall' (Fin.castAdd jY i) x) = fun i => Qstar i x := by
          funext i; simp [Qall']
        rw [hq1, normCompDeriv_shift (Cstar h1) x]
        exact congrArg (xor (xor (Cstar h1 x) (Cstar h1 vOne))) (hdCstar h1 x)
      · simp only [Call', τC, Fin.addCases_right, Fin.append_right]
        have hZ'one : Z' h2 vOne = Z h2 vOne := by simp [Z', hA_one, hEZ_one h2]
        have hγflip : γ (vAdd vOne x) = !(γ x) := by
          change xor true (γ x) = !(γ x); cases γ x <;> rfl
        have hncZ' : normCompDeriv (Z' h2) x = xor (normCompDeriv (Z h2) (A x)) (E_Z h2 x) := by
          unfold normCompDeriv
          rw [hZ'one]
          change xor (xor (xor (Z h2 (A (vAdd vOne x))) (γ (vAdd vOne x) && E_Z h2 (vAdd vOne x)))
                          (xor (Z h2 (A x)) (γ x && E_Z h2 x))) (Z h2 vOne) = _
          rw [hAshift, hγflip, hEZ_comp_inv h2 x]
          exact splice_xor_bool _ _ _ _ _
        have hrhs : xor (normCompDeriv (Z h2) (A x)) (E_Z h2 x) =
            (dZ h2).evalFormal (fun b => dotF2 (T' b) x) (fun i => Qall' i x) := by
          rw [hdZ h2 (A x), hT'_eval x]
          simp only [QuadExpr.evalOn, QuadExpr.evalFormal, E_Z]
          have hsplit1 : finsetXor Finset.univ (fun i => (dZ h2).qC i && Fin.append Qstar Y i (A x)) =
              xor (finsetXor Finset.univ (fun i1 : Fin jV => (dZ h2).qC (Fin.castAdd jY i1) && Qstar i1 (A x)))
                  (finsetXor Finset.univ (fun i2 : Fin jY => (dZ h2).qC (Fin.natAdd jV i2) && Y i2 (A x))) := by
            have hfn : (fun i : Fin (jV + jY) => (dZ h2).qC i && Fin.append Qstar Y i (A x)) =
                Fin.append (fun i1 => (dZ h2).qC (Fin.castAdd jY i1) && Qstar i1 (A x))
                           (fun i2 => (dZ h2).qC (Fin.natAdd jV i2) && Y i2 (A x)) := by
              funext i; refine Fin.addCases (fun i1 => by simp) (fun i2 => by simp) i
            rw [hfn, finsetXor_append]
          have hsplit2 : finsetXor Finset.univ (fun i => (dZ h2).qC i && Qall' i x) =
              xor (finsetXor Finset.univ (fun i1 : Fin jV => (dZ h2).qC (Fin.castAdd jY i1) && Qstar i1 x))
                  (finsetXor Finset.univ (fun i2 : Fin jY => (dZ h2).qC (Fin.natAdd jV i2) && Y i2 (A x))) := by
            have hfn : (fun i : Fin (jV + jY) => (dZ h2).qC i && Qall' i x) =
                Fin.append (fun i1 => (dZ h2).qC (Fin.castAdd jY i1) && Qstar i1 x)
                           (fun i2 => (dZ h2).qC (Fin.natAdd jV i2) && Y i2 (A x)) := by
              funext i; refine Fin.addCases (fun i1 => by simp [Qall']) (fun i2 => by simp [Qall', Y']) i
            rw [hfn, finsetXor_append]
          change xor (xor (finsetXor Finset.univ (fun i => (dZ h2).qC i && Fin.append Qstar Y i (A x)))
              ((dZ h2).D (fun b => dotF2 (T b) (A x)))) _ = _
          rw [hsplit1, hsplit2]
          have hcancel : xor (finsetXor Finset.univ (fun i1 : Fin jV =>
                (dZ h2).qC (Fin.castAdd jY i1) && Qstar i1 (A x)))
              (finsetXor Finset.univ (fun i1 : Fin jV =>
                (dZ h2).qC (Fin.castAdd jY i1) && xor (Qstar i1 x) (Qstar i1 (A x)))) =
              finsetXor Finset.univ (fun i1 : Fin jV =>
                (dZ h2).qC (Fin.castAdd jY i1) && Qstar i1 x) := by
            rw [← finsetXor_xor]
            apply finsetXor_congr rfl
            intro i1 _
            generalize (dZ h2).qC (Fin.castAdd jY i1) = c, Qstar i1 x = a, Qstar i1 (A x) = b
            cases c <;> cases a <;> cases b <;> rfl
          generalize finsetXor Finset.univ (fun i1 : Fin jV =>
              (dZ h2).qC (Fin.castAdd jY i1) && Qstar i1 (A x)) = s1 at hcancel ⊢
          generalize finsetXor Finset.univ (fun i1 : Fin jV =>
              (dZ h2).qC (Fin.castAdd jY i1) && xor (Qstar i1 x) (Qstar i1 (A x))) = sE at hcancel ⊢
          generalize finsetXor Finset.univ (fun i1 : Fin jV =>
              (dZ h2).qC (Fin.castAdd jY i1) && Qstar i1 x) = s2 at hcancel ⊢
          generalize finsetXor Finset.univ (fun i2 : Fin jY =>
              (dZ h2).qC (Fin.natAdd jV i2) && Y i2 (A x)) = sY
          generalize (dZ h2).D (fun b => dotF2 (T b) (A x)) = sD
          rw [← hcancel]
          cases s1 <;> cases sE <;> cases sY <;> cases sD <;> rfl
        rw [normCompDeriv_shift (Z' h2) x, hZ'one, hncZ', hrhs]
  have hfix_tuple : ∀ x : Cube n, A x = x →
      (fun b => dotF2 (T' b) x) = (fun b => dotF2 (T b) x) ∧
      (fun i => Qall' i x) = (fun i => Qall i x) ∧
      (fun h => Call' h x) = (fun h => Call h x) := by
    intro x hx
    refine ⟨funext fun b => by rw [dotF2_dualMap A hA_lin, hx], ?_, ?_⟩
    · funext i
      refine Fin.addCases (fun i1 => by simp [Qall', Qall])
        (fun i2 => by simp [Qall', Qall, Y', hx]) i
    · funext h
      refine Fin.addCases (fun h1 => by simp [Call', Call]) (fun h2 => ?_) h
      have hEz0 : E_Z h2 x = false := by simp [E_Z, hx]
      simp [Call', Call, Z', hx, hEz0]
  let L' : Fin w → Cube n := fun a => dualMap A (comp.L a)
  let Q' : Fin j → BoolOp n := fun i => (σW_F.mapQ i).evalOn T' Qall'
  let C' : Fin t → BoolOp n := fun h => (σW_F.mapC h).evalOn T' Qall' Call'
  have hL'_eq : ∀ x : Cube n, (fun a => dotF2 (L' a) x) = σW_F.evalL (fun b => dotF2 (T' b) x) := by
    intro x
    funext a
    change dotF2 (dualMap A (comp.L a)) x = dotF2 (σW_F.mapL a) (fun b => dotF2 (dualMap A (T b)) x)
    rw [dotF2_dualMap A hA_lin, hσWF.1 a, dotF2_linSum, dotF2_comm]
    congr 1
    funext b
    exact (dotF2_dualMap A hA_lin (T b) x).symm
  have hQ'_one : ∀ i, Q' i vOne = comp.Q i vOne := fun i => by
    have h1 := hfix_tuple vOne hA_one
    change (σW_F.mapQ i).evalFormal (fun b => dotF2 (T' b) vOne) (fun l => Qall' l vOne) = comp.Q i vOne
    rw [h1.1, h1.2.1]
    exact (hσWF.2.1 i vOne).symm
  have hC'_one : ∀ h, C' h vOne = comp.C h vOne := fun h => by
    have h1 := hfix_tuple vOne hA_one
    change (σW_F.mapC h).evalFormal (fun b => dotF2 (T' b) vOne) (fun l => Qall' l vOne)
      (fun r => Call' r vOne) = comp.C h vOne
    rw [h1.1, h1.2.1, h1.2.2]
    exact (hσWF.2.2 h vOne).symm
  let comp' : ClosedCubicPres w j t P := {
    L := L'
    Q := Q'
    C := C'
    dec := comp.dec
    Q_norm := fun i => ⟨(σW_F.mapQ i).evalOn_vZero T' Qall' (fun l => (hQall'_norm l).1),
      (σW_F.mapQ i).evalOn_deg T' Qall' (fun l => (hQall'_norm l).2)⟩
    C_norm := fun h => ⟨(σW_F.mapC h).evalOn_vZero T' Qall' Call'
      (fun l => (hQall'_norm l).1) (fun r => (hCall'_norm r).1),
      (σW_F.mapC h).evalOn_deg T' Qall' Call'
      (fun l => (hQall'_norm l).2) (fun r => (hCall'_norm r).2)⟩
    Q_closed := fun i => by
      obtain ⟨c, hc⟩ := comp.Q_closed i
      refine ⟨c, fun x => ?_⟩
      obtain ⟨z, hzL, hzQ, hzC⟩ := hSurj (fun b => dotF2 (T' b) x) (fun l => Qall' l x) (fun r => Call' r x)
      have horig := hc z
      unfold normCompDeriv at horig ⊢
      rw [hQ'_one i]
      have h1 : Q' i (vAdd vOne x) = comp.Q i (vAdd vOne z) := by
        change (σW_F.mapQ i).evalFormal (fun b => dotF2 (T' b) (vAdd vOne x))
          (fun l => Qall' l (vAdd vOne x)) = comp.Q i (vAdd vOne z)
        rw [(hτ_new x).1, (hτ_new x).2.1, ← hzL, ← hzQ, ← (hτ_orig z).1, ← (hτ_orig z).2.1]
        exact (hσWF.2.1 i (vAdd vOne z)).symm
      have h2 : Q' i x = comp.Q i z := by
        change (σW_F.mapQ i).evalFormal (fun b => dotF2 (T' b) x) (fun l => Qall' l x) = comp.Q i z
        rw [← hzL, ← hzQ]
        exact (hσWF.2.1 i z).symm
      have h3 : (fun a => dotF2 (L' a) x) = (fun a => dotF2 (comp.L a) z) := by
        rw [hL'_eq x, ← hzL, FormalSubst.sound_evalL hσWF z]
      rw [h1, h2]
      refine horig.trans ?_
      exact finsetXor_congr rfl fun a _ => by rw [congrFun h3 a]
    C_closed := fun h => by
      obtain ⟨a, D, hDdeg, hDeq⟩ := comp.C_closed h
      refine ⟨a, D, hDdeg, fun x => ?_⟩
      obtain ⟨z, hzL, hzQ, hzC⟩ := hSurj (fun b => dotF2 (T' b) x) (fun l => Qall' l x) (fun r => Call' r x)
      have horig := hDeq z
      unfold normCompDeriv at horig ⊢
      rw [hC'_one h]
      have h1 : C' h (vAdd vOne x) = comp.C h (vAdd vOne z) := by
        change (σW_F.mapC h).evalFormal (fun b => dotF2 (T' b) (vAdd vOne x))
          (fun l => Qall' l (vAdd vOne x)) (fun r => Call' r (vAdd vOne x)) = comp.C h (vAdd vOne z)
        rw [(hτ_new x).1, (hτ_new x).2.1, (hτ_new x).2.2, ← hzL, ← hzQ, ← hzC,
          ← (hτ_orig z).1, ← (hτ_orig z).2.1, ← (hτ_orig z).2.2]
        exact (hσWF.2.2 h (vAdd vOne z)).symm
      have h2 : C' h x = comp.C h z := by
        change (σW_F.mapC h).evalFormal (fun b => dotF2 (T' b) x) (fun l => Qall' l x)
          (fun r => Call' r x) = comp.C h z
        rw [← hzL, ← hzQ, ← hzC]
        exact (hσWF.2.2 h z).symm
      have h3 : (fun b => dotF2 (L' b) x) = (fun b => dotF2 (comp.L b) z) := by
        rw [hL'_eq x, ← hzL, FormalSubst.sound_evalL hσWF z]
      have h4 : (fun i => Q' i x) = (fun i => comp.Q i z) := funext fun i => by
        change (σW_F.mapQ i).evalFormal (fun b => dotF2 (T' b) x) (fun l => Qall' l x) = comp.Q i z
        rw [← hzL, ← hzQ]; exact (hσWF.2.1 i z).symm
      rw [h1, h2, h3]
      refine horig.trans ?_
      congr 1
      exact finsetXor_congr rfl fun i _ => by rw [congrFun h4 i]
    eval_eq := fun x => by
      obtain ⟨z, hzL, hzQ, hzC⟩ := hSurj (fun b => dotF2 (T' b) x) (fun l => Qall' l x) (fun r => Call' r x)
      have hPz : P x = P z := by
        rw [hdecRef_eval x, hdecRef_eval z]
        congr 1
        · have h1 := hV_from_T' x
          rw [← hzL, FormalSubst.sound_evalL hσVF z] at h1
          exact h1.symm
        · funext i
          have := congrFun hzQ (Fin.castAdd jY i)
          simpa [Qall, Qall'] using this.symm
        · funext h
          have := congrFun hzC (Fin.castAdd tZ h)
          simpa [Call, Call'] using this.symm
      rw [hPz, comp.eval_eq z]
      congr 1
      · rw [hL'_eq x, ← hzL, FormalSubst.sound_evalL hσWF z]
      · funext i
        change comp.Q i z = (σW_F.mapQ i).evalFormal (fun b => dotF2 (T' b) x) (fun l => Qall' l x)
        rw [← hzL, ← hzQ]; exact hσWF.2.1 i z
      · funext h
        change comp.C h z = (σW_F.mapC h).evalFormal (fun b => dotF2 (T' b) x) (fun l => Qall' l x)
          (fun r => Call' r x)
        rw [← hzL, ← hzQ, ← hzC]; exact hσWF.2.2 h z
  }
  refine ⟨comp', rfl, fun x hx => ?_⟩
  have hfx := hfix_tuple x hx
  refine ⟨fun i => ?_, fun h => ?_⟩
  · change (σW_F.mapQ i).evalFormal (fun b => dotF2 (T' b) x) (fun l => Qall' l x) = comp.Q i x
    rw [hfx.1, hfx.2.1]
    exact (hσWF.2.1 i x).symm
  · change (σW_F.mapC h).evalFormal (fun b => dotF2 (T' b) x) (fun l => Qall' l x)
      (fun r => Call' r x) = comp.C h x
    rw [hfx.1, hfx.2.1, hfx.2.2]
    exact (hσWF.2.2 h x).symm

/-- **Lemma 4.2 (`lem:transport`, Transport at fixed slot counts, 100% unconditional)**:
From an initial closed presentation of counts `(w0, j0, t0)` and a competitor size bound `b`,
there exists a uniform bound `Wref` and a reference linear space `V` (`wV ≤ Wref`, independent)
such that every competitor `(W, Q, C)` with `w + j + t ≤ b` and every linear map `A : 𝔽₂^n → 𝔽₂^n`
satisfying `A vOne = vOne` and `A^*|_V = id` yields a presentation of `P` with linear list `A^* W`
and the same counts `(w, j, t)`, agreeing with the competitor on all fixed points of `A`. -/
theorem lem_transport (w0 j0 t0 b : ℕ) :
    ∃ Wref : ℕ, ∀ (n : ℕ), 1 ≤ n → ∀ (P : BoolOp n),
      ClosedCubicPres w0 j0 t0 P →
      ∃ (wV : ℕ) (V : Fin wV → Cube n),
        wV ≤ Wref ∧ Independent (List.ofFn V) ∧
        ∀ (w j t : ℕ), w + j + t ≤ b →
          ∀ (comp : ClosedCubicPres w j t P) (A : Cube n → Cube n),
            IsLinearMap A → A vOne = vOne →
            (∀ a : Fin wV, dualMap A (V a) = V a) →
            ∃ comp' : ClosedCubicPres w j t P,
              comp'.L = (fun a => dualMap A (comp.L a)) ∧
              (∀ x, A x = x →
                (∀ i, comp'.Q i x = comp.Q i x) ∧
                (∀ h, comp'.C h x = comp.C h x)) := by
  classical
  refine ⟨maxSize (refThresh b) t0 j0 w0, ?_⟩
  intro n hn P pres0
  obtain ⟨w0', L0', M0, hw0', hL0'ind, _, hM0⟩ := compress_rows pres0.L
  let σ0 : FormalSubst w0 j0 t0 w0' j0 t0 := {
    mapL := M0
    mapQ := quadVar
    mapC := cubicVar
  }
  have hσ0 : σ0.Sound pres0.L pres0.Q pres0.C L0' pres0.Q pres0.C :=
    ⟨hM0, fun i x => by simp [σ0, QuadExpr.evalOn, quadVar_evalFormal],
     fun h x => by simp [σ0, CubicExpr.evalOn, cubicVar_evalFormal]⟩
  let tup0 : SplitTuple n w0' 0 j0 0 t0 Fin.elim0 Fin.elim0 := {
    L := L0'
    Q2 := pres0.Q
    C2 := pres0.C
    L_ind := hL0'ind
    Q2_norm := pres0.Q_norm
    C2_norm := pres0.C_norm
    Q1_closed := fun i => i.elim0
    Q2_closed := fun i => lift_lin_closed hM0 (pres0.Q_closed i)
    C1_closed := fun h => h.elim0
    C2_closed := fun h => by
      obtain ⟨e, he⟩ := closedCubicPres_C_quadExpr pres0 h
      let e0 : QuadExpr w0' (0 + j0) := {
        qC := fun i => (e.subst σ0).qC ⟨i.val, by omega⟩
        D := (e.subst σ0).D
        D_zero := (e.subst σ0).D_zero
        D_deg := (e.subst σ0).D_deg
      }
      refine ⟨e0, fun x => ?_⟩
      rw [he x]
      change e.evalFormal (fun a => dotF2 (pres0.L a) x) (fun i => pres0.Q i x) = _
      have hs := QuadExpr.subst_evalFormal σ0 e (fun b => dotF2 (L0' b) x) (fun i => pres0.Q i x)
      rw [FormalSubst.sound_evalL hσ0 x] at hs
      have hqv : σ0.evalQ (fun b => dotF2 (L0' b) x) (fun i => pres0.Q i x) = fun i => pres0.Q i x :=
        funext fun i => by simp [σ0, FormalSubst.evalQ, quadVar_evalFormal]
      rw [hqv] at hs
      rw [← hs]
      simp only [QuadExpr.evalOn, QuadExpr.evalFormal, e0]
      congr 1
      rw [finsetXor_zero_add]
      exact (finsetXor_congr rfl fun i _ => by simp).symm
  }
  have h0_bound : refThresh b (maxSize (refThresh b) (0 + t0) (0 + j0) w0') ≤
      refThresh b (maxSize (refThresh b) t0 j0 w0) :=
    refThresh_mono b (by simpa only [Nat.zero_add] using maxSize_mono_jw (refThresh_mono b) t0 le_rfl hw0')
  obtain ⟨wV, jV, tV, tupV, σV, hvSz, hσV, hVQR, hVCR⟩ :=
    regularizeSplit (refThresh_mono b)
      (Q1 := (Fin.elim0 : Fin 0 → BoolOp n)) (C1 := (Fin.elim0 : Fin 0 → BoolOp n))
      (fun i => i.elim0) (fun h => h.elim0)
      (fun _ ⟨i, _⟩ => i.elim0) (fun _ ⟨h, _⟩ => h.elim0)
      t0 j0 w0' tup0 h0_bound
  have hwV_le : wV ≤ maxSize (refThresh b) t0 j0 w0 := by
    have h1 : maxSize (refThresh b) (0 + t0) (0 + j0) w0' ≤ maxSize (refThresh b) t0 j0 w0 := by
      simpa only [Nat.zero_add] using maxSize_mono_jw (refThresh_mono b) t0 le_rfl hw0'
    omega
  let V : Fin wV → Cube n := tupV.L
  let Qstar : Fin jV → BoolOp n := tupV.Q2
  let Cstar : Fin tV → BoolOp n := tupV.C2
  let vStar : ℕ := wV + jV + tV
  have hQstar_prot : ∀ lam : Fin jV → Bool, (∃ i, lam i = true) →
      ∀ r < refThresh b vStar, ¬ HasPartitionRankLe r (combPolar2 Qstar lam) := by
    intro lam ⟨i, hi⟩ r hr hpr
    let lam' : Fin (0 + jV) → Bool := fun j => lam ⟨j.val, by omega⟩
    have h1 : combPolar2 (Fin.append Fin.elim0 Qstar) lam' = combPolar2 Qstar lam := by
      funext xs; unfold combPolar2
      rw [finsetXor_zero_add]
      exact finsetXor_congr rfl fun j _ => by simp [lam']
    rw [← h1] at hpr
    have hv' : vStar = wV + (0 + jV) + (0 + tV) := by omega
    rw [hv'] at hr
    exact hVQR lam' ⟨⟨i.val, by omega⟩, by simpa [lam'] using hi⟩ r hr hpr
  have hCstar_prot : ∀ mu : Fin tV → Bool, (∃ h, mu h = true) →
      ∀ r < refThresh b vStar, ¬ HasSliceRankLe r (combPolar3 Cstar mu) := by
    intro mu ⟨h, hh⟩ r hr hsr
    let mu' : Fin (0 + tV) → Bool := fun j => mu ⟨j.val, by omega⟩
    have h1 : combPolar3 (Fin.append Fin.elim0 Cstar) mu' = combPolar3 Cstar mu := by
      funext xs; unfold combPolar3
      rw [finsetXor_zero_add]
      exact finsetXor_congr rfl fun j _ => by simp [mu']
    rw [← h1] at hsr
    have hv' : vStar = wV + (0 + jV) + (0 + tV) := by omega
    rw [hv'] at hr
    exact hVCR mu' ⟨⟨h.val, by omega⟩, by simpa [mu'] using hh⟩ r hr hsr
  let padQ0 (qv : Cube jV) : Cube (0 + jV) := fun i => qv ⟨i.val, by omega⟩
  let padC0 (cv : Cube tV) : Cube (0 + tV) := fun h => cv ⟨h.val, by omega⟩
  let unpadQ0 (qv : Cube (0 + j0)) : Cube j0 := fun i => qv (Fin.natAdd 0 i)
  let unpadC0 (cv : Cube (0 + t0)) : Cube t0 := fun h => cv (Fin.natAdd 0 h)
  let decRef (lv : Cube wV) (qv : Cube jV) (cv : Cube tV) : Bool :=
    pres0.dec (σ0.evalL (σV.evalL lv))
      (unpadQ0 (σV.evalQ lv (padQ0 qv)))
      (unpadC0 (σV.evalC lv (padQ0 qv) (padC0 cv)))
  have hdecRef_eval : ∀ x : Cube n,
      P x = decRef (fun a => dotF2 (V a) x) (fun i => Qstar i x) (fun h => Cstar h x) := by
    intro x
    rw [pres0.eval_eq x]
    unfold decRef
    have hQeq : padQ0 (fun i => Qstar i x) = fun i => Fin.append Fin.elim0 Qstar i x := by
      funext i; refine Fin.addCases (fun i0 => i0.elim0) (fun i2 => by simp [padQ0]) i
    have hCeq : padC0 (fun h => Cstar h x) = fun h => Fin.append Fin.elim0 Cstar h x := by
      funext h; refine Fin.addCases (fun h0 => h0.elim0) (fun h2 => by simp [padC0]) h
    have hL1 : σV.evalL (fun a => dotF2 (V a) x) = fun b => dotF2 (L0' b) x := FormalSubst.sound_evalL hσV x
    have hL2 : σ0.evalL (fun b => dotF2 (L0' b) x) = fun a => dotF2 (pres0.L a) x := FormalSubst.sound_evalL hσ0 x
    have hQ1 : unpadQ0 (σV.evalQ (fun a => dotF2 (V a) x) (padQ0 (fun i => Qstar i x))) =
        fun i => pres0.Q i x := by
      funext i
      rw [hQeq]
      have hs := hσV.2.1 (Fin.natAdd 0 i) x
      rw [Fin.append_right] at hs
      exact hs.symm
    have hC1 : unpadC0 (σV.evalC (fun a => dotF2 (V a) x) (padQ0 (fun i => Qstar i x))
        (padC0 (fun h => Cstar h x))) = fun h => pres0.C h x := by
      funext h
      rw [hQeq, hCeq]
      have hs := hσV.2.2 (Fin.natAdd 0 h) x
      rw [Fin.append_right] at hs
      exact hs.symm
    rw [hL1, hL2, hQ1, hC1]
  have hCstar_cl : ∀ h : Fin tV, ∃ e : QuadExpr wV jV,
      ∀ x, normCompDeriv (Cstar h) x = e.evalOn V Qstar x := by
    intro h
    obtain ⟨e, he⟩ := tupV.C2_closed h
    refine ⟨⟨fun i => e.qC (Fin.natAdd 0 i), e.D, e.D_zero, e.D_deg⟩, fun x => ?_⟩
    rw [he x]
    simp only [QuadExpr.evalOn, QuadExpr.evalFormal]
    congr 1
    rw [finsetXor_zero_add]
    exact finsetXor_congr rfl fun i _ => by rw [Fin.append_right]
  choose dQstar hdQstar using tupV.Q2_closed
  choose dCstar hdCstar using hCstar_cl
  exact ⟨wV, V, hwV_le, tupV.L_ind, fun w j t hcomp_sz comp A hA_lin hA_one hA_fixV =>
    transport_from_ref hn V Qstar Cstar tupV.Q2_norm tupV.C2_norm hQstar_prot hCstar_prot
      decRef hdecRef_eval dQstar hdQstar dCstar hdCstar hcomp_sz comp A hA_lin hA_one hA_fixV⟩

end PCSP45.CubicFactors
