module

public import PCSP45.SpecGate
public import PCSP45.Contracts
public import PCSP45.F2Core
public import PCSP45.CubicFactors.ShortOdd
public import PCSP45.CubicFactors.Transport
public import PCSP45.CubicFactors.MinimumSpaces

@[expose] public section

/-!
# Section 4.3 (Conclusion): Cap Table, Profile Minimization, and Theorem 1.1 (`th:cubic`)

This module constructs the descending lexicographic cap table for `(t, j)`, regularizes
in-range presentations to minimize `(t, j, w)`, proves monotonicity and equal-profile
preservation under minors, marks `supp(α_W) ∪ supp(v_W)` across all minimum regular spaces,
and establishes Theorem 1.1 (`th_cubic : ThCubicStmt`).
-/

namespace PCSP45.CubicFactors

open PCSP45.SpecGate PCSP45.Contracts PCSP45.F2Core

/-! ## 1. Initial Presentation, Minor Pullback, and Presentation Elimination Steps -/

/-- Build an initial `ClosedCubicPres m m m P` from `HasBoundedDegFactors 3 m P` by normalizing
the `m` cubics, adjoining their normalized complement derivatives `∂C_h` as quadratics, and
adjoining the polar covectors of `∂Q_h` as linear rows. -/
theorem initClosedPres {m n : ℕ} {P : BoolOp n} (h : HasBoundedDegFactors 3 m P) :
    Nonempty (ClosedCubicPres m m m P) := by
  classical
  obtain ⟨F, dec, hFdeg, hFeq⟩ := h
  let C : Fin m → BoolOp n := fun h x => xor (F h x) (F h vZero)
  have hCnorm : ∀ h, C h vZero = false ∧ HasDegLe 3 (C h) := fun h =>
    ⟨by simp [C], degree_add (hFdeg h) (degree_const _)⟩
  let Q : Fin m → BoolOp n := fun h => normCompDeriv (C h)
  have hQnorm : ∀ h, Q h vZero = false ∧ HasDegLe 2 (Q h) := fun h =>
    ⟨normCompDeriv_vZero (C h) (hCnorm h).1, degree_normCompDeriv (hCnorm h).2⟩
  choose L hL using fun h : Fin m => exists_quad_polar_covector (hQnorm h).1 (hQnorm h).2
  refine ⟨{
    L := L
    Q := Q
    C := C
    dec := fun _ _ cv => dec (fun h => xor (cv h) (F h vZero))
    Q_norm := hQnorm
    C_norm := hCnorm
    Q_closed := fun i => ⟨stdBasis i, fun x => by
      rw [hL i x]
      exact (dotF2_stdBasis_left i (fun a => dotF2 (L a) x)).symm⟩
    C_closed := fun h => ⟨stdBasis h, fun _ => false, degree_const false, fun x => by
      change Q h x = xor (dotF2 (stdBasis h) (fun i => Q i x)) false
      rw [dotF2_stdBasis_left, Bool.xor_false]⟩
    eval_eq := fun x => by
      rw [hFeq x]
      congr 1
      funext h
      simp [C]
  }⟩

/-- Pull back a `ClosedCubicPres` along a minor substitution `π : Fin n → Fin p`. -/
def minorPres {n p w j t : ℕ} {P : BoolOp n}
    (pres : ClosedCubicPres w j t P) (π : Fin n → Fin p) :
    ClosedCubicPres w j t (minor P π) where
  L := fun a => dualMap (pullback π) (pres.L a)
  Q := fun i => minor (pres.Q i) π
  C := fun h => minor (pres.C h) π
  dec := pres.dec
  Q_norm := fun i => ⟨(pres.Q_norm i).1, degree_minor (pres.Q_norm i).2 π⟩
  C_norm := fun h => ⟨(pres.C_norm h).1, degree_minor (pres.C_norm h).2 π⟩
  Q_closed := fun i => by
    obtain ⟨c, hc⟩ := pres.Q_closed i
    refine ⟨c, fun y => ?_⟩
    have hlin : IsLinearMap (pullback π) := fun _ _ => rfl
    rw [normCompDeriv_minor, hc (pullback π y)]
    exact finsetXor_congr rfl fun a _ => by rw [dotF2_dualMap (pullback π) hlin]
  C_closed := fun h => by
    obtain ⟨a, D, hDdeg, hDeq⟩ := pres.C_closed h
    refine ⟨a, D, hDdeg, fun y => ?_⟩
    have hlin : IsLinearMap (pullback π) := fun _ _ => rfl
    rw [normCompDeriv_minor, hDeq (pullback π y)]
    congr 2
    funext b
    exact (dotF2_dualMap (pullback π) hlin (pres.L b) y).symm
  eval_eq := fun y => by
    have hlin : IsLinearMap (pullback π) := fun _ _ => rfl
    change P (pullback π y) = _
    rw [pres.eval_eq (pullback π y)]
    congr 1
    funext b
    exact (dotF2_dualMap (pullback π) hlin (pres.L b) y).symm

/-- Eliminate one quadratic slot from a `ClosedCubicPres w (j + 1) t P` when a nonzero combination
of its quadratic polars has global matrix rank `≤ r`. -/
private theorem elimQuadPres {n w j t r : ℕ} {P : BoolOp n}
    (pres : ClosedCubicPres w (j + 1) t P)
    (lam : Fin (j + 1) → Bool) (k : Fin (j + 1)) (hk : lam k = true)
    (hr : HasPartitionRankLe r (combPolar2 pres.Q lam)) :
    Nonempty (ClosedCubicPres (w + (r + 1)) j t P) := by
  let q := combBoolOp pres.Q lam
  have hq0 : q vZero = false := combBoolOp_vZero (fun i => (pres.Q_norm i).1) lam
  have hqdeg : HasDegLe 2 q := hasDegLe_combBoolOp (fun i => (pres.Q_norm i).2) lam
  have hqpr : HasPartitionRankLe r (polar 2 q) := by rwa [polar2_combBoolOp]
  obtain ⟨M, q', hq'deg, hq'0, hq'eq⟩ := quadratic_elimination hqdeg hqpr
  let L' : Fin (w + (r + 1)) → Cube n := Fin.append pres.L M
  let Q' : Fin j → BoolOp n := fun i' => pres.Q (k.succAbove i')
  let qkExpr (lv : Cube (w + (r + 1))) (qv : Cube j) : Bool :=
    xor (finsetXor Finset.univ (fun i' : Fin j => lam (k.succAbove i') && qv i'))
        (q' (fun s => lv (Fin.natAdd w s)))
  have hqk_eq : ∀ x : Cube n,
      pres.Q k x = qkExpr (fun a => dotF2 (L' a) x) (fun i' => Q' i' x) := by
    intro x
    have h1 := hq'eq x
    change finsetXor Finset.univ (fun i => lam i && pres.Q i x) = _ at h1
    rw [finsetXor_succAbove k, hk, Bool.true_and] at h1
    have hbool : ∀ a b c : Bool, xor a b = c → a = xor b c := by decide
    have h2 := hbool _ _ _ h1
    simpa only [qkExpr, Q', L', Fin.append_right] using h2
  let insQ (lv : Cube (w + (r + 1))) (qv : Cube j) : Cube (j + 1) :=
    Fin.succAboveCases k (qkExpr lv qv) qv
  refine ⟨{
    L := L'
    Q := Q'
    C := pres.C
    dec := fun lv qv cv => pres.dec (fun a => lv (Fin.castAdd (r + 1) a)) (insQ lv qv) cv
    Q_norm := fun i' => pres.Q_norm (k.succAbove i')
    C_norm := pres.C_norm
    Q_closed := fun i' => by
      obtain ⟨c, hc⟩ := pres.Q_closed (k.succAbove i')
      refine ⟨Fin.append c (fun _ => false), fun x => ?_⟩
      rw [hc x]
      have hfn : (fun a : Fin (w + (r + 1)) => Fin.append c (fun _ => false) a && dotF2 (L' a) x) =
          Fin.append (fun a => c a && dotF2 (pres.L a) x) (fun _ => false) := by
        funext a; refine Fin.addCases (fun a1 => by simp [L']) (fun a2 => by simp) a
      rw [hfn, finsetXor_append, finsetXor_false, Bool.xor_false]
    C_closed := fun h => by
      obtain ⟨a, D, hDdeg, hDeq⟩ := pres.C_closed h
      let a' : Fin j → Bool := fun i' =>
        xor (a (k.succAbove i')) (a k && lam (k.succAbove i'))
      let projL : Cube (w + (r + 1)) → Cube w := fun lv b => lv (Fin.castAdd (r + 1) b)
      let projM : Cube (w + (r + 1)) → Cube (r + 1) := fun lv s => lv (Fin.natAdd w s)
      let D' : BoolOp (w + (r + 1)) := fun lv =>
        xor (a k && q' (projM lv)) (D (projL lv))
      have hD'deg : HasDegLe 2 D' := by
        apply degree_add
        · cases hak : a k
          · simpa [hak] using (degree_const (m := w + (r + 1)) (d := 2) false)
          · simpa [hak] using degree_linear_comp hq'deg projM (fun _ _ => rfl)
        · exact degree_linear_comp hDdeg projL (fun _ _ => rfl)
      refine ⟨a', D', hD'deg, fun x => ?_⟩
      rw [hDeq x, finsetXor_succAbove k, hqk_eq x]
      simp only [a', D', qkExpr, projL, projM, Q', L', Fin.append_left, Fin.append_right]
      have h1 : finsetXor Finset.univ (fun i' : Fin j =>
          xor (a (k.succAbove i')) (a k && lam (k.succAbove i')) && pres.Q (k.succAbove i') x) =
          xor (finsetXor Finset.univ (fun i' : Fin j => a (k.succAbove i') && pres.Q (k.succAbove i') x))
              (a k && finsetXor Finset.univ (fun i' : Fin j => lam (k.succAbove i') && pres.Q (k.succAbove i') x)) := by
        rw [← finsetXor_and_const_left, ← finsetXor_xor]
        exact finsetXor_congr rfl fun i' _ => by
          rw [Bool.and_xor_distrib_right, Bool.and_assoc]
      rw [h1]
      generalize a k = ak
      generalize finsetXor Finset.univ (fun i' : Fin j => lam (k.succAbove i') && pres.Q (k.succAbove i') x) = sL
      generalize q' (fun s => dotF2 (M s) x) = sM
      generalize finsetXor Finset.univ (fun i' : Fin j => a (k.succAbove i') && pres.Q (k.succAbove i') x) = sA
      generalize D (fun b => dotF2 (pres.L b) x) = sD
      cases ak <;> cases sL <;> cases sM <;> cases sA <;> cases sD <;> rfl
    eval_eq := fun x => by
      rw [pres.eval_eq x]
      congr 1
      · funext a; simp [L']
      · funext i
        refine Fin.succAboveCases k ?_ (fun i' => ?_) i
        · simpa [insQ] using hqk_eq x
        · simp [insQ, Q']
  }⟩

/-- Eliminate one cubic slot from a `ClosedCubicPres w j (t + 1) P` when a nonzero combination
of its cubic polars has global slice rank `≤ r`. -/
private theorem elimCubicPres {n w j t r : ℕ} {P : BoolOp n}
    (pres : ClosedCubicPres w j (t + 1) P)
    (mu : Fin (t + 1) → Bool) (k : Fin (t + 1)) (hk : mu k = true)
    (hr : HasSliceRankLe r (combPolar3 pres.C mu)) :
    Nonempty (ClosedCubicPres (w + (r + (r + 1))) (j + (r + 1)) t P) := by
  classical
  let c := combBoolOp pres.C mu
  have hc0 : c vZero = false := combBoolOp_vZero (fun h => (pres.C_norm h).1) mu
  have hcdeg : HasDegLe 3 c := hasDegLe_combBoolOp (fun h => (pres.C_norm h).2) mu
  have hcsr : HasSliceRankLe r (polar 3 c) := by rwa [polar3_combBoolOp]
  obtain ⟨q0, M, qs, hq0deg, hq0z, hqsdeg, hceq⟩ := cubic_slice_elimination hcdeg hcsr
  let qNorm : Fin (r + 1) → BoolOp n := Fin.cons q0 (fun s x => xor (qs s x) (qs s vZero))
  have hqNorm : ∀ u : Fin (r + 1), qNorm u vZero = false ∧ HasDegLe 2 (qNorm u) := by
    intro u
    refine Fin.cases ⟨hq0z hc0, hq0deg⟩ (fun s => ?_) u
    exact ⟨by simp [qNorm], degree_add (hqsdeg s) (degree_const _)⟩
  choose uPol huPol using fun u : Fin (r + 1) =>
    exists_quad_polar_covector (hqNorm u).1 (hqNorm u).2
  let L' : Fin (w + (r + (r + 1))) → Cube n := Fin.append pres.L (Fin.append M uPol)
  let Q' : Fin (j + (r + 1)) → BoolOp n := Fin.append pres.Q qNorm
  let C' : Fin t → BoolOp n := fun h' => pres.C (k.succAbove h')
  let ckExpr (lv : Cube (w + (r + (r + 1)))) (qv : Cube (j + (r + 1))) (cv : Cube t) : Bool :=
    xor (finsetXor Finset.univ (fun h' : Fin t => mu (k.succAbove h') && cv h'))
        (xor (qv (Fin.natAdd j 0))
             (finsetXor Finset.univ (fun s : Fin r =>
               lv (Fin.natAdd w (Fin.castAdd (r + 1) s)) &&
               xor (qv (Fin.natAdd j s.succ)) (qs s vZero))))
  have hck_eq : ∀ x : Cube n,
      pres.C k x = ckExpr (fun a => dotF2 (L' a) x) (fun i => Q' i x) (fun h' => C' h' x) := by
    intro x
    have h1 := hceq x
    change finsetXor Finset.univ (fun h => mu h && pres.C h x) = _ at h1
    rw [finsetXor_succAbove k, hk, Bool.true_and] at h1
    have hbool : ∀ a b d : Bool, xor a b = d → a = xor b d := by decide
    rw [hbool _ _ _ h1]
    simp only [ckExpr, L', Q', C', qNorm, Fin.append_right, Fin.append_left, Fin.cons_zero, Fin.cons_succ]
    congr 2
    exact finsetXor_congr rfl fun s _ => by simp
  let insC lv qv cv : Cube (t + 1) := Fin.succAboveCases k (ckExpr lv qv cv) cv
  refine ⟨{
    L := L'
    Q := Q'
    C := C'
    dec := fun lv qv cv => pres.dec (fun a => lv (Fin.castAdd _ a))
      (fun i => qv (Fin.castAdd _ i)) (insC lv qv cv)
    Q_norm := fun i => Fin.addCases (fun i1 => by simpa [Q'] using pres.Q_norm i1)
      (fun u => by simpa [Q'] using hqNorm u) i
    C_norm := fun h' => pres.C_norm (k.succAbove h')
    Q_closed := fun i => by
      refine Fin.addCases (fun i1 => ?_) (fun u => ?_) i
      · obtain ⟨cl, hcl⟩ := pres.Q_closed i1
        refine ⟨Fin.append cl (fun _ => false), fun x => ?_⟩
        simp only [Q', Fin.append_left, hcl x]
        have hfn : (fun a : Fin (w + (r + (r + 1))) => Fin.append cl (fun _ => false) a && dotF2 (L' a) x) =
            Fin.append (fun a => cl a && dotF2 (pres.L a) x) (fun _ => false) := by
          funext a; refine Fin.addCases (fun a1 => by simp [L']) (fun a2 => by simp) a
        rw [hfn, finsetXor_append, finsetXor_false, Bool.xor_false]
      · refine ⟨stdBasis (Fin.natAdd w (Fin.natAdd r u)), fun x => ?_⟩
        simp only [Q', Fin.append_right, huPol u x]
        change dotF2 (uPol u) x = dotF2 (stdBasis (Fin.natAdd w (Fin.natAdd r u))) (fun a => dotF2 (L' a) x)
        rw [dotF2_stdBasis_left]
        simp [L']
    C_closed := fun h' => by
      obtain ⟨a, D, hDdeg, hDeq⟩ := pres.C_closed (k.succAbove h')
      let projL : Cube (w + (r + (r + 1))) → Cube w := fun lv b => lv (Fin.castAdd _ b)
      refine ⟨Fin.append a (fun _ => false), fun lv => D (projL lv),
        degree_linear_comp hDdeg projL (fun _ _ => rfl), fun x => ?_⟩
      simp only [C', hDeq x, projL, L', Fin.append_left]
      congr 1
      have hfn : (fun i : Fin (j + (r + 1)) => Fin.append a (fun _ => false) i && Q' i x) =
          Fin.append (fun i1 => a i1 && pres.Q i1 x) (fun _ => false) := by
        funext i; refine Fin.addCases (fun i1 => by simp [Q']) (fun i2 => by simp) i
      rw [hfn, finsetXor_append, finsetXor_false, Bool.xor_false]
    eval_eq := fun x => by
      rw [pres.eval_eq x]
      congr 1
      · funext a; simp [L']
      · funext i; simp [Q']
      · funext h
        refine Fin.succAboveCases k ?_ (fun h' => ?_) h
        · simpa [insC] using hck_eq x
        · simp [insC, C']
  }⟩

/-! ## 2. Uniform Short-Odd & Minimum-Space Parameters and Descending Cap Table -/

open Classical in
private structure SlotParams (wCap j t r : ℕ) where
  B : ℕ
  R2 : ℕ
  R3 : ℕ
  Sbound : ℕ
  odd_ok : ∀ (n w : ℕ) (P : BoolOp n) (pres : ClosedCubicPres w j t P),
    w ≤ wCap →
    (∀ π : Fin n → Fin r, ¬ IsSymmetric (minor P π)) →
    IsRegularPres R2 R3 pres →
    ∃ α : Cube n, InSpan (List.ofFn pres.L) α ∧ dotF2 α vOne = true ∧ wt α ≤ B
  min_ok : ∀ (n : ℕ) (P : BoolOp n) (wMin : ℕ),
    wMin ≤ wCap →
    (∀ π : Fin n → Fin r, ¬ IsSymmetric (minor P π)) →
    (∀ w' < wMin, ∀ pres' : ClosedCubicPres w' j t P, ¬ IsRegularPres R2 R3 pres') →
    (Finset.univ.filter (fun W : Finset (Cube n) =>
      ∃ pres : ClosedCubicPres wMin j t P,
        IsRegularPres R2 R3 pres ∧ spanSet pres.L = W)).card ≤ Sbound

private theorem exists_short_odd_cap (hAR3 : DisjointSubtensorARHyp 3)
    (wCap j t r : ℕ) (hr3 : 3 ≤ r) (hrodd : r % 2 = 1) :
    ∃ B R2 R3 : ℕ, ∀ (n w : ℕ) (P : BoolOp n) (pres : ClosedCubicPres w j t P),
      w ≤ wCap →
      (∀ π : Fin n → Fin r, ¬ IsSymmetric (minor P π)) →
      IsRegularPres R2 R3 pres →
      ∃ α : Cube n, InSpan (List.ofFn pres.L) α ∧ dotF2 α vOne = true ∧ wt α ≤ B := by
  have haux : ∀ k : ℕ, ∃ B R2 R3 : ℕ, ∀ (n w : ℕ) (P : BoolOp n) (pres : ClosedCubicPres w j t P),
      w ≤ k →
      (∀ π : Fin n → Fin r, ¬ IsSymmetric (minor P π)) →
      (∀ lam : Fin j → Bool, (∃ i, lam i = true) →
        ∀ rk < R2, ¬ HasSubspacePRLe (List.ofFn pres.L) rk (combPolar2 pres.Q lam)) →
      (∀ mu : Fin t → Bool, (∃ h, mu h = true) →
        ∀ rk < R3, ¬ HasSubspacePRLe (List.ofFn pres.L) rk (combPolar3 pres.C mu)) →
      ∃ α : Cube n, InSpan (List.ofFn pres.L) α ∧ dotF2 α vOne = true ∧ wt α ≤ B := by
    intro k
    induction k with
    | zero =>
      obtain ⟨B, R2, R3, hspec⟩ := lem_short_odd_covector hAR3 0 j t r hr3 hrodd
      refine ⟨B, R2, R3, fun n w P pres hw hnosym hR2 hR3 => ?_⟩
      have hw0 : w = 0 := by omega
      subst hw0
      exact hspec n P pres hnosym hR2 hR3
    | succ k ih =>
      obtain ⟨B1, R21, R31, h1⟩ := ih
      obtain ⟨B2, R22, R32, h2⟩ := lem_short_odd_covector hAR3 (k + 1) j t r hr3 hrodd
      refine ⟨max B1 B2, max R21 R22, max R31 R32, fun n w P pres hw hnosym hR2 hR3 => ?_⟩
      by_cases hlt : w ≤ k
      · obtain ⟨α, hs, ho, hwt⟩ := h1 n w P pres hlt hnosym
          (fun lam hlam rk hrk => hR2 lam hlam rk (lt_of_lt_of_le hrk (le_max_left _ _)))
          (fun mu hmu rk hrk => hR3 mu hmu rk (lt_of_lt_of_le hrk (le_max_left _ _)))
        exact ⟨α, hs, ho, hwt.trans (le_max_left _ _)⟩
      · have hweq : w = k + 1 := by omega
        subst hweq
        obtain ⟨α, hs, ho, hwt⟩ := h2 n P pres hnosym
          (fun lam hlam rk hrk => hR2 lam hlam rk (lt_of_lt_of_le hrk (le_max_right _ _)))
          (fun mu hmu rk hrk => hR3 mu hmu rk (lt_of_lt_of_le hrk (le_max_right _ _)))
        exact ⟨α, hs, ho, hwt.trans (le_max_right _ _)⟩
  obtain ⟨B, R2, R3, hspec⟩ := haux wCap
  exact ⟨B, R2, R3, fun n w P pres hw hnosym hreg =>
    let hrks := isRegularPres_sound_ranks hreg
    hspec n w P pres hw hnosym hrks.1 hrks.2⟩

private noncomputable def getSlotParams (hAR3 : DisjointSubtensorARHyp 3)
    (r : ℕ) (hr3 : 3 ≤ r) (hrodd : r % 2 = 1) (wCap j t : ℕ) : SlotParams wCap j t r :=
  let hodd := exists_short_odd_cap hAR3 wCap j t r hr3 hrodd
  let B := hodd.choose
  let R2 := hodd.choose_spec.choose
  let R3 := hodd.choose_spec.choose_spec.choose
  let hodd_spec := hodd.choose_spec.choose_spec.choose_spec
  let hmin := lem_minimum_spaces wCap j t r B R2 R3 hr3 hodd_spec
  { B := B, R2 := R2, R3 := R3, Sbound := hmin.choose, odd_ok := hodd_spec, min_ok := hmin.choose_spec }

/-- Linear caps `wCapDown` for a fixed cubic count `t` starting at `wStart` for `j = jMax`
and descending `d = jMax - j` steps down to `j = 0`. -/
private noncomputable def wCapDown (hAR3 : DisjointSubtensorARHyp 3)
    (r : ℕ) (hr3 : 3 ≤ r) (hrodd : r % 2 = 1) (t jMax wStart : ℕ) : ℕ → ℕ
  | 0 => wStart
  | d + 1 =>
    let wp := wCapDown hAR3 r hr3 hrodd t jMax wStart d
    let sp := getSlotParams hAR3 r hr3 hrodd wp (jMax - d) t
    wp + (sp.R2 + 2 * wp + 1)

private theorem wCapDown_mono (hAR3 : DisjointSubtensorARHyp 3)
    (r : ℕ) (hr3 : 3 ≤ r) (hrodd : r % 2 = 1) (t jMax wStart : ℕ) :
    ∀ {d1 d2 : ℕ}, d1 ≤ d2 →
      wCapDown hAR3 r hr3 hrodd t jMax wStart d1 ≤ wCapDown hAR3 r hr3 hrodd t jMax wStart d2 := by
  intro d1 d2 hd
  induction hd with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (Nat.le_add_right _ _)

/-- Per-cubic-level `(jCap, wStart)` computed top-down by `s = m - t`. -/
private noncomputable def levelCap (hAR3 : DisjointSubtensorARHyp 3)
    (m r : ℕ) (hr3 : 3 ≤ r) (hrodd : r % 2 = 1) : ℕ → ℕ × ℕ
  | 0 => (m, m)
  | s + 1 =>
    let (jPrev, wStartPrev) := levelCap hAR3 m r hr3 hrodd s
    let tPrev := m - s
    let rC (j : Fin (jPrev + 1)) : ℕ :=
      let wj := wCapDown hAR3 r hr3 hrodd tPrev jPrev wStartPrev (jPrev - j.val)
      let sp := getSlotParams hAR3 r hr3 hrodd wj j.val tPrev
      milBound3 (sp.R3 + 1) + 3 * wj
    let jNext := jPrev + (Finset.univ.sup rC) + 1
    let wNext := Finset.univ.sup fun j : Fin (jPrev + 1) =>
      let wj := wCapDown hAR3 r hr3 hrodd tPrev jPrev wStartPrev (jPrev - j.val)
      wj + (rC j + (rC j + 1))
    (jNext, wNext)

/-! ## 3. Theorem 1.1 (`th:cubic`) -/

/-- Monotone descending sequence of `L + 1` naturals all `< L` must have an adjacent equality. -/
private theorem exists_adj_eq_of_antitone_lt (L : ℕ) (f : Fin (L + 1) → ℕ)
    (hlt : f 0 < L) (hanti : ∀ i : Fin L, f i.succ ≤ f i.castSucc) :
    ∃ i : Fin L, f i.succ = f i.castSucc := by
  by_contra hnone
  push Not at hnone
  have hdrop : ∀ k : ℕ, (hk : k ≤ L) → f ⟨k, by omega⟩ + k ≤ f 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      let idx : Fin L := ⟨k, by omega⟩
      have h1 := hanti idx
      have h2 := hnone idx
      have h3 := ih (by omega)
      have hlt' : f ⟨k + 1, by omega⟩ < f ⟨k, by omega⟩ := lt_of_le_of_ne h1 h2
      omega
  have hL := hdrop L le_rfl
  omega

/-- Core Theorem 1.1 on any minion whose operations have bounded cubic factors and no symmetric
`r`-ary minor (`r ≥ 3` odd). -/
private theorem th_cubic_no_sym (hAR3 : DisjointSubtensorARHyp 3)
    (m r : ℕ) (hr3 : 3 ≤ r) (hrodd : r % 2 = 1) :
    ∃ B L : ℕ, ∀ (ℱ : OpFamily),
      IsMinion ℱ →
      (∀ n f, ℱ n f → ∀ π : Fin n → Fin r, ¬ IsSymmetric (minor f π)) →
      (∀ n f, ℱ n f → HasBoundedDegFactors 3 m f) →
      HasBoundedAdjacentOverlap ℱ B L := by
  classical
  let jCap (t : ℕ) : ℕ := (levelCap hAR3 m r hr3 hrodd (m - t)).1
  let wStart (t : ℕ) : ℕ := (levelCap hAR3 m r hr3 hrodd (m - t)).2
  let wCap (t j : ℕ) : ℕ := wCapDown hAR3 r hr3 hrodd t (jCap t) (wStart t) (jCap t - j)
  let params (t j : ℕ) : SlotParams (wCap t j) j t r :=
    getSlotParams hAR3 r hr3 hrodd (wCap t j) j t
  let R2of (t j : ℕ) : ℕ := (params t j).R2
  let R3of (t j : ℕ) : ℕ := (params t j).R3
  let InRange (t j w : ℕ) : Prop := t ≤ m ∧ j ≤ jCap t ∧ w ≤ wCap t j
  -- Verify cap closure under quadratic and cubic elimination steps.
  have hquad_cap : ∀ (t j w rk : ℕ), t ≤ m → j + 1 ≤ jCap t → w ≤ wCap t (j + 1) →
      rk < R2of t (j + 1) → w + (rk + 2 * w + 1) ≤ wCap t j := by
    intro t j w rk _ hj hw hrk
    let d := jCap t - (j + 1)
    have hd : jCap t - j = d + 1 := by omega
    have hjd : jCap t - d = j + 1 := by omega
    dsimp only [wCap]
    rw [hd]
    simp only [wCapDown]
    rw [hjd]
    have hwp : w ≤ wCapDown hAR3 r hr3 hrodd t (jCap t) (wStart t) d := hw
    have hrk' : rk < (getSlotParams hAR3 r hr3 hrodd
        (wCapDown hAR3 r hr3 hrodd t (jCap t) (wStart t) d) (j + 1) t).R2 := hrk
    omega
  have hcubic_cap : ∀ (t j w : ℕ), t + 1 ≤ m → j ≤ jCap (t + 1) → w ≤ wCap (t + 1) j →
      let rC := milBound3 (R3of (t + 1) j + 1) + 3 * w
      j + (rC + 1) ≤ jCap t ∧ w + (rC + (rC + 1)) ≤ wCap t (j + (rC + 1)) := by
    intro t j w ht hj hw rC
    have hs : m - t = (m - (t + 1)) + 1 := by omega
    have htprev : m - (m - (t + 1)) = t + 1 := by omega
    let jPrev := (levelCap hAR3 m r hr3 hrodd (m - (t + 1))).1
    let wStartPrev := (levelCap hAR3 m r hr3 hrodd (m - (t + 1))).2
    have hj' : j ≤ jPrev := hj
    let jFin : Fin (jPrev + 1) := ⟨j, by omega⟩
    let rCmax (jj : Fin (jPrev + 1)) : ℕ :=
      let wj := wCapDown hAR3 r hr3 hrodd (t + 1) jPrev wStartPrev (jPrev - jj.val)
      let sp := getSlotParams hAR3 r hr3 hrodd wj jj.val (t + 1)
      milBound3 (sp.R3 + 1) + 3 * wj
    have hR3eq : ∀ (a b : ℕ), a = b → ∀ (jj : Fin (jPrev + 1)),
        (getSlotParams hAR3 r hr3 hrodd (wCapDown hAR3 r hr3 hrodd a jPrev wStartPrev (jPrev - jj.val)) jj.val a).R3 =
        (getSlotParams hAR3 r hr3 hrodd (wCapDown hAR3 r hr3 hrodd b jPrev wStartPrev (jPrev - jj.val)) jj.val b).R3 := by
      rintro a _ rfl _; rfl
    have hrC_le : rC ≤ rCmax jFin := by
      dsimp only [rC, rCmax, jFin, R3of, params, wCap, jCap, wStart, jPrev, wStartPrev]
      have hw' : w ≤ wCapDown hAR3 r hr3 hrodd (t + 1)
          (levelCap hAR3 m r hr3 hrodd (m - (t + 1))).1
          (levelCap hAR3 m r hr3 hrodd (m - (t + 1))).2
          ((levelCap hAR3 m r hr3 hrodd (m - (t + 1))).1 - j) := hw
      omega
    have hsup1 : rCmax jFin ≤ Finset.univ.sup rCmax := Finset.le_sup (Finset.mem_univ jFin)
    have hjCap_eq : jCap t = jPrev + Finset.univ.sup rCmax + 1 := by
      dsimp only [jCap]
      rw [hs]
      dsimp only [levelCap]
      change jPrev + (Finset.univ.sup fun jj : Fin (jPrev + 1) =>
        milBound3 ((getSlotParams hAR3 r hr3 hrodd
          (wCapDown hAR3 r hr3 hrodd (m - (m - (t + 1))) jPrev wStartPrev (jPrev - jj.val))
          jj.val (m - (m - (t + 1)))).R3 + 1) +
          3 * wCapDown hAR3 r hr3 hrodd (m - (m - (t + 1))) jPrev wStartPrev (jPrev - jj.val)) + 1 =
        jPrev + Finset.univ.sup rCmax + 1
      congr 2
      exact Finset.sup_congr rfl fun jj _ => by
        dsimp only [rCmax]
        rw [hR3eq (m - (m - (t + 1))) (t + 1) htprev jj, htprev]
    have hwStart_eq : wStart t = Finset.univ.sup (fun jj : Fin (jPrev + 1) =>
        let wj := wCapDown hAR3 r hr3 hrodd (t + 1) jPrev wStartPrev (jPrev - jj.val)
        wj + (rCmax jj + (rCmax jj + 1))) := by
      dsimp only [wStart]
      rw [hs]
      dsimp only [levelCap]
      exact Finset.sup_congr rfl fun jj _ => by
        dsimp only [rCmax]
        rw [hR3eq (m - (m - (t + 1))) (t + 1) htprev jj, htprev]
    have hsup2 : wCap (t + 1) j + (rCmax jFin + (rCmax jFin + 1)) ≤ wStart t := by
      rw [hwStart_eq]
      exact Finset.le_sup (f := fun jj : Fin (jPrev + 1) =>
        let wj := wCapDown hAR3 r hr3 hrodd (t + 1) jPrev wStartPrev (jPrev - jj.val)
        wj + (rCmax jj + (rCmax jj + 1))) (Finset.mem_univ jFin)
    have hwmono : wStart t ≤ wCap t (j + (rC + 1)) :=
      wCapDown_mono hAR3 r hr3 hrodd t (jCap t) (wStart t) (Nat.zero_le _)
    constructor <;> omega
  -- Global uniform bounds Jmax, Wmax, Bmax, Smax, and chain length Lmax.
  let Jmax : ℕ := Finset.univ.sup fun t : Fin (m + 1) => jCap t.val
  let Wmax : ℕ := Finset.univ.sup fun t : Fin (m + 1) => wCap t.val 0
  let Bmax : ℕ := Finset.univ.sup fun p : Fin (m + 1) × Fin (Jmax + 1) => (params p.1.val p.2.val).B
  let Smax : ℕ := Finset.univ.sup fun p : Fin (m + 1) × Fin (Jmax + 1) => (params p.1.val p.2.val).Sbound
  let Jbig : ℕ := Jmax + 1
  let Wbig : ℕ := Wmax + 1
  let code (t j w : ℕ) : ℕ := (t * Jbig + j) * Wbig + w
  let Lmax : ℕ := (m + 1) * Jbig * Wbig
  have hcode_lt : ∀ t j w, InRange t j w → code t j w < Lmax := by
    rintro t j w ⟨ht, hj, hw⟩
    have hjM : j ≤ Jmax := hj.trans (Finset.le_sup (f := fun x : Fin (m + 1) => jCap x.val)
      (Finset.mem_univ ⟨t, by omega⟩))
    have hwM : w ≤ Wmax := by
      have h1 : wCap t j ≤ wCap t 0 := wCapDown_mono hAR3 r hr3 hrodd t (jCap t) (wStart t) (by omega)
      exact hw.trans (h1.trans (Finset.le_sup (f := fun x : Fin (m + 1) => wCap x.val 0)
        (Finset.mem_univ ⟨t, by omega⟩)))
    dsimp only [code, Lmax]
    calc (t * Jbig + j) * Wbig + w
        < (t * Jbig + j) * Wbig + Wbig := Nat.add_lt_add_left (by omega) _
      _ = (t * Jbig + (j + 1)) * Wbig := by ring
      _ ≤ (t * Jbig + Jbig) * Wbig := Nat.mul_le_mul_right _ (Nat.add_le_add_left (by omega) _)
      _ = (t + 1) * Jbig * Wbig := by ring
      _ ≤ (m + 1) * Jbig * Wbig := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have hcode_lt_t : ∀ t1 j1 w1 t2 j2 w2, InRange t1 j1 w1 → t1 < t2 →
      code t1 j1 w1 < code t2 j2 w2 := by
    rintro t1 j1 w1 t2 j2 w2 ⟨ht1, hj1, hw1⟩ htt
    have hjM : j1 < Jbig := by
      have := hj1.trans (Finset.le_sup (f := fun x : Fin (m + 1) => jCap x.val)
        (Finset.mem_univ ⟨t1, by omega⟩))
      omega
    have hwM : w1 < Wbig := by
      have h1 : wCap t1 j1 ≤ wCap t1 0 := wCapDown_mono hAR3 r hr3 hrodd t1 (jCap t1) (wStart t1) (by omega)
      have := hw1.trans (h1.trans (Finset.le_sup (f := fun x : Fin (m + 1) => wCap x.val 0)
        (Finset.mem_univ ⟨t1, by omega⟩)))
      omega
    dsimp only [code]
    calc (t1 * Jbig + j1) * Wbig + w1
        < (t1 * Jbig + j1) * Wbig + Wbig := Nat.add_lt_add_left hwM _
      _ = (t1 * Jbig + (j1 + 1)) * Wbig := by ring
      _ ≤ (t1 * Jbig + Jbig) * Wbig := Nat.mul_le_mul_right _ (Nat.add_le_add_left (by omega) _)
      _ = (t1 + 1) * Jbig * Wbig := by ring
      _ ≤ t2 * Jbig * Wbig := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ ≤ (t2 * Jbig + j2) * Wbig + w2 :=
        (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
  have hcode_lt_j : ∀ t j1 w1 j2 w2, InRange t j1 w1 → j1 < j2 →
      code t j1 w1 < code t j2 w2 := by
    rintro t j1 w1 j2 w2 ⟨ht, hj1, hw1⟩ hjj
    have hwM : w1 < Wbig := by
      have h1 : wCap t j1 ≤ wCap t 0 := wCapDown_mono hAR3 r hr3 hrodd t (jCap t) (wStart t) (by omega)
      have := hw1.trans (h1.trans (Finset.le_sup (f := fun x : Fin (m + 1) => wCap x.val 0)
        (Finset.mem_univ ⟨t, by omega⟩)))
      omega
    dsimp only [code]
    calc (t * Jbig + j1) * Wbig + w1
        < (t * Jbig + j1) * Wbig + Wbig := Nat.add_lt_add_left hwM _
      _ = (t * Jbig + (j1 + 1)) * Wbig := by ring
      _ ≤ (t * Jbig + j2) * Wbig := Nat.mul_le_mul_right _ (Nat.add_le_add_left (by omega) _)
      _ ≤ (t * Jbig + j2) * Wbig + w2 := Nat.le_add_right _ _
  have hcode_inj : ∀ t1 j1 w1 t2 j2 w2, InRange t1 j1 w1 → InRange t2 j2 w2 →
      code t1 j1 w1 = code t2 j2 w2 → t1 = t2 ∧ j1 = j2 ∧ w1 = w2 := by
    intro t1 j1 w1 t2 j2 w2 hr1 hr2 heq
    have ht : t1 = t2 := by
      rcases lt_trichotomy t1 t2 with h | h | h
      · exact absurd heq (ne_of_lt (hcode_lt_t t1 j1 w1 t2 j2 w2 hr1 h))
      · exact h
      · exact absurd heq.symm (ne_of_lt (hcode_lt_t t2 j2 w2 t1 j1 w1 hr2 h))
    subst ht
    have hj : j1 = j2 := by
      rcases lt_trichotomy j1 j2 with h | h | h
      · exact absurd heq (ne_of_lt (hcode_lt_j t1 j1 w1 j2 w2 hr1 h))
      · exact h
      · exact absurd heq.symm (ne_of_lt (hcode_lt_j t1 j2 w2 j1 w1 hr2 h))
    subst hj
    dsimp only [code] at heq
    exact ⟨rfl, rfl, by omega⟩
  -- Regularize any in-range presentation to a regular one of code ≤ starting code
  -- (and strictly smaller code if not already regular).
  have hreg_exists : ∀ (t j w n : ℕ) (P : BoolOp n), InRange t j w →
      ∀ pres : ClosedCubicPres w j t P,
      ∃ t' j' w', InRange t' j' w' ∧ code t' j' w' ≤ code t j w ∧
        (¬ IsRegularPres (R2of t j) (R3of t j) pres → code t' j' w' < code t j w) ∧
        ∃ pres' : ClosedCubicPres w' j' t' P, IsRegularPres (R2of t' j') (R3of t' j') pres' := by
    intro t
    induction t with
    | zero =>
      intro j
      induction j with
      | zero =>
        intro w n P hrng pres
        have hreg : IsRegularPres (R2of 0 0) (R3of 0 0) pres :=
          ⟨fun _ ⟨i, _⟩ => i.elim0, fun _ ⟨h, _⟩ => h.elim0⟩
        exact ⟨0, 0, w, hrng, le_rfl, fun h => absurd hreg h, pres, hreg⟩
      | succ j ihj =>
        intro w n P hrng pres
        by_cases hreg : IsRegularPres (R2of 0 (j + 1)) (R3of 0 (j + 1)) pres
        · exact ⟨0, j + 1, w, hrng, le_rfl, fun h => absurd hreg h, pres, hreg⟩
        · have hqf : ¬ ∀ lam : Fin (j + 1) → Bool, (∃ i, lam i = true) →
              HasQuadWitness pres.L (R2of 0 (j + 1)) (combPolar2 pres.Q lam) :=
            fun hq => hreg ⟨hq, fun _ ⟨h, _⟩ => h.elim0⟩
          push Not at hqf
          obtain ⟨lam, ⟨k, hk⟩, hfail⟩ := hqf
          have hml : IsMultilinearForm (combPolar2 pres.Q lam) := by
            rw [← polar2_combBoolOp]
            exact polar_isMultilinear 2 _ (hasDegLe_combBoolOp (fun i => (pres.Q_norm i).2) lam)
          obtain ⟨rk, hrk, ⟨R, hR, hag⟩⟩ := hasQuadWitness_complete hml hfail
          have hglob := subspace_restriction_rank_drop_two hml (List.ofFn pres.L) (c := w)
            (by simp) hR hag
          obtain ⟨pres1⟩ := elimQuadPres pres lam k hk hglob
          have hw1 : w + (rk + 2 * w + 1) ≤ wCap 0 j := hquad_cap 0 j w rk hrng.1 hrng.2.1 hrng.2.2 hrk
          have hrng1 : InRange 0 j (w + (rk + 2 * w + 1)) := ⟨hrng.1, by omega, hw1⟩
          obtain ⟨t', j', w', hrng', hcle, _, pres', hreg'⟩ := ihj _ n P hrng1 pres1
          have hlt : code t' j' w' < code 0 (j + 1) w :=
            lt_of_le_of_lt hcle (hcode_lt_j 0 j _ (j + 1) w hrng1 (by omega))
          exact ⟨t', j', w', hrng', le_of_lt hlt, fun _ => hlt, pres', hreg'⟩
    | succ t iht =>
      intro j
      induction j with
      | zero =>
        intro w n P hrng pres
        by_cases hreg : IsRegularPres (R2of (t + 1) 0) (R3of (t + 1) 0) pres
        · exact ⟨t + 1, 0, w, hrng, le_rfl, fun h => absurd hreg h, pres, hreg⟩
        · have hcf : ¬ ∀ mu : Fin (t + 1) → Bool, (∃ h, mu h = true) →
              HasCubicWitness pres.L (R3of (t + 1) 0) (combPolar3 pres.C mu) :=
            fun hc => hreg ⟨fun _ ⟨i, _⟩ => i.elim0, hc⟩
          push Not at hcf
          obtain ⟨mu, ⟨k, hk⟩, hfail⟩ := hcf
          have hml : IsMultilinearForm (combPolar3 pres.C mu) := by
            rw [← polar3_combBoolOp]
            exact polar_isMultilinear 3 _ (hasDegLe_combBoolOp (fun h => (pres.C_norm h).2) mu)
          have hglob := hasCubicWitness_complete_global hml hfail
          obtain ⟨pres1⟩ := elimCubicPres pres mu k hk hglob
          have ⟨hj1, hw1⟩ := hcubic_cap t 0 w hrng.1 hrng.2.1 hrng.2.2
          have hrng1 : InRange t _ _ := ⟨by omega, hj1, hw1⟩
          obtain ⟨t', j', w', hrng', hcle, _, pres', hreg'⟩ := iht _ _ n P hrng1 pres1
          have hlt : code t' j' w' < code (t + 1) 0 w :=
            lt_of_le_of_lt hcle (hcode_lt_t t _ _ (t + 1) 0 w hrng1 (by omega))
          exact ⟨t', j', w', hrng', le_of_lt hlt, fun _ => hlt, pres', hreg'⟩
      | succ j ihj =>
        intro w n P hrng pres
        by_cases hreg : IsRegularPres (R2of (t + 1) (j + 1)) (R3of (t + 1) (j + 1)) pres
        · exact ⟨t + 1, j + 1, w, hrng, le_rfl, fun h => absurd hreg h, pres, hreg⟩
        · by_cases hqok : ∀ lam : Fin (j + 1) → Bool, (∃ i, lam i = true) →
              HasQuadWitness pres.L (R2of (t + 1) (j + 1)) (combPolar2 pres.Q lam)
          · have hcf : ¬ ∀ mu : Fin (t + 1) → Bool, (∃ h, mu h = true) →
                HasCubicWitness pres.L (R3of (t + 1) (j + 1)) (combPolar3 pres.C mu) :=
              fun hc => hreg ⟨hqok, hc⟩
            push Not at hcf
            obtain ⟨mu, ⟨k, hk⟩, hfail⟩ := hcf
            have hml : IsMultilinearForm (combPolar3 pres.C mu) := by
              rw [← polar3_combBoolOp]
              exact polar_isMultilinear 3 _ (hasDegLe_combBoolOp (fun h => (pres.C_norm h).2) mu)
            have hglob := hasCubicWitness_complete_global hml hfail
            obtain ⟨pres1⟩ := elimCubicPres pres mu k hk hglob
            have ⟨hj1, hw1⟩ := hcubic_cap t (j + 1) w hrng.1 hrng.2.1 hrng.2.2
            have hrng1 : InRange t _ _ := ⟨by omega, hj1, hw1⟩
            obtain ⟨t', j', w', hrng', hcle, _, pres', hreg'⟩ := iht _ _ n P hrng1 pres1
            have hlt : code t' j' w' < code (t + 1) (j + 1) w :=
              lt_of_le_of_lt hcle (hcode_lt_t t _ _ (t + 1) (j + 1) w hrng1 (by omega))
            exact ⟨t', j', w', hrng', le_of_lt hlt, fun _ => hlt, pres', hreg'⟩
          · push Not at hqok
            obtain ⟨lam, ⟨k, hk⟩, hfail⟩ := hqok
            have hml : IsMultilinearForm (combPolar2 pres.Q lam) := by
              rw [← polar2_combBoolOp]
              exact polar_isMultilinear 2 _ (hasDegLe_combBoolOp (fun i => (pres.Q_norm i).2) lam)
            obtain ⟨rk, hrk, ⟨R, hR, hag⟩⟩ := hasQuadWitness_complete hml hfail
            have hglob := subspace_restriction_rank_drop_two hml (List.ofFn pres.L) (c := w)
              (by simp) hR hag
            obtain ⟨pres1⟩ := elimQuadPres pres lam k hk hglob
            have hw1 : w + (rk + 2 * w + 1) ≤ wCap (t + 1) j :=
              hquad_cap (t + 1) j w rk hrng.1 hrng.2.1 hrng.2.2 hrk
            have hrng1 : InRange (t + 1) j (w + (rk + 2 * w + 1)) := ⟨hrng.1, by omega, hw1⟩
            obtain ⟨t', j', w', hrng', hcle, _, pres', hreg'⟩ := ihj _ n P hrng1 pres1
            have hlt : code t' j' w' < code (t + 1) (j + 1) w :=
              lt_of_le_of_lt hcle (hcode_lt_j (t + 1) j _ (j + 1) w hrng1 (by omega))
            exact ⟨t', j', w', hrng', le_of_lt hlt, fun _ => hlt, pres', hreg'⟩
  -- Build bounded coordinate lists with list bound Smax * (Bmax + Wmax) and chain length Lmax.
  let HasCode {n : ℕ} (P : BoolOp n) (c : ℕ) : Prop :=
    ∃ t j w, InRange t j w ∧ code t j w = c ∧
      ∃ pres : ClosedCubicPres w j t P, IsRegularPres (R2of t j) (R3of t j) pres
  have hHasCode_of_fac : ∀ {n : ℕ} (P : BoolOp n), HasBoundedDegFactors 3 m P →
      ∃ c, HasCode P c := by
    intro n P hfac
    obtain ⟨pres0⟩ := initClosedPres hfac
    have hrng0 : InRange m m m := by
      refine ⟨le_rfl, ?_, ?_⟩
      · simp [jCap, levelCap]
      · simp [wCap, jCap, wStart, levelCap, wCapDown]
    obtain ⟨t', j', w', hrng', _, _, pres', hreg'⟩ := hreg_exists m m m n P hrng0 pres0
    exact ⟨code t' j' w', t', j', w', hrng', rfl, pres', hreg'⟩
  refine ⟨Smax * (Bmax + Wmax), Lmax, ?_⟩
  intro ℱ _hmin hnosym hfac
  let prof {n : ℕ} (P : BoolOp n) : ℕ :=
    if h : ∃ c, HasCode P c then Nat.find h else 0
  let marksFor {n : ℕ} (P : BoolOp n) : Finset (Fin n) :=
    if h : ℱ n P then
      let hex := hHasCode_of_fac P (hfac n P h)
      let spec := Nat.find_spec hex
      let t := spec.choose
      let j := spec.choose_spec.choose
      let w := spec.choose_spec.choose_spec.choose
      let minSp : Finset (Finset (Cube n)) :=
        Finset.univ.filter (fun W : Finset (Cube n) =>
          ∃ pres : ClosedCubicPres w j t P,
            IsRegularPres (R2of t j) (R3of t j) pres ∧ spanSet pres.L = W)
      minSp.biUnion fun W =>
        if hW : W ∈ minSp then
          let hpres := (Finset.mem_filter.mp hW).2
          let pres := hpres.choose
          let hreg := hpres.choose_spec.1
          let hrng := spec.choose_spec.choose_spec.choose_spec.1
          let α := ((params t j).odd_ok n w P pres hrng.2.2 (hnosym n P h) hreg).choose
          let v := (exists_short_pin_witness pres.L).choose
          vecSupp α ∪ vecSupp v
        else ∅
    else ∅
  refine ⟨fun _ P => marksFor P, ?_, ?_⟩
  · -- Cardinality bound: (marksFor P).card ≤ Smax * (Bmax + Wmax).
    intro n P hP
    let hex := hHasCode_of_fac P (hfac n P hP)
    let spec := Nat.find_spec hex
    let t := spec.choose
    let j := spec.choose_spec.choose
    let w := spec.choose_spec.choose_spec.choose
    have hrng : InRange t j w := spec.choose_spec.choose_spec.choose_spec.1
    have hceq : code t j w = Nat.find hex := spec.choose_spec.choose_spec.choose_spec.2.1
    let minSp : Finset (Finset (Cube n)) :=
      Finset.univ.filter (fun W : Finset (Cube n) =>
        ∃ pres : ClosedCubicPres w j t P,
          IsRegularPres (R2of t j) (R3of t j) pres ∧ spanSet pres.L = W)
    have hminSp_card : minSp.card ≤ Smax := by
      have hmin_w : ∀ w' < w, ∀ pres' : ClosedCubicPres w' j t P, ¬ IsRegularPres (R2of t j) (R3of t j) pres' := by
        intro w' hw' pres' hreg'
        have hrng' : InRange t j w' := ⟨hrng.1, hrng.2.1, by omega⟩
        have hlt : code t j w' < Nat.find hex := by rw [← hceq]; dsimp only [code]; omega
        exact Nat.find_min hex hlt ⟨t, j, w', hrng', rfl, pres', hreg'⟩
      have hc := (params t j).min_ok n P w hrng.2.2 (hnosym n P hP) hmin_w
      have hjM : j ≤ Jmax := hrng.2.1.trans (Finset.le_sup (f := fun x : Fin (m + 1) => jCap x.val)
        (Finset.mem_univ ⟨t, by omega⟩))
      exact hc.trans (Finset.le_sup (f := fun p : Fin (m + 1) × Fin (Jmax + 1) => (params p.1.val p.2.val).Sbound)
        (Finset.mem_univ (⟨t, by omega⟩, ⟨j, by omega⟩)))
    have hmarks_eq : marksFor P = minSp.biUnion (fun W =>
        if hW : W ∈ minSp then
          let hpres := (Finset.mem_filter.mp hW).2
          let pres := hpres.choose
          let hreg := hpres.choose_spec.1
          let α := ((params t j).odd_ok n w P pres hrng.2.2 (hnosym n P hP) hreg).choose
          let v := (exists_short_pin_witness pres.L).choose
          vecSupp α ∪ vecSupp v
        else ∅) := by
      dsimp only [marksFor]
      rw [dite_eq_left hP]
    change (marksFor P).card ≤ Smax * (Bmax + Wmax)
    rw [hmarks_eq]
    apply (Finset.card_biUnion_le_card_mul minSp _ (Bmax + Wmax) ?_).trans
      (Nat.mul_le_mul_right _ hminSp_card)
    intro W hW
    rw [dite_eq_left hW]
    let hpres := (Finset.mem_filter.mp hW).2
    let pres := hpres.choose
    let hreg := hpres.choose_spec.1
    have hα_wt := ((params t j).odd_ok n w P pres hrng.2.2 (hnosym n P hP) hreg).choose_spec.2.2
    have hv_wt := (exists_short_pin_witness pres.L).choose_spec.1
    have hjM : j ≤ Jmax := hrng.2.1.trans (Finset.le_sup (f := fun x : Fin (m + 1) => jCap x.val)
      (Finset.mem_univ ⟨t, by omega⟩))
    have hB : (params t j).B ≤ Bmax :=
      Finset.le_sup (f := fun p : Fin (m + 1) × Fin (Jmax + 1) => (params p.1.val p.2.val).B)
        (Finset.mem_univ (⟨t, by omega⟩, ⟨j, by omega⟩))
    have hWle : w ≤ Wmax := by
      have h1 : wCap t j ≤ wCap t 0 := wCapDown_mono hAR3 r hr3 hrodd t (jCap t) (wStart t) (by omega)
      exact hrng.2.2.trans (h1.trans (Finset.le_sup (f := fun x : Fin (m + 1) => wCap x.val 0)
        (Finset.mem_univ ⟨t, by omega⟩)))
    exact (Finset.card_union_le _ _).trans (by rw [card_vecSupp, card_vecSupp]; omega)
  · -- Adjacent overlap on every minor chain of length Lmax.
    intro ch
    have hprof_lt : prof (ch.op 0) < Lmax := by
      have hex := hHasCode_of_fac (ch.op 0) (hfac _ _ (ch.mem 0))
      simp only [prof, hex, ↓reduceDIte]
      obtain ⟨t, j, w, hrng, hceq, _⟩ := Nat.find_spec hex
      rw [← hceq]
      exact hcode_lt t j w hrng
    have hprof_anti : ∀ idx : Fin Lmax, prof (ch.op idx.succ) ≤ prof (ch.op idx.castSucc) := by
      intro idx
      have hex1 := hHasCode_of_fac (ch.op idx.castSucc) (hfac _ _ (ch.mem idx.castSucc))
      have hex2 := hHasCode_of_fac (ch.op idx.succ) (hfac _ _ (ch.mem idx.succ))
      simp only [prof, hex1, hex2, ↓reduceDIte]
      obtain ⟨t, j, w, hrng, hceq, pres, _⟩ := Nat.find_spec hex1
      let presPull : ClosedCubicPres w j t (ch.op idx.succ) :=
        ch.minor_eq idx ▸ minorPres pres (ch.step idx)
      obtain ⟨t', j', w', hrng', hcle, _, pres', hreg'⟩ :=
        hreg_exists t j w (ch.arity idx.succ) (ch.op idx.succ) hrng presPull
      exact (Nat.find_min' hex2 ⟨t', j', w', hrng', rfl, pres', hreg'⟩).trans (hcle.trans hceq.le)
    obtain ⟨idx, hprof_eq⟩ := exists_adj_eq_of_antitone_lt Lmax (fun i => prof (ch.op i)) hprof_lt hprof_anti
    let P := ch.op idx.castSucc
    let Q := ch.op idx.succ
    let π := ch.step idx
    have hP := ch.mem idx.castSucc
    have hQ := ch.mem idx.succ
    have hπ : minor P π = Q := ch.minor_eq idx
    have hexP := hHasCode_of_fac P (hfac _ P hP)
    have hexQ := hHasCode_of_fac Q (hfac _ Q hQ)
    have hfind_eq : Nat.find hexQ = Nat.find hexP := by
      change prof Q = prof P at hprof_eq
      dsimp only [prof] at hprof_eq
      rw [dite_eq_left hexQ, dite_eq_left hexP] at hprof_eq
      exact hprof_eq
    let specP := Nat.find_spec hexP
    let tP := specP.choose
    let jP := specP.choose_spec.choose
    let wP := specP.choose_spec.choose_spec.choose
    have hrngP : InRange tP jP wP := specP.choose_spec.choose_spec.choose_spec.1
    have hcodeP : code tP jP wP = Nat.find hexP := specP.choose_spec.choose_spec.choose_spec.2.1
    let specQ := Nat.find_spec hexQ
    let tQ := specQ.choose
    let jQ := specQ.choose_spec.choose
    let wQ := specQ.choose_spec.choose_spec.choose
    have hrngQ : InRange tQ jQ wQ := specQ.choose_spec.choose_spec.choose_spec.1
    have hcodeQ : code tQ jQ wQ = Nat.find hexQ := specQ.choose_spec.choose_spec.choose_spec.2.1
    have ⟨hteq, hjeq, hweq⟩ := hcode_inj tP jP wP tQ jQ wQ hrngP hrngQ (by omega)
    let minSpP : Finset (Finset (Cube (ch.arity idx.castSucc))) :=
      Finset.univ.filter (fun W =>
        ∃ pres : ClosedCubicPres wP jP tP P,
          IsRegularPres (R2of tP jP) (R3of tP jP) pres ∧ spanSet pres.L = W)
    let minSpQ : Finset (Finset (Cube (ch.arity idx.succ))) :=
      Finset.univ.filter (fun W =>
        ∃ pres : ClosedCubicPres wQ jQ tQ Q,
          IsRegularPres (R2of tQ jQ) (R3of tQ jQ) pres ∧ spanSet pres.L = W)
    obtain ⟨pres0P, hreg0P⟩ := specP.choose_spec.choose_spec.choose_spec.2.2
    let W := spanSet pres0P.L
    have hW_mem : W ∈ minSpP := Finset.mem_filter.mpr ⟨Finset.mem_univ _, pres0P, hreg0P, rfl⟩
    let hpresP := (Finset.mem_filter.mp hW_mem).2
    let presP := hpresP.choose
    let hregP := hpresP.choose_spec.1
    have hα_spec := ((params tP jP).odd_ok _ wP P presP hrngP.2.2 (hnosym _ P hP) hregP).choose_spec
    let αW := ((params tP jP).odd_ok _ wP P presP hrngP.2.2 (hnosym _ P hP) hregP).choose
    -- Pull presP back along π to obtain a minimum regular presentation of Q.
    let presPullP : ClosedCubicPres wP jP tP Q := hπ ▸ minorPres presP π
    have hpull_reg : IsRegularPres (R2of tP jP) (R3of tP jP) presPullP := by
      by_contra hfail
      obtain ⟨t', j', w', hrng', _, hlt, pres', hreg'⟩ :=
        hreg_exists tP jP wP _ Q hrngP presPullP
      have hlt' : code t' j' w' < Nat.find hexQ := by rw [hfind_eq, ← hcodeP]; exact hlt hfail
      exact Nat.find_min hexQ hlt' ⟨t', j', w', hrng', rfl, pres', hreg'⟩
    let W' := spanSet presPullP.L
    have hW'_mem : W' ∈ minSpQ := by
      have hmem : ∀ (t1 j1 w1 t2 j2 w2 : ℕ), t1 = t2 → j1 = j2 → w1 = w2 →
          ∀ (p : ClosedCubicPres w1 j1 t1 Q), IsRegularPres (R2of t1 j1) (R3of t1 j1) p →
            spanSet p.L ∈ Finset.univ.filter (fun W =>
              ∃ pres : ClosedCubicPres w2 j2 t2 Q,
                IsRegularPres (R2of t2 j2) (R3of t2 j2) pres ∧ spanSet pres.L = W) := by
        rintro t1 j1 w1 _ _ _ rfl rfl rfl p hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hp, rfl⟩
      exact hmem tP jP wP tQ jQ wQ hteq hjeq hweq presPullP hpull_reg
    let hpresQ := (Finset.mem_filter.mp hW'_mem).2
    let presQ := hpresQ.choose
    have hspanQ : spanSet presQ.L = W' := hpresQ.choose_spec.2
    let vW' := (exists_short_pin_witness presQ.L).choose
    have hvW'_spec := (exists_short_pin_witness presQ.L).choose_spec.2
    -- Show α' = J_π^*(αW) lies in W' and is odd.
    let α' : Cube (ch.arity idx.succ) := dualMap (pullback π) αW
    have hα'_in_W' : α' ∈ W' := by
      rw [mem_spanSet]
      have hL_pull : presPullP.L = fun a => dualMap (pullback π) (presP.L a) := by
        have haux : ∀ (R : BoolOp (ch.arity idx.succ)) (heq : minor P π = R),
            (heq ▸ minorPres presP π).L = fun a => dualMap (pullback π) (presP.L a) := by
          rintro _ rfl; rfl
        exact haux Q hπ
      rw [hL_pull]
      intro y hy
      have hlin : IsLinearMap (pullback π) := fun _ _ => rfl
      dsimp only [α']
      rw [dotF2_dualMap (pullback π) hlin]
      apply hα_spec.1 (pullback π y)
      intro u hu
      rcases List.mem_ofFn.mp hu with ⟨a, rfl⟩
      have hya := hy (dualMap (pullback π) (presP.L a)) (List.mem_ofFn.mpr ⟨a, rfl⟩)
      rwa [dotF2_dualMap (pullback π) hlin] at hya
    have hα'_dot_vW' : dotF2 α' vW' = true := by
      have hmemQ : InSpan (List.ofFn presQ.L) α' := (mem_spanSet presQ.L α').mp (hspanQ ▸ hα'_in_W')
      have hker_diff : ker (List.ofFn presQ.L) (vAdd vW' vOne) := by
        intro u hu
        rcases List.mem_ofFn.mp hu with ⟨a, rfl⟩
        rw [dotF2_add_right, hvW'_spec a, Bool.xor_self]
      have h0 := hmemQ (vAdd vW' vOne) hker_diff
      rw [dotF2_add_right] at h0
      have hodd' : dotF2 α' vOne = true := by
        have hlin : IsLinearMap (pullback π) := fun _ _ => rfl
        dsimp only [α']
        rw [dotF2_dualMap (pullback π) hlin]
        exact hα_spec.2.1
      rw [hodd'] at h0
      cases h : dotF2 α' vW'
      · rw [h] at h0; exact Bool.noConfusion h0
      · rfl
    -- Extract a witness coordinate a with αW a = true and vW' (π a) = true!
    have hlin : IsLinearMap (pullback π) := fun _ _ => rfl
    dsimp only [α'] at hα'_dot_vW'
    rw [dotF2_dualMap (pullback π) hlin] at hα'_dot_vW'
    have hex_a : ∃ a : Fin (ch.arity idx.castSucc), αW a = true ∧ vW' (π a) = true := by
      by_contra hnone
      push Not at hnone
      have hall : ∀ a : Fin (ch.arity idx.castSucc), (αW a && vW' (π a)) = false := by
        intro a
        cases ha : αW a
        · rfl
        · cases hv : vW' (π a)
          · rfl
          · exact absurd hv (hnone a ha)
      have hz : dotF2 αW (pullback π vW') = false :=
        (finsetXor_congr rfl fun a _ => hall a).trans (finsetXor_false _)
      rw [hz] at hα'_dot_vW'
      exact Bool.noConfusion hα'_dot_vW'
    obtain ⟨a, ha_src, ha_tgt⟩ := hex_a
    refine ⟨idx, a, ?_, ?_⟩
    · change a ∈ marksFor P
      dsimp only [marksFor]
      rw [dite_eq_left hP]
      refine Finset.mem_biUnion.mpr ⟨W, hW_mem, ?_⟩
      rw [dite_eq_left hW_mem]
      exact Finset.mem_union_left _ (mem_vecSupp.mpr ha_src)
    · change π a ∈ marksFor Q
      dsimp only [marksFor]
      rw [dite_eq_left hQ]
      refine Finset.mem_biUnion.mpr ⟨W', hW'_mem, ?_⟩
      rw [dite_eq_left hW'_mem]
      exact Finset.mem_union_right _ (mem_vecSupp.mpr ha_tgt)

/-- **Theorem 1.1 (`th:cubic`, Coordinate lists from cubic factors)**:
Fix `m` and `k ≥ 2`. Any minion missing width `k` whose operations are Boolean functions of at
most `m` classical cubics admits uniform `B, L` (depending only on `m, k`) with adjacent overlap
on every ordinary minor chain of `L` arrows. -/
theorem th_cubic : ThCubicStmt := by
  intro hAR3 m k hk
  let r := oddWidthArity k
  obtain ⟨B, L, hcore⟩ := th_cubic_no_sym hAR3 m r (oddWidthArity_ge_three hk) (oddWidthArity_odd k)
  refine ⟨B, L, fun ℱ hmin hmiss hfac => ?_⟩
  apply hasBoundedAdjacentOverlap_of_diagNormalize
  apply hcore (diagNormalizeFamily ℱ) (diagNormalizeFamily_isMinion hmin)
  · intro n g hg π hsym
    exact no_sym_oddWidthArity_of_no_width
      (fun σ hs => diagNormalizeFamily_missesWidth hmiss ⟨n, g, hg, σ, hs⟩) π hsym
  · rintro n _ ⟨f, hf, rfl⟩
    exact diagNormalize_hasBoundedDegFactors (hfac n f hf)

end PCSP45.CubicFactors
