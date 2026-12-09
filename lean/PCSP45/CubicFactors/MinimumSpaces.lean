module

public import PCSP45.SpecGate
public import PCSP45.Contracts
public import PCSP45.F2Core
public import PCSP45.CubicFactors.ShortOdd
public import PCSP45.CubicFactors.Transport

@[expose] public section

/-!
# Section 4.3: Bounded-Dimension Rank Witnesses and Lemma 4.3 (`lem:minimum`)

This module introduces finite witness predicates `HasQuadWitness` (via invertible `R2 × R2`
Gram matrices inside `W^⊥`) and `HasCubicWitness` (via `F2Core.exists_bounded_subspace_ar`,
avoiding external rank-extraction dependencies), defines witness-regular closed cubic
presentations `IsRegularPres`, and proves Lemma 4.3 (`lem_minimum_spaces`): among regular
presentations of minimum linear dimension, the number of distinct spaces `W` is bounded
uniformly in the arity.
-/

namespace PCSP45.CubicFactors

open PCSP45.SpecGate PCSP45.Contracts PCSP45.F2Core

/-! ## 1. Finite Bilinear and Trilinear Rank Witnesses on `W^⊥` -/

private def matRowAct {k : ℕ} (M : Fin k → Fin k → Bool) (x : Cube k) : Cube k :=
  fun j => finsetXor Finset.univ (fun i => x i && M i j)

private theorem matRowAct_linear {k : ℕ} (M : Fin k → Fin k → Bool) : IsLinearMap (matRowAct M) :=
  fun x y => funext fun j => dotF2_add_left x y (fun i => M i j)

private theorem mat_singleton_covec {s n : ℕ} {F : (Fin s → Cube n) → Bool} {i : Fin s}
    (h : IsMultilinearOn {i} F) : ∃ v : Cube n, ∀ xs, F xs = dotF2 v (xs i) := by
  let g (x : Cube n) := F (fun _ => x)
  have he (xs : Fin s → Cube n) : F xs = g (xs i) :=
    h.1 _ _ (fun j hj => by obtain rfl := Finset.mem_singleton.mp hj; rfl)
  have hg (u v : Cube n) : g (vAdd u v) = xor (g u) (g v) := by
    have H := h.2 i (Finset.mem_singleton_self _) (fun _ => vZero) u v
    simpa only [he, Function.update_self] using H
  exact ⟨fun idx => g (stdBasis idx), fun xs => (he xs).trans (linear_coordinates g hg _).symm⟩

private theorem mat_rank_decomp {n a : ℕ} {F : (Fin 2 → Cube n) → Bool}
    (h : HasPartitionRankLe a F) :
    ∃ u v : Fin a → Cube n, ∀ xs,
      F xs = finsetXor Finset.univ (fun j => dotF2 (u j) (xs 0) && dotF2 (v j) (xs 1)) := by
  obtain ⟨P, ho, he⟩ := h
  have one : ∀ j : Fin a, ∃ u v : Cube n, ∀ xs, P j xs = (dotF2 u (xs 0) && dotF2 v (xs 1)) := by
    intro j
    obtain ⟨I, hn, hp, A, B, ha, hb, hpe⟩ := ho j
    have allI : ∀ I : Finset (Fin 2), I.Nonempty → I ≠ Finset.univ → I = {0} ∨ I = {1} := by decide
    rcases allI I hn hp with rfl | rfl
    · rw [show (Finset.univ : Finset (Fin 2)) \ {0} = {1} by decide] at hb
      obtain ⟨u, hu⟩ := mat_singleton_covec ha
      obtain ⟨v, hv⟩ := mat_singleton_covec hb
      exact ⟨u, v, fun xs => by rw [hpe, hu, hv]⟩
    · rw [show (Finset.univ : Finset (Fin 2)) \ {1} = {0} by decide] at hb
      obtain ⟨v, hv⟩ := mat_singleton_covec ha
      obtain ⟨u, hu⟩ := mat_singleton_covec hb
      exact ⟨u, v, fun xs => by rw [hpe, hu, hv, Bool.and_comm]⟩
  choose u v huv using one
  exact ⟨u, v, fun xs => (he xs).trans (finsetXor_congr rfl fun j _ => huv j xs)⟩

private theorem mat_border_invertible {k : ℕ} (M : Fin k → Fin k → Bool)
    (hM : IsInvertibleMatrix M) (d : Bool) (u v c : Cube k)
    (hc : matRowAct M c = v) (hd : dotF2 c u ≠ d) :
    IsInvertibleMatrix (Fin.cons (Fin.cons d v) (fun i => Fin.cons (u i) (M i))) := by
  have hinj : Function.Injective (matRowAct M) := hM.1
  let N : Fin (k + 1) → Cube (k + 1) := Fin.cons (Fin.cons d v) (fun i => Fin.cons (u i) (M i))
  change Function.Bijective (matRowAct N)
  apply Finite.injective_iff_bijective.mp
  intro x y hxy
  have hdiff : matRowAct N (vAdd x y) = vZero := by rw [matRowAct_linear, hxy, vAdd_self]
  suffices hz : ∀ z : Cube (k + 1), matRowAct N z = vZero → z = vZero by
    have h0 := congrArg (fun t => vAdd t y) (hz (vAdd x y) hdiff)
    simpa only [vAdd_cancel_right, zero_vAdd] using h0
  intro z hz
  have hsplit0 : matRowAct N z 0 = xor (z 0 && d) (dotF2 (tail z) u) := by
    unfold matRowAct
    rw [finsetXor_succAbove 0]
    rfl
  have hsplitS (j : Fin k) : matRowAct N z j.succ = xor (z 0 && v j) (matRowAct M (tail z) j) := by
    unfold matRowAct
    rw [finsetXor_succAbove 0]
    rfl
  have h0 := congrFun hz 0
  rw [hsplit0] at h0
  cases hzb : z 0 with
  | false =>
    have ht : matRowAct M (tail z) = matRowAct M vZero := by
      rw [isLinearMap_zero (matRowAct_linear M)]
      funext j
      have hj := congrFun hz j.succ
      rw [hsplitS j, hzb, Bool.false_and, Bool.false_xor] at hj
      exact hj
    have ht0 := hinj ht
    funext i
    exact Fin.cases hzb (fun j => congrFun ht0 j) i
  | true =>
    have eqb : ∀ p q : Bool, xor p q = false → q = p := by decide
    have ht : matRowAct M (tail z) = v := funext fun j => by
      have hj := congrFun hz j.succ
      rw [hsplitS j, hzb, Bool.true_and] at hj
      exact eqb _ _ hj
    have htc : tail z = c := hinj (ht.trans hc.symm)
    rw [hzb, Bool.true_and, htc] at h0
    exact False.elim (hd (eqb _ _ h0))

/-- A bilinear form `B` has an `R2`-witness on `ker (List.ofFn L)` if there exist `R2` pairs of
vectors in `ker (List.ofFn L)` spanning an invertible `R2 × R2` Gram matrix. -/
def HasQuadWitness {w n : ℕ} (L : Fin w → Cube n) (R2 : ℕ)
    (B : (Fin 2 → Cube n) → Bool) : Prop :=
  ∃ u v : Fin R2 → Cube n,
    (∀ p, ker (List.ofFn L) (u p) ∧ ker (List.ofFn L) (v p)) ∧
    IsInvertibleMatrix (fun p q => B ![u p, v q])

theorem hasQuadWitness_iff_ker {w1 w2 n R2 : ℕ} {L1 : Fin w1 → Cube n} {L2 : Fin w2 → Cube n}
    {B : (Fin 2 → Cube n) → Bool} (hker : ker (List.ofFn L1) = ker (List.ofFn L2)) :
    HasQuadWitness L1 R2 B ↔ HasQuadWitness L2 R2 B := by
  simp only [HasQuadWitness, hker]

theorem hasQuadWitness_sound {w n R2 : ℕ} {L : Fin w → Cube n}
    {B : (Fin 2 → Cube n) → Bool} (hw : HasQuadWitness L R2 B) :
    ∀ r < R2, ¬ HasSubspacePRLe (List.ofFn L) r B := by
  rintro r hr ⟨R, hR, hag⟩
  obtain ⟨u, v, huv, hinv⟩ := hw
  obtain ⟨a, b, hab⟩ := mat_rank_decomp hR
  let M : Fin R2 → Fin R2 → Bool := fun p q => B ![u p, v q]
  let f : Cube R2 → Cube r := fun x s => finsetXor Finset.univ (fun p => x p && dotF2 (a s) (u p))
  have hfinj : Function.Injective f := by
    intro x y hxy
    apply hinv.1
    funext q
    change matRowAct M x q = matRowAct M y q
    have hact : ∀ z : Cube R2,
        matRowAct M z q = finsetXor Finset.univ (fun s : Fin r => f z s && dotF2 (b s) (v q)) := by
      intro z
      unfold matRowAct
      have hM : ∀ p : Fin R2, (z p && M p q) =
          finsetXor Finset.univ (fun s : Fin r => z p && dotF2 (a s) (u p) && dotF2 (b s) (v q)) := by
        intro p
        have hp : M p q = R ![u p, v q] := hag ![u p, v q] (fun ν => by fin_cases ν; exact (huv p).1; exact (huv q).2)
        rw [hp, hab, ← finsetXor_and_const_left]
        exact finsetXor_congr rfl fun s _ => by simp [Bool.and_assoc]
      have hR' : ∀ s : Fin r, (f z s && dotF2 (b s) (v q)) =
          finsetXor Finset.univ (fun p : Fin R2 => z p && dotF2 (a s) (u p) && dotF2 (b s) (v q)) :=
        fun s => (finsetXor_and_const_right Finset.univ (fun p => z p && dotF2 (a s) (u p)) _).symm
      rw [finsetXor_congr rfl fun p _ => hM p, finsetXor_congr rfl fun s _ => hR' s]
      exact finsetXor_comm Finset.univ Finset.univ _
    rw [hact x, hact y, hxy]
  have hle := cube_injection_dim f hfinj
  omega

theorem hasQuadWitness_complete {w n R2 : ℕ} {L : Fin w → Cube n}
    {B : (Fin 2 → Cube n) → Bool} (hB : IsMultilinearForm B)
    (hfail : ¬ HasQuadWitness L R2 B) :
    ∃ r < R2, HasSubspacePRLe (List.ofFn L) r B := by
  classical
  by_contra hall
  push Not at hall
  apply hfail
  have aux : ∀ k : ℕ, k ≤ R2 → HasQuadWitness L k B := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨Fin.elim0, Fin.elim0, fun p => p.elim0, ?_⟩
      exact ⟨fun x y _ => cube_zero_unique x y, fun y => ⟨vZero, cube_zero_unique _ _⟩⟩
    | succ k ih =>
      intro hk
      obtain ⟨u, v, huv, hinv⟩ := ih (by omega)
      let M : Fin k → Fin k → Bool := fun p q => B ![u p, v q]
      let e : Cube k ≃ Cube k := Equiv.ofBijective (matRowAct M) hinv
      have he (x : Cube k) : matRowAct M (e.symm x) = x := e.apply_symm_apply x
      have he_lin : IsLinearMap e.symm := by
        intro x y
        apply e.injective
        change matRowAct M (e.symm (vAdd x y)) = matRowAct M (vAdd (e.symm x) (e.symm y))
        rw [he, matRowAct_linear, he, he]
      have hBleft : ∀ x1 x2 y, B ![vAdd x1 x2, y] = xor (B ![x1, y]) (B ![x2, y]) := by
        intro x1 x2 y
        have hu : ∀ z, Function.update (![x1, y] : Fin 2 → Cube n) 0 z = ![z, y] := by
          intro z; funext i; fin_cases i <;> rfl
        simpa only [hu] using hB 0 ![x1, y] x1 x2
      have hBright : ∀ x y1 y2, B ![x, vAdd y1 y2] = xor (B ![x, y1]) (B ![x, y2]) := by
        intro x y1 y2
        have hu : ∀ z, Function.update (![x, y1] : Fin 2 → Cube n) 1 z = ![x, z] := by
          intro z; funext i; fin_cases i <;> rfl
        simpa only [hu] using hB 1 ![x, y1] y1 y2
      let coeff (x : Cube n) : Cube k := e.symm (fun q => B ![x, v q])
      have hcoeff : IsLinearMap coeff := fun x1 x2 =>
        (congrArg e.symm (funext fun q => hBleft x1 x2 (v q))).trans (he_lin _ _)
      let vals (y : Cube n) : Cube k := fun p => B ![u p, y]
      let R (xs : Fin 2 → Cube n) : Bool := dotF2 (coeff (xs 0)) (vals (xs 1))
      have hR : HasPartitionRankLe k R := by
        refine ⟨fun p xs => coeff (xs 0) p && vals (xs 1) p, ?_, fun _ => rfl⟩
        intro p
        refine ⟨{0}, Finset.singleton_nonempty 0, by decide,
          fun xs => coeff (xs 0) p, fun xs => vals (xs 1) p, ?_, ?_, fun _ => rfl⟩
        · refine ⟨fun xs ys h => congrArg (fun z => coeff z p) (h 0 (by simp)), ?_⟩
          intro ν hν xs a b
          obtain rfl := Finset.mem_singleton.mp hν
          have hc := congrFun (hcoeff a b) p
          simpa [vAdd] using hc
        · rw [show (Finset.univ : Finset (Fin 2)) \ {0} = {1} by decide]
          refine ⟨fun xs ys h => congrArg (fun z => vals z p) (h 1 (by simp)), ?_⟩
          intro ν hν xs a b
          obtain rfl := Finset.mem_singleton.mp hν
          simpa using hBright (u p) a b
      have hne : ¬ (∀ xs, (∀ ν, ker (List.ofFn L) (xs ν)) → B xs = R xs) :=
        fun hag => hall k (by omega) ⟨R, hR, hag⟩
      push Not at hne
      obtain ⟨xs, hxs_ker, hxs_ne⟩ := hne
      have heta : ![xs 0, xs 1] = xs := by funext i; fin_cases i <;> rfl
      rw [← heta] at hxs_ne
      let u' : Fin (k + 1) → Cube n := Fin.cons (xs 0) u
      let v' : Fin (k + 1) → Cube n := Fin.cons (xs 1) v
      refine ⟨u', v', ?_, ?_⟩
      · intro p
        refine Fin.cases ⟨hxs_ker 0, hxs_ker 1⟩ (fun p' => huv p') p
      · have heqM : (fun p q => B ![u' p, v' q]) =
            Fin.cons (Fin.cons (B ![xs 0, xs 1]) (fun q => B ![xs 0, v q]))
              (fun p => Fin.cons (vals (xs 1) p) (M p)) := by
          funext p q
          refine Fin.cases ?_ (fun p' => ?_) p
          · refine Fin.cases rfl (fun _ => rfl) q
          · refine Fin.cases rfl (fun _ => rfl) q
        rw [heqM]
        exact mat_border_invertible M hinv (B ![xs 0, xs 1]) (vals (xs 1))
          (fun q => B ![xs 0, v q]) (coeff (xs 0)) (he _) (Ne.symm hxs_ne)
  exact aux R2 le_rfl

/-- Bounded-dimension order-3 analytic-rank witness inside `ker (List.ofFn L)`, using the
unconditional `F2Core.exists_bounded_subspace_ar` theorem. -/
def HasCubicWitness {w n : ℕ} (L : Fin w → Cube n) (A3 : ℕ)
    (T : (Fin 3 → Cube n) → Bool) : Prop :=
  ∃ ψ : Cube (A3 + 4) → Cube n,
    IsLinearMap ψ ∧
    (∀ u, ker (List.ofFn L) (ψ u)) ∧
    HasAnalyticRankGt A3 (pullbackForm ψ T)

theorem hasCubicWitness_iff_ker {w1 w2 n A3 : ℕ} {L1 : Fin w1 → Cube n} {L2 : Fin w2 → Cube n}
    {T : (Fin 3 → Cube n) → Bool} (hker : ker (List.ofFn L1) = ker (List.ofFn L2)) :
    HasCubicWitness L1 A3 T ↔ HasCubicWitness L2 A3 T := by
  simp only [HasCubicWitness, hker]

theorem hasCubicWitness_sound {w n A3 : ℕ} {L : Fin w → Cube n}
    {T : (Fin 3 → Cube n) → Bool} (hT : IsMultilinearForm T)
    (hw : HasCubicWitness L A3 T) :
    ∀ r ≤ A3, ¬ HasSubspacePRLe (List.ofFn L) r T := by
  rintro r hr ⟨R, hR, hag⟩
  obtain ⟨ψ, hψ_lin, hψ_ker, har⟩ := hw
  have heq : pullbackForm ψ T = pullbackForm ψ R :=
    funext fun xs => hag (fun ν => ψ (xs ν)) (fun ν => hψ_ker (xs ν))
  have hpr : HasPartitionRankLe A3 (pullbackForm ψ T) := by
    rw [heq]
    exact partitionRank_mono (by decide) hr (partitionRank_linear_comp hR (A := fun _ => ψ) (fun _ => hψ_lin))
  have hml : IsMultilinearForm (pullbackForm ψ T) :=
    multilinear_linear_comp hT (A := fun _ => ψ) (fun _ => hψ_lin)
  exact lovett_ar_le_pr 3 (by decide) _ A3 _ hml hpr har

theorem hasCubicWitness_complete_global {w n A3 : ℕ} {L : Fin w → Cube n}
    {T : (Fin 3 → Cube n) → Bool} (hT : IsMultilinearForm T)
    (hfail : ¬ HasCubicWitness L A3 T) :
    HasSliceRankLe (milBound3 (A3 + 1) + 3 * w) T := by
  obtain ⟨_, _, P, _, _, _, hP_lin, hP_ker, hP_fix, _, _⟩ := ker_projection (List.ofFn L)
  have hnot_ar : ¬ HasAnalyticRankGt (A3 + 1) (pullbackForm P T) := by
    intro har
    obtain ⟨ψ', hψ'_lin, har'⟩ := exists_bounded_subspace_ar A3 n n P T hP_lin hT har
    exact hfail ⟨fun u => P (ψ' u), fun x y => by dsimp only; rw [hψ'_lin, hP_lin],
      fun u => hP_ker (ψ' u), har'⟩
  have hmlP : IsMultilinearForm (pullbackForm P T) :=
    multilinear_linear_comp hT (A := fun _ => P) (fun _ => hP_lin)
  have hsrP : HasSliceRankLe (milBound3 (A3 + 1)) (pullbackForm P T) :=
    milBound3_spec (A3 + 1) hmlP hnot_ar
  have hdrop := subspace_restriction_rank_drop_pullback (by decide : 2 ≤ 3) hT (List.ofFn L)
    hP_lin (fun x hx => ⟨x, hP_fix x hx⟩) hsrP
  simpa only [List.length_ofFn] using hdrop

/-- A closed cubic presentation is `(R2, R3)`-regular if every nonzero quadratic combination
has an `R2`-witness on `W^⊥` and every nonzero cubic combination has an `R3`-witness on `W^⊥`. -/
def IsRegularPres {n w j t : ℕ} {P : BoolOp n} (R2 R3 : ℕ)
    (pres : ClosedCubicPres w j t P) : Prop :=
  (∀ lam : Fin j → Bool, (∃ i, lam i = true) →
    HasQuadWitness pres.L R2 (combPolar2 pres.Q lam)) ∧
  (∀ mu : Fin t → Bool, (∃ h, mu h = true) →
    HasCubicWitness pres.L R3 (combPolar3 pres.C mu))

theorem isRegularPres_sound_ranks {n w j t R2 R3 : ℕ} {P : BoolOp n}
    {pres : ClosedCubicPres w j t P} (hreg : IsRegularPres R2 R3 pres) :
    (∀ lam : Fin j → Bool, (∃ i, lam i = true) →
      ∀ rk < R2, ¬ HasSubspacePRLe (List.ofFn pres.L) rk (combPolar2 pres.Q lam)) ∧
    (∀ mu : Fin t → Bool, (∃ h, mu h = true) →
      ∀ rk < R3, ¬ HasSubspacePRLe (List.ofFn pres.L) rk (combPolar3 pres.C mu)) := by
  refine ⟨fun lam hlam => hasQuadWitness_sound (hreg.1 lam hlam), fun mu hmu rk hrk => ?_⟩
  have hml : IsMultilinearForm (combPolar3 pres.C mu) := by
    rw [← polar3_combBoolOp]
    exact polar_isMultilinear 3 _ (hasDegLe_combBoolOp (fun h => (pres.C_norm h).2) mu)
  exact hasCubicWitness_sound hml (hreg.2 mu hmu) rk (Nat.le_of_lt hrk)

private theorem iterDiff_congr_on_fix {n s : ℕ} {A : Cube n → Cube n} (hA : IsLinearMap A)
    {f g : BoolOp n} (hfg : ∀ x, A x = x → f x = g x) :
    ∀ (hs : Fin s → Cube n) (x : Cube n),
      (∀ ν, A (hs ν) = hs ν) → A x = x → iterDiff s hs f x = iterDiff s hs g x := by
  induction s with
  | zero => intro _ x _ hx; exact hfg x hx
  | succ s ih =>
    intro hs x hhs hx
    simp only [iterDiff, rawDiff]
    have hadd : A (vAdd x (hs 0)) = vAdd x (hs 0) := by rw [hA, hx, hhs 0]
    rw [ih (fun i => hs i.succ) (vAdd x (hs 0)) (fun i => hhs i.succ) hadd,
        ih (fun i => hs i.succ) x (fun i => hhs i.succ) hx]

private theorem polar_congr_on_fix {n s : ℕ} {A : Cube n → Cube n} (hA : IsLinearMap A)
    {f g : BoolOp n} (hfg : ∀ x, A x = x → f x = g x)
    (hs : Fin s → Cube n) (hhs : ∀ ν, A (hs ν) = hs ν) :
    polar s f hs = polar s g hs :=
  iterDiff_congr_on_fix hA hfg hs vZero hhs (isLinearMap_zero hA)

private theorem linear_fix_of_basis {k n : ℕ} {A : Cube n → Cube n} {ψ : Cube k → Cube n}
    (hA : IsLinearMap A) (hψ : IsLinearMap ψ)
    (hb : ∀ i : Fin k, A (ψ (stdBasis i)) = ψ (stdBasis i)) (u : Cube k) :
    A (ψ u) = ψ u := by
  have hexp : ∀ {m : ℕ} (f : Cube m → Cube n), IsLinearMap f →
      ∀ x : Cube m, f x = linSum (fun i => f (stdBasis i)) x := by
    intro m f hf x
    funext j
    have h1 := linSum_apply (fun v : Cube n => v j) (fun _ _ => rfl) (fun i => f (stdBasis i)) x
    have h2 := linear_coordinates (fun v => f v j) (fun a b => congrFun (hf a b) j) x
    exact h2.symm.trans h1.symm
  have hcomp : IsLinearMap (fun x => A (ψ x)) := fun x y => by dsimp only; rw [hψ, hA]
  rw [hexp (fun x => A (ψ x)) hcomp u, hexp ψ hψ u]
  exact congrArg (fun g => linSum g u) (funext hb)

private theorem cubeList_length (m : ℕ) : (cubeList m).length = 2 ^ m := by
  induction m with
  | zero => simp [cubeList]
  | succ m ih => simp [cubeList, ih, Nat.pow_succ]; omega

/-- Collect all witness vectors for a regular presentation into a single list `U` of uniformly
bounded length inside `W^⊥`; any linear map `A` fixing every vector in `U` preserves regularity. -/
private theorem collect_witness_vectors {n w j t R2 R3 : ℕ} {P : BoolOp n}
    (pres : ClosedCubicPres w j t P) (hreg : IsRegularPres R2 R3 pres) :
    ∃ U : List (Cube n),
      U.length ≤ 2 ^ j * (2 * R2) + 2 ^ t * (R3 + 4) ∧
      (∀ u ∈ U, ker (List.ofFn pres.L) u) ∧
      ∀ (comp' : ClosedCubicPres w j t P) (A : Cube n → Cube n),
        IsLinearMap A →
        comp'.L = (fun a => dualMap A (pres.L a)) →
        (∀ u ∈ U, A u = u) →
        (∀ x, A x = x → (∀ i, comp'.Q i x = pres.Q i x) ∧ (∀ h, comp'.C h x = pres.C h x)) →
        IsRegularPres R2 R3 comp' := by
  classical
  let qVecs (lam : Cube j) : List (Cube n) :=
    if h : ∃ i, lam i = true then
      let hw := hreg.1 lam h
      List.ofFn hw.choose ++ List.ofFn hw.choose_spec.choose
    else []
  let cVecs (mu : Cube t) : List (Cube n) :=
    if h : ∃ i, mu i = true then
      let hw := hreg.2 mu h
      List.ofFn (fun k : Fin (R3 + 4) => hw.choose (stdBasis k))
    else []
  let UQ : List (Cube n) := (cubeList j).flatMap qVecs
  let UC : List (Cube n) := (cubeList t).flatMap cVecs
  let U : List (Cube n) := UQ ++ UC
  have hlen_flat : ∀ {α : Type} (l : List α) (f : α → List (Cube n)) (k : ℕ),
      (∀ a ∈ l, (f a).length ≤ k) → (l.flatMap f).length ≤ l.length * k := by
    intro α l f k hfk
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have h1 := hfk a (by simp)
      have h2 := ih (fun x hx => hfk x (by simp [hx]))
      omega
  refine ⟨U, ?_, ?_, ?_⟩
  · simp only [U, List.length_append]
    have h1 : UQ.length ≤ (cubeList j).length * (2 * R2) := by
      apply hlen_flat
      intro lam _
      dsimp only [qVecs]
      split <;> simp; omega
    have h2 : UC.length ≤ (cubeList t).length * (R3 + 4) := by
      apply hlen_flat
      intro mu _
      dsimp only [cVecs]
      split <;> simp
    rw [cubeList_length j] at h1
    rw [cubeList_length t] at h2
    omega
  · intro u hu
    rcases List.mem_append.mp hu with hq | hc
    · rcases List.mem_flatMap.mp hq with ⟨lam, _, hmem⟩
      dsimp only [qVecs] at hmem
      split at hmem
      · rename_i hlive
        have hspec := (hreg.1 lam hlive).choose_spec.choose_spec.1
        rcases List.mem_append.mp hmem with h1 | h2
        · rcases List.mem_ofFn.mp h1 with ⟨p, rfl⟩; exact (hspec p).1
        · rcases List.mem_ofFn.mp h2 with ⟨p, rfl⟩; exact (hspec p).2
      · contradiction
    · rcases List.mem_flatMap.mp hc with ⟨mu, _, hmem⟩
      dsimp only [cVecs] at hmem
      split at hmem
      · rename_i hlive
        have hspec := (hreg.2 mu hlive).choose_spec.2.1
        rcases List.mem_ofFn.mp hmem with ⟨k, rfl⟩
        exact hspec (stdBasis k)
      · contradiction
  · intro comp' A hA hL' hfixU hfixQC
    have hker_pull : ∀ x : Cube n, ker (List.ofFn pres.L) x → A x = x →
        ker (List.ofFn comp'.L) x := by
      intro x hx hAx α hα
      rw [hL'] at hα
      rcases List.mem_ofFn.mp hα with ⟨a, rfl⟩
      rw [dotF2_dualMap A hA, hAx]
      exact hx (pres.L a) (List.mem_ofFn.mpr ⟨a, rfl⟩)
    refine ⟨?_, ?_⟩
    · intro lam hlive
      let hw := hreg.1 lam hlive
      let u := hw.choose
      let v := hw.choose_spec.choose
      have huv := hw.choose_spec.choose_spec.1
      have hinv := hw.choose_spec.choose_spec.2
      have hfix_u : ∀ p, A (u p) = u p := fun p => by
        apply hfixU
        apply List.mem_append_left
        refine List.mem_flatMap.mpr ⟨lam, mem_cubeList lam, ?_⟩
        simp only [qVecs, hlive, ↓reduceDIte]
        exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨p, rfl⟩)
      have hfix_v : ∀ p, A (v p) = v p := fun p => by
        apply hfixU
        apply List.mem_append_left
        refine List.mem_flatMap.mpr ⟨lam, mem_cubeList lam, ?_⟩
        simp only [qVecs, hlive, ↓reduceDIte]
        exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨p, rfl⟩)
      refine ⟨u, v, fun p => ⟨hker_pull _ (huv p).1 (hfix_u p), hker_pull _ (huv p).2 (hfix_v p)⟩, ?_⟩
      have heqM : (fun p q => combPolar2 comp'.Q lam ![u p, v q]) =
          (fun p q => combPolar2 pres.Q lam ![u p, v q]) := by
        funext p q
        rw [← polar2_combBoolOp, ← polar2_combBoolOp]
        exact polar_congr_on_fix hA
          (fun x hx => finsetXor_congr rfl fun i _ => by rw [(hfixQC x hx).1 i])
          ![u p, v q] (fun ν => by fin_cases ν; exact hfix_u p; exact hfix_v q)
      rwa [heqM]
    · intro mu hlive
      let hw := hreg.2 mu hlive
      let ψ := hw.choose
      have hψ_lin := hw.choose_spec.1
      have hψ_ker := hw.choose_spec.2.1
      have har := hw.choose_spec.2.2
      have hfix_ψ : ∀ x : Cube (R3 + 4), A (ψ x) = ψ x :=
        linear_fix_of_basis hA hψ_lin fun k => by
          apply hfixU
          apply List.mem_append_right
          refine List.mem_flatMap.mpr ⟨mu, mem_cubeList mu, ?_⟩
          simp only [cVecs, hlive, ↓reduceDIte]
          exact List.mem_ofFn.mpr ⟨k, rfl⟩
      refine ⟨ψ, hψ_lin, fun x => hker_pull _ (hψ_ker x) (hfix_ψ x), ?_⟩
      have heqT : pullbackForm ψ (combPolar3 comp'.C mu) = pullbackForm ψ (combPolar3 pres.C mu) := by
        funext xs
        change combPolar3 comp'.C mu (fun ν => ψ (xs ν)) = combPolar3 pres.C mu (fun ν => ψ (xs ν))
        rw [← polar3_combBoolOp, ← polar3_combBoolOp]
        exact polar_congr_on_fix hA
          (fun x hx => finsetXor_congr rfl fun h _ => by rw [(hfixQC x hx).2 h])
          (fun ν => ψ (xs ν)) (fun ν => hfix_ψ (xs ν))
      rwa [heqT]

/-! ## 2. Padding, Compressing, and Canonical Subspace Sets -/

open Classical in
/-- Canonical set of covectors in `span(L)`. -/
noncomputable def spanSet {w n : ℕ} (L : Fin w → Cube n) : Finset (Cube n) :=
  Finset.univ.filter (fun α => decide (InSpan (List.ofFn L) α))

theorem mem_spanSet {w n : ℕ} (L : Fin w → Cube n) (α : Cube n) :
    α ∈ spanSet L ↔ InSpan (List.ofFn L) α := by
  classical
  simp [spanSet]

def padLinearPres {n w wCap j t : ℕ} {P : BoolOp n}
    (pres : ClosedCubicPres w j t P) (hw : w ≤ wCap) :
    ClosedCubicPres wCap j t P where
  L := fun a => if h : a.val < w then pres.L ⟨a.val, h⟩ else vZero
  Q := pres.Q
  C := pres.C
  dec := fun lv qv cv => pres.dec (fun a => lv (a.castLE hw)) qv cv
  Q_norm := pres.Q_norm
  C_norm := pres.C_norm
  Q_closed := fun i => by
    obtain ⟨c, hc⟩ := pres.Q_closed i
    refine ⟨fun a => if h : a.val < w then c ⟨a.val, h⟩ else false, fun x => ?_⟩
    rw [hc x]
    have hcard : (Finset.univ.filter (fun a : Fin w => (c a && dotF2 (pres.L a) x) = true)).card =
        (Finset.univ.filter (fun a : Fin wCap =>
          ((if h : a.val < w then c ⟨a.val, h⟩ else false) &&
           dotF2 (if h : a.val < w then pres.L ⟨a.val, h⟩ else vZero) x) = true)).card := by
      refine Finset.card_bij (fun a _ => a.castLE hw) ?_ ?_ ?_
      · intro a ha; simpa [a.isLt] using ha
      · intro a _ b _ h; exact Fin.castLE_injective hw h
      · intro a ha
        have h2 := (Finset.mem_filter.mp ha).2
        split at h2
        · rename_i hlt
          exact ⟨⟨a.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hlt] using h2⟩, Fin.ext rfl⟩
        · simp at h2
    simp only [finsetXor, hcard]
  C_closed := fun h => by
    obtain ⟨a, D, hDdeg, hDeq⟩ := pres.C_closed h
    let proj : Cube wCap → Cube w := fun lv b => lv (b.castLE hw)
    have hproj : IsLinearMap proj := fun _ _ => rfl
    refine ⟨a, fun lv => D (proj lv), degree_linear_comp hDdeg proj hproj, fun x => ?_⟩
    rw [hDeq x]
    congr 2
    funext b
    simp [proj, b.isLt]
  eval_eq := fun x => by
    rw [pres.eval_eq x]
    congr 1
    funext a
    simp [a.isLt]

theorem compressLinearPres {n w j t : ℕ} {P : BoolOp n}
    (pres : ClosedCubicPres w j t P) :
    ∃ (w' : ℕ) (pres' : ClosedCubicPres w' j t P),
      w' ≤ w ∧ Independent (List.ofFn pres'.L) ∧
      ker (List.ofFn pres'.L) = ker (List.ofFn pres.L) ∧
      pres'.Q = pres.Q ∧ pres'.C = pres.C := by
  obtain ⟨w', L', M, hw', hLind, hker, hM⟩ := compress_rows pres.L
  let mapL : Cube w' → Cube w := fun lv a => dotF2 (M a) lv
  have hmapL_lin : IsLinearMap mapL := fun u v => funext fun a => dotF2_add_right (M a) u v
  have hmapL_eval : ∀ x : Cube n, mapL (fun b => dotF2 (L' b) x) = fun a => dotF2 (pres.L a) x := by
    intro x; funext a; rw [hM a, dotF2_linSum, dotF2_comm]
  let pres' : ClosedCubicPres w' j t P := {
    L := L'
    Q := pres.Q
    C := pres.C
    dec := fun lv qv cv => pres.dec (mapL lv) qv cv
    Q_norm := pres.Q_norm
    C_norm := pres.C_norm
    Q_closed := fun i => by
      obtain ⟨c, hc⟩ := pres.Q_closed i
      refine ⟨fun b => finsetXor Finset.univ (fun a => c a && M a b), fun x => ?_⟩
      rw [hc x]
      have h1 : ∀ a, (c a && dotF2 (pres.L a) x) =
          finsetXor Finset.univ (fun b => c a && M a b && dotF2 (L' b) x) := by
        intro a
        rw [hM a, dotF2_linSum_eq_finsetXor, ← finsetXor_and_const_left]
        exact finsetXor_congr rfl fun b _ => by rw [Bool.and_assoc]
      have h2 : ∀ b, (finsetXor Finset.univ (fun a => c a && M a b) && dotF2 (L' b) x) =
          finsetXor Finset.univ (fun a => c a && M a b && dotF2 (L' b) x) :=
        fun b => (finsetXor_and_const_right Finset.univ (fun a => c a && M a b) (dotF2 (L' b) x)).symm
      rw [finsetXor_congr rfl fun a _ => h1 a, finsetXor_congr rfl fun b _ => h2 b]
      exact finsetXor_comm Finset.univ Finset.univ _
    C_closed := fun h => by
      obtain ⟨a, D, hDdeg, hDeq⟩ := pres.C_closed h
      refine ⟨a, fun lv => D (mapL lv), degree_linear_comp hDdeg mapL hmapL_lin, fun x => ?_⟩
      dsimp only
      rw [hDeq x, hmapL_eval x]
    eval_eq := fun x => by rw [pres.eval_eq x, hmapL_eval x]
  }
  exact ⟨w', pres', hw', hLind, hker, rfl, rfl⟩

/-! ## 3. Dual Collapse Map and Counting Lemma -/

private theorem independent_append_inter {n : ℕ} {BI BV BW : List (Cube n)}
    (hV : Independent (BV ++ BI)) (hW : Independent (BW ++ BI))
    (hinter : ∀ x : Cube n, InSpan (BV ++ BI) x → InSpan (BW ++ BI) x → InSpan BI x) :
    Independent (BW ++ (BV ++ BI)) := by
  rw [independent_iff_linSum_inj] at hV hW ⊢
  intro s hs
  let e : Fin (BW ++ (BV ++ BI)).length ≃ Fin (BW.length + (BV ++ BI).length) :=
    finCongr (by simp)
  let sW : Cube BW.length := fun i => s (e.symm (Fin.castAdd _ i))
  let sVI : Cube (BV ++ BI).length := fun j => s (e.symm (Fin.natAdd _ j))
  have hsplit : linSum (BW ++ (BV ++ BI)).get s =
      vAdd (linSum BW.get sW) (linSum (BV ++ BI).get sVI) := by
    funext idx
    change linSum _ s idx = xor (linSum BW.get sW idx) (linSum (BV ++ BI).get sVI idx)
    rw [← dotF2_stdBasis_right (linSum _ s) idx,
        ← dotF2_stdBasis_right (linSum BW.get sW) idx,
        ← dotF2_stdBasis_right (linSum (BV ++ BI).get sVI) idx,
        dotF2_linSum_eq_finsetXor, dotF2_linSum_eq_finsetXor, dotF2_linSum_eq_finsetXor]
    rw [← finsetXor_append]
    exact finsetXor_equiv e (fun _ => by simp) fun i => by
      generalize hq : e i = q
      have hsym : i = e.symm q := e.eq_symm_apply.mpr hq
      subst hsym
      refine Fin.addCases (fun a => ?_) (fun b => ?_) q
      · simp [sW, e, List.getElem_append_left a.isLt]
      · simp only [Fin.append_right, sVI]
        simp [e, List.getElem_append_right (Nat.le_add_right BW.length b.val)]
  rw [hsplit] at hs
  have heq : linSum BW.get sW = linSum (BV ++ BI).get sVI := by
    have h1 := congrArg (fun z => vAdd z (linSum (BV ++ BI).get sVI)) hs
    simpa only [vAdd_cancel_right, zero_vAdd] using h1
  have hinV : InSpan (BV ++ BI) (linSum BW.get sW) := heq ▸ inSpan_of_sum (BV ++ BI) sVI
  have hinW : InSpan (BW ++ BI) (linSum BW.get sW) := fun x hx =>
    inSpan_of_sum BW sW x ((ker_append BW BI x).mp hx).1
  have hinI : InSpan BI (linSum BW.get sW) := hinter _ hinV hinW
  have hI_ind : Independent BI := by
    rw [independent_iff_linSum_inj]
    intro t ht
    let t0 : Cube (BV ++ BI).length := fun j =>
      if h : j.val < BV.length then false else t ⟨j.val - BV.length, by have := j.isLt; simp at this; omega⟩
    have ht0 : linSum (BV ++ BI).get t0 = linSum BI.get t := by
      funext idx
      rw [← dotF2_stdBasis_right (linSum (BV ++ BI).get t0) idx,
          ← dotF2_stdBasis_right (linSum BI.get t) idx,
          dotF2_linSum_eq_finsetXor, dotF2_linSum_eq_finsetXor]
      let e2 : Fin (BV ++ BI).length ≃ Fin (BV.length + BI.length) := finCongr (by simp)
      rw [finsetXor_equiv e2 (t := Finset.univ) (fun _ => by simp)
          (g := Fin.append (fun _ => false) (fun k => t k && dotF2 (BI.get k) (stdBasis idx))) ?_,
          finsetXor_append, finsetXor_false, Bool.false_xor]
      intro j
      generalize hq : e2 j = q
      have hsym : j = e2.symm q := e2.eq_symm_apply.mpr hq
      subst hsym
      refine Fin.addCases (fun a => by simp [t0, e2, a.isLt]) (fun b => ?_) q
      have hnot : ¬ (BV.length + b.val < BV.length) := by omega
      simp [t0, e2, hnot, List.getElem_append_right (Nat.le_add_right BV.length b.val)]
    have hz := hV t0 (ht0.trans ht)
    funext k
    have hk := congrFun hz ⟨BV.length + k.val, by simp⟩
    simpa [t0, vZero] using hk
  obtain ⟨sI, hsI⟩ := span_representation hI_ind hinI
  let eW : Fin (BW ++ BI).length ≃ Fin (BW.length + BI.length) := finCongr (by simp)
  let sWI : Cube (BW ++ BI).length := fun i => Fin.append sW sI (eW i)
  have hsWI : linSum (BW ++ BI).get sWI = vZero := by
    have hsp : linSum (BW ++ BI).get sWI = vAdd (linSum BW.get sW) (linSum BI.get sI) := by
      funext idx
      change linSum _ sWI idx = xor (linSum BW.get sW idx) (linSum BI.get sI idx)
      rw [← dotF2_stdBasis_right (linSum (BW ++ BI).get sWI) idx,
          ← dotF2_stdBasis_right (linSum BW.get sW) idx,
          ← dotF2_stdBasis_right (linSum BI.get sI) idx,
          dotF2_linSum_eq_finsetXor, dotF2_linSum_eq_finsetXor, dotF2_linSum_eq_finsetXor,
          ← finsetXor_append]
      exact finsetXor_equiv eW (fun _ => by simp) fun i => by
        generalize hq : eW i = q
        have hsym : i = eW.symm q := eW.eq_symm_apply.mpr hq
        subst hsym
        refine Fin.addCases (fun a => by simp [sWI, eW, List.getElem_append_left a.isLt])
          (fun b => by simp [sWI, eW, List.getElem_append_right (Nat.le_add_right BW.length b.val)]) q
    rw [hsp, hsI, vAdd_self]
  have hsWI0 := hW sWI hsWI
  have hsW0 : sW = vZero := funext fun a => by
    have ha := congrFun hsWI0 (eW.symm (Fin.castAdd BI.length a))
    simpa [sWI, vZero] using ha
  rw [hsW0, linSum_zero] at heq
  have hsVI0 : sVI = vZero := hV sVI heq.symm
  funext i
  generalize hq : e i = q
  have hsym : i = e.symm q := e.eq_symm_apply.mpr hq
  subst hsym
  refine Fin.addCases (fun a => congrFun hsW0 a) (fun b => congrFun hsVI0 b) q

/-- Given a subspace `V = span(V_rows)`, a subspace `W = span(W_rows)`, a witness list `U ⊆ W^⊥`,
a basis `BI` of `V ∩ W` extended to `BV ++ BI` (for `V`) and `BW ++ BI` (for `W`), and an odd
covector `η` annihilating `U`, construct a linear map `A : Cube n → Cube n` fixing `vOne`, `U`,
and every covector in `V`, while mapping `W` into `span(η :: BI)`. -/
private theorem exists_collapse_map {n wV wW : ℕ}
    (V : Fin wV → Cube n) (W : Fin wW → Cube n) (U : List (Cube n))
    (hU : ∀ u ∈ U, ker (List.ofFn W) u)
    (BI BV BW : List (Cube n))
    (hV_ind : Independent (BV ++ BI)) (hV_ker : ker (BV ++ BI) = ker (List.ofFn V))
    (hW_ind : Independent (BW ++ BI)) (hW_ker : ker (BW ++ BI) = ker (List.ofFn W))
    (hinter : ∀ x, InSpan (BV ++ BI) x → InSpan (BW ++ BI) x → InSpan BI x)
    (η : Cube n) (hη_odd : dotF2 η vOne = true) (hη_U : ∀ u ∈ U, dotF2 η u = false) :
    ∃ A : Cube n → Cube n,
      IsLinearMap A ∧ A vOne = vOne ∧
      (∀ u ∈ U, A u = u) ∧
      (∀ a : Fin wV, dualMap A (V a) = V a) ∧
      (∀ α : Cube n, InSpan (List.ofFn (fun a => dualMap A (W a))) α →
        InSpan (η :: BI) α) := by
  have hWVI : Independent (BW ++ (BV ++ BI)) := independent_append_inter hV_ind hW_ind hinter
  obtain ⟨BC, _, hFull_ind, hFull_ker⟩ :=
    extend_basis (List.ofFn (stdBasis (n := n))) (BW ++ (BV ++ BI)) hWVI
  let Bfull := BC ++ (BW ++ (BV ++ BI))
  have hFull_span : ∀ x : Cube n, InSpan Bfull x := by
    intro x y hy
    rw [hFull_ker, ker_append] at hy
    have hy0 : y = vZero := funext fun i => by
      have hi := hy.1 (stdBasis i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
      simpa [vZero] using hi
    rw [hy0, dotF2_zero_right]
  let img (k : Fin Bfull.length) : Cube n :=
    let b := Bfull.get k
    if BC.length ≤ k.val ∧ k.val < BC.length + BW.length then
      if dotF2 b vOne then η else vZero
    else b
  let F : Cube n → Cube n := fun x => linSum img (dualMap (sectionMap Bfull hFull_ind) x)
  have hF_lin : IsLinearMap F := fun x y => by
    simp only [F, dualMap_add, linSum_add]
  have hF_basis : ∀ k : Fin Bfull.length, F (Bfull.get k) = img k := by
    intro k
    have hcoord : dualMap (sectionMap Bfull hFull_ind) (Bfull.get k) = stdBasis k := by
      funext l
      change dotF2 (Bfull.get k) (sectionMap Bfull hFull_ind (stdBasis l)) = decide (l = k)
      have hsr := congrFun (section_right Bfull hFull_ind (stdBasis l)) k
      simpa [syndrome, stdBasis, eq_comm] using hsr
    simp only [F, hcoord]
    funext i
    rw [← dotF2_stdBasis_right (linSum img (stdBasis k)) i, dotF2_linSum,
      dotF2_stdBasis_right, dotF2_stdBasis_right]
  let A : Cube n → Cube n := dualMap F
  have hA_lin : IsLinearMap A := dualMap_add F
  have hA_dual : dualMap A = F := dualMap_dualMap hF_lin
  have hdot_basis_eq : ∀ z : Cube n,
      (∀ k : Fin Bfull.length, dotF2 (img k) z = dotF2 (Bfull.get k) z) → A z = z := by
    intro z hbz
    funext i
    rw [← dotF2_stdBasis_left i (A z), ← dotF2_stdBasis_left i z,
      ← dotF2_dualMap A hA_lin, hA_dual]
    obtain ⟨s, hs⟩ := span_representation hFull_ind (hFull_span (stdBasis i))
    have hFs : F (linSum Bfull.get s) = linSum img s := by
      funext j
      rw [linSum_apply (fun v => F v j) (fun a b => congrFun (hF_lin a b) j) Bfull.get s,
          linSum_apply (fun v => v j) (fun _ _ => rfl) img s]
      simp only [hF_basis]
    rw [hs, hFs, dotF2_linSum_eq_finsetXor, dotF2_linSum_eq_finsetXor]
    exact finsetXor_congr rfl fun k _ => by rw [hbz k]
  refine ⟨A, hA_lin, ?_, ?_, ?_, ?_⟩
  · apply hdot_basis_eq vOne
    intro k
    dsimp only [img]
    split
    · cases h1 : dotF2 (Bfull.get k) vOne <;> simp [hη_odd]
    · rfl
  · intro u hu
    apply hdot_basis_eq u
    intro k
    dsimp only [img]
    split
    · rename_i hrange
      have hmemW : Bfull.get k ∈ BW := by
        simp only [Bfull, List.get_eq_getElem]
        rw [List.getElem_append_right hrange.1, List.getElem_append_left (by omega)]
        exact List.getElem_mem _
      have hdot0 : dotF2 (Bfull.get k) u = false := by
        have hku := hU u hu
        rw [← hW_ker, ker_append] at hku
        exact hku.1 _ hmemW
      change dotF2 (if dotF2 (Bfull.get k) vOne = true then η else vZero) u = dotF2 (Bfull.get k) u
      rw [hdot0]
      cases dotF2 (Bfull.get k) vOne <;> simp [hη_U u hu]
    · rfl
  · intro a
    rw [hA_dual]
    have hinV : InSpan (BV ++ BI) (V a) := fun x hx => by
      rw [hV_ker] at hx; exact hx (V a) (List.mem_ofFn.mpr ⟨a, rfl⟩)
    obtain ⟨s, hs⟩ := span_representation hV_ind hinV
    rw [hs]
    have hmap : ∀ (m : ℕ) (g : Fin m → Cube n) (c : Cube m),
        (∀ i, F (g i) = g i) → F (linSum g c) = linSum g c := by
      intro m g c hfg
      induction m with
      | zero => simp [linSum, isLinearMap_zero hF_lin]
      | succ m ih =>
        simp only [linSum]
        rw [hF_lin, ih (fun i => g i.succ) (tail c) (fun i => hfg i.succ)]
        congr 1
        cases c 0
        · simp [isLinearMap_zero hF_lin]
        · simp [hfg 0]
    apply hmap
    intro j
    have hjlt : j.val < BV.length + BI.length := by simpa using j.isLt
    let k : Fin Bfull.length := ⟨BC.length + BW.length + j.val, by simp [Bfull]; omega⟩
    have hk_eq : Bfull.get k = (BV ++ BI).get j := by
      simp only [Bfull, k, List.get_eq_getElem]
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      congr 1; omega
    have hnot : ¬ (BC.length ≤ k.val ∧ k.val < BC.length + BW.length) := by dsimp [k]; omega
    rw [← hk_eq, hF_basis k]
    simp [img, hnot]
  · intro α hα
    -- It suffices to show F (W a) ∈ InSpan (η :: BI) for every a : Fin wW.
    have hFa : ∀ a : Fin wW, InSpan (η :: BI) (F (W a)) := by
      intro a
      have hinW : InSpan (BW ++ BI) (W a) := fun x hx => by
        rw [hW_ker] at hx; exact hx (W a) (List.mem_ofFn.mpr ⟨a, rfl⟩)
      obtain ⟨s, hs⟩ := span_representation hW_ind hinW
      rw [hs]
      intro x hx
      have hxη : dotF2 η x = false := (ker_cons η BI x).mp hx |>.1
      have hxI : ker BI x := (ker_cons η BI x).mp hx |>.2
      have hlin := linSum_apply (fun v => dotF2 (F v) x)
        (fun u v => by rw [hF_lin, dotF2_add_left]) (BW ++ BI).get s
      rw [hlin]
      have hall0 : (fun j : Fin (BW ++ BI).length => dotF2 (F ((BW ++ BI).get j)) x) = vZero := by
        funext j
        by_cases hj : j.val < BW.length
        · let k : Fin Bfull.length := ⟨BC.length + j.val, by simp [Bfull]; omega⟩
          have hk_eq : Bfull.get k = (BW ++ BI).get j := by
            simp only [Bfull, k, List.get_eq_getElem]
            rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega),
                List.getElem_append_left hj]
            congr 1; omega
          have hrg : BC.length ≤ k.val ∧ k.val < BC.length + BW.length := by dsimp [k]; omega
          rw [← hk_eq, hF_basis k]
          simp only [img, hrg, and_self, ↓reduceIte, vZero]
          cases dotF2 (Bfull.get k) vOne <;> simp [hxη]
        · let jI : Fin BI.length := ⟨j.val - BW.length, by have := j.isLt; simp at this; omega⟩
          let k : Fin Bfull.length := ⟨BC.length + BW.length + BV.length + jI.val, by simp [Bfull]; omega⟩
          have hk_eq : Bfull.get k = BI.get jI := by
            simp only [Bfull, k, List.get_eq_getElem]
            rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
                List.getElem_append_right (by omega)]
            congr 1; omega
          have hj_eq : (BW ++ BI).get j = BI.get jI := by
            simp only [jI, List.get_eq_getElem]
            rw [List.getElem_append_right (by omega)]
          have hnot : ¬ (BC.length ≤ k.val ∧ k.val < BC.length + BW.length) := by dsimp [k]; omega
          rw [hj_eq, ← hk_eq, hF_basis k]
          simp only [img, hnot, ↓reduceIte, hk_eq, vZero]
          exact hxI (BI.get jI) (List.getElem_mem _)
      rw [hall0, dotF2_zero_left]
    intro x hx
    apply hα x
    intro v hv
    rcases List.mem_ofFn.mp hv with ⟨a, rfl⟩
    rw [hA_dual]
    exact hFa a x hx

/-- Elementary Hamming ball bound: `|{δ : Cube n | wt δ ≤ B}| ≤ (n + 1) ^ B`. -/
private theorem hamming_ball_card_le (n B : ℕ) :
    (Finset.univ.filter (fun δ : Cube n => wt δ ≤ B)).card ≤ (n + 1) ^ B := by
  classical
  let f : (Fin B → Option (Fin n)) → Cube n := fun g i => decide (∃ t : Fin B, g t = some i)
  have hsub : Finset.univ.filter (fun δ : Cube n => wt δ ≤ B) ⊆ Finset.univ.image f := by
    intro δ hδ
    have hwt : (vecSupp δ).toList.length ≤ B := by
      simpa [card_vecSupp] using (Finset.mem_filter.mp hδ).2
    let l := (vecSupp δ).toList
    let g : Fin B → Option (Fin n) := fun t => l[t.val]?
    refine Finset.mem_image.mpr ⟨g, Finset.mem_univ g, ?_⟩
    funext i
    simp only [f, g]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨t, ht⟩
      have hmem : i ∈ l := List.mem_of_getElem? ht
      exact mem_vecSupp.mp (Finset.mem_toList.mp hmem)
    · intro hi
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem (Finset.mem_toList.mpr (mem_vecSupp.mpr hi))
      exact ⟨⟨idx, Nat.lt_of_lt_of_le hidx hwt⟩, by dsimp [g]; rw [List.getElem?_eq_getElem hidx, hget]⟩
  calc
    (Finset.univ.filter (fun δ : Cube n => wt δ ≤ B)).card
        ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin B → Option (Fin n))).card := Finset.card_image_le
    _ = (n + 1) ^ B := by simp

/-- Pure `ℕ` exponential dominance: `∃ N0, ∀ n ≥ N0, C * (n + 1) ^ B < 2 ^ n`. -/
private theorem exists_pow_lt_two_pow (C B : ℕ) :
    ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n → C * (n + 1) ^ B < 2 ^ n := by
  let a : ℕ := B + 1
  have hbase : 2 * a * a + 4 * a < 2 ^ (2 * a + 3) := by
    have aux : ∀ m : ℕ, 2 * m * m + 4 * m < 2 ^ (2 * m + 3) := by
      intro m
      induction m with
      | zero => decide
      | succ m ih =>
        have hpow : 2 ^ (2 * (m + 1) + 3) = 4 * 2 ^ (2 * m + 3) := by
          rw [show 2 * (m + 1) + 3 = (2 * m + 3) + 2 by omega, Nat.pow_add]; omega
        rw [hpow]
        cases m with
        | zero => decide
        | succ k => nlinarith
    exact aux a
  have hlin : ∀ q : ℕ, 2 * a + 3 ≤ q → a * (q + 1) ≤ 2 ^ q := by
    intro q hq
    induction q with
    | zero => omega
    | succ q ih =>
      by_cases heq : q + 1 = 2 * a + 3
      · rw [heq]
        have : a * (2 * a + 3 + 1) = 2 * a * a + 4 * a := by ring
        omega
      · have ih' := ih (by omega)
        have hpow : 2 ^ (q + 1) = 2 * 2 ^ q := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow]
        nlinarith
  refine ⟨max (a * (2 * a + 3)) (a * (C + 1)), fun n hn => ?_⟩
  let q : ℕ := n / a
  have ha0 : 0 < a := by omega
  have hq1 : 2 * a + 3 ≤ q := Nat.le_div_iff_mul_le ha0 |>.mpr (by rw [Nat.mul_comm]; exact le_of_max_le_left hn)
  have hq2 : C + 1 ≤ q := Nat.le_div_iff_mul_le ha0 |>.mpr (by rw [Nat.mul_comm]; exact le_of_max_le_right hn)
  have hn1 : n + 1 ≤ 2 ^ q := by
    have hdiv : n < a * (q + 1) := by
      have := Nat.lt_div_mul_add (a := n) ha0
      dsimp [q]; nlinarith
    exact (Nat.succ_le_of_lt hdiv).trans (hlin q hq1)
  have hpowB : (n + 1) ^ B ≤ 2 ^ (B * q) := by
    rw [Nat.mul_comm, Nat.pow_mul]
    exact Nat.pow_le_pow_left hn1 B
  have hC : C < 2 ^ q := lt_of_lt_of_le (by omega) (Nat.lt_two_pow_self (n := q)).le
  calc
    C * (n + 1) ^ B ≤ C * 2 ^ (B * q) := Nat.mul_le_mul_left C hpowB
    _ < 2 ^ q * 2 ^ (B * q) := Nat.mul_lt_mul_of_pos_right hC (Nat.two_pow_pos _)
    _ = 2 ^ (a * q) := by rw [← Nat.pow_add]; congr 1; dsimp [a]; ring
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (Nat.mul_div_le n a)

/-! ## 4. Lemma 4.3 (`lem:minimum`): Bounded Number of Minimum Regular Spaces -/

open Classical in
/-- **Lemma 4.3 (`lem:minimum`, Minimum spaces)**:
Fix slot caps `(wCap, j, t)` and odd `r ≥ 3`, with short-odd-covector parameters `(B, R2, R3)`.
Among `(R2, R3)`-regular closed cubic presentations of minimum linear count `wMin ≤ wCap` for
an operation `P` with no symmetric `r`-ary minor, the number of distinct covector spaces `W` is
bounded by a uniform constant `Sbound` independent of `n` and `P`. -/
theorem lem_minimum_spaces
    (wCap j t r B R2 R3 : ℕ) (_hr3 : 3 ≤ r)
    (hOdd : ∀ (n w : ℕ) (P : BoolOp n) (pres : ClosedCubicPres w j t P),
      w ≤ wCap →
      (∀ π : Fin n → Fin r, ¬ IsSymmetric (minor P π)) →
      IsRegularPres R2 R3 pres →
      ∃ α : Cube n, InSpan (List.ofFn pres.L) α ∧ dotF2 α vOne = true ∧ wt α ≤ B) :
    ∃ Sbound : ℕ, ∀ (n : ℕ) (P : BoolOp n) (wMin : ℕ),
      wMin ≤ wCap →
      (∀ π : Fin n → Fin r, ¬ IsSymmetric (minor P π)) →
      (∀ w' < wMin, ∀ pres' : ClosedCubicPres w' j t P, ¬ IsRegularPres R2 R3 pres') →
      (Finset.univ.filter (fun W : Finset (Cube n) =>
        ∃ pres : ClosedCubicPres wMin j t P,
          IsRegularPres R2 R3 pres ∧ spanSet pres.L = W)).card ≤ Sbound := by
  classical
  obtain ⟨Wref, hTrans⟩ := lem_transport wCap j t (wCap + j + t)
  let uBound : ℕ := 2 ^ j * (2 * R2) + 2 ^ t * (R3 + 4)
  obtain ⟨N0, hN0⟩ := exists_pow_lt_two_pow (2 ^ (uBound + 1) * 2 ^ Wref) B
  refine ⟨max (2 ^ (2 ^ Wref)) (2 ^ (2 ^ N0)), ?_⟩
  intro n P wMin hwMin hnosym hmin
  let minSpaces : Finset (Finset (Cube n)) :=
    Finset.univ.filter (fun W : Finset (Cube n) =>
      ∃ pres : ClosedCubicPres wMin j t P, IsRegularPres R2 R3 pres ∧ spanSet pres.L = W)
  by_cases hn_small : n < N0
  · calc
      minSpaces.card ≤ (Finset.univ : Finset (Finset (Cube n))).card := Finset.card_le_univ _
      _ = 2 ^ (2 ^ n) := by simp
      _ ≤ 2 ^ (2 ^ N0) := Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hn_small))
      _ ≤ _ := le_max_right _ _
  · have hn_ge : N0 ≤ n := by omega
    by_cases hempty : minSpaces = ∅
    · simp [hempty, minSpaces]
    obtain ⟨W0, hW0⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    obtain ⟨pres0, _, _⟩ := (Finset.mem_filter.mp hW0).2
    -- P cannot be 0-ary since every 0-ary minor is constant hence symmetric.
    have hn1 : 1 ≤ n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0
      apply hnosym (fun i => i.elim0)
      intro x y _
      exact congrArg P (cube_zero_unique _ _)
    obtain ⟨wV, V, hwV_le, hVind, hVtrans⟩ := hTrans n hn1 P (padLinearPres pres0 hwMin)
    have hVspan_card : (spanSet V).card ≤ 2 ^ Wref := by
      have hsub : spanSet V ⊆ Finset.univ.image (linSum V) := by
        intro α hα
        obtain ⟨s, hs⟩ := span_representation hVind ((mem_spanSet V α).mp hα)
        refine Finset.mem_image.mpr ⟨fun i => s (Fin.cast (List.length_ofFn (f := V)).symm i),
          Finset.mem_univ _, ?_⟩
        rw [linSum_ofFn_eq, hs]
        congr 1
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by
        simp; exact Nat.pow_le_pow_right (by decide) hwV_le))
    have hsub_pow : minSpaces ⊆ (spanSet V).powerset := by
      intro W hW
      rw [Finset.mem_powerset]
      obtain ⟨pres, hreg, rfl⟩ := (Finset.mem_filter.mp hW).2
      -- Build bases BI of V ∩ W, BV ++ BI of V, BW ++ BI of W.
      let Vlist := List.ofFn V
      let Wlist := List.ofFn pres.L
      let Iall := (cubeList n).filter (fun α => decide (InSpan Vlist α ∧ InSpan Wlist α))
      obtain ⟨BI, hBI_sub, hBI_ind, hBI_ker⟩ := extend_basis Iall [] trivial
      simp only [List.append_nil] at hBI_ind hBI_ker
      have hBI_span : ∀ α : Cube n, InSpan BI α ↔ InSpan Vlist α ∧ InSpan Wlist α := by
        intro α
        constructor
        · intro hα
          obtain ⟨s, rfl⟩ := span_representation hBI_ind hα
          have hmem : ∀ i : Fin BI.length, InSpan Vlist (BI.get i) ∧ InSpan Wlist (BI.get i) := fun i =>
            of_decide_eq_true (List.mem_filter.mp (hBI_sub _ (List.getElem_mem _))).2
          refine ⟨fun x hx => ?_, fun x hx => ?_⟩
          · rw [dotF2_linSum_eq_finsetXor]
            exact (finsetXor_congr rfl fun i _ => by rw [(hmem i).1 x hx, Bool.and_false]).trans (finsetXor_false _)
          · rw [dotF2_linSum_eq_finsetXor]
            exact (finsetXor_congr rfl fun i _ => by rw [(hmem i).2 x hx, Bool.and_false]).trans (finsetXor_false _)
        · intro hα x hx
          rw [hBI_ker] at hx
          exact hx α (List.mem_filter.mpr ⟨mem_cubeList α, decide_eq_true hα⟩)
      obtain ⟨BV, _, hBV_ind, hBV_ker⟩ := extend_basis Vlist BI hBI_ind
      obtain ⟨BW, _, hBW_ind, hBW_ker⟩ := extend_basis Wlist BI hBI_ind
      have hBV_ker' : ker (BV ++ BI) = ker Vlist := by
        rw [hBV_ker]; funext x; rw [ker_append]; apply propext
        exact ⟨And.left, fun hx => ⟨hx, fun b hb => ((hBI_span b).mp (fun y hy => hy b hb)).1 x hx⟩⟩
      have hBW_ker' : ker (BW ++ BI) = ker Wlist := by
        rw [hBW_ker]; funext x; rw [ker_append]; apply propext
        exact ⟨And.left, fun hx => ⟨hx, fun b hb => ((hBI_span b).mp (fun y hy => hy b hb)).2 x hx⟩⟩
      have hinter : ∀ x, InSpan (BV ++ BI) x → InSpan (BW ++ BI) x → InSpan BI x := fun x h1 h2 =>
        (hBI_span x).mpr ⟨fun y hy => h1 y (hBV_ker'.symm ▸ hy), fun y hy => h2 y (hBW_ker'.symm ▸ hy)⟩
      obtain ⟨U, hU_len, hU_ker, hU_pres⟩ := collect_witness_vectors pres hreg
      by_cases hIodd : ∃ β : Cube n, InSpan BI β ∧ dotF2 β vOne = true
      · -- Case 1: I = V ∩ W contains an odd covector β; collapse W onto I.
        obtain ⟨β, hβ_I, hβ_odd⟩ := hIodd
        have hβ_U : ∀ u ∈ U, dotF2 β u = false := fun u hu =>
          ((hBI_span β).mp hβ_I).2 u (hU_ker u hu)
        obtain ⟨A, hA_lin, hA_one, hA_U, hA_V, hA_im⟩ :=
          exists_collapse_map V pres.L U hU_ker BI BV BW hBV_ind hBV_ker' hBW_ind hBW_ker'
            hinter β hβ_odd hβ_U
        obtain ⟨comp', hcomp'_L, hcomp'_fix⟩ := hVtrans wMin j t (by omega) pres A hA_lin hA_one hA_V
        have hcomp'_reg : IsRegularPres R2 R3 comp' := hU_pres comp' A hA_lin hcomp'_L hA_U hcomp'_fix
        obtain ⟨w', comp'', _, hcomp''_ind, hcomp''_ker, hcomp''_Q, hcomp''_C⟩ :=
          compressLinearPres comp'
        have hcomp''_reg : IsRegularPres R2 R3 comp'' := by
          refine ⟨fun lam hlam => ?_, fun mu hmu => ?_⟩
          · rw [hcomp''_Q, hasQuadWitness_iff_ker hcomp''_ker]; exact hcomp'_reg.1 lam hlam
          · rw [hcomp''_C, hasCubicWitness_iff_ker hcomp''_ker]; exact hcomp'_reg.2 mu hmu
        have hker_sub : ∀ x : Cube n, ker BI x → ker (List.ofFn comp''.L) x := by
          intro x hx
          rw [hcomp''_ker]
          intro α hα
          have hinI : InSpan (β :: BI) α := by
            rw [hcomp'_L] at hα
            exact hA_im α (fun y hy => hy α hα)
          exact hinI x ((ker_cons β BI x).mpr ⟨hβ_I x hx, hx⟩)
        have hcard_le : kerCard BI ≤ kerCard (List.ofFn comp''.L) := by
          unfold kerCard
          rw [countOnes_eq_filter_card, countOnes_eq_filter_card]
          exact Finset.card_le_card fun x hx => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hx ⊢
            exact hker_sub x hx
        have hw'_le_BI : w' ≤ BI.length := by
          have hc1 := independent_kernel_card hBI_ind
          have hc2 := independent_kernel_card hcomp''_ind
          rw [List.length_ofFn] at hc2
          by_contra hgt
          have hlt : 2 ^ BI.length < 2 ^ w' := Nat.pow_lt_pow_right (by decide) (by omega)
          have hpos : 0 < kerCard BI := by
            have := Nat.two_pow_pos n; cases h : kerCard BI <;> simp_all
          have hmul : 2 ^ BI.length * kerCard BI < 2 ^ w' * kerCard (List.ofFn comp''.L) :=
            Nat.mul_lt_mul_of_lt_of_le' hlt hcard_le hpos
          omega
        have hwMin_le : wMin ≤ w' := by
          by_contra hlt
          exact hmin w' (by omega) comp'' hcomp''_reg
        have hW_dim : BW.length + BI.length ≤ wMin := by
          have h1 : dim (BW ++ BI) = (BW ++ BI).length := independent_dimension hBW_ind
          have h1' : dim (BW ++ BI) = dim Wlist := kernel_dimension_eq hBW_ker'
          have h2 : dim Wlist ≤ Wlist.length := dimension_le_length Wlist
          have h3 : Wlist.length = wMin := List.length_ofFn
          have h4 : (BW ++ BI).length = BW.length + BI.length := List.length_append
          omega
        have hBW_nil : BW = [] := List.eq_nil_of_length_eq_zero (by omega)
        intro α hα
        rw [mem_spanSet] at hα ⊢
        rw [hBW_nil, List.nil_append] at hBW_ker'
        exact ((hBI_span α).mp (fun x hx => hα x (hBW_ker' ▸ hx))).1
      · -- Case 2: I is even; pick odd η annihilating U outside all radius-B balls around I.
        exfalso
        push Not at hIodd
        have hIeven : ∀ β, InSpan BI β → dotF2 β vOne = false := fun β hβ => by
          cases h : dotF2 β vOne
          · rfl
          · exact absurd h (hIodd β hβ)
        obtain ⟨α0, hα0_W, hα0_odd, _⟩ := hOdd n wMin P pres hwMin hnosym hreg
        have hα0_U : ker U α0 := fun u hu => (dotF2_comm u α0).trans (hα0_W u (hU_ker u hu))
        let Kodd : Finset (Cube n) := Finset.univ.filter (fun η => ker U η ∧ dotF2 η vOne = true)
        let Keven : Finset (Cube n) := Finset.univ.filter (fun η => ker U η ∧ dotF2 η vOne = false)
        have hKbij : Keven.card = Kodd.card := by
          refine Finset.card_bij (fun η _ => vAdd η α0) ?_ ?_ ?_
          · intro η hη
            have ⟨h1, h2⟩ := (Finset.mem_filter.mp hη).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ker_add h1 hα0_U, by
              rw [dotF2_add_left, h2, hα0_odd]; rfl⟩
          · intro a _ b _ hab
            have := congrArg (fun z => vAdd z α0) hab
            simpa only [vAdd_cancel_right] using this
          · intro η hη
            have ⟨h1, h2⟩ := (Finset.mem_filter.mp hη).2
            exact ⟨vAdd η α0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ker_add h1 hα0_U, by
              rw [dotF2_add_left, h2, hα0_odd]; rfl⟩, vAdd_cancel_right η α0⟩
        have hKunion : 2 * Kodd.card = kerCard U := by
          have hdisj : Disjoint Keven Kodd := Finset.disjoint_left.mpr fun x h1 h2 => by
            have := (Finset.mem_filter.mp h1).2.2
            have := (Finset.mem_filter.mp h2).2.2
            simp_all
          have hun : Keven ∪ Kodd = Finset.univ.filter (fun η => decide (ker U η) = true) := by
            ext η
            simp only [Keven, Kodd, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              decide_eq_true_eq]
            cases dotF2 η vOne <;> simp
          unfold kerCard
          rw [countOnes_eq_filter_card, ← hun, Finset.card_union_of_disjoint hdisj, hKbij, two_mul]
        have hKodd_lb : 2 ^ n ≤ 2 ^ (uBound + 1) * Kodd.card := by
          have hkg := kerCard_ge_two_pow U
          have hpow : 2 ^ U.length ≤ 2 ^ uBound := Nat.pow_le_pow_right (by decide) hU_len
          rw [← hKunion] at hkg
          calc 2 ^ n ≤ 2 ^ U.length * (2 * Kodd.card) := hkg
            _ = (2 * 2 ^ U.length) * Kodd.card := by ring
            _ ≤ (2 * 2 ^ uBound) * Kodd.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hpow)
            _ = 2 ^ (uBound + 1) * Kodd.card := by rw [Nat.pow_succ]; ring
        let Iset : Finset (Cube n) := Finset.univ.filter (fun β => InSpan BI β)
        have hIset_sub : Iset ⊆ spanSet V := fun β hβ =>
          (mem_spanSet V β).mpr ((hBI_span β).mp (Finset.mem_filter.mp hβ).2).1
        have hIset_card : Iset.card ≤ 2 ^ Wref := (Finset.card_le_card hIset_sub).trans hVspan_card
        let bad : Finset (Cube n) := Iset.biUnion (fun β => Finset.univ.filter (fun η => wt (vAdd β η) ≤ B))
        have hbad_card : bad.card ≤ 2 ^ Wref * (n + 1) ^ B := by
          have hball : ∀ β : Cube n,
              (Finset.univ.filter (fun η : Cube n => wt (vAdd β η) ≤ B)).card ≤ (n + 1) ^ B := by
            intro β
            have heq : (Finset.univ.filter (fun η : Cube n => wt (vAdd β η) ≤ B)).card =
                (Finset.univ.filter (fun δ : Cube n => wt δ ≤ B)).card := by
              refine Finset.card_bij (fun η _ => vAdd β η) ?_ ?_ ?_
              · intro η hη; simpa using hη
              · intro a _ b _ hab
                have := congrArg (fun z => vAdd β z) hab
                simpa only [vAdd_cancel_left] using this
              · intro δ hδ; exact ⟨vAdd β δ, by simpa only [Finset.mem_filter, Finset.mem_univ,
                  true_and, vAdd_cancel_left] using hδ, vAdd_cancel_left β δ⟩
            rw [heq]
            exact hamming_ball_card_le n B
          exact (Finset.card_biUnion_le_card_mul Iset _ ((n + 1) ^ B) (fun β _ => hball β)).trans
            (Nat.mul_le_mul_right _ hIset_card)
        have hlt_card : bad.card < Kodd.card := by
          have hdom := hN0 n hn_ge
          have hmul : 2 ^ (uBound + 1) * bad.card < 2 ^ (uBound + 1) * Kodd.card := by
            calc 2 ^ (uBound + 1) * bad.card
                ≤ 2 ^ (uBound + 1) * (2 ^ Wref * (n + 1) ^ B) := Nat.mul_le_mul_left _ hbad_card
              _ = 2 ^ (uBound + 1) * 2 ^ Wref * (n + 1) ^ B := by ring
              _ < 2 ^ n := hdom
              _ ≤ 2 ^ (uBound + 1) * Kodd.card := hKodd_lb
          exact Nat.lt_of_mul_lt_mul_left hmul
        have hex_η : ∃ η ∈ Kodd, η ∉ bad := by
          by_contra hsub
          push Not at hsub
          have := Finset.card_le_card hsub
          omega
        obtain ⟨η, hη_K, hη_nbad⟩ := hex_η
        have hη_kerU : ker U η := (Finset.mem_filter.mp hη_K).2.1
        have hη_odd : dotF2 η vOne = true := (Finset.mem_filter.mp hη_K).2.2
        have hη_U : ∀ u ∈ U, dotF2 η u = false := fun u hu => (dotF2_comm η u).trans (hη_kerU u hu)
        obtain ⟨A, hA_lin, hA_one, hA_U, hA_V, hA_im⟩ :=
          exists_collapse_map V pres.L U hU_ker BI BV BW hBV_ind hBV_ker' hBW_ind hBW_ker'
            hinter η hη_odd hη_U
        obtain ⟨comp', hcomp'_L, hcomp'_fix⟩ := hVtrans wMin j t (by omega) pres A hA_lin hA_one hA_V
        have hcomp'_reg : IsRegularPres R2 R3 comp' := hU_pres comp' A hA_lin hcomp'_L hA_U hcomp'_fix
        obtain ⟨α, hα_span, hα_odd, hα_wt⟩ := hOdd n wMin P comp' hwMin hnosym hcomp'_reg
        have hα_in : InSpan (η :: BI) α := hA_im α (hcomp'_L ▸ hα_span)
        have hη_ind : Independent (η :: BI) := by
          refine ⟨?_, hBI_ind⟩
          exact ⟨vOne, fun b hb => hIeven b (fun y hy => hy b hb), hη_odd⟩
        obtain ⟨s, hs⟩ := span_representation hη_ind hα_in
        let β : Cube n := linSum BI.get (tail s)
        have hβ_I : InSpan BI β := inSpan_of_sum BI (tail s)
        have hα_eq : α = vAdd (if s 0 then η else vZero) β := hs
        cases hs0 : s 0 with
        | false =>
          rw [hs0] at hα_eq
          simp only [Bool.false_eq_true, ↓reduceIte, zero_vAdd] at hα_eq
          have := hIeven β hβ_I
          rw [← hα_eq, hα_odd] at this
          exact Bool.noConfusion this
        | true =>
          rw [hs0] at hα_eq
          simp only [↓reduceIte] at hα_eq
          rw [vAdd_comm η β] at hα_eq
          apply hη_nbad
          exact Finset.mem_biUnion.mpr ⟨β, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ_I⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα_eq ▸ hα_wt⟩⟩
    calc
      minSpaces.card ≤ (spanSet V).powerset.card := Finset.card_le_card hsub_pow
      _ = 2 ^ (spanSet V).card := Finset.card_powerset _
      _ ≤ 2 ^ (2 ^ Wref) := Nat.pow_le_pow_right (by decide) hVspan_card
      _ ≤ _ := le_max_left _ _

end PCSP45.CubicFactors
