module

public import PCSP45.F2Core.Poly

@[expose] public section

namespace PCSP45.F2Core

open PCSP45.SpecGate PCSP45.Contracts

variable {m n d e r t : ℕ}

theorem parityOp_eq_dotF2_vOne {r : ℕ} (y : Cube r) :
    parityOp r y = dotF2 vOne y := by
  simp only [parityOp, dotF2, finsetXor, wt, vOne, Bool.true_and]
  congr 2

theorem parityOp_cons (b : Bool) (x : Cube n) :
    parityOp (n + 1) (cons b x) = (b ^^ parityOp n x) := by
  rw [parityOp_eq_dotF2_vOne, vOne_cons, dotF2_cons, Bool.true_and,
    ← parityOp_eq_dotF2_vOne]

def parityJ (r : ℕ) := 2 ^ r
def extensionDegree (d r : ℕ) := d + (d - 1) * parityJ r
def correlationExponent (d r : ℕ) := (r - 2) * extensionDegree d r + (d - 1) * parityJ r
private def equationBound (d r : ℕ) := (r - 2) * extensionDegree d r + parityJ r

private def zeroTest : List (BoolOp m) → BoolOp m
  | [] => fun _ => true
  | q :: qs => mulF (addF q (fun _ => true)) (zeroTest qs)

private theorem zeroTest_eq (qs : List (BoolOp m)) (x : Cube m) :
    zeroTest qs x = true ↔ ∀ q ∈ qs, q x = false := by
  induction qs with
  | nil => simp [zeroTest]
  | cons q qs ih => simp [zeroTest, mulF, addF, ih]

private theorem degree_test (qs : List (BoolOp m)) (h : ∀ q ∈ qs, HasDegLe e q) :
    HasDegLe (e * qs.length) (zeroTest qs) := by
  induction qs with
  | nil => exact degree_const _
  | cons q qs ih =>
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm]
    exact degree_mul (degree_add (h q List.mem_cons_self) (degree_const _))
      (ih (fun _ hm => h _ (List.mem_cons_of_mem _ hm)))

private theorem test_append (l r : List (BoolOp m)) :
    zeroTest (l ++ r) = mulF (zeroTest l) (zeroTest r) := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [mulF, Bool.and_eq_true_iff, zeroTest_eq, List.forall_mem_append]

private theorem cubeList_size (n : ℕ) : (cubeList n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [cubeList, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

/-- The last slot absorbs every coordinate still available for extension. -/
private def clock (t : ℕ) (y : Cube (t + 1)) : Bool :=
  parityOp (t + 1) y ^^ (decide (t % 2 = 1) && y (Fin.last t))

private theorem clock_succ (y : Cube (t + 2)) : clock (t + 1) y =
    (clock t (tail y) ^^ (y 0 ^^ y (Fin.last (t + 1)))) := by
  have p : parityOp (t + 2) y = (y 0 ^^ parityOp (t + 1) (tail y)) := by
    exact (congrArg (parityOp (t + 2)) (cons_tail y)).symm.trans
      (parityOp_cons (y 0) (tail y))
  unfold clock
  rw [p]
  change ((_ ^^ _) ^^ (decide ((t + 1) % 2 = 1) && _)) =
    ((parityOp (t + 1) (tail y) ^^ (decide (t % 2 = 1) && y (Fin.last (t + 1)))) ^^ _)
  have step : (t + 1) % 2 = 1 - t % 2 := by omega
  rw [step]
  generalize y 0 = a
  generalize parityOp (t + 1) (tail y) = b
  generalize y (Fin.last (t + 1)) = c
  have hr : t % 2 = 0 ∨ t % 2 = 1 := by omega
  rcases hr with h | h
  all_goals rw [h]
  all_goals cases a <;> cases b <;> cases c <;> rfl

private def zerosOff (s : List (Fin m)) (x : Cube m) : Cube m :=
  fun i => if i ∈ s then false else x i

private theorem degree_zerosOff (s : List (Fin m)) {g : BoolOp m} (hg : HasDegLe e g) :
    HasDegLe e (fun x => g (zerosOff s x)) := by
  apply degree_affine_comp hg (zerosOff s)
  intro i
  by_cases h : i ∈ s
  · simpa only [zerosOff, h, ↓reduceIte] using (degree_const (m := m) (d := 1) false)
  · simpa only [zerosOff, h, ↓reduceIte] using degree_coord i

private def interaction (f : BoolOp m) (z : Cube m) := addF (rawDiff z f) (fun _ => f z)

private structure Failure (f : BoolOp m) (d r : ℕ) where
  eqs : List (BoolOp m)
  number : eqs.length ≤ equationBound d r
  degrees : ∀ q ∈ eqs, HasDegLe (d - 1) q
  joint : HasDegLe (correlationExponent d r) (zeroTest eqs)
  origin : zeroTest eqs vZero = true
  forced : ∀ x, zeroTest eqs x = true → f x = false

private theorem extend_or_fail {f : BoolOp m} (hd : 2 ≤ d) (hr : 3 ≤ r) (odd : r % 2 = 1)
    (pin : IsPinned f) (deg : HasDegLe d f) (t : ℕ) (lt : t < r)
    (S : List (Fin m)) (size : S.length ≤ t * extensionDegree d r)
    (π : Fin m → Fin (t + 1)) (outside : ∀ i, i ∉ S → π i = Fin.last t)
    (good : ∀ y, f (pullback π y) = clock t y) :
    HasOddParityMinor r f ∨ Nonempty (Failure f d r) := by
  classical
  by_cases last : t + 1 = r
  · subst r
    left
    refine ⟨π, funext fun y => ?_⟩
    change f (pullback π y) = parityOp (t + 1) y
    have even : t % 2 = 0 := by omega
    rw [good]
    simp [clock, even]
  have step : t + 1 < r := by omega
  let qs := (cubeList (t + 1)).map fun y => interaction f (pullback π y)
  have hq : ∀ q ∈ qs, HasDegLe (d - 1) q := by
    intro q h
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp h
    exact degree_add (degree_rawDiff deg _) (degree_const _)
  have nq : qs.length ≤ parityJ r := by
    unfold qs parityJ
    rw [List.length_map, cubeList_size]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) step.le
  have dg := degree_mono (degree_test qs hq) (Nat.mul_le_mul_left (d - 1) nq)
  let test := mulF f (zeroTest qs)
  have dtest : HasDegLe (extensionDegree d r) test := degree_mul deg dg
  by_cases yes : ∃ x, test (zerosOff S x) = true
  · obtain ⟨x, hit, w⟩ := anf_sparse_nonvanishing (degree_zerosOff S dtest) yes
    let v := zerosOff S x
    have hw : wt v ≤ extensionDegree d r := by
      apply Nat.le_trans (wt_mono (x := v) (y := x) ?_) w
      intro i
      by_cases h : i ∈ S <;> simp [v, zerosOff, h]
    have hit' : f v = true ∧ zeroTest qs v = true := Bool.and_eq_true_iff.mp hit
    have flip (y : Cube (t + 1)) : f (vAdd (pullback π y) v) = !(f (pullback π y)) := by
      have h := (zeroTest_eq qs v).mp hit'.2 _ (List.mem_map_of_mem (f := fun y =>
        interaction f (pullback π y)) (mem_cubeList y))
      change ((f (vAdd v (pullback π y)) ^^ f v) ^^ f (pullback π y)) = false at h
      rw [vAdd_comm v (pullback π y), hit'.1] at h
      revert h
      cases f (pullback π y) <;> cases f (vAdd (pullback π y) v) <;> decide
    have old (i : Fin m) (hv : v i = true) : π i = Fin.last t := by
      apply outside
      intro hm
      simp [v, zerosOff, hm] at hv
    let π' (i : Fin m) : Fin (t + 2) := if v i then 0 else (π i).succ
    refine extend_or_fail hd hr odd pin deg (t + 1) step (S ++ supportList v) ?_ π' ?_ ?_
    · rw [List.length_append, Nat.succ_mul]
      have len : (supportList v).length = wt v := (wt_eq_wtRec v).symm
      omega
    · intro i hi
      simp only [List.mem_append, not_or, mem_supportList] at hi
      change (if v i then 0 else (π i).succ) = Fin.last (t + 1)
      rw [Bool.eq_false_iff.mpr hi.2, outside i hi.1]
      rfl
    · intro y
      rw [clock_succ, ← good]
      by_cases same : y 0 = y (Fin.last (t + 1))
      · have eqn : pullback π' y = pullback π (tail y) := by
          funext i
          change y (if v i then 0 else (π i).succ) = y (π i).succ
          cases hv : v i
          · rfl
          · rw [old i hv]
            exact same
        rw [eqn, same]
        simp
      · have toggles (a b : Bool) (h : a ≠ b) : a = (b ^^ true) ∧ (a ^^ b) = true := by
          cases a <;> cases b <;> simp_all
        have toggle := toggles _ _ same
        have eqn : pullback π' y = vAdd (pullback π (tail y)) v := by
          funext i
          change y (if v i then 0 else (π i).succ) = (y (π i).succ ^^ v i)
          cases hv : v i
          · simp
          · rw [old i hv]
            change y 0 = (y (Fin.last (t + 1)) ^^ true)
            exact toggle.1
        rw [eqn, flip, toggle.2, Bool.xor_true]
  · right
    let coords := S.map fun i (x : Cube m) => x i
    have nc : S.length ≤ (r - 2) * extensionDegree d r := Nat.le_trans size
      (Nat.mul_le_mul_right _ (by omega))
    have dc : ∀ q ∈ coords, HasDegLe 1 q := by
      intro q h
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
      exact degree_coord i
    refine ⟨⟨coords ++ qs, ?_, ?_, ?_, ?_, ?_⟩⟩
    · change (coords ++ qs).length ≤ (r - 2) * extensionDegree d r + parityJ r
      rw [List.length_append]
      exact Nat.add_le_add (by simpa only [coords, List.length_map] using nc) nq
    · intro q h
      rcases List.mem_append.mp h with hc | hq'
      · exact degree_mono (dc _ hc) (by omega)
      · exact hq _ hq'
    · rw [test_append]
      apply degree_mul _ dg
      exact degree_mono (degree_test coords dc) (by simpa [coords] using nc)
    · apply (zeroTest_eq _ _).mpr
      intro q h
      rcases List.mem_append.mp h with hc | hq'
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
        rfl
      · obtain ⟨y, _, rfl⟩ := List.mem_map.mp hq'
        simp [interaction, rawDiff, addF, pin.1]
    · intro x hx
      have h := (zeroTest_eq _ _).mp hx
      have es : zerosOff S x = x := by
        funext i
        by_cases hi : i ∈ S
        · have val := h _ (List.mem_append_left qs
            (List.mem_map_of_mem (f := fun i (x : Cube m) => x i) hi))
          simpa only [zerosOff, hi, ↓reduceIte] using val.symm
        · simp [zerosOff, hi]
      have hz := (zeroTest_eq qs x).mpr (fun q hq' => h q (List.mem_append_right _ hq'))
      cases he : f x
      · rfl
      · exact False.elim (yes ⟨x, by simp [es, test, mulF, he, hz]⟩)
termination_by r - t

private theorem parity_or_failure {f : BoolOp m} (hd : 2 ≤ d) (hr : 3 ≤ r) (odd : r % 2 = 1)
    (pin : IsPinned f) (deg : HasDegLe d f) :
    HasOddParityMinor r f ∨ Nonempty (Failure f d r) := by
  apply extend_or_fail hd hr odd pin deg 0 (by omega) [] (by simp) (fun _ => 0)
  · intro i _
    rfl
  · intro y
    have par : parityOp 1 y = y 0 := by
      rw [parityOp_eq_dotF2_vOne, dotF2_eq_dotRec]
      change ((true && y 0) ^^ false) = y 0
      simp
    change f (fun _ => y 0) = clock 0 y
    have base : clock 0 y = y 0 := by simp [clock, par]
    rw [base]
    cases y 0
    · exact pin.1
    · exact pin.2

private def maskedBias (f : BoolOp m) (qs : List (BoolOp m)) :=
  sumI (fun x => boolSign (f x) * ((zeroTest qs x).toNat : Int))

private theorem extract_phase (f : BoolOp m) (qs : List (BoolOp m)) (hd : ∀ q ∈ qs, HasDegLe e q) :
    ∃ Q, HasDegLe e Q ∧ maskedBias f qs ≤ biasSum (addF f Q) := by
  induction qs generalizing f with
  | nil =>
    refine ⟨fun _ => false, degree_const _, ?_⟩
    simp [maskedBias, biasSum, zeroTest, addF]
  | cons q qs ih =>
    have taildeg := fun p (hm : p ∈ qs) => hd p (List.mem_cons_of_mem _ hm)
    have avg : 2 * maskedBias f (q::qs) = maskedBias f qs + maskedBias (addF f q) qs := by
      unfold maskedBias
      rw [← sumI_mul, ← sumI_add]
      apply congrArg sumI
      funext x
      simp only [zeroTest, mulF, addF]
      cases f x <;> cases q x <;> cases zeroTest qs x <;> decide
    by_cases low : maskedBias f (q::qs) ≤ maskedBias f qs
    · obtain ⟨Q,hQ,h⟩ := ih f taildeg
      exact ⟨Q,hQ,Int.le_trans low h⟩
    · obtain ⟨Q,hQ,h⟩ := ih (addF f q) taildeg
      refine ⟨addF q Q, degree_add (hd q List.mem_cons_self) hQ, ?_⟩
      have eqn : addF f (addF q Q) = addF (addF f q) Q := by funext x; simp [addF]
      rw [eqn]; omega

theorem parity_minor_or_lower_degree_corr {f : BoolOp m} (hd : 2 ≤ d) (hr : 3 ≤ r)
    (odd : r % 2 = 1) (pin : IsPinned f) (deg : HasDegLe d f) :
    HasOddParityMinor r f ∨ ∃ Q, HasDegLe (d-1) Q ∧
      (2 : Int)^(correlationExponent d r) * biasSum (addF f Q) ≥ 2^m := by
  rcases parity_or_failure hd hr odd pin deg with hp | hfail
  · exact Or.inl hp
  obtain ⟨F⟩ := hfail
  right
  obtain ⟨Q,hQ,h⟩ := extract_phase f F.eqs F.degrees
  refine ⟨Q,hQ,?_⟩
  have e : maskedBias f F.eqs = (countOnes (zeroTest F.eqs) : Int) := by
    rw [maskedBias, ← sumI_indicator]
    apply congrArg sumI; funext x
    cases he : zeroTest F.eqs x
    · simp
    · simp [F.forced x he, boolSign]
  rw [e] at h
  have lower := anf_density_lower_bound F.joint ⟨vZero,F.origin⟩
  rw [← countOnes_eq_filter_card] at lower
  have lowerI := Int.ofNat_le.mpr lower
  simp only [Int.natCast_mul, Int.natCast_pow, Int.cast_ofNat_Int] at lowerI
  exact Int.le_trans lowerI (Int.mul_le_mul_of_nonneg_left h (Int.pow_nonneg (by decide)))

private def readProbes (qs : List (BoolOp m)) (x : Cube m) := qs.map fun q => q x

private theorem missing_parity_list {f : BoolOp m} (hd : 2 ≤ d) (hr : 3 ≤ r)
    (odd : r % 2 = 1) (pin : IsPinned f) (deg : HasDegLe d f) (missing : ¬HasOddParityMinor r f) :
    ∃ (qs : List (BoolOp m)) (decode : List Bool → Bool),
      qs.length ≤ 2^(correlationExponent d r) * (equationBound d r + 1) ∧
      (∀ q ∈ qs, HasDegLe (d-1) q) ∧ ∀ x, f x = decode (readProbes qs x) := by
  classical
  obtain ⟨F⟩ := (parity_or_failure hd hr odd pin deg).resolve_left missing
  obtain ⟨shifts, size, _, hit⟩ := sparse_shift_cover F.joint ⟨vZero,F.origin⟩
  let block (u : Cube m) : List (BoolOp m) :=
    rawDiff u f :: F.eqs.map (fun q x => q (vAdd x u))
  let probes := shifts.flatMap block
  let decode (bits : List Bool) := decide (∃ x, readProbes probes x = bits ∧ f x = true)
  refine ⟨probes, decode, ?_, ?_, ?_⟩
  · have lenBlock (u : Cube m) : (block u).length = F.eqs.length + 1 := by simp [block]
    have len (a : List (Cube m)) : (a.flatMap block).length = a.length * (F.eqs.length + 1) := by
      induction a with
      | nil => simp
      | cons u us ih =>
        rw [List.flatMap_cons, List.length_append, lenBlock, ih, List.length_cons, Nat.succ_mul]
        omega
    exact Nat.le_trans (Nat.le_of_eq (len _)) (Nat.mul_le_mul size (Nat.add_le_add_right F.number _))
  · intro q h
    obtain ⟨u,_,hm⟩ := List.mem_flatMap.mp h
    rcases List.mem_cons.mp hm with rfl | hq
    · exact degree_rawDiff deg u
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
      exact degree_translate (F.degrees p hp) u
  · have same (x y : Cube m) (he : readProbes probes x = readProbes probes y) : f x = f y := by
      have equal : ∀ q ∈ probes, q x = q y := List.map_inj_left.mp he
      obtain ⟨u,hu,hx⟩ := hit x
      have mem (q : BoolOp m) (hq : q ∈ block u) : q ∈ probes := List.mem_flatMap.mpr ⟨u,hu,hq⟩
      have hy : zeroTest F.eqs (vAdd y u) = true := by
        apply (zeroTest_eq _ _).mpr
        intro q hm
        have tr := equal (fun z => q (vAdd z u)) (mem _ (List.mem_cons_of_mem _
          (List.mem_map_of_mem (f := fun p z => p (vAdd z u)) hm)))
        exact tr ▸ (zeroTest_eq _ _).mp hx q hm
      have der := equal _ (mem _ List.mem_cons_self)
      simpa [rawDiff, F.forced _ hx, F.forced _ hy] using der
    intro x
    apply Bool.eq_iff_iff.mpr
    simp only [decode, decide_eq_true_eq]
    exact ⟨fun h => ⟨x,rfl,h⟩, fun ⟨y,e,h⟩ => (same y x e) ▸ h⟩

theorem missing_parity_functional_rank : MissingParityFunctionalRankStmt := by
  intro d r hd hr odd
  let M := 2 ^ (correlationExponent d r) * (equationBound d r + 1)
  refine ⟨M, ?_⟩
  intro n f pin deg missing
  obtain ⟨qs, decode, bound, degrees, reads⟩ := missing_parity_list hd hr odd pin deg missing
  let P (j : Fin M) : BoolOp n := if h : j.val < qs.length then qs[j.val] else fun _ => false
  let emb (i : Fin qs.length) : Fin M := ⟨i.val, Nat.lt_of_lt_of_le i.isLt bound⟩
  refine ⟨P, fun v => decode ((List.finRange qs.length).map (fun i => v (emb i))), ?_, ?_⟩
  · intro j
    by_cases h : j.val < qs.length
    · simpa only [P, h, ↓reduceDIte] using degrees _ (List.getElem_mem h)
    · simpa only [P, h, ↓reduceDIte] using (degree_const (m := n) (d := d - 1) false)
  · intro x
    refine (reads x).trans (congrArg decode ?_)
    change qs.map (fun q => q x) = (List.finRange qs.length).map (fun i => P (emb i) x)
    apply List.ext_getElem
    · simp
    · intro i hi _
      have hi' : i < qs.length := by simpa using hi
      have hidx : ((List.finRange qs.length)[i]'(by simpa using hi')).val = i := by
        simp [List.getElem_finRange]
      simp only [List.getElem_map, P, emb]
      split
      · grind
      · omega

private theorem splice_difference (a b c g e : Bool) :
    (((a ^^ ((!g) && e)) ^^ (b ^^ (g && e))) ^^ c) = (((a ^^ b) ^^ c) ^^ e) := by
  revert a b c g e
  decide

theorem prop_translation_transport : PropTranslationTransportStmt := by
  intro n s k hn hs A G G' τ F expr hA hOne hF _ hG' _ hfix hrepr hinv hdeg
  let γ : BoolOp n := fun x => x ⟨0, by omega⟩
  let E : BoolOp n := fun x => expr (fun j => G' j x) ^^ normCompDeriv F (A x)
  let F' : BoolOp n := fun x => F (A x) ^^ (γ x && E x)
  have dE : HasDegLe (s - 1) E :=
    degree_add hdeg (degree_linear_comp (degree_normCompDeriv hF) A hA)
  have dγ : HasDegLe 1 γ := degree_coord _
  have dF' : HasDegLe s F' := degree_add (degree_linear_comp hF A hA)
    (degree_mono (degree_mul dγ dE) (by omega))
  have fixed (x : Cube n) (hx : A x = x) : F' x = F x := by
    have vanish : E x = false := by
      change (expr (fun j => G' j x) ^^ normCompDeriv F (A x)) = false
      rw [hx, hrepr, funext (hfix x hx), Bool.xor_self]
    change (F (A x) ^^ (γ x && E x)) = F x
    rw [hx, vanish, Bool.and_false, Bool.xor_false]
  have one := fixed vOne hOne
  refine ⟨F', dF', fixed vZero (isLinearMap_zero hA), one, ?_, fixed⟩
  have translate (x : Cube n) : A (vAdd vOne x) = vAdd vOne (A x) := by
    rw [hA vOne x, hOne]
  have periodic (z : Cube n) : normCompDeriv F (vAdd vOne z) = normCompDeriv F z := by
    simp only [normCompDeriv, vAdd_cancel_left]
    rw [Bool.xor_comm (F z) (F (vAdd vOne z))]
  have invariant (x : Cube n) : E (vAdd vOne x) = E x := by
    unfold E
    rw [hG' x, hinv, translate x, periodic]
  intro x
  have flip : γ (vAdd vOne x) = !(γ x) := by
    change (true ^^ γ x) = !(γ x)
    cases γ x <;> rfl
  calc
    normCompDeriv F' x = (normCompDeriv F (A x) ^^ E x) := by
      unfold normCompDeriv
      rw [one]
      change (((F (A (vAdd vOne x)) ^^ (γ (vAdd vOne x) && E (vAdd vOne x))) ^^
        (F (A x) ^^ (γ x && E x))) ^^ F vOne) = _
      rw [translate x, flip, invariant x]
      exact splice_difference _ _ _ _ _
    _ = expr (fun j => G' j x) := by
      unfold E
      generalize normCompDeriv F (A x) = b
      generalize expr (fun j => G' j x) = c
      cases b <;> cases c <;> rfl

end PCSP45.F2Core
