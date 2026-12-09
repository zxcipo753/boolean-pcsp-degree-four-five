module

public import PCSP45.F2Core.Poly
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace PCSP45.F2Core

open PCSP45.SpecGate PCSP45.Contracts
open scoped BigOperators

variable {n m k s d r a b : ℕ}

theorem iterDiff_deg (hs : Fin s → Cube n) {f : BoolOp n} (hf : HasDegLe d f) :
    HasDegLe (d - s) (iterDiff s hs f) := by
  induction s with
  | zero => exact hf
  | succ s ih =>
    rw [iterDiff, show d - (s + 1) = (d - s) - 1 by omega]
    exact degree_rawDiff (ih _) _

theorem iterDiff_eq_false_of_deg_lt (hs : Fin s → Cube n) {f : BoolOp n}
    (hf : HasDegLe d f) (hlt : d < s) : iterDiff s hs f = fun _ => false := by
  cases s with
  | zero => omega
  | succ s =>
    have h := iterDiff_deg (fun i => hs i.succ) hf
    rw [show d - s = 0 by omega] at h
    funext x
    change xor _ _ = false
    rw [degree_zero_constant h (vAdd x (hs 0)) x, Bool.xor_self]

private theorem xor_interchange (p q u v : Bool) :
    xor (xor p q) (xor u v) = xor (xor p u) (xor q v) := by decide +revert

theorem iterDiff_add (hs : Fin s → Cube n) (f g : BoolOp n) (x : Cube n) :
    iterDiff s hs (fun y => xor (f y) (g y)) x =
      xor (iterDiff s hs f x) (iterDiff s hs g x) := by
  induction s generalizing x with
  | zero => rfl
  | succ s ih =>
    simp only [iterDiff, rawDiff, ih]
    exact xor_interchange ..

theorem iterDiff_rawDiff (hs : Fin s → Cube n) (h : Cube n) (f : BoolOp n) :
    iterDiff s hs (rawDiff h f) = rawDiff h (iterDiff s hs f) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    change rawDiff _ (iterDiff s _ (rawDiff h f)) = rawDiff h (rawDiff _ _)
    rw [ih, deriv_comm]

private theorem diffFold (hs : Fin s → Cube n) (f : BoolOp n) :
    iterDiff s hs f = (List.ofFn hs).foldr rawDiff f := by
  induction s with
  | zero => rfl
  | succ s ih => rw [List.ofFn_succ, List.foldr_cons, iterDiff, ih]

private theorem diffFold_perm {l l' : List (Cube n)} (h : l.Perm l') (f : BoolOp n) :
    l.foldr rawDiff f = l'.foldr rawDiff f := by
  induction h with
  | nil => rfl
  | cons u _ ih => exact congrArg (rawDiff u) ih
  | swap => exact deriv_comm _ _ _
  | trans _ _ ih ih' => exact ih.trans ih'

theorem iterDiff_perm (hs : Fin s → Cube n) (σ : Equiv.Perm (Fin s)) (f : BoolOp n) :
    iterDiff s (fun i => hs (σ i)) f = iterDiff s hs f := by
  rw [diffFold, diffFold]
  exact diffFold_perm (σ.ofFn_comp_perm hs) f

private def otherMode (i : Fin (s + 1)) (j : Fin s) : Fin (s + 1) :=
  Equiv.swap 0 i j.succ

private theorem otherMode_ne (i : Fin (s + 1)) (j : Fin s) : otherMode i j ≠ i := by
  simpa [otherMode] using (Equiv.swap 0 i).injective.ne (Fin.succ_ne_zero j)

private theorem diffPick (i : Fin (s + 1)) (hs : Fin (s + 1) → Cube n) (f : BoolOp n) :
    iterDiff (s + 1) hs f =
      rawDiff (hs i) (iterDiff s (fun j => hs (otherMode i j)) f) := by
  calc
    _ = iterDiff (s + 1) (fun j => hs (Equiv.swap 0 i j)) f := (iterDiff_perm ..).symm
    _ = _ := by simp only [iterDiff, Equiv.swap_apply_left, otherMode]

theorem iterDiff_repeat (hs : Fin s → Cube n) (f : BoolOp n) {i j : Fin s}
    (hne : i ≠ j) (he : hs i = hs j) : iterDiff s hs f = fun _ => false := by
  have hsz : 2 ≤ s := by
    have hi := i.isLt
    have hj := j.isLt
    by_contra h
    exact hne (Fin.ext (by omega))
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
  let σ := Equiv.swap (0 : Fin (t + 2)) i
  have hσ : σ 0 = i := Equiv.swap_apply_left _ _
  have hn : σ.symm j ≠ 0 := fun h => hne (by simpa only [Equiv.apply_symm_apply, hσ]
    using (congrArg σ h).symm)
  obtain ⟨k, hk⟩ := Fin.exists_succ_eq_of_ne_zero hn
  have ho : otherMode i k = j := by change σ k.succ = j; rw [hk, Equiv.apply_symm_apply]
  rw [diffPick i, diffPick k, ho, he]
  funext x
  simp [rawDiff, Bool.xor_comm]

theorem polar_isSymmetric (s : ℕ) (f : BoolOp n) : IsSymmetricForm (polar s f) :=
  fun σ x => congrFun (iterDiff_perm x σ f) vZero

theorem polar_isAlternating (s : ℕ) (f : BoolOp n) (_hs : 2 ≤ s) :
    IsAlternatingForm (polar s f) :=
  fun x _ _ h e => congrFun (iterDiff_repeat x f h e) vZero

theorem iterDiff_eq_polar (hs : Fin s → Cube n) {f : BoolOp n}
    (hf : HasDegLe s f) (x : Cube n) : iterDiff s hs f x = polar s f hs :=
  degree_zero_constant (by simpa using iterDiff_deg hs hf) x vZero

theorem polar_isMultilinear (s : ℕ) (f : BoolOp n) (hf : HasDegLe s f) :
    IsMultilinearForm (polar s f) := by
  cases s with
  | zero => intro i; exact i.elim0
  | succ s =>
    intro i xs u v
    let g := iterDiff s (fun j => xs (otherMode i j)) f
    have hg : HasDegLe 1 g := by simpa [g] using iterDiff_deg (fun j => xs (otherMode i j)) hf
    have he (h : Cube n) : polar (s + 1) f (Function.update xs i h) = rawDiff h g vZero := by
      unfold polar
      rw [diffPick i]
      simp only [Function.update_self, Function.update_of_ne (otherMode_ne i _), g]
    have hz := degree_zero_constant (degree_rawDiff hg v) u vZero
    simp only [rawDiff, zero_vAdd] at hz
    simp only [he, rawDiff, zero_vAdd]
    revert hz
    generalize g (vAdd u v) = p, g u = q, g v = t, g vZero = z
    decide +revert

theorem polar_eq_false_of_deg_lt {f : BoolOp n} (hf : HasDegLe d f) (hlt : d < s)
    (xs : Fin s → Cube n) : polar s f xs = false :=
  congrFun (iterDiff_eq_false_of_deg_lt xs hf hlt) vZero

theorem polar_add (f g : BoolOp n) (xs : Fin s → Cube n) :
    polar s (fun x => xor (f x) (g x)) xs = xor (polar s f xs) (polar s g xs) :=
  iterDiff_add xs f g vZero

theorem iterDiff_linear_comp {A : Cube m → Cube n} (hA : IsLinearMap A)
    (xs : Fin s → Cube m) (f : BoolOp n) (x : Cube m) :
    iterDiff s xs (fun y => f (A y)) x = iterDiff s (fun i => A (xs i)) f (A x) := by
  induction s generalizing x with
  | zero => rfl
  | succ s ih => simp only [iterDiff, rawDiff, ih, hA x (xs 0)]

theorem polar_linear_comp {A : Cube m → Cube n} (hA : IsLinearMap A)
    (f : BoolOp n) (xs : Fin s → Cube m) :
    polar s (fun x => f (A x)) xs = polar s f (fun i => A (xs i)) := by
  simp only [polar, iterDiff_linear_comp hA, isLinearMap_zero hA]

private theorem degree_of_diff_zero (t : ℕ) (f : BoolOp n)
    (h : ∀ hs x, iterDiff (t + 1) hs f x = false) : HasDegLe t f := by
  induction t generalizing f with
  | zero =>
    have he : f = fun _ => f vZero := by
      funext x
      have hx := h (fun _ => x) vZero
      change xor (f (vAdd vZero x)) (f vZero) = false at hx
      simpa using hx
    rw [he]
    exact degree_const _
  | succ t ih =>
    apply degree_of_rawDiff
    intro u
    apply ih
    intro hs x
    rw [iterDiff_rawDiff]
    have hh := h (Fin.cons u hs) x
    simpa only [iterDiff, Fin.cons_zero, Fin.cons_succ] using hh

theorem hasDegLe_of_polar_zero {f : BoolOp n} (hs : 1 ≤ s) (hf : HasDegLe s f)
    (h : ∀ xs, polar s f xs = false) : HasDegLe (s - 1) f := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  exact degree_of_diff_zero t f (fun xs x => (iterDiff_eq_polar xs hf x).trans (h xs))

section Forms

variable {dims src : Fin s → ℕ}
variable {T U : ((i : Fin s) → Cube (dims i)) → Bool}

theorem multilinearOn_zero_at {I : Finset (Fin s)} (h : IsMultilinearOn I T)
    {i : Fin s} (hi : i ∈ I) {x : (j : Fin s) → Cube (dims j)} (hx : x i = vZero) :
    T x = false := by
  have hu : Function.update x i vZero = x := by rw [← hx, Function.update_eq_self]
  simpa only [vAdd_self, hu, Bool.xor_self] using h.2 i hi x vZero vZero

theorem multilinear_zero_at (h : IsMultilinearForm T) {i : Fin s}
    {x : (j : Fin s) → Cube (dims j)} (hx : x i = vZero) : T x = false :=
  multilinearOn_zero_at (I := Finset.univ)
    ⟨fun _ _ he => congrArg T (funext fun j => he j (Finset.mem_univ _)), fun j _ => h j⟩
    (Finset.mem_univ i) hx

theorem multilinearOn_add_at {I : Finset (Fin s)} (h : IsMultilinearOn I T)
    {i : Fin s} (hi : i ∈ I) (xs : (j : Fin s) → Cube (dims j)) (u v : Cube (dims i)) :
    T (Function.update xs i (vAdd u v)) =
      xor (T (Function.update xs i u)) (T (Function.update xs i v)) := h.2 i hi xs u v

theorem multilinear_add_forms (hT : IsMultilinearForm T) (hU : IsMultilinearForm U) :
    IsMultilinearForm (fun x => xor (T x) (U x)) := by
  intro i xs u v
  dsimp only
  rw [hT, hU]
  exact xor_interchange ..

theorem multilinear_finsetXor {α : Type*} (S : Finset α)
    (F : α → ((i : Fin s) → Cube (dims i)) → Bool) (hF : ∀ j ∈ S, IsMultilinearForm (F j)) :
    IsMultilinearForm (fun x => finsetXor S (fun j => F j x)) := by
  intro i x u v
  exact (finsetXor_congr rfl (fun j hj => hF j hj i x u v)).trans (finsetXor_xor ..)

theorem multilinear_expand_basis (hT : IsMultilinearForm T) (hU : IsMultilinearForm U)
    (h : ∀ idx : (i : Fin s) → Fin (dims i),
      T (fun i => stdBasis (idx i)) = U (fun i => stdBasis (idx i))) : T = U := by
  classical
  have aux (S : Finset (Fin s)) (x : (i : Fin s) → Cube (dims i))
      (hx : ∀ i ∉ S, ∃ j, x i = stdBasis j) : T x = U x := by
    induction S using Finset.induction_on generalizing x with
    | empty =>
      choose idx hi using fun i => hx i (Finset.notMem_empty i)
      rw [funext hi]
      exact h idx
    | @insert i S hi ih =>
      let F (V : ((j : Fin s) → Cube (dims j)) → Bool) (u : Cube (dims i)) :=
        V (Function.update x i u)
      have he (j : Fin (dims i)) : F T (stdBasis j) = F U (stdBasis j) := by
        apply ih
        intro k hk
        by_cases hki : k = i
        · subst k; exact ⟨j, Function.update_self ..⟩
        · rw [Function.update_of_ne hki]
          exact hx k (by simp [hki, hk])
      have eqn := (linear_coordinates (F T) (hT i x) (x i)).symm.trans <|
        (congrArg (fun v => dotF2 v (x i)) (funext he)).trans
          (linear_coordinates (F U) (hU i x) (x i))
      simpa [F] using eqn
  exact funext fun x => aux Finset.univ x (by simp)

private theorem map_update (A : (i : Fin s) → Cube (src i) → Cube (dims i))
    (x : (j : Fin s) → Cube (src j)) (i : Fin s) (w : Cube (src i)) :
    (fun j => A j (Function.update x i w j)) = Function.update (fun j => A j (x j)) i (A i w) := by
  funext j
  by_cases he : j = i
  · subst j; simp
  · simp [he]

theorem multilinear_linear_comp (hT : IsMultilinearForm T)
    {A : (i : Fin s) → Cube (src i) → Cube (dims i)} (hA : ∀ i, IsLinearMap (A i)) :
    IsMultilinearForm (fun x => T (fun i => A i (x i))) := by
  intro i x u v
  simp only [map_update, hA i u v]
  exact hT i _ _ _

private theorem on_comp {I : Finset (Fin s)} (hT : IsMultilinearOn I T)
    {A : (i : Fin s) → Cube (src i) → Cube (dims i)} (hA : ∀ i, IsLinearMap (A i)) :
    IsMultilinearOn I (fun x => T (fun i => A i (x i))) := by
  refine ⟨fun x y he => hT.1 _ _ (fun i hi => congrArg (A i) (he i hi)), ?_⟩
  intro i hi x u v
  simp only [map_update, hA i u v]
  exact hT.2 i hi _ _ _

theorem partitionRank_linear_comp (hT : HasPartitionRankLe r T)
    {A : (i : Fin s) → Cube (src i) → Cube (dims i)} (hA : ∀ i, IsLinearMap (A i)) :
    HasPartitionRankLe r (fun x => T (fun i => A i (x i))) := by
  obtain ⟨P, hP, he⟩ := hT
  refine ⟨fun j x => P j (fun i => A i (x i)), ?_, fun x => he _⟩
  intro j
  obtain ⟨I, hn, hp, F, G, hF, hG, h⟩ := hP j
  exact ⟨I, hn, hp, _, _, on_comp hF hA, on_comp hG hA, fun x => h _⟩

private theorem singleton_proper (hs : 2 ≤ s) (i : Fin s) : ({i} : Finset _) ≠ Finset.univ := by
  intro h
  have hc := congrArg Finset.card h
  simp at hc
  omega

private theorem one_zero (hs : 2 ≤ s) :
    IsPartitionRankOne (dims := dims) (fun _ => false) := by
  let i : Fin s := ⟨0, by omega⟩
  have h (I : Finset (Fin s)) : IsMultilinearOn (dims := dims) I (fun _ => false) :=
    ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  exact ⟨{i}, Finset.singleton_nonempty _, singleton_proper hs i, _, _, h _, h _, fun _ => rfl⟩

theorem partitionRank_zero (_hs : 2 ≤ s) : HasPartitionRankLe (dims := dims) 0 (fun _ => false) :=
  ⟨Fin.elim0, fun j => j.elim0, fun _ => by simp⟩

private theorem finsetXor_univ_succ (f : Fin (a + 1) → Bool) :
    finsetXor Finset.univ f = xor (f 0) (finsetXor Finset.univ (fun i : Fin a => f i.succ)) := by
  have dot (k : ℕ) (z : Cube k) : dotF2 vOne z = finsetXor Finset.univ z := by simp [dotF2, vOne]
  calc
    _ = dotRec vOne f := (dot _ f).symm.trans (dotF2_eq_dotRec _ _)
    _ = xor (f 0) (dotRec vOne (tail f)) :=
      congrArg (fun b => xor b (dotRec vOne (tail f))) (Bool.true_and (f 0))
    _ = _ := congrArg (xor (f 0)) ((dotF2_eq_dotRec _ _).symm.trans (dot _ (tail f)))

private theorem rank_cons (hT : HasPartitionRankLe r T) (hU : IsPartitionRankOne U) :
    HasPartitionRankLe (r + 1) (fun x => xor (U x) (T x)) := by
  obtain ⟨P, hP, he⟩ := hT
  refine ⟨Fin.cons U P, ?_, fun x => ?_⟩
  · exact Fin.cases (by simpa using hU) (fun j => by simpa using hP j)
  · rw [finsetXor_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, he x]

theorem partitionRank_add (hT : HasPartitionRankLe a T) (hU : HasPartitionRankLe b U) :
    HasPartitionRankLe (a + b) (fun x => xor (T x) (U x)) := by
  obtain ⟨Q, hQ, he⟩ := hU
  have aux (t : ℕ) (F : Fin t → ((j : Fin s) → Cube (dims j)) → Bool)
      (hF : ∀ j, IsPartitionRankOne (F j)) :
      HasPartitionRankLe (a + t) (fun x => xor (T x) (finsetXor Finset.univ (fun j => F j x))) := by
    induction t with
    | zero => simpa using hT
    | succ t ih =>
      have H := rank_cons (ih (fun j => F j.succ) (fun j => hF j.succ)) (hF 0)
      convert H using 1
      funext x
      rw [finsetXor_univ_succ]
      exact Bool.xor_left_comm ..
  simpa only [← he] using aux b Q hQ

theorem partitionRank_mono (hs : 2 ≤ s) (hab : a ≤ b) (h : HasPartitionRankLe a T) :
    HasPartitionRankLe b T := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  have hz : HasPartitionRankLe (dims := dims) k (fun _ => false) :=
    ⟨fun _ _ => false, fun _ => one_zero hs, fun _ => (finsetXor_false _).symm⟩
  simpa using partitionRank_add h hz

theorem essentialPR_of_partitionRank {V : (Fin s → Cube n) → Bool} (hm : IsMultilinearForm V)
    (h : HasPartitionRankLe r V) : HasEssentialPRLe r V := ⟨V, hm, h, fun _ _ => rfl⟩

theorem essentialPR_mono {V : (Fin s → Cube n) → Bool} (hs : 2 ≤ s) (hab : a ≤ b)
    (h : HasEssentialPRLe a V) : HasEssentialPRLe b V := by
  obtain ⟨R, hR, hr, he⟩ := h
  exact ⟨R, hR, partitionRank_mono hs hab hr, he⟩

theorem essentialPR_add {V W : (Fin s → Cube n) → Bool} (hV : HasEssentialPRLe a V)
    (hW : HasEssentialPRLe b W) : HasEssentialPRLe (a + b) (fun x => xor (V x) (W x)) := by
  obtain ⟨F, hf, rf, ef⟩ := hV
  obtain ⟨G, hg, rg, eg⟩ := hW
  exact ⟨_, multilinear_add_forms hf hg, partitionRank_add rf rg,
    fun idx hi => congrArg₂ xor (ef idx hi) (eg idx hi)⟩

end Forms

theorem exists_short_pin_witness {w : ℕ} (L : Fin w → Cube n) :
    ∃ v : Cube n, wt v ≤ w ∧ ∀ i, dotF2 (L i) v = dotF2 (L i) vOne := by
  let F (i : Fin w) (x : Cube n) := xor (dotF2 (L i) x) (!(dotF2 (L i) vOne))
  have hf (i : Fin w) : HasDegLe 1 (F i) :=
    degree_add (degree_linear_bit (dotF2_add_right _)) (degree_const _)
  have h := degree_finsetProd Finset.univ F (fun _ => 1) (fun i _ => hf i)
  have hd : HasDegLe w (fun x => finsetProd Finset.univ (fun i => F i x)) := by simpa using h
  have eqn (v : Cube n) : finsetProd Finset.univ (fun i => F i v) = true ↔
      ∀ i, dotF2 (L i) v = dotF2 (L i) vOne := by
    simp [finsetProd, F]
  obtain ⟨v, hv, hw⟩ := anf_sparse_nonvanishing hd ⟨vOne, (eqn _).mpr (fun _ => rfl)⟩
  exact ⟨v, hw, (eqn _).mp hv⟩

private theorem singleton_linear {dims : Fin s → ℕ} (i : Fin s) (l : BoolOp (dims i))
    (hl : ∀ u v, l (vAdd u v) = xor (l u) (l v)) :
    IsMultilinearOn {i} (fun x : (j : Fin s) → Cube (dims j) => l (x i)) := by
  refine ⟨fun x y he => congrArg l (he i (Finset.mem_singleton_self _)), ?_⟩
  intro j hj x u v
  obtain rfl := Finset.mem_singleton.mp hj
  simpa only [Function.update_self] using hl u v

private theorem fixed_mode {T : (Fin s → Cube n) → Bool} (hT : IsMultilinearForm T)
    (i : Fin s) (w : Cube n) :
    IsMultilinearOn (Finset.univ \ {i}) (fun x => T (Function.update x i w)) := by
  refine ⟨?_, ?_⟩
  · intro x y h
    apply congrArg T
    funext j
    by_cases he : j = i
    · subst j; simp
    · simpa [he] using h j (by simp [he])
  · intro j hj x u v
    have hn : j ≠ i := by simpa using hj
    simpa only [Function.update_comm hn] using hT j (Function.update x i w) u v

/-- Projecting just one input costs at most one slice for each equation. -/
private theorem one_mode_cost {T : (Fin s → Cube n) → Bool} (hs : 2 ≤ s)
    (hT : IsMultilinearForm T) (i : Fin s) (P : Cube n → Cube n)
    (L W : Fin k → Cube n)
    (he : ∀ x, vAdd x (P x) = linSum W (fun j => dotF2 (L j) x)) :
    HasPartitionRankLe k (fun xs => xor (T xs) (T (Function.update xs i (P (xs i))))) := by
  let term (j : Fin k) (xs : Fin s → Cube n) :=
    dotF2 (L j) (xs i) && T (Function.update xs i (W j))
  refine ⟨term, fun j => ⟨{i}, Finset.singleton_nonempty _, singleton_proper hs i,
    _, _, singleton_linear i _ (dotF2_add_right (L j)), fixed_mode hT i (W j), fun _ => rfl⟩, ?_⟩
  intro xs
  let g (v : Cube n) := T (Function.update xs i v)
  have hg := hT i xs
  have hm := hg (xs i) (P (xs i))
  rw [Function.update_eq_self, he] at hm
  exact hm.symm.trans <| (linSum_apply g hg W _).trans (dotF2_comm ..)

private theorem projection_cost {T : (Fin s → Cube n) → Bool} (hs : 2 ≤ s)
    (hT : IsMultilinearForm T) {P : Cube n → Cube n} (hp : IsLinearMap P)
    (L W : Fin k → Cube n) (he : ∀ x, vAdd x (P x) = linSum W (fun j => dotF2 (L j) x)) :
    HasPartitionRankLe (s * k) (fun xs => xor (T xs) (T (fun i => P (xs i)))) := by
  let M (t : ℕ) (i : Fin s) (x : Cube n) := if i.val < t then P x else x
  let V (t : ℕ) (xs : Fin s → Cube n) := T (fun i => M t i (xs i))
  have step (t : ℕ) (ht : t < s) :
      HasPartitionRankLe k (fun xs => xor (V t xs) (V (t+1) xs)) := by
    let i : Fin s := ⟨t, ht⟩
    have hM (j : Fin s) : IsLinearMap (M t j) := by
      by_cases h : j.val < t
      · simpa [M, h] using hp
      · simp [M, h, IsLinearMap]
    have H := partitionRank_linear_comp (one_mode_cost hs hT i P L W he) hM
    convert H using 1
    funext xs
    apply congrArg (xor (V t xs))
    apply congrArg T
    funext j
    by_cases e : j = i
    · subst j; simp [M, i]
    · have hne : j.val ≠ t := fun h => e (Fin.ext h)
      have hiff : j.val < t + 1 ↔ j.val < t := by omega
      simp [M, Function.update_of_ne e, hiff]
  have inductionStep (t : ℕ) (ht : t ≤ s) :
      HasPartitionRankLe (t * k) (fun xs => xor (T xs) (V t xs)) := by
    induction t with
    | zero => simpa [V, M] using (partitionRank_zero (dims := fun _ : Fin s => n) hs)
    | succ t ih =>
      have H := partitionRank_add (ih (by omega)) (step t (by omega))
      simpa [Nat.succ_mul, Bool.xor_assoc] using H
  simpa [V, M] using inductionStep s le_rfl

theorem subspace_restriction_rank_drop {c : ℕ} {T R : (Fin s → Cube n) → Bool}
    (hs : 2 ≤ s) (hT : IsMultilinearForm T) (A : List (Cube n)) (hc : A.length ≤ c)
    (hR : HasPartitionRankLe r R) (h : ∀ xs, (∀ i, ker A (xs i)) → T xs = R xs) :
    HasPartitionRankLe (r + s * c) T := by
  obtain ⟨B, W, P, _, hb, _, hp, hker, _, he, _⟩ := ker_projection A
  have hd := projection_cost hs hT hp B.get W he
  have hr := partitionRank_linear_comp hR (A := fun _ => P) (fun _ => hp)
  have H := partitionRank_add hr hd
  have eqn : (fun xs => xor (R (fun i => P (xs i))) (xor (T xs) (T (fun i => P (xs i))))) = T := by
    funext xs
    rw [h _ (fun i => hker (xs i))]
    generalize T xs = p, R (fun i => P (xs i)) = q
    decide +revert
  rw [eqn] at H
  exact partitionRank_mono hs (Nat.add_le_add_left (Nat.mul_le_mul_left s (hb.trans hc)) r) H

private theorem linSum_basis_map {A : Cube n → Cube m} (hA : IsLinearMap A) (x : Cube n) :
    linSum (fun i => A (stdBasis i)) x = A x := by
  funext j
  let l (v : Cube m) := v j
  exact (linSum_apply l (fun _ _ => rfl) _ x).trans
    (linear_coordinates (fun v => A v j) (fun u v => congrFun (hA u v) j) x)

private theorem map_linSum {A : Cube n → Cube m} (hA : IsLinearMap A)
    (W : Fin k → Cube n) (x : Cube k) :
    A (linSum W x) = linSum (fun i => A (W i)) x := by
  funext j
  exact (linSum_apply (fun v => A v j) (fun u v => congrFun (hA u v) j) W x).trans
    (linSum_apply (fun v : Cube m => v j) (fun _ _ => rfl) _ x).symm

theorem subspace_restriction_rank_drop_pullback {T : (Fin s → Cube n) → Bool}
    (hs : 2 ≤ s) (hT : IsMultilinearForm T) (A : List (Cube n)) {φ : Cube k → Cube n}
    (hφ : IsLinearMap φ) (onto : ∀ x, ker A x → ∃ u, φ u = x)
    (hr : HasPartitionRankLe r (pullbackForm φ T)) :
    HasPartitionRankLe (r + s * A.length) T := by
  obtain ⟨_, _, P, _, _, _, hp, hk, hfix, _, _⟩ := ker_projection A
  choose w hw using fun i : Fin n => onto (P (stdBasis i)) (hk _)
  let ψ := linSum w
  have hψ (x : Cube n) : φ (ψ x) = P x := by
    change φ (linSum w x) = P x
    rw [map_linSum hφ, funext hw, linSum_basis_map hp]
  apply subspace_restriction_rank_drop hs hT A le_rfl
    (partitionRank_linear_comp hr (A := fun _ => ψ) (fun _ => linSum_add w))
  intro xs hxs
  unfold pullbackForm
  simp only [hψ, hfix _ (hxs _)]

theorem subspace_restriction_rank_drop_two {c : ℕ} {T R : (Fin 2 → Cube n) → Bool}
    (hT : IsMultilinearForm T) (A : List (Cube n)) (hc : A.length ≤ c)
    (hR : HasPartitionRankLe r R) (h : ∀ xs, (∀ i, ker A (xs i)) → T xs = R xs) :
    HasPartitionRankLe (r + 2 * c) T := subspace_restriction_rank_drop (by decide) hT A hc hR h

theorem subspace_restriction_rank_drop_three {c : ℕ} {T R : (Fin 3 → Cube n) → Bool}
    (hT : IsMultilinearForm T) (A : List (Cube n)) (hc : A.length ≤ c)
    (hR : HasSliceRankLe r R) (h : ∀ xs, (∀ i, ker A (xs i)) → T xs = R xs) :
    HasSliceRankLe (r + 3 * c) T := subspace_restriction_rank_drop (by decide) hT A hc hR h

def zeroOnSet (S : Finset (Fin n)) (x : Cube n) : Cube n :=
  fun i => if i ∈ S then false else x i

theorem zeroOnSet_linear (S : Finset (Fin n)) : IsLinearMap (zeroOnSet S) := by
  intro x y
  funext i
  by_cases hi : i ∈ S <;> simp [zeroOnSet, vAdd, hi]

theorem epr_deletion_cost {T : (Fin s → Cube n) → Bool} (hs : 2 ≤ s)
    (hT : IsMultilinearForm T) (S : Finset (Fin n))
    (hr : HasEssentialPRLe r (fun xs => T (fun i => zeroOnSet S (xs i)))) :
    HasEssentialPRLe (r + s * S.card) T := by
  classical
  let V (xs : Fin s → Cube n) := T (fun i => zeroOnSet S (xs i))
  let D (xs : Fin s → Cube n) := xor (T xs) (V xs)
  let A := S.toList.map stdBasis
  have hD : IsMultilinearForm D :=
    multilinear_add_forms hT (multilinear_linear_comp hT (fun _ => zeroOnSet_linear S))
  have hfix (x : Cube n) (hx : ker A x) : zeroOnSet S x = x := by
    funext i
    by_cases hi : i ∈ S
    · have hh := hx (stdBasis i) (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi, rfl⟩)
      simpa [zeroOnSet, hi] using hh.symm
    · simp [zeroOnSet, hi]
  have cost : HasPartitionRankLe (s * S.card) D := by
    have H := subspace_restriction_rank_drop hs hD A (c := S.card) (by simp [A])
      (partitionRank_zero (dims := fun _ : Fin s => n) hs) (fun xs hx => by
        simp only [D, V, hfix _ (hx _), Bool.xor_self])
    simpa using H
  obtain ⟨R, hR, rk, agree⟩ := hr
  refine ⟨_, multilinear_add_forms hR hD, partitionRank_add rk cost, fun idx hi => ?_⟩
  change xor (R _) (xor (T _) (V _)) = _
  rw [agree idx hi]
  change xor (V _) (xor (T _) (V _)) = _
  generalize V (fun i => stdBasis (idx i)) = p, T (fun i => stdBasis (idx i)) = q
  decide +revert

private theorem singleton_covector {F : (Fin s → Cube n) → Bool} {i : Fin s}
    (h : IsMultilinearOn {i} F) : ∃ v : Cube n, ∀ xs, F xs = dotF2 v (xs i) := by
  let g (x : Cube n) := F (fun _ => x)
  have he (xs : Fin s → Cube n) : F xs = g (xs i) :=
    h.1 _ _ (fun j hj => by obtain rfl := Finset.mem_singleton.mp hj; rfl)
  have hg (u v : Cube n) : g (vAdd u v) = xor (g u) (g v) := by
    have H := h.2 i (Finset.mem_singleton_self _) (fun _ => vZero) u v
    simpa only [he, Function.update_self] using H
  exact ⟨_, fun xs => (he xs).trans (linear_coordinates g hg _).symm⟩

private theorem matrix_one {F : (Fin 2 → Cube n) → Bool} (h : IsPartitionRankOne F) :
    ∃ u v : Cube n, ∀ xs, F xs = (dotF2 u (xs 0) && dotF2 v (xs 1)) := by
  obtain ⟨I, hn, hp, A, B, ha, hb, he⟩ := h
  have allI : ∀ I : Finset (Fin 2), I.Nonempty → I ≠ Finset.univ → I = {0} ∨ I = {1} := by decide
  rcases allI I hn hp with rfl | rfl
  · rw [show (Finset.univ : Finset (Fin 2)) \ {0} = {1} by decide] at hb
    obtain ⟨u, hu⟩ := singleton_covector ha
    obtain ⟨v, hv⟩ := singleton_covector hb
    exact ⟨u, v, fun xs => by rw [he, hu, hv]⟩
  · rw [show (Finset.univ : Finset (Fin 2)) \ {1} = {0} by decide] at hb
    obtain ⟨v, hv⟩ := singleton_covector ha
    obtain ⟨u, hu⟩ := singleton_covector hb
    exact ⟨u, v, fun xs => by rw [he, hu, hv, Bool.and_comm]⟩

private theorem matrix_decomp {F : (Fin 2 → Cube n) → Bool} (h : HasPartitionRankLe a F) :
    ∃ u v : Fin a → Cube n, ∀ xs,
      F xs = finsetXor Finset.univ (fun j => dotF2 (u j) (xs 0) && dotF2 (v j) (xs 1)) := by
  obtain ⟨P, ho, he⟩ := h
  choose u v huv using fun j => matrix_one (ho j)
  exact ⟨u, v, fun xs => (he xs).trans (finsetXor_congr rfl (fun j _ => huv j xs))⟩

private theorem slice_equations {T : (Fin 3 → Cube n) → Bool} (h : HasSliceRankLe a T) :
    ∃ L : Fin a → Cube n, ∀ xs, (∀ i, ker (List.ofFn L) (xs i)) → T xs = false := by
  obtain ⟨P, hP, he⟩ := h
  have one (j : Fin a) : ∃ (w : Cube n) (i : Fin 3), ∀ xs, dotF2 w (xs i) = false → P j xs = false := by
    obtain ⟨I, hn, hp, A, B, ha, hb, eqn⟩ := hP j
    have classify : ∀ I : Finset (Fin 3), I.Nonempty → I ≠ Finset.univ →
        ∃ i, I = {i} ∨ Finset.univ \ I = {i} := by decide
    obtain ⟨i, hi | hi⟩ := classify I hn hp
    · rw [hi] at ha
      obtain ⟨w, hw⟩ := singleton_covector ha
      exact ⟨w, i, fun xs hz => by simp [eqn, hw, hz]⟩
    · rw [hi] at hb
      obtain ⟨w, hw⟩ := singleton_covector hb
      exact ⟨w, i, fun xs hz => by simp [eqn, hw, hz]⟩
  choose L i hL using one
  refine ⟨L, fun xs hx => (he xs).trans ((finsetXor_congr rfl ?_).trans (finsetXor_false _))⟩
  exact fun j _ => hL j xs (hx (i j) _ (List.mem_ofFn.mpr ⟨j, rfl⟩))

private theorem pair_eta (xs : Fin 2 → Cube n) : ![xs 0, xs 1] = xs := by
  funext i
  fin_cases i <;> rfl

private theorem pair_left {T : (Fin 2 → Cube n) → Bool} (hT : IsMultilinearForm T)
    (u v y : Cube n) : T ![vAdd u v,y] = xor (T ![u,y]) (T ![v,y]) := by
  have he (x : Cube n) : Function.update (![u,y] : Fin 2 → Cube n) 0 x = ![x,y] := by
    funext i; fin_cases i <;> rfl
  simpa only [he] using hT 0 ![u,y] u v

private theorem pair_right {T : (Fin 2 → Cube n) → Bool} (hT : IsMultilinearForm T)
    (x u v : Cube n) : T ![x,vAdd u v] = xor (T ![x,u]) (T ![x,v]) := by
  have he (y : Cube n) : Function.update (![x,u] : Fin 2 → Cube n) 1 y = ![x,y] := by
    funext i; fin_cases i <;> rfl
  simpa only [he] using hT 1 ![x,u] u v

private theorem polar_rad_iff (q : BoolOp n) (u : Cube n) :
    InPolarRad q u ↔ ∀ x, polar 2 q ![u,x] = false := by
  have he (x : Cube n) : polar 2 q ![u,x] = xor (rawDiff u q x) (rawDiff u q vZero) := by
    exact (congrFun (deriv_comm u x q) vZero).trans
      (congrArg (fun z => xor (rawDiff u q z) (rawDiff u q vZero)) (zero_vAdd x))
  simp [InPolarRad, he]

theorem quadratic_polar_bias_bound {q : BoolOp n} (hq : HasDegLe 2 q)
    (high : ∀ r < a, ¬ HasPartitionRankLe r (polar 2 q)) :
    (2 : ℤ) ^ a * (∑ x : Cube n, boolSign (q x)) ^ 2 ≤ (2 : ℤ) ^ (2 * n) := by
  classical
  let T := polar 2 q
  have ht : IsMultilinearForm T := polar_isMultilinear 2 q hq
  let row (y : Cube n) (i : Fin n) := T ![stdBasis i,y]
  have hrow (x y : Cube n) : dotF2 (row y) x = T ![x,y] :=
    linear_coordinates (fun z => T ![z,y]) (fun u v => pair_left ht u v y) x
  let A := (cubeList n).map row
  have hk (x : Cube n) : ker A x ↔ InPolarRad q x := by
    rw [polar_rad_iff]
    constructor
    · intro h y
      exact (hrow x y).symm.trans (h _ (List.mem_map.mpr ⟨y, mem_cubeList _, rfl⟩))
    · intro h w hw
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hw
      exact (hrow _ _).trans (h y)
  obtain ⟨B, W, P, hi, _, hb, _, hker, _, he, _⟩ := ker_projection A
  have hpr := one_mode_cost (by decide : 2 ≤ 2) ht 0 P B.get W he
  have vanish (xs : Fin 2 → Cube n) : T (Function.update xs 0 (P (xs 0))) = false := by
    let z := Function.update xs 0 (P (xs 0))
    have hz : ker A (z 0) := by simpa only [z, Function.update_self] using hker (xs 0)
    exact (congrArg T (pair_eta z)).symm.trans ((polar_rad_iff q (z 0)).mp ((hk _).mp hz) (z 1))
  have H : HasPartitionRankLe B.length T := by simpa only [vanish, Bool.xor_false] using hpr
  have hle : a ≤ B.length := by by_contra h; exact high B.length (by omega) H
  have hc : kerCard B = radCard q := by
    have e : ker B = InPolarRad q := hb.trans (funext fun x => propext (hk x))
    unfold kerCard radCard
    simp only [e]
  have card : (2 : ℤ)^B.length * (radCard q : ℤ) = 2^n := by
    have hcard := independent_kernel_card hi
    rw [hc] at hcard
    exact_mod_cast hcard
  rw [← biasSum_eq_univ_sum]
  calc
    _ ≤ (2 : ℤ)^B.length * biasSum q ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by decide) hle) (sq_nonneg _)
    _ ≤ (2 : ℤ)^B.length * (2^n * (radCard q : ℤ)) :=
      mul_le_mul_of_nonneg_left (quadratic_bias_sq_le_rad_card hq) (pow_nonneg (by decide) _)
    _ = (2 : ℤ)^n * (2^B.length * (radCard q : ℤ)) := mul_left_comm _ _ _
    _ = _ := by rw [card, two_mul, pow_add]

private def padRows {k a : ℕ} (L : Fin k → Cube n) (i : Fin a) : Cube n :=
  if h : i.val < k then L ⟨i.val,h⟩ else vZero

private def cutBits (h : k ≤ a) (x : Cube a) : Cube k := fun i => x (i.castLE h)

private theorem cut_readings (h : k ≤ a) (L : Fin k → Cube n) (x : Cube n) :
    cutBits h (fun i => dotF2 (padRows L i) x) = fun i => dotF2 (L i) x := by
  funext i
  simp [cutBits, padRows, i.isLt]

theorem quadratic_elimination {q : BoolOp n} (hq : HasDegLe 2 q)
    (hr : HasPartitionRankLe a (polar 2 q)) :
    ∃ (L : Fin (a + 1) → Cube n) (q' : BoolOp (a + 1)), HasDegLe 2 q' ∧
      (q vZero = false → q' vZero = false) ∧ ∀ x, q x = q' (fun i => dotF2 (L i) x) := by
  obtain ⟨U, V, huv⟩ := matrix_decomp hr
  let A := List.ofFn U
  have rad (u : Cube n) (hu : ker A u) : InPolarRad q u := by
    apply (polar_rad_iff ..).mpr
    intro x
    rw [huv]
    have h (j : Fin a) : dotF2 (U j) u = false := hu _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
    simp [h]
  obtain ⟨B, W, P, _, hlen, _, hp, hk, _, he, _⟩ := ker_projection A
  have hb : B.length ≤ a := by simpa [A] using hlen
  let l (x : Cube n) := rawDiff (P x) q vZero
  have hl (x y : Cube n) : l (vAdd x y) = xor (l x) (l y) := by
    have H := rad (P y) (hk y) (P x)
    simp only [rawDiff, zero_vAdd] at H
    simp only [l, hp x y, rawDiff, zero_vAdd]
    have cancel : ∀ p b c z : Bool, xor p b = xor c z →
        xor p z = xor (xor b z) (xor c z) := by decide
    exact cancel _ _ _ _ H
  let L : Fin (a+1) → Cube n := Fin.cons (fun i => l (stdBasis i)) (padRows (a := a) B.get)
  let J (x : Cube (a+1)) := linSum W (cutBits hb (tail x))
  have hJ : IsLinearMap J := fun x y => linSum_add W (cutBits hb (tail x)) (cutBits hb (tail y))
  let q' (z : Cube (a+1)) := xor (q (J z)) (z 0)
  refine ⟨L, q', degree_add (degree_linear_comp hq J hJ)
    (degree_mono (degree_coord 0) (by decide)), ?_, ?_⟩
  · intro h
    change xor (q (J vZero)) false = false
    rw [isLinearMap_zero hJ, h]
    rfl
  · intro x
    have ej : J (fun i => dotF2 (L i) x) = vAdd x (P x) := by
      change linSum W (cutBits hb (fun i => dotF2 (L i.succ) x)) = _
      simp only [L, Fin.cons_succ, cut_readings]
      exact (he x).symm
    change q x = xor (q (J _)) (dotF2 (fun i => l (stdBasis i)) x)
    rw [ej, linear_coordinates l hl]
    have H := rad (P x) (hk x) x
    change xor (q (vAdd x (P x))) (q x) = l x at H
    rw [← H]
    simp

private theorem xor_pad {k a : ℕ} (hk : k ≤ a) (f : Fin k → Bool) :
    finsetXor Finset.univ (fun i : Fin a => if h : i.val < k then f ⟨i.val,h⟩ else false) =
    finsetXor Finset.univ f := by
  have eqn : (Finset.univ.filter (fun i : Fin k => f i = true)).card =
      (Finset.univ.filter (fun i : Fin a =>
        (if h : i.val < k then f ⟨i.val,h⟩ else false) = true)).card := by
    apply Finset.card_bij (fun i _ => i.castLE hk)
    · intro i hi; simpa [i.isLt] using hi
    · intro i _ j _ h; exact Fin.castLE_injective hk h
    · intro i hi
      have he := (Finset.mem_filter.mp hi).2
      split at he
      · rename_i h
        exact ⟨⟨i.val,h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, Fin.ext rfl⟩
      · contradiction
  simp only [finsetXor, eqn]

private theorem cubic_telescope (C : BoolOp n) (hc : HasDegLe 3 C) (J : Cube n → Cube n)
    (hJ : IsLinearMap J) (L W : Fin k → Cube n) :
    ∃ Q : Fin k → BoolOp n, (∀ j, HasDegLe 2 (Q j)) ∧ ∀ x,
      C (vAdd (J x) (linSum W (fun i => dotF2 (L i) x))) =
        xor (C (J x)) (finsetXor Finset.univ (fun i => dotF2 (L i) x && Q i x)) := by
  induction k with
  | zero => exact ⟨Fin.elim0, fun j => j.elim0, fun _ => by simp [linSum]⟩
  | succ k ih =>
    let K (x : Cube n) := vAdd (J x) (linSum (fun i => W i.succ) (fun i => dotF2 (L i.succ) x))
    have hK : IsLinearMap K := by
      intro x y
      have hz : (fun i : Fin k => dotF2 (L i.succ) (vAdd x y)) =
          vAdd (fun i => dotF2 (L i.succ) x) (fun i => dotF2 (L i.succ) y) :=
        funext fun _ => dotF2_add_right ..
      simp only [K, hJ x y, hz, linSum_add]
      funext i
      exact xor_interchange ..
    obtain ⟨Q, hQ, eqn⟩ := ih (fun i => L i.succ) (fun i => W i.succ)
    let g (x : Cube n) := rawDiff (W 0) C (K x)
    have hg : HasDegLe 2 g := degree_linear_comp (degree_rawDiff hc _) K hK
    refine ⟨Fin.cons g Q, Fin.cases (by simpa using hg) (fun i => by simpa using hQ i), ?_⟩
    intro x
    have H : K x = vAdd (J x) (linSum (fun i => W i.succ) (fun i => dotF2 (L i.succ) x)) := rfl
    have ev := eqn x
    rw [← H] at ev
    rw [finsetXor_univ_succ]
    have htail : tail (fun i => dotF2 (L i) x) = fun i => dotF2 (L i.succ) x := rfl
    simp only [linSum, Fin.cons_zero, Fin.cons_succ]
    rw [htail]
    rcases (show dotF2 (L 0) x = false ∨ dotF2 (L 0) x = true by
      cases dotF2 (L 0) x <;> simp) with h | h
    · simpa [K, h] using ev
    · simp only [h, ↓reduceIte, Bool.true_and]
      have rearr (v w z : Cube n) : vAdd v (vAdd w z) = vAdd (vAdd v z) w := by
        rw [vAdd_assoc, vAdd_comm z w]
      rw [rearr, ← H]
      change C (vAdd (K x) (W 0)) = xor _ (xor (xor (C (vAdd (K x) (W 0))) (C (K x))) _)
      have combine : ∀ p q b z : Bool, q = xor b z →
          p = xor b (xor (xor p q) z) := by decide
      exact combine _ _ _ _ ev

theorem cubic_slice_elimination {C : BoolOp n} (hC : HasDegLe 3 C)
    (hr : HasSliceRankLe a (polar 3 C)) :
    ∃ (q0 : BoolOp n) (L : Fin a → Cube n) (q : Fin a → BoolOp n), HasDegLe 2 q0 ∧
      (C vZero = false → q0 vZero = false) ∧ (∀ i, HasDegLe 2 (q i)) ∧ ∀ x,
      C x = xor (q0 x) (finsetXor Finset.univ (fun i => dotF2 (L i) x && q i x)) := by
  obtain ⟨L, hL⟩ := slice_equations hr
  obtain ⟨B, W, P, _, hb, _, hp, hk, _, he, _⟩ := ker_projection (List.ofFn L)
  have hab : B.length ≤ a := by simpa using hb
  let q0 (x : Cube n) := C (P x)
  have h0 : HasDegLe 2 q0 :=
    hasDegLe_of_polar_zero (s := 3) (by decide) (degree_linear_comp hC P hp)
      (fun xs => (polar_linear_comp hp C xs).trans (hL _ (fun i => hk (xs i))))
  obtain ⟨Q, hQ, eval⟩ := cubic_telescope C hC P hp B.get W
  let q (i : Fin a) := if h : i.val < B.length then Q ⟨i.val,h⟩ else fun _ => false
  refine ⟨q0, padRows B.get, q, h0, fun h => by simpa [q0, isLinearMap_zero hp] using h, ?_, ?_⟩
  · intro i; dsimp only [q]; split <;> first | exact hQ _ | exact degree_const _
  · intro x
    have H := eval x
    change C (vAdd (P x) (linSum W (syndrome B x))) = _ at H
    rw [← he, vAdd_comm x (P x), vAdd_cancel_left] at H
    rw [H]
    apply congrArg (xor (q0 x))
    refine (xor_pad hab (fun j => dotF2 (B.get j) x && Q j x)).symm.trans ?_
    apply finsetXor_congr rfl
    intro i _
    by_cases hi : i.val < B.length <;> simp [padRows, q, hi]

section Bias

variable {dims : Fin s → ℕ}

private theorem linear_sign_sum (l : BoolOp n)
    (hl : ∀ x y, l (vAdd x y) = xor (l x) (l y)) :
    (∑ x, boolSign (l x)) = if (fun i => l (stdBasis i)) = vZero then (2 : ℤ)^n else 0 := by
  classical
  simpa only [sumI_eq_univ_sum, dotF2_comm _ (fun i => l (stdBasis i)), linear_coordinates l hl]
    using char_orthogonality (fun i => l (stdBasis i))

private theorem sign_sum_nonneg (l : BoolOp n) (hl : ∀ x y, l (vAdd x y) = xor (l x) (l y)) :
    0 ≤ ∑ x, boolSign (l x) := by
  rw [linear_sign_sum l hl]
  split
  · exact pow_nonneg (by decide) _
  · exact le_rfl

private theorem sum_by_mode_le (i : Fin s) (F G : ((j : Fin s) → Cube (dims j)) → ℤ)
    (h : ∀ xs, (∑ u, F (Function.update xs i u)) ≤ ∑ u, G (Function.update xs i u)) :
    (∑ xs, F xs) ≤ ∑ xs, G xs := by
  classical
  let e := Equiv.piSplitAt i (fun j => Cube (dims j))
  have splitSum (f : ((j : Fin s) → Cube (dims j)) → ℤ) :
      (∑ xs, f xs) = ∑ z : (j : {j : Fin s // j ≠ i}) → Cube (dims j),
        ∑ u : Cube (dims i), f (e.symm (u,z)) := by
    rw [← Fintype.sum_prod_type_right (fun p => f (e.symm p))]
    exact Fintype.sum_equiv e _ _ (fun x => by simp)
  rw [splitSum, splitSum]
  apply Finset.sum_le_sum
  intro z _
  have he (u : Cube (dims i)) : Function.update (e.symm (vZero,z)) i u = e.symm (u,z) := by
    funext j
    by_cases hj : j = i
    · subst j; simp [e, Equiv.piSplitAt]
    · simp [e, Equiv.piSplitAt, hj]
  simpa only [he] using h (e.symm (vZero,z))

theorem tensorBiasSum_nonneg {T : ((i : Fin s) → Cube (dims i)) → Bool}
    (hs : 1 ≤ s) (ht : IsMultilinearForm T) : 0 ≤ tensorBiasSum T := by
  let i : Fin s := ⟨0, by omega⟩
  have H := sum_by_mode_le i (fun _ => 0) (fun x => boolSign (T x))
    (fun xs => by simpa using sign_sum_nonneg _ (ht i xs))
  simpa [tensorBiasSum] using H

private theorem equations_count (S : Finset (Fin r)) (L : Fin r → BoolOp n)
    (hl : ∀ j ∈ S, ∀ u v, L j (vAdd u v) = xor (L j u) (L j v)) :
    (2 : ℤ)^n ≤ 2^S.card * ∑ x : Cube n, (if ∀ j ∈ S, L j x = false then (1 : ℤ) else 0) := by
  classical
  let row (j : Fin r) : Cube n := fun i => L j (stdBasis i)
  let B := S.toList.map row
  have hk (x : Cube n) : ker B x ↔ ∀ j ∈ S, L j x = false := by
    have coord (j : Fin r) (hj : j ∈ S) : dotF2 (row j) x = L j x :=
      linear_coordinates (L j) (hl j hj) x
    constructor
    · intro h j hj
      exact (coord j hj).symm.trans (h (row j) (List.mem_map.mpr ⟨j, Finset.mem_toList.mpr hj, rfl⟩))
    · intro h v hv
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      have hj' := Finset.mem_toList.mp hj
      exact (coord j hj').trans (h j hj')
  have H := kerCard_ge_two_pow B
  rw [kerCard, countOnes_eq_filter_card] at H
  simp only [decide_eq_true_eq, hk] at H
  have hb : B.length = S.card := by simp [B]
  rw [hb] at H
  rw [Finset.sum_boole]
  exact_mod_cast H

private theorem zero_density (J : Fin r → Finset (Fin s))
    (F : Fin r → ((i : Fin s) → Cube (dims i)) → Bool)
    (hn : ∀ j, (J j).Nonempty) (hm : ∀ j, IsMultilinearOn (J j) (F j)) :
    (2 : ℤ)^(∑ i, dims i) ≤ (2 : ℤ)^r *
      ∑ x, (if ∀ j, F j x = false then (1 : ℤ) else 0) := by
  classical
  let top (j : Fin r) := (J j).max' (hn j)
  let S (t : ℕ) := Finset.univ.filter (fun j : Fin r => (top j).val < t)
  let good (t : ℕ) (x : (i : Fin s) → Cube (dims i)) := ∀ j ∈ S t, F j x = false
  let w (t : ℕ) (x : (i : Fin s) → Cube (dims i)) : ℤ := if good t x then 1 else 0
  have ind (t : ℕ) (ht : t ≤ s) :
      (2 : ℤ)^(∑ i, dims i) ≤ (2 : ℤ)^(S t).card * ∑ x, w t x := by
    induction t with
    | zero =>
      have hc : Fintype.card ((i : Fin s) → Cube (dims i)) = 2^(∑ i, dims i) := by
        simp [Fintype.card_pi, Finset.prod_pow_eq_pow_sum]
      simp [S, w, good, hc]
    | succ t ih =>
      let i : Fin s := ⟨t, by omega⟩
      let D := Finset.univ.filter (fun j : Fin r => top j = i)
      have hu : S (t+1) = S t ∪ D := by
        ext j
        simp only [S, D, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
        rw [Fin.ext_iff]
        dsimp [i]
        omega
      have hd : Disjoint (S t) D := by
        refine Finset.disjoint_left.mpr (fun j hj hk => ?_)
        have h := (Finset.mem_filter.mp hj).2
        have he : top j = i := (Finset.mem_filter.mp hk).2
        change (top j).val < t at h
        rw [he] at h
        exact (Nat.lt_irrefl t) h
      have stable (x : (j : Fin s) → Cube (dims j)) (u : Cube (dims i)) :
          good t (Function.update x i u) ↔ good t x := by
        have he (j : Fin r) (hj : j ∈ S t) : F j (Function.update x i u) = F j x := by
          apply (hm j).1
          intro l hl
          have htop : l ≤ top j := (J j).le_max' _ hl
          have hlt : (top j).val < t := (Finset.mem_filter.mp hj).2
          exact Function.update_of_ne (fun h => by subst l; exact (Nat.not_le_of_lt hlt) htop) ..
        exact ⟨fun h j hj => (he j hj).symm.trans (h j hj),
          fun h j hj => (he j hj).trans (h j hj)⟩
      have cmp : (∑ x, w t x) ≤ (2 : ℤ)^D.card * ∑ x, w (t+1) x := by
        rw [Finset.mul_sum]
        apply sum_by_mode_le i
        intro xs
        by_cases hx : good t xs
        · have h₁ (u : Cube (dims i)) : w t (Function.update xs i u) = 1 := by
            simp only [w, (stable xs u).mpr hx, ↓reduceIte]
          have h₂ (u : Cube (dims i)) : w (t+1) (Function.update xs i u) =
              if ∀ j ∈ D, F j (Function.update xs i u) = false then 1 else 0 := by
            have iffGood : good (t+1) (Function.update xs i u) ↔
                ∀ j ∈ D, F j (Function.update xs i u) = false := by
              unfold good
              rw [hu, Finset.forall_mem_union]
              exact and_iff_right ((stable xs u).mpr hx)
            simp only [w, iffGood]
          simp only [h₁, h₂, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, mul_one]
          have H := equations_count D (fun j u => F j (Function.update xs i u))
            (fun j hj => (hm j).2 i (by
              have he : top j = i := (Finset.mem_filter.mp hj).2
              exact he ▸ (J j).max'_mem (hn j)) xs)
          simpa [Fintype.card_pi] using H
        · have h₀ (u : Cube (dims i)) : w t (Function.update xs i u) = 0 := by
            have hn' := mt (stable xs u).mp hx
            simp only [w, hn', ↓reduceIte]
          simp only [h₀, Finset.sum_const_zero]
          apply Finset.sum_nonneg
          intro u _
          apply mul_nonneg (pow_nonneg (by decide) _)
          unfold w
          split <;> decide
      have hcard : (S (t+1)).card = (S t).card + D.card := by rw [hu, Finset.card_union_of_disjoint hd]
      rw [hcard, pow_add, mul_assoc]
      exact (ih (by omega)).trans (mul_le_mul_of_nonneg_left cmp (pow_nonneg (by decide) _))
  have endS : S s = Finset.univ := by ext j; simp [S]
  simpa [w, good, endS] using ind s le_rfl

theorem lovett_ar_le_pr : LovettARLePRStmt := by
  classical
  intro s hs dims r T hT hR
  let i : Fin s := ⟨s - 1, by omega⟩
  obtain ⟨P, hP, he⟩ := hR
  have pick (j : Fin r) : ∃ (I : Finset (Fin s)) (F : ((l : Fin s) → Cube (dims l)) → Bool),
      I.Nonempty ∧ i ∉ I ∧ IsMultilinearOn I F ∧ ∀ xs, F xs = false → P j xs = false := by
    obtain ⟨I, hn, hp, A, B, ha, hb, eqn⟩ := hP j
    by_cases hi : i ∈ I
    · exact ⟨_, B, Finset.sdiff_nonempty.mpr (fun h => hp (Finset.Subset.antisymm (Finset.subset_univ _) h)),
        by simp [hi], hb, fun xs h => by simp [eqn, h]⟩
    · exact ⟨I, A, hn, hi, ha, fun xs h => by simp [eqn, h]⟩
  choose I F hn hi hm hz using pick
  let good (xs : (l : Fin s) → Cube (dims l)) := ∀ j, F j xs = false
  have H := zero_density I F hn hm
  have cmp : (∑ xs, if good xs then (1 : ℤ) else 0) ≤ tensorBiasSum T := by
    apply sum_by_mode_le i
    intro xs
    have keep (j : Fin r) (u : Cube (dims i)) : F j (Function.update xs i u) = F j xs :=
      (hm j).1 _ _ (fun l hl => Function.update_of_ne (fun e : l = i => hi j (e ▸ hl)) u xs)
    by_cases h : good xs
    · apply Finset.sum_le_sum
      intro u _
      have h' : good (Function.update xs i u) := fun j => (keep j u).trans (h j)
      have hzero : T (Function.update xs i u) = false := (he _).trans
        ((finsetXor_congr rfl (fun j _ => hz j _ (h' j))).trans (finsetXor_false _))
      simp [h', hzero, boolSign]
    · have h' (u : Cube (dims i)) : ¬ good (Function.update xs i u) :=
        fun hu => h (fun j => (keep j u).symm.trans (hu j))
      simpa only [h', ↓reduceIte, Finset.sum_const_zero] using sign_sum_nonneg _ (hT i xs)
  exact not_lt_of_ge (H.trans (mul_le_mul_of_nonneg_left cmp (pow_nonneg (by decide) _)))

end Bias

private theorem depends_update {I : Finset (Fin s)} {F : (Fin s → Cube n) → Bool}
    (h : DependsOnlyOn I F) {i : Fin s} (hi : i ∉ I) (xs : Fin s → Cube n) (v : Cube n) :
    F (Function.update xs i v) = F xs :=
  h _ _ (fun j hj => Function.update_of_ne (fun e : j = i => hi (e ▸ hj)) v xs)

private theorem rankOne_multilinear {T : (Fin s → Cube n) → Bool} (h : IsPartitionRankOne T) :
    IsMultilinearForm T := by
  obtain ⟨I, _, _, F, G, hf, hg, he⟩ := h
  intro i xs u v
  by_cases hi : i ∈ I
  · have hn : i ∉ Finset.univ \ I := by simp [hi]
    simp only [he, hf.2 i hi, depends_update hg.1 hn]
    cases G xs <;> simp
  · have hm : i ∈ Finset.univ \ I := by simp [hi]
    simp only [he, hg.2 i hm, depends_update hf.1 hi]
    cases F xs <;> simp

private theorem rank_multilinear {T : (Fin s → Cube n) → Bool} (h : HasPartitionRankLe r T) :
    IsMultilinearForm T := by
  obtain ⟨P, hp, he⟩ := h
  rw [funext he]
  exact multilinear_finsetXor _ _ (fun j _ => rankOne_multilinear (hp j))

private def reindex (σ : Equiv.Perm (Fin s)) (T : (Fin s → Cube n) → Bool) (xs : Fin s → Cube n) :=
  T (fun j => xs (σ j))

private theorem reindex_rank {T : (Fin s → Cube n) → Bool} (σ : Equiv.Perm (Fin s))
    (h : HasPartitionRankLe r T) : HasPartitionRankLe r (reindex σ T) := by
  classical
  have onI (I : Finset (Fin s)) (F : (Fin s → Cube n) → Bool) (hf : IsMultilinearOn I F) :
      IsMultilinearOn (I.image σ) (reindex σ F) := by
    refine ⟨fun x y he => hf.1 _ _ (fun i hi => he _ (Finset.mem_image_of_mem _ hi)), ?_⟩
    intro i hi xs u v
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    have eqn (w : Cube n) : (fun l => Function.update xs (σ j) w (σ l)) =
        Function.update (fun l => xs (σ l)) j w := by
      funext l
      by_cases e : l = j
      · subst l; simp
      · simp [e, σ.injective.ne e]
    simp only [reindex, eqn, hf.2 j hj]
  obtain ⟨P, hp, he⟩ := h
  refine ⟨fun j => reindex σ (P j), ?_, fun xs => he _⟩
  intro j
  obtain ⟨I, hn, hi, A, B, ha, hb, eqn⟩ := hp j
  have mem (J : Finset (Fin s)) (i : Fin s) : i ∈ J.image σ ↔ σ.symm i ∈ J := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨j,hj,rfl⟩; simpa using hj
    · exact fun h => ⟨σ.symm i,h,σ.apply_symm_apply _⟩
  have hc : (Finset.univ \ I).image σ = Finset.univ \ I.image σ := by
    ext i; simp [mem]
  refine ⟨I.image σ, hn.image _, ?_, _, _, onI I A ha, hc ▸ onI _ B hb, fun xs => eqn _⟩
  intro hh
  apply hi
  apply Finset.eq_univ_of_forall
  intro i
  have hm := (mem I (σ i)).mp (hh.symm ▸ Finset.mem_univ (σ i))
  simpa using hm

private def rot : Equiv.Perm (Fin 3) where
  toFun := (![1,2,0] : Fin 3 → Fin 3)
  invFun := (![2,0,1] : Fin 3 → Fin 3)
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def cyc (T : (Fin 3 → Cube n) → Bool) (xs : Fin 3 → Cube n) :=
  xor (xor (T xs) (reindex rot T xs)) (reindex rot (reindex rot T) xs)

private theorem cyc_rank {T : (Fin 3 → Cube n) → Bool} (h : HasSliceRankLe a T) :
    HasSliceRankLe (3*a) (cyc T) := by
  rw [show 3*a = a+a+a by omega]
  exact partitionRank_add (partitionRank_add h (reindex_rank rot h)) (reindex_rank rot (reindex_rank rot h))

private theorem cyc_rot (T : (Fin 3 → Cube n) → Bool) (xs : Fin 3 → Cube n) :
    cyc T (fun i => xs (rot i)) = cyc T xs := by
  have he : (fun i => xs (rot (rot (rot i)))) = xs := by funext i; fin_cases i <;> rfl
  simp only [cyc, reindex, he]
  exact (Bool.xor_comm _ _).trans (Bool.xor_assoc _ _ _).symm

private theorem completion_cyclic {T R : (Fin 3 → Cube n) → Bool}
    (hs : IsSymmetricForm T) (hr : ∀ idx : Fin 3 → Fin n, Function.Injective idx →
      R (fun j => stdBasis (idx j)) = T (fun j => stdBasis (idx j))) (idx : Fin 3 → Fin n)
    (hi : Function.Injective idx) : cyc R (fun j => stdBasis (idx j)) = T (fun j => stdBasis (idx j)) := by
  let xs := fun j => stdBasis (idx j)
  have one := hr (idx ∘ rot) (hi.comp rot.injective)
  have two := hr ((idx ∘ rot) ∘ rot) ((hi.comp rot.injective).comp rot.injective)
  change xor (xor (R xs) (R (fun j => xs (rot j)))) (R (fun j => xs (rot (rot j)))) = T xs
  change R (fun j => xs (rot j)) = T (fun j => xs (rot j)) at one
  change R (fun j => xs (rot (rot j))) = T (fun j => xs (rot (rot j))) at two
  rw [show R xs = T xs from hr idx hi, one, two, hs rot (fun j => xs (rot j)), hs rot xs]
  simp

private theorem cyc_symmetric {T R : (Fin 3 → Cube n) → Bool} (hs : IsSymmetricForm T)
    (rk : HasSliceRankLe a R) (hr : ∀ idx : Fin 3 → Fin n, Function.Injective idx →
      R (fun j => stdBasis (idx j)) = T (fun j => stdBasis (idx j))) : IsSymmetricForm (cyc R) := by
  intro σ
  have eqn : reindex σ (cyc R) = cyc R := by
    apply multilinear_expand_basis (rank_multilinear (reindex_rank σ (cyc_rank rk)))
      (rank_multilinear (cyc_rank rk))
    intro idx
    let xs := fun j => stdBasis (idx j)
    change cyc R (fun j => xs (σ j)) = cyc R xs
    by_cases hi : Function.Injective idx
    · exact (completion_cyclic hs hr (idx ∘ σ) (hi.comp σ.injective)).trans
        ((hs σ xs).trans (completion_cyclic hs hr idx hi).symm)
    · simp only [Function.Injective, not_forall] at hi
      obtain ⟨i,j,hij,hne⟩ := hi
      let adj (p q : Fin 3) (l : Fin 3 → Fin 3) :=
        ∀ k, σ k = l k ∨ (σ k = p ∧ l k = q) ∨ (σ k = q ∧ l k = p)
      have rotations : ∀ u v w p q : Fin 3, u ≠ v → u ≠ w → v ≠ w → p ≠ q →
          let τ : Fin 3 → Fin 3 := ![u,v,w]
          let aligned (l : Fin 3 → Fin 3) :=
            ∀ k, τ k = l k ∨ (τ k = p ∧ l k = q) ∨ (τ k = q ∧ l k = p)
          aligned id ∨ aligned rot ∨ aligned (rot ∘ rot) := by decide
      have hσ : (![σ 0,σ 1,σ 2] : Fin 3 → Fin 3) = σ := by
        funext k
        fin_cases k <;> rfl
      have cover : adj i j id ∨ adj i j rot ∨ adj i j (rot ∘ rot) := by
        simpa only [hσ, adj] using rotations (σ 0) (σ 1) (σ 2) i j
          (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) hne
      have key (l : Fin 3 → Fin 3) (hl : adj i j l) :
          (fun k => xs (σ k)) = fun k => xs (l k) := by
        funext k
        rcases hl k with h | ⟨h,h'⟩ | ⟨h,h'⟩
        · rw [h]
        · simp only [h,h',xs,hij]
        · simp only [h,h',xs,hij]
      rcases cover with h | h | h
      · exact congrArg (cyc R) (key id h)
      · exact (congrArg (cyc R) (key rot h)).trans (cyc_rot R xs)
      · exact (congrArg (cyc R) (key (rot ∘ rot) h)).trans
          ((cyc_rot R (fun j => xs (rot j))).trans (cyc_rot R xs))
  exact fun xs => congrFun eqn xs

private theorem tri_first {T : (Fin 3 → Cube n) → Bool} (hT : IsMultilinearForm T)
    (u v y z : Cube n) : T ![vAdd u v,y,z] = xor (T ![u,y,z]) (T ![v,y,z]) := by
  have he (w : Cube n) : Function.update (![u,y,z] : Fin 3 → Cube n) 0 w = ![w,y,z] := by
    funext i; fin_cases i <;> rfl
  simpa only [he] using hT 0 ![u,y,z] u v

private theorem tri_second {T : (Fin 3 → Cube n) → Bool} (hT : IsMultilinearForm T)
    (x u v z : Cube n) : T ![x,vAdd u v,z] = xor (T ![x,u,z]) (T ![x,v,z]) := by
  have he (w : Cube n) : Function.update (![x,u,z] : Fin 3 → Cube n) 1 w = ![x,w,z] := by
    funext i; fin_cases i <;> rfl
  simpa only [he] using hT 1 ![x,u,z] u v

private theorem tri_third {T : (Fin 3 → Cube n) → Bool} (hT : IsMultilinearForm T)
    (x y u v : Cube n) : T ![x,y,vAdd u v] = xor (T ![x,y,u]) (T ![x,y,v]) := by
  have he (w : Cube n) : Function.update (![x,y,u] : Fin 3 → Cube n) 2 w = ![x,y,w] := by
    funext i; fin_cases i <;> rfl
  simpa only [he] using hT 2 ![x,y,u] u v

private theorem tri_swap {T : (Fin 3 → Cube n) → Bool} (hs : IsSymmetricForm T)
    (x y z : Cube n) : T ![y,x,z] = T ![x,y,z] := by
  have he : (fun i => ![x,y,z] (Equiv.swap (0 : Fin 3) 1 i)) = ![y,x,z] := by
    funext i; fin_cases i <;> rfl
  exact (congrArg T he).symm.trans (hs (Equiv.swap 0 1) ![x,y,z])

private theorem tri_rot {T : (Fin 3 → Cube n) → Bool} (hs : IsSymmetricForm T)
    (x y z : Cube n) : T ![y,z,x] = T ![x,y,z] := by
  have he : (fun i => ![x,y,z] (rot i)) = ![y,z,x] := by funext i; fin_cases i <;> rfl
  exact (congrArg T he).symm.trans (hs rot ![x,y,z])

private def diagPair (T : (Fin 3 → Cube n) → Bool) (x : Fin 2 → Cube n) := T ![x 0,x 0,x 1]

private theorem diagPair_ml {T : (Fin 3 → Cube n) → Bool} (hT : IsMultilinearForm T)
    (hs : IsSymmetricForm T) : IsMultilinearForm (diagPair T) := by
  intro i xs u v
  fin_cases i
  · change T ![vAdd u v, vAdd u v, xs 1] = xor (T ![u,u,xs 1]) (T ![v,v,xs 1])
    rw [tri_first hT, tri_second hT u, tri_second hT v, tri_swap hs u v (xs 1)]
    have cancel : ∀ p q r : Bool, xor (xor p q) (xor q r) = xor p r := by decide
    exact cancel ..
  · exact tri_third hT (xs 0) (xs 0) u v

private def had (x y : Cube n) : Cube n := fun i => x i && y i

private theorem had_add (x y z : Cube n) : had (vAdd x y) z = vAdd (had x z) (had y z) := by
  funext i
  cases h : z i <;> simp [had, vAdd, h]

private theorem had_add' (x y z : Cube n) : had x (vAdd y z) = vAdd (had x y) (had x z) := by
  funext i
  cases h : x i <;> simp [had, vAdd, h]

private theorem had_basis (i j : Fin n) : had (stdBasis i) (stdBasis j) =
    if i = j then stdBasis i else vZero := by
  funext k
  by_cases hi : i = j
  · subst j; simp [had, stdBasis]
  · by_cases hk : k = i
    · subst k; simp [had, stdBasis, vZero, hi]
    · simp [had, stdBasis, vZero, hi, hk]

private def pairHad (B : (Fin 2 → Cube n) → Bool) (xs : Fin 3 → Cube n) :=
  B ![had (xs 0) (xs 1),xs 2]

private theorem had_rank {B : (Fin 2 → Cube n) → Bool} (hr : HasPartitionRankLe a B) :
    HasSliceRankLe a (pairHad B) := by
  obtain ⟨U,V,he⟩ := matrix_decomp hr
  let P (j : Fin a) (xs : Fin 3 → Cube n) := dotF2 (U j) (had (xs 0) (xs 1)) && dotF2 (V j) (xs 2)
  refine ⟨P, ?_, fun xs => he ![had (xs 0) (xs 1),xs 2]⟩
  intro j
  refine ⟨{0,1}, by decide, by decide, (fun xs => dotF2 (U j) (had (xs 0) (xs 1))),
    (fun xs => dotF2 (V j) (xs 2)), ?_, ?_, fun _ => rfl⟩
  · refine ⟨fun _ _ h => congrArg (dotF2 (U j)) (congrArg₂ had (h 0 (by decide)) (h 1 (by decide))), ?_⟩
    intro i hi xs u v
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact (congrArg (dotF2 (U j)) (had_add u v (xs 1))).trans (dotF2_add_right ..)
    · obtain rfl := Finset.mem_singleton.mp hi
      exact (congrArg (dotF2 (U j)) (had_add' (xs 0) u v)).trans (dotF2_add_right ..)
  · rw [show (Finset.univ : Finset (Fin 3)) \ {0,1} = {2} by decide]
    exact singleton_linear (dims := fun _ : Fin 3 => n) 2 (dotF2 (V j)) (dotF2_add_right _)

theorem lem_alternating_cubic_polar : LemAlternatingCubicPolarStmt := by
  intro n a T hT hsym halt hr
  obtain ⟨R, _, rk, agree⟩ := hr
  let S := cyc R
  let E := fun xs => xor (T xs) (S xs)
  have sr : HasSliceRankLe (3*a) S := cyc_rank rk
  have symS := cyc_symmetric hsym rk agree
  have mlE : IsMultilinearForm E := multilinear_add_forms hT (rank_multilinear sr)
  have symE : IsSymmetricForm E := fun σ xs => congrArg₂ xor (hsym σ xs) (symS σ xs)
  have distinct (idx : Fin 3 → Fin n) (hi : Function.Injective idx) :
      E (fun j => stdBasis (idx j)) = false := by
    simp only [E, S, completion_cyclic hsym agree idx hi, Bool.xor_self]
  obtain ⟨L, hL⟩ := slice_equations sr
  let B := diagPair E
  have br : HasPartitionRankLe (6*a) B := by
    have H := subspace_restriction_rank_drop_two (diagPair_ml mlE symE) (List.ofFn L)
      (c := 3*a) (by simp) (partitionRank_zero (dims := fun _ : Fin 2 => n) (by decide))
      (fun xs hxs => by
        let z : Fin 3 → Cube n := ![xs 0,xs 0,xs 1]
        have hz : ∀ i, ker (List.ofFn L) (z i) := by
          intro i; fin_cases i <;> first | exact hxs 0 | exact hxs 1
        change xor (T z) (S z) = false
        rw [halt z 0 1 (by decide) rfl, hL z hz]
        rfl)
    simpa only [Nat.zero_add, ← Nat.mul_assoc] using H
  have hH := cyc_rank (had_rank br)
  have eqn : E = cyc (pairHad B) := by
    apply multilinear_expand_basis mlE (rank_multilinear hH)
    intro idx
    let i := idx 0
    let j := idx 1
    let k := idx 2
    let e := @stdBasis n
    have eta : (fun t => e (idx t)) = ![e i,e j,e k] := by funext t; fin_cases t <;> rfl
    rw [eta]
    change E ![e i,e j,e k] = xor (xor (B ![had (e i) (e j),e k]) (B ![had (e j) (e k),e i]))
      (B ![had (e k) (e i),e j])
    have hz (v : Cube n) : B ![vZero,v] = false :=
      multilinear_zero_at (diagPair_ml mlE symE) (i := 0) (x := ![vZero,v]) rfl
    have hb (u v : Cube n) : B ![u,v] = E ![u,u,v] := rfl
    have readHad (p q r : Fin n) : B ![had (e p) (e q),e r] =
        if p = q then E ![e p,e p,e r] else false := by
      by_cases h : p = q
      · subst q
        simp only [e, had_basis, ↓reduceIte, hb]
      · simp only [e, had_basis, h, ↓reduceIte, hz]
    rw [readHad i j k, readHad j k i, readHad k i j]
    by_cases h₁ : i = j
    · by_cases h₂ : j = k
      · simp [h₁, h₂]
      · simp [h₁, h₂, Ne.symm h₂]
    · by_cases h₂ : j = k
      · simpa [← h₂, h₁, Ne.symm h₁] using (tri_rot symE (e i) (e j) (e j)).symm
      · by_cases h₃ : k = i
        · simpa [h₃, h₁, Ne.symm h₁] using tri_rot symE (e i) (e i) (e j)
        · have hi : Function.Injective idx := by
            intro p q he
            fin_cases p <;> fin_cases q <;>
              first
              | rfl
              | exact (h₁ he).elim
              | exact (h₂ he).elim
              | exact (h₃ he).elim
              | exact (h₁ he.symm).elim
              | exact (h₂ he.symm).elim
              | exact (h₃ he.symm).elim
          have hh := distinct idx hi
          rw [eta] at hh
          simpa only [h₁, h₂, h₃, ↓reduceIte, Bool.false_xor] using hh
  have epr : HasSliceRankLe (3*(6*a)) E := eqn.symm ▸ hH
  have hh := partitionRank_add epr sr
  have recov : (fun xs => xor (E xs) (S xs)) = T := by funext xs; simp [E]
  rw [recov] at hh
  exact (show 3*(6*a)+3*a = 21*a by omega) ▸ hh

private def rowAction (M : Fin k → Fin k → Bool) (x : Cube k) : Cube k :=
  fun j => dotF2 x (fun i => M i j)

def IsInvertibleMatrix {q : ℕ} (M : Fin q → Fin q → Bool) : Prop :=
  Function.Bijective (fun x : Cube q => fun j : Fin q =>
    finsetXor Finset.univ (fun i => x i && M i j))

private theorem rowAction_linear (M : Fin k → Fin k → Bool) : IsLinearMap (rowAction M) :=
  fun x y => funext fun j => dotF2_add_left x y (fun i => M i j)

private theorem inj_of_kernel {f : Cube k → Cube k} (hf : IsLinearMap f)
    (hz : ∀ x, f x = vZero → x = vZero) : Function.Injective f := by
  intro x y h
  have H := hz (vAdd x y) (by rw [hf, h, vAdd_self])
  have hh := congrArg (fun z => vAdd z y) H
  simpa only [vAdd_cancel_right, zero_vAdd] using hh

private theorem border_invertible (M : Fin k → Fin k → Bool) (hM : IsInvertibleMatrix M)
    (d : Bool) (u v c : Cube k) (hc : rowAction M c = v) (hd : dotF2 c u ≠ d) :
    IsInvertibleMatrix (Fin.cons (Fin.cons d v) (fun i => Fin.cons (u i) (M i))) := by
  have hinj : Function.Injective (rowAction M) := hM.1
  let N : Fin (k+1) → Cube (k+1) := Fin.cons (Fin.cons d v) (fun i => Fin.cons (u i) (M i))
  change Function.Bijective (rowAction N)
  apply Finite.injective_iff_bijective.mp
  apply inj_of_kernel (rowAction_linear N)
  intro x hx
  have split₀ : rowAction N x 0 = xor (x 0 && d) (dotF2 (tail x) u) := by
    exact finsetXor_univ_succ (fun i => x i && N i 0)
  have splitS (j : Fin k) :
      rowAction N x j.succ = xor (x 0 && v j) (rowAction M (tail x) j) := by
    exact finsetXor_univ_succ (fun i => x i && N i j.succ)
  have h0 := congrFun hx 0
  rw [split₀] at h0
  have ht (j : Fin k) := (splitS j).symm.trans (congrFun hx j.succ)
  change xor (x 0 && d) (dotF2 (tail x) u) = false at h0
  cases hb : x 0 with
  | false =>
    have ht' : rowAction M (tail x) = rowAction M vZero := by
      rw [isLinearMap_zero (rowAction_linear M)]
      funext j
      simpa only [hb, Bool.false_and, Bool.false_xor, vZero] using ht j
    have ht0 := hinj ht'
    funext i
    exact Fin.cases hb (fun j => congrFun ht0 j) i
  | true =>
    have eqbool : ∀ p q : Bool, xor p q = false → q = p := by decide
    have he : rowAction M (tail x) = v := funext fun j =>
      eqbool _ _ (by simpa only [hb, Bool.true_and, vZero] using ht j)
    have ht' : tail x = c := hinj (he.trans hc.symm)
    exact False.elim (hd (eqbool _ _ (by simpa [hb, ht'] using h0)))

private theorem zeroOnSet_basis (S : Finset (Fin n)) (i : Fin n) :
    zeroOnSet S (stdBasis i) = if i ∈ S then vZero else stdBasis i := by
  funext j
  by_cases he : j = i
  · subst j; by_cases hi : i ∈ S <;> simp [zeroOnSet, hi, vZero]
  · by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [zeroOnSet, stdBasis, he, hi, hj, vZero]

private theorem matrixOuter (f g : BoolOp n)
    (hf : ∀ u v, f (vAdd u v) = xor (f u) (f v))
    (hg : ∀ u v, g (vAdd u v) = xor (g u) (g v)) :
    IsPartitionRankOne (fun xs : Fin 2 → Cube n => f (xs 0) && g (xs 1)) := by
  refine ⟨{0}, by decide, by decide, (fun xs => f (xs 0)), (fun xs => g (xs 1)),
    singleton_linear (dims := fun _ : Fin 2 => n) 0 f hf, ?_, fun _ => rfl⟩
  rw [show (Finset.univ : Finset (Fin 2)) \ {0} = {1} by decide]
  exact singleton_linear (dims := fun _ : Fin 2 => n) 1 g hg

private def rect (T : (Fin 2 → Cube n) → Bool) (u v : Fin k → Fin n) :=
  fun i j => T ![stdBasis (u i), stdBasis (v j)]

private def HasMinor (T : (Fin 2 → Cube n) → Bool) (k : ℕ) : Prop :=
  ∃ u v : Fin k → Fin n, Function.Injective u ∧ Function.Injective v ∧
    (∀ i j, u i ≠ v j) ∧ IsInvertibleMatrix (rect T u v)

private theorem extend_minor {T : (Fin 2 → Cube n) → Bool} (hT : IsMultilinearForm T)
    (h : HasMinor T k) (high : ¬ HasEssentialPRLe (5*k) T) : HasMinor T (k+1) := by
  classical
  obtain ⟨u,v,hu,hv,hd,hM⟩ := h
  let M := rect T u v
  let e : Cube k ≃ Cube k := Equiv.ofBijective (rowAction M) hM
  have he (x : Cube k) : rowAction M (e.symm x) = x := e.apply_symm_apply x
  have hi : IsLinearMap e.symm := by
    intro x y
    apply e.injective
    change rowAction M (e.symm (vAdd x y)) = rowAction M (vAdd (e.symm x) (e.symm y))
    rw [he, rowAction_linear, he, he]
  let coeff (x : Cube n) := e.symm (fun j => T ![x,stdBasis (v j)])
  have hcoeff : IsLinearMap coeff := by
    intro x y
    exact (congrArg e.symm (funext (fun j => pair_left hT x y (stdBasis (v j))))).trans (hi _ _)
  let vals (y : Cube n) := fun j => T ![stdBasis (u j),y]
  let R (xs : Fin 2 → Cube n) := dotF2 (coeff (xs 0)) (vals (xs 1))
  have hr : HasPartitionRankLe k R := by
    refine ⟨fun j xs => coeff (xs 0) j && vals (xs 1) j, ?_, fun _ => rfl⟩
    intro j
    exact matrixOuter (fun x => coeff x j) (fun y => vals y j)
      (fun x y => congrFun (hcoeff x y) j) (fun x y => pair_right hT (stdBasis (u j)) x y)
  let S := Finset.univ.image u ∪ Finset.univ.image v
  have hsize : S.card ≤ 2*k := by
    have h₁ : (Finset.univ.image u).card ≤ k := by simpa using (Finset.card_image_le (s := Finset.univ) (f := u))
    have h₂ : (Finset.univ.image v).card ≤ k := by simpa using (Finset.card_image_le (s := Finset.univ) (f := v))
    have h₃ := Finset.card_union_le (Finset.univ.image u) (Finset.univ.image v)
    dsimp [S]
    omega
  have defect : ∃ i j : Fin n, i ∉ S ∧ j ∉ S ∧ i ≠ j ∧
      R ![stdBasis i,stdBasis j] ≠ T ![stdBasis i,stdBasis j] := by
    by_contra hn
    apply high
    apply essentialPR_mono (by decide : 2 ≤ 2) (show k + 2*S.card ≤ 5*k by omega)
    apply epr_deletion_cost (by decide) hT S
    have hR := rank_multilinear hr
    refine ⟨fun xs => R (fun ν => zeroOnSet S (xs ν)),
      multilinear_linear_comp hR (A := fun _ => zeroOnSet S) (fun _ => zeroOnSet_linear S),
      partitionRank_linear_comp (dims := fun _ : Fin 2 => n) (src := fun _ : Fin 2 => n) hr
        (A := fun _ => zeroOnSet S) (fun _ => zeroOnSet_linear S), ?_⟩
    intro idx hidx
    let xs := fun l : Fin 2 => zeroOnSet S (stdBasis (idx l))
    change R xs = T xs
    by_cases h0 : idx 0 ∈ S
    · have hZ : xs 0 = vZero := by simp [xs, zeroOnSet_basis, h0]
      rw [multilinear_zero_at hR hZ, multilinear_zero_at hT hZ]
    by_cases h1 : idx 1 ∈ S
    · have hZ : xs 1 = vZero := by simp [xs, zeroOnSet_basis, h1]
      rw [multilinear_zero_at hR hZ, multilinear_zero_at hT hZ]
    have eqn : xs = ![stdBasis (idx 0),stdBasis (idx 1)] := by
      rw [← pair_eta xs]
      simp only [xs, zeroOnSet_basis, h0, h1, ↓reduceIte]
    rw [eqn]
    exact Classical.byContradiction (fun h => hn ⟨_,_,h0,h1,hidx.ne (by decide : (0 : Fin 2) ≠ 1),h⟩)
  obtain ⟨i,j,hiS,hjS,hij,hit⟩ := defect
  have left (l : Fin k) : u l ∈ S := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have right (l : Fin k) : v l ∈ S := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  refine ⟨Fin.cons i u, Fin.cons j v,
    Fin.cons_injective_of_injective (fun ⟨l,hl⟩ => hiS (hl ▸ left l)) hu,
    Fin.cons_injective_of_injective (fun ⟨l,hl⟩ => hjS (hl ▸ right l)) hv, ?_, ?_⟩
  · intro p q
    refine Fin.cases ?_ (fun p' => ?_) p
    · refine Fin.cases ?_ (fun l => ?_) q
      · exact hij
      · intro h; simp only [Fin.cons_zero, Fin.cons_succ] at h; exact hiS (h.symm ▸ right l)
    · refine Fin.cases ?_ (fun l => ?_) q
      · intro h; simp only [Fin.cons_zero, Fin.cons_succ] at h; exact hjS (h ▸ left p')
      · exact hd p' l
  · let col := vals (stdBasis j)
    let row := fun l => T ![stdBasis i,stdBasis (v l)]
    let d := T ![stdBasis i,stdBasis j]
    have eqn : rect T (Fin.cons i u) (Fin.cons j v) =
        Fin.cons (Fin.cons d row) (fun l => Fin.cons (col l) (M l)) := by
      funext p q
      refine Fin.cases ?_ (fun p' => ?_) p <;> exact Fin.cases rfl (fun _ => rfl) q
    rw [eqn]
    exact border_invertible M hM d col row (coeff (stdBasis i)) (he row) hit

theorem exists_disjoint_invertible_submatrix (q n : ℕ) (T : (Fin 2 → Cube n) → Bool)
    (hT : IsMultilinearForm T) (high : ∀ r < 5*q, ¬ HasEssentialPRLe r T) :
    ∃ emb0 emb1 : Fin q → Fin n, Function.Injective emb0 ∧ Function.Injective emb1 ∧
      (∀ i j, emb0 i ≠ emb1 j) ∧
        IsInvertibleMatrix (fun i j => T ![stdBasis (emb0 i),stdBasis (emb1 j)]) := by
  have aux (k : ℕ) (hk : k ≤ q) : HasMinor T k := by
    induction k with
    | zero =>
      refine ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
      exact ⟨fun x y _ => cube_zero_unique x y, fun y => ⟨vZero, cube_zero_unique _ y⟩⟩
    | succ k ih => exact extend_minor hT (ih (by omega)) (high (5*k) (by omega))
  exact aux q le_rfl

private def embedCoord (f : Fin k → Fin n) (x : Cube k) : Cube n :=
  fun i => finsetXor Finset.univ (fun j => if f j = i then x j else false)

private theorem embedCoord_linear (f : Fin k → Fin n) : IsLinearMap (embedCoord f) := by
  intro x y
  funext i
  change finsetXor _ _ = xor (finsetXor _ _) (finsetXor _ _)
  rw [← finsetXor_xor]
  apply finsetXor_congr rfl
  intro j _
  by_cases h : f j = i <;> simp [h, vAdd]

private theorem embedCoord_basis (f : Fin k → Fin n) (j : Fin k) :
    embedCoord f (stdBasis j) = stdBasis (f j) := by
  funext i
  change finsetXor _ _ = decide (i = f j)
  calc
    _ = finsetXor Finset.univ (fun l => if l = j then decide (i = f j) else false) := by
      apply finsetXor_congr rfl
      intro l _
      by_cases hl : l = j
      · subst l
        by_cases he : f j = i
        · subst i; simp [stdBasis]
        · simp [he, Ne.symm he]
      · simp [stdBasis, hl]
    _ = _ := by rw [finsetXor_ite_eq]; simp

private theorem minor_bias {T : (Fin 2 → Cube n) → Bool} (hT : IsMultilinearForm T)
    (u v : Fin k → Fin n) (hm : IsInvertibleMatrix (rect T u v)) :
    tensorBiasSum (restrictTensor T (sz := fun _ => k) ![u,v]) = (2 : ℤ)^k := by
  classical
  let F (x y : Cube k) := T ![embedCoord u x,embedCoord v y]
  let M := rect T u v
  have hl (x p q : Cube k) : F x (vAdd p q) = xor (F x p) (F x q) := by
    exact (congrArg (fun y => T ![embedCoord u x,y]) (embedCoord_linear v p q)).trans
      (pair_right hT _ _ _)
  have he (x : Cube k) (j : Fin k) : F x (stdBasis j) = rowAction M x j := by
    have lin (p q : Cube k) : F (vAdd p q) (stdBasis j) = xor (F p (stdBasis j)) (F q (stdBasis j)) := by
      exact (congrArg (fun z => T ![z,embedCoord v (stdBasis j)]) (embedCoord_linear u p q)).trans
        (pair_left hT _ _ _)
    calc
      F x (stdBasis j) = dotF2 (fun i => F (stdBasis i) (stdBasis j)) x :=
        (linear_coordinates (fun p => F p (stdBasis j)) lin x).symm
      _ = dotF2 (fun i => M i j) x := by simp only [F, embedCoord_basis, M, rect]
      _ = rowAction M x j := dotF2_comm _ _
  have hinj : Function.Injective (rowAction M) := hm.1
  have zero_iff (x : Cube k) : rowAction M x = vZero ↔ x = vZero :=
    ⟨fun h => hinj (h.trans (isLinearMap_zero (rowAction_linear M)).symm),
      fun h => (congrArg (rowAction M) h).trans (isLinearMap_zero (rowAction_linear M))⟩
  have fiber (x : Cube k) : (∑ y, boolSign (F x y)) = if x = vZero then (2 : ℤ)^k else 0 := by
    rw [linear_sign_sum _ (hl x), funext (he x)]
    simp only [zero_iff]
  let e := piFinTwoEquiv (fun _ : Fin 2 => Cube k)
  have eqn (xs : Fin 2 → Cube k) : restrictTensor T (sz := fun _ => k) ![u,v] xs = F (xs 0) (xs 1) := by
    apply congrArg T
    funext i; fin_cases i <;> rfl
  unfold tensorBiasSum
  rw [Fintype.sum_equiv e _ (fun p => boolSign (F p.1 p.2)) (fun xs => congrArg boolSign (eqn xs)),
    Fintype.sum_prod_type, Finset.sum_congr rfl (fun x _ => fiber x)]
  simp

theorem disjointSubtensorARHyp_two : DisjointSubtensorARHyp 2 := by
  intro A
  refine ⟨5*(A+1), A+1, ?_⟩
  intro n T hT high
  obtain ⟨u,v,hu,hv,hd,hm⟩ := exists_disjoint_invertible_submatrix (A+1) n T hT high
  refine ⟨fun _ => A+1, (![u,v] : Fin 2 → Fin (A+1) → Fin n), fun _ => le_rfl, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hu
    · exact hv
  · intro i j hn p q
    fin_cases i <;> fin_cases j
    · exact (hn rfl).elim
    · exact hd p q
    · exact (hd q p).symm
    · exact (hn rfl).elim
  · unfold HasAnalyticRankGt
    rw [minor_bias hT u v hm, ← pow_add]
    apply pow_lt_pow_right₀ (by decide : (1 : ℤ) < 2)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega

end PCSP45.F2Core
