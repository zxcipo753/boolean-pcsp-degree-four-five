module

public import PCSP45.F2Core.Ranks

@[expose] public section

namespace PCSP45.F2Core

open PCSP45.SpecGate PCSP45.Contracts
open scoped BigOperators

variable {a b c q r : ℕ}

private theorem bits_card (n : ℕ) : Fintype.card (Cube n) = 2^n := by
  change Fintype.card (Fin n → Bool) = 2^n
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]

private structure TriAdd (B : Cube a → Cube b → Cube c → Bool) : Prop where
  first : ∀ u v y z, B (vAdd u v) y z = xor (B u y z) (B v y z)
  second : ∀ x z u v, B x (vAdd u v) z = xor (B x u z) (B x v z)
  third : ∀ x y u v, B x y (vAdd u v) = xor (B x y u) (B x y v)

private def triple {d : Fin 3 → ℕ} (x : Cube (d 0)) (y : Cube (d 1)) (z : Cube (d 2)) :
    (i : Fin 3) → Cube (d i) :=
  Fin.cons x (Fin.cons y (Fin.cons z finZeroElim))

private theorem triple_eta {d : Fin 3 → ℕ} (v : (i : Fin 3) → Cube (d i)) :
    triple (d := d) (v 0) (v 1) (v 2) = v := by
  funext i
  fin_cases i <;> rfl

private theorem triple_add {d : Fin 3 → ℕ} {T : ((i : Fin 3) → Cube (d i)) → Bool}
    (hT : IsMultilinearForm T) : TriAdd (fun x y z => T (triple (d := d) x y z)) := by
  constructor
  · intro u v y z
    let p := triple (d := d) u y z
    have he (t : Cube (d 0)) : Function.update p 0 t = triple (d := d) t y z := by
      funext i
      fin_cases i <;> rfl
    simpa only [he] using hT 0 p u v
  · intro x z u v
    let p := triple (d := d) x u z
    have he (t : Cube (d 1)) : Function.update p 1 t = triple (d := d) x t z := by
      funext i
      fin_cases i <;> rfl
    simpa only [he] using hT 1 p u v
  · intro x y u v
    let p := triple (d := d) x y u
    have he (t : Cube (d 2)) : Function.update p 2 t = triple (d := d) x y t := by
      funext i
      fin_cases i <;> rfl
    simpa only [he] using hT 2 p u v

private theorem triple_sum {d : Fin 3 → ℕ} (f : ((i : Fin 3) → Cube (d i)) → ℤ) :
    (∑ v, f v) = ∑ x, ∑ y, ∑ z, f (triple (d := d) x y z) := by
  let e : ((i : Fin 3) → Cube (d i)) ≃ Cube (d 0) × Cube (d 1) × Cube (d 2) :=
    { toFun := fun v => (v 0, v 1, v 2)
      invFun := fun p => triple p.1 p.2.1 p.2.2
      left_inv := triple_eta
      right_inv := fun _ => rfl }
  rw [Fintype.sum_equiv e f (fun p => f (triple (d := d) p.1 p.2.1 p.2.2))
    (fun v => congrArg f (triple_eta v).symm)]
  simp only [Fintype.sum_prod_type]

private theorem left_equations (F : Cube b → Cube c → Bool)
    (hF : ∀ z u v, F (vAdd u v) z = xor (F u z) (F v z)) :
    ∃ L : List (Cube b), Independent L ∧ ∀ y, ker L y ↔ ∀ z, F y z = false := by
  let row (z : Cube c) : Cube b := fun j => F (stdBasis j) z
  obtain ⟨L, hi, _, he⟩ := kernel_basis ((cubeList c).map row)
  refine ⟨L, hi, fun y => ?_⟩
  rw [he]
  have eqn (z : Cube c) : dotF2 (row z) y = F y z :=
    linear_coordinates (fun v => F v z) (hF z) y
  constructor
  · intro h z
    exact (eqn z).symm.trans (h _ (List.mem_map.mpr ⟨z, mem_cubeList z, rfl⟩))
  · intro h w hw
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hw
    exact (eqn z).trans (h z)

private theorem slice_bias (F : Cube b → Cube c → Bool)
    (hF : ∀ y u v, F y (vAdd u v) = xor (F y u) (F y v))
    (L : List (Cube b)) (hL : ∀ y, ker L y ↔ ∀ z, F y z = false) :
    (∑ y, ∑ z, boolSign (F y z)) = (2 : ℤ)^c * (kerCard L : ℤ) := by
  classical
  have fiber (y : Cube b) :
      (∑ z, boolSign (F y z)) = (2 : ℤ)^c * (if ker L y then 1 else 0) := by
    let w : Cube c := fun i => F y (stdBasis i)
    have ev (z : Cube c) : dotF2 z w = F y z :=
      (dotF2_comm z w).trans (linear_coordinates _ (hF y) z)
    have hz : w = vZero ↔ ker L y := by
      rw [hL]
      constructor
      · intro h z
        rw [← ev, h, dotF2_zero_right]
      · intro h
        exact funext fun i => h (stdBasis i)
    have e := char_orthogonality w
    rw [sumI_eq_univ_sum] at e
    simp only [ev, hz] at e
    rw [e]
    by_cases h : ker L y <;> simp [h]
  simp_rw [fiber]
  rw [← Finset.mul_sum, Finset.sum_boole, kerCard, countOnes_eq_filter_card]
  simp only [decide_eq_true_eq]

/-- Equations killing a bilinear form from either side. -/
private def SliceCuts (F : Cube b → Cube c → Bool) (t : ℕ) : Prop :=
  ∃ (L : List (Cube b)) (R : List (Cube c)), L.length ≤ t ∧ R.length ≤ t ∧
    (∀ y, ker L y → ∀ z, F y z = false) ∧ (∀ z, ker R z → ∀ y, F y z = false)

private theorem cuts_of_left (F : Cube b → Cube c → Bool)
    (hy : ∀ z u v, F (vAdd u v) z = xor (F u z) (F v z))
    (hz : ∀ y u v, F y (vAdd u v) = xor (F y u) (F y v))
    (L : List (Cube b)) (hL : ∀ y, ker L y ↔ ∀ z, F y z = false)
    {t : ℕ} (ht : L.length ≤ t) : SliceCuts F t := by
  obtain ⟨C, W, P, _, hlen, _, _, hP, _, he, _⟩ := ker_projection L
  let row (i : Fin C.length) : Cube c := fun j => F (W i) (stdBasis j)
  refine ⟨L, List.ofFn row, ht, by simpa using hlen.trans ht, fun y => (hL y).mp, ?_⟩
  intro z hR y
  have vanish : (fun i => F (W i) z) = vZero := by
    funext i
    exact (linear_coordinates _ (hz (W i)) z).symm.trans
      (hR _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
  have e := hy z y (P y)
  rw [he, (hL (P y)).mp (hP y) z, Bool.xor_false] at e
  have hsum := linSum_apply (fun w => F w z) (hy z) W (syndrome C y)
  rw [vanish, dotF2_zero_left] at hsum
  exact e.symm.trans hsum

private theorem add_cuts {B : Cube a → Cube b → Cube c → Bool} (h : TriAdd B)
    {u v : Cube a} {s t : ℕ} (hu : SliceCuts (B u) s) (hv : SliceCuts (B v) t) :
    SliceCuts (B (vAdd u v)) (s + t) := by
  obtain ⟨L, R, hL, hR, ly, rz⟩ := hu
  obtain ⟨L', R', hL', hR', ly', rz'⟩ := hv
  refine ⟨L ++ L', R ++ R', by simpa using Nat.add_le_add hL hL',
    by simpa using Nat.add_le_add hR hR', ?_, ?_⟩
  · intro y hker z
    obtain ⟨e, f⟩ := (ker_append ..).mp hker
    rw [h.first, ly y e z, ly' y f z]
    rfl
  · intro z hker y
    obtain ⟨e, f⟩ := (ker_append ..).mp hker
    rw [h.first, rz z e y, rz' z f y]
    rfl

private theorem dense_slices {B : Cube a → Cube b → Cube c → Bool} (h : TriAdd B) (A : ℕ)
    (hb : (2 : ℤ)^(a+b+c) ≤ 2^A * ∑ x, ∑ y, ∑ z, boolSign (B x y z)) :
    ∃ H : List (Cube a), H.length ≤ 2 * (2^(A+1))^4 ∧
      ∀ u, ker H u → SliceCuts (B u) (4 * (A+1)) := by
  classical
  choose L hi hk using fun x => left_equations (B x) (h.second x)
  have hc (x) := independent_kernel_card (hi x)
  have fibers (x) := slice_bias (B x) (h.third x) (L x) (hk x)
  simp_rw [fibers] at hb
  rw [← Finset.mul_sum] at hb
  have mass : 2^(a+b+c) ≤ 2^A * (2^c * ∑ x, kerCard (L x)) := by
    exact_mod_cast hb
  have total : 2^a * 2^b ≤ 2^A * ∑ x, kerCard (L x) := by
    apply Nat.le_of_mul_le_mul_right (c := 2^c)
    · calc
        (2^a * 2^b) * 2^c = 2^(a+b+c) := by rw [Nat.pow_add, Nat.pow_add]
        _ ≤ 2^A * (2^c * ∑ x, kerCard (L x)) := mass
        _ = (2^A * ∑ x, kerCard (L x)) * 2^c := by ac_rfl
    · exact Nat.two_pow_pos _
  let D (x : Cube a) := decide ((L x).length ≤ A+1)
  let t := 2^(A+1)
  let N := 2^b
  have bound (x : Cube a) :
      t * kerCard (L x) ≤ N + t * N * (if D x = true then 1 else 0) := by
    by_cases hx : (L x).length ≤ A+1
    · have hle : kerCard (L x) ≤ N := by
        calc
          kerCard (L x) = 1 * kerCard (L x) := (one_mul _).symm
          _ ≤ 2^(L x).length * kerCard (L x) :=
            Nat.mul_le_mul_right _ (Nat.two_pow_pos _)
          _ = N := hc x
      have hD : D x = true := decide_eq_true hx
      simpa [hD] using (Nat.le_trans (Nat.mul_le_mul_left t hle) (Nat.le_add_left (t*N) N))
    · have hD : D x = false := decide_eq_false hx
      have hp : t ≤ 2^(L x).length := Nat.pow_le_pow_right (by decide) (by omega)
      simpa [hD] using (Nat.mul_le_mul_right (kerCard (L x)) hp).trans (hc x).le
  have summed := Finset.sum_le_sum (s := Finset.univ) (fun x _ => bound x)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole] at summed
  have upper : t * (∑ x, kerCard (L x)) ≤ 2^a * N + t * N * countOnes D := by
    simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.cast_id,
      bits_card, countOnes_eq_filter_card] using summed
  have lower : 2 * (2^a * N) ≤ t * ∑ x, kerCard (L x) := by
    simpa only [t, N, pow_succ', Nat.mul_assoc] using Nat.mul_le_mul_left 2 total
  have density : 2^a ≤ t * countOnes D := by
    have le : 2^a * N ≤ t * N * countOnes D := by omega
    apply Nat.le_of_mul_le_mul_right (c := N)
    · simpa only [Nat.mul_right_comm t N (countOnes D)] using le
    · exact Nat.two_pow_pos _
  obtain ⟨H, sizeH, four⟩ := fourfold_sumset_kernel D t density
  refine ⟨H, sizeH, ?_⟩
  have small (x : Cube a) (hx : D x = true) : SliceCuts (B x) (A+1) :=
    cuts_of_left (B x) (h.second x) (h.third x) (L x) (hk x) (of_decide_eq_true hx)
  intro u hu
  obtain ⟨v, w, x, y, rfl, hv, hw, hx, hy⟩ := four u hu
  have e := add_cuts h (add_cuts h (small v hv) (small w hw))
    (add_cuts h (small x hx) (small y hy))
  rwa [show 4 * (A+1) = ((A+1)+(A+1)) + ((A+1)+(A+1)) by omega]

/-- A slice realizes all bit patterns on the selected columns, using rows in the
given subspace. This formulation also covers the empty minor. -/
private def Reading (B : Cube a → Cube b → Cube c → Bool) (H : List (Cube a))
    (L : List (Cube b)) (R : List (Cube c)) (t : ℕ) : Prop :=
  ∃ u, ker H u ∧ ∃ w : Fin t → Cube c, (∀ i, ker R (w i)) ∧
    ∀ s : Cube t, ∃ y, ker L y ∧ ∀ i, B u y (w i) = s i

private theorem reading_bound {B : Cube a → Cube b → Cube c → Bool} (h : TriAdd B)
    {H : List (Cube a)} {L : List (Cube b)} {R : List (Cube c)}
    (cuts : ∀ u, ker H u → SliceCuts (B u) r) (rd : Reading B H L R q) : q ≤ r := by
  classical
  obtain ⟨u, hu, w, _, hy⟩ := rd
  obtain ⟨M, _, hM, _, kill, _⟩ := cuts u hu
  choose y _ ey using hy
  apply le_trans (cube_injection_dim (fun s => syndrome M (y s)) ?_) hM
  intro s t he
  have hk : ker M (vAdd (y s) (y t)) :=
    (syndrome_zero_iff ..).mp (by rw [syndrome_add, he, vAdd_self])
  funext i
  have e := kill _ hk (w i)
  rw [h.second, ey, ey] at e
  exact (show ∀ p q : Bool, xor p q = false → p = q by decide) _ _ e

/-- Border a minor lying in the two radicals of a slice with a nonzero entry.
Adding that slice toggles the new pivot and preserves all the old readings. -/
private theorem border_reading {B : Cube a → Cube b → Cube c → Bool} (h : TriAdd B)
    {H : List (Cube a)} {L M : List (Cube b)} {R N : List (Cube c)}
    {u : Cube a} {y : Cube b} {z : Cube c}
    (hu : ker H u) (hy : ker L y) (hz : ker R z) (pivot : B u y z = true)
    (leftKill : ∀ p, ker M p → ∀ v, B u p v = false)
    (rightKill : ∀ v, ker N v → ∀ p, B u p v = false)
    (rd : Reading B H (L ++ M) (R ++ N) q) : Reading B H L R (q+1) := by
  classical
  obtain ⟨v, hv, w, hw, old⟩ := rd
  choose p hp ep using old
  have hpL (s) := ((ker_append ..).mp (hp s)).1
  have hpM (s) := ((ker_append ..).mp (hp s)).2
  have hwR (i) := ((ker_append ..).mp (hw i)).1
  have hwN (i) := ((ker_append ..).mp (hw i)).2
  let bits : Cube q := fun i => B v y (w i)
  let y' := vAdd y (p bits)
  have hy' : ker L y' := ker_add hy (hpL bits)
  have ev (i : Fin q) : B v y' (w i) = false := by
    change B v (vAdd y (p bits)) (w i) = false
    rw [h.second, ep]
    exact Bool.xor_self _
  have eu : B u y' z = true := by
    change B u (vAdd y (p bits)) z = true
    rw [h.second, leftKill _ (hpM bits) z, Bool.xor_false, pivot]
  have choice : ∃ v', ker H v' ∧ B v' y' z = true ∧
      ∀ t i, B v' t (w i) = B v t (w i) := by
    cases hvp : B v y' z with
    | true => exact ⟨v, hv, hvp, fun _ _ => rfl⟩
    | false =>
      refine ⟨vAdd v u, ker_add hv hu, ?_, ?_⟩
      · rw [h.first, hvp, eu]
        rfl
      · intro t i
        rw [h.first, rightKill _ (hwN i) t, Bool.xor_false]
  obtain ⟨v', hv', head, keep⟩ := choice
  refine ⟨v', hv', Fin.cons z w, ?_, ?_⟩
  · exact Fin.cases hz hwR
  · intro s
    let p₀ := p (tail s)
    have base (i : Fin q) : B v' p₀ (w i) = s i.succ :=
      (keep _ _).trans (ep _ _)
    by_cases e : B v' p₀ z = s 0
    · exact ⟨p₀, hpL _, Fin.cases e base⟩
    · refine ⟨vAdd p₀ y', ker_add (hpL _) hy', Fin.cases ?_ ?_⟩
      · change B v' (vAdd p₀ y') z = s 0
        rw [h.second, head]
        exact (show ∀ p q : Bool, p ≠ q → xor p true = q by decide) _ _ e
      · intro i
        change B v' (vAdd p₀ y') (w i) = s i.succ
        rw [h.second, base, keep y', ev, Bool.xor_false]

private theorem cut_or_read {B : Cube a → Cube b → Cube c → Bool} (h : TriAdd B)
    (H : List (Cube a)) (cuts : ∀ u, ker H u → SliceCuts (B u) r)
    (t : ℕ) (L : List (Cube b)) (R : List (Cube c)) :
    (∃ (L' : List (Cube b)) (R' : List (Cube c)),
      L'.length ≤ L.length + t*r ∧ R'.length ≤ R.length + t*r ∧
      ∀ u, ker H u → ∀ y, ker L' y → ∀ z, ker R' z → B u y z = false) ∨
      Reading B H L R t := by
  classical
  induction t generalizing L R with
  | zero =>
    exact Or.inr ⟨vZero, ker_zero _, Fin.elim0, finZeroElim, fun _ => ⟨vZero, ker_zero _, finZeroElim⟩⟩
  | succ t ih =>
    by_cases hz : ∀ u, ker H u → ∀ y, ker L y → ∀ z, ker R z → B u y z = false
    · exact Or.inl ⟨L, R, Nat.le_add_right .., Nat.le_add_right .., hz⟩
    push Not at hz
    obtain ⟨u, hu, y, hy, z, hR, hit⟩ := hz
    have hpivot : B u y z = true := by cases e : B u y z <;> simp_all
    obtain ⟨M, N, hM, hN, km, kn⟩ := cuts u hu
    rcases ih (L ++ M) (R ++ N) with ⟨L', R', hL', hR', van⟩ | rd
    · simp only [List.length_append] at hL' hR'
      exact Or.inl ⟨L', R', by rw [Nat.succ_mul]; omega, by rw [Nat.succ_mul]; omega, van⟩
    · exact Or.inr (border_reading h hu hy hR hpivot km kn rd)

private def projected {d : Fin 3 → ℕ} (T : ((j : Fin 3) → Cube (d j)) → Bool)
    (i : Fin 3) (P : Cube (d i) → Cube (d i)) (x : (j : Fin 3) → Cube (d j)) :=
  T (Function.update x i (P (x i)))

private theorem projected_add {d : Fin 3 → ℕ} {T : ((j : Fin 3) → Cube (d j)) → Bool}
    (hT : IsMultilinearForm T) (i : Fin 3) {P : Cube (d i) → Cube (d i)}
    (hp : IsLinearMap P) : IsMultilinearForm (projected T i P) := by
  intro j x u v
  by_cases hj : j = i
  · subst j
    simpa only [projected, Function.update_self, Function.update_idem, hp u v] using
      hT i x (P u) (P v)
  · simpa only [projected, Function.update_of_ne (Ne.symm hj), Function.update_comm hj]
      using hT j (Function.update x i (P (x i))) u v

/-- Remove the equations on one of the three (possibly different) spaces. -/
private theorem peel_mode {d : Fin 3 → ℕ} {T : ((j : Fin 3) → Cube (d j)) → Bool}
    (hT : IsMultilinearForm T) (i : Fin 3) (L : List (Cube (d i)))
    (cont : ∀ P : Cube (d i) → Cube (d i), IsLinearMap P → (∀ x, ker L (P x)) →
      HasSliceRankLe q (projected T i P)) : HasSliceRankLe (L.length + q) T := by
  obtain ⟨C, W, P, _, hlen, _, hp, hker, _, e, _⟩ := ker_projection L
  let V := projected T i P
  let bit (t : Fin C.length) (x : (j : Fin 3) → Cube (d j)) := syndrome C (x i) t
  let fixed (t : Fin C.length) (x : (j : Fin 3) → Cube (d j)) := T (Function.update x i (W t))
  have diff : HasSliceRankLe C.length (fun x => xor (T x) (V x)) := by
    refine ⟨fun t x => bit t x && fixed t x, ?_, ?_⟩
    · intro t
      refine ⟨{i}, Finset.singleton_nonempty i, ?_, bit t, fixed t, ?_, ?_, fun _ => rfl⟩
      · intro he
        have hc := congrArg Finset.card he
        simp at hc
      · constructor
        · intro x y eqn
          exact congrArg (fun p => syndrome C p t) (eqn i (Finset.mem_singleton_self i))
        · intro j hj x u v
          obtain rfl := Finset.mem_singleton.mp hj
          simpa only [bit, Function.update_self, vAdd] using congrFun (syndrome_add C u v) t
      · constructor
        · intro x y eqn
          apply congrArg T
          funext j
          by_cases he : j = i
          · subst j
            simp
          · simpa [he] using eqn j (by simp [he])
        · intro j hj x u v
          have hn : j ≠ i := by simpa using hj
          simpa only [fixed, Function.update_comm hn] using hT j (Function.update x i (W t)) u v
    · intro x
      let f (w : Cube (d i)) := T (Function.update x i w)
      have expn := hT i x (x i) (P (x i))
      rw [Function.update_eq_self, e] at expn
      exact expn.symm.trans ((linSum_apply f (hT i x) W _).trans (dotF2_comm ..))
  have both := partitionRank_add diff (cont P hp hker)
  have eqn : (fun x => xor (xor (T x) (V x)) (V x)) = T := by
    funext x
    cases T x <;> cases V x <;> rfl
  rw [eqn] at both
  exact partitionRank_mono (by decide) (Nat.add_le_add_right hlen q) both

private theorem rank_from_box {d : Fin 3 → ℕ} {T : ((j : Fin 3) → Cube (d j)) → Bool}
    (hT : IsMultilinearForm T) (H : List (Cube (d 0))) (L : List (Cube (d 1)))
    (R : List (Cube (d 2)))
    (van : ∀ x, ker H x → ∀ y, ker L y → ∀ z, ker R z → T (triple x y z) = false) :
    HasSliceRankLe (H.length + (L.length + R.length)) T := by
  apply peel_mode hT 0 H
  intro P hP kP
  apply peel_mode (projected_add hT 0 hP) 1 L
  intro Q hQ kQ
  rw [← Nat.add_zero R.length]
  apply peel_mode (projected_add (projected_add hT 0 hP) 1 hQ) 2 R
  intro S _ kS
  have eqn : projected (projected (projected T 0 P) 1 Q) 2 S = fun _ => false := by
    funext x
    let xs := Function.update x (2 : Fin 3) (S (x 2))
    let ys := Function.update xs (1 : Fin 3) (Q (xs 1))
    let zs := Function.update ys (0 : Fin 3) (P (ys 0))
    change T zs = false
    rw [← triple_eta zs]
    exact van _ (kP _) _ (kQ _) _ (kS _)
  rw [eqn]
  exact partitionRank_zero (by decide)

theorem qualitative_milicevic_order3 : QualitativeMilicevic3Stmt := by
  intro A
  let r := 4*(A+1)
  refine ⟨2*(2^(A+1))^4 + ((r+1)*r + (r+1)*r), ?_⟩
  intro d T hT har
  let B (x : Cube (d 0)) (y : Cube (d 1)) (z : Cube (d 2)) := T (triple x y z)
  have h : TriAdd B := triple_add hT
  have hd : (∑ i : Fin 3, d i) = d 0 + d 1 + d 2 := by
    have all3 : (Finset.univ : Finset (Fin 3)) = {0,1,2} := by decide
    rw [all3, Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1,2} : Finset _)),
      Finset.sum_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset _)), Finset.sum_singleton]
    omega
  change ¬ ((2 : ℤ)^A * tensorBiasSum T < 2^(∑ i, d i)) at har
  have mass := le_of_not_gt har
  rw [hd, tensorBiasSum, triple_sum] at mass
  obtain ⟨H, hH, cuts⟩ := dense_slices h A mass
  rcases cut_or_read h H cuts (r+1) [] [] with ⟨L, R, hL, hR, van⟩ | rd
  · apply partitionRank_mono (by decide) _ (rank_from_box hT H L R van)
    simp only [List.length_nil, Nat.zero_add] at hL hR
    exact Nat.add_le_add hH (Nat.add_le_add hL hR)
  · have imp := reading_bound h cuts rd
    change r+1 ≤ r at imp
    omega

private theorem array_card (s n : ℕ) :
    (Fintype.card (Fin s → Cube n) : ℤ) = (2 : ℤ)^(s*n) := by
  have e : Fintype.card (Fin s → Cube n) = 2^(s*n) := by
    rw [Fintype.card_fun, Fintype.card_fin, bits_card, ← pow_mul, Nat.mul_comm]
  exact_mod_cast e

private theorem three_dims (n : ℕ) : (∑ _ : Fin 3, n) = 3*n := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private def shiftBits {n : ℕ} (w : Cube n) : Equiv.Perm (Cube n) where
  toFun x := vAdd x w
  invFun x := vAdd x w
  left_inv x := vAdd_cancel_right x w
  right_inv x := vAdd_cancel_right x w

private def shiftArray {ι : Type*} {n : ℕ} (w : ι → Cube n) : Equiv.Perm (ι → Cube n) where
  toFun x i := vAdd (x i) (w i)
  invFun x i := vAdd (x i) (w i)
  left_inv x := funext fun i => vAdd_cancel_right (x i) (w i)
  right_inv x := funext fun i => vAdd_cancel_right (x i) (w i)

/-- A translation of the output that lifts to a permutation of the input
preserves the sum. Averaging this identity gives the uniform-fiber formula. -/
private theorem translated_average {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y) (shift : Y → Equiv.Perm Y)
    (lift : ∀ b, ∃ p : Equiv.Perm X, ∀ x, f (p x) = shift (f x) b) (g : Y → ℤ) :
    (Fintype.card Y : ℤ) * (∑ x, g (f x)) = (Fintype.card X : ℤ) * ∑ y, g y := by
  have row (b : Y) : (∑ x, g (f x)) = ∑ x, g (shift (f x) b) := by
    obtain ⟨p, hp⟩ := lift b
    calc
      _ = ∑ x, g (f (p x)) := (Fintype.sum_equiv p _ (fun x => g (f x)) (fun _ => rfl)).symm
      _ = _ := Finset.sum_congr rfl (fun x _ => congrArg g (hp x))
  have col (x : X) : (∑ b, g (shift (f x) b)) = ∑ b, g b :=
    Fintype.sum_equiv (shift (f x)) _ g (fun _ => rfl)
  calc
    _ = ∑ _b : Y, ∑ x, g (f x) := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ∑ b : Y, ∑ x, g (shift (f x) b) := Finset.sum_congr rfl (fun b _ => row b)
    _ = ∑ x, ∑ b, g (shift (f x) b) := Finset.sum_comm
    _ = _ := by simp only [col, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private def readings {m : ℕ} (u : Fin 3 → Cube m) (x : Cube m) : Cube 3 :=
  fun i => dotF2 (u i) x

private def relationVector {m : ℕ} (e : Cube 3) (u : Fin 3 → Cube m) : Cube m :=
  fun j => dotF2 e (fun i => u i j)

private theorem missing_reading {m : ℕ} (u : Fin 3 → Cube m)
    (bad : ¬ Function.Surjective (readings u)) :
    ∃ e : Cube 3, e ≠ vZero ∧ relationVector e u = vZero := by
  classical
  let K := Set.range (readings u)
  have add (x y : Cube m) : readings u (vAdd x y) = vAdd (readings u x) (readings u y) :=
    funext fun i => dotF2_add_right _ _ _
  have h0 : K vZero := ⟨vZero, funext fun i => dotF2_zero_right (u i)⟩
  have plus (x y : Cube 3) (hx : K x) (hy : K y) : K (vAdd x y) := by
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    exact ⟨vAdd p q, add p q⟩
  obtain ⟨w, hw⟩ : ∃ w, ¬ K w := Classical.not_forall.mp bad
  obtain ⟨e, hit, ann⟩ := separating_form K h0 plus hw
  refine ⟨e, ?_, ?_⟩
  · intro eqn
    rw [eqn, dotF2_zero_left] at hit
    contradiction
  · funext j
    have col : readings u (stdBasis j) = fun i => u i j :=
      funext fun i => dotF2_stdBasis_right _ j
    exact (congrArg (dotF2 e) col).symm.trans (ann _ ⟨stdBasis j, rfl⟩)

open Classical in
private theorem relation_count {m : ℕ} (e : Cube 3) (he : e ≠ vZero) :
    (Finset.univ.filter (fun u : Fin 3 → Cube m => relationVector e u = vZero)).card =
      2^(2*m) := by
  classical
  have live : ∃ i, e i = true := by
    by_contra! none
    apply he
    funext i
    cases h : e i <;> simp_all [vZero]
  obtain ⟨i, hi⟩ := live
  have onto (w : Cube m) : ∃ u, relationVector e u = w := by
    let u (t : Fin 3) (j : Fin m) := (if w j then stdBasis i else vZero) t
    refine ⟨u, funext fun j => ?_⟩
    change dotF2 e (if w j then stdBasis i else vZero) = w j
    cases w j with
    | false => exact dotF2_zero_right e
    | true => exact (dotF2_stdBasis_right e i).trans hi
  have lift (w : Cube m) : ∃ p : Equiv.Perm (Fin 3 → Cube m),
      ∀ x, relationVector e (p x) = shiftBits (relationVector e x) w := by
    obtain ⟨v, hv⟩ := onto w
    refine ⟨shiftArray v, fun x => ?_⟩
    funext j
    change dotF2 e (vAdd (fun i => x i j) (fun i => v i j)) =
      xor (w j) (relationVector e x j)
    rw [dotF2_add_right, ← congrFun hv j]
    exact Bool.xor_comm ..
  let g (w : Cube m) : ℤ := if w = vZero then 1 else 0
  have eqn := translated_average (relationVector (m := m) e) shiftBits lift g
  have single : (∑ w, g w) = 1 := by simp [g]
  have cards : (Fintype.card (Cube m) : ℤ) = (2 : ℤ)^m := by exact_mod_cast bits_card m
  rw [single, mul_one, array_card, cards] at eqn
  simp only [g, Finset.sum_boole] at eqn
  have power : (2 : ℤ)^(3*m) = 2^m * 2^(2*m) := by
    rw [← pow_add]
    exact congrArg (fun n : ℕ => (2 : ℤ)^n) (by omega)
  rw [power] at eqn
  have cancel := mul_left_cancel₀ (pow_ne_zero m (by decide : (2 : ℤ) ≠ 0)) eqn
  exact_mod_cast cancel

open Classical in
private theorem bad_readings_count (m : ℕ) :
    (Finset.univ.filter (fun u : Fin 3 → Cube m => ¬ Function.Surjective (readings u))).card ≤
      7 * 2^(2*m) := by
  classical
  let S := (Finset.univ : Finset (Cube 3)).erase vZero
  let V (e : Cube 3) := Finset.univ.filter (fun u : Fin 3 → Cube m => relationVector e u = vZero)
  have cover : (Finset.univ.filter (fun u : Fin 3 → Cube m =>
      ¬ Function.Surjective (readings u))) ⊆ S.biUnion V := by
    intro u hu
    obtain ⟨e, he, hz⟩ := missing_reading u (Finset.mem_filter.mp hu).2
    exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_erase.mpr ⟨he, Finset.mem_univ _⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩
  have sizeS : S.card = 7 := by
    change ((Finset.univ : Finset (Cube 3)).erase vZero).card = 7
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, bits_card]
    rfl
  have bound := Finset.card_biUnion_le_card_mul S V (2^(2*m))
    (fun e he => (relation_count e (Finset.mem_erase.mp he).1).le)
  rw [sizeS] at bound
  exact (Finset.card_le_card cover).trans bound

private def sampleMap {m k : ℕ} (M : Fin k → Cube m) (x : Cube m) : Cube k :=
  fun j => dotF2 x (M j)

private theorem sample_linear {m k : ℕ} (M : Fin k → Cube m) : IsLinearMap (sampleMap M) :=
  fun x y => funext fun j => dotF2_add_left x y (M j)

private theorem uniform_readings {m k : ℕ} (u : Fin 3 → Cube m)
    (good : Function.Surjective (readings u)) (g : (Fin 3 → Cube k) → ℤ) :
    (Fintype.card (Fin 3 → Cube k) : ℤ) *
        (∑ M : Fin k → Cube m, g (fun i => sampleMap M (u i))) =
      (Fintype.card (Fin k → Cube m) : ℤ) * ∑ y, g y := by
  apply translated_average (fun M i => sampleMap M (u i)) shiftArray _ g
  intro w
  choose v hv using fun j : Fin k => good (fun i => w i j)
  refine ⟨shiftArray v, fun M => ?_⟩
  funext i j
  change dotF2 (u i) (vAdd (M j) (v j)) = xor (w i j) (dotF2 (u i) (M j))
  have eqn : dotF2 (u i) (v j) = w i j := congrFun (hv j) i
  rw [dotF2_add_right, eqn, Bool.xor_comm]

theorem exists_bounded_subspace_ar : RandomSubspaceWitness3Stmt := by
  classical
  intro A k n φ T _ _ har
  let m := A+4
  let U := Fin 3 → Cube m
  let X := Fin k → Cube m
  let V := Fin 3 → Cube k
  let T' : V → Bool := pullbackForm φ T
  let g (x : V) := boolSign (T' x)
  let D : ℤ := Fintype.card X
  let N := (2 : ℤ)^(3*m)
  let scale := (2 : ℤ)^(A+1)
  let F (M : X) := tensorBiasSum (pullbackForm (sampleMap M) T')
  let S (u : U) := ∑ M : X, g (fun i => sampleMap M (u i))
  let bad (u : U) : ℤ := if ¬ Function.Surjective (readings u) then 1 else 0
  have dpos : 0 < D := by
    change 0 < (Fintype.card (Fin k → Cube m) : ℤ)
    rw [array_card]
    exact pow_pos (by decide) _
  have spos : 0 < scale := pow_pos (by decide) _
  have input : scale * (∑ y, g y) < (Fintype.card V : ℤ) := by
    change (2 : ℤ)^(A+1) * tensorBiasSum (pullbackForm φ T) < (Fintype.card (Fin 3 → Cube k) : ℤ)
    rw [array_card]
    simpa only [HasAnalyticRankGt, three_dims] using har
  have pt (u : U) : scale * S u ≤ D + (scale*D) * bad u := by
    by_cases good : Function.Surjective (readings u)
    · have eqn : (Fintype.card V : ℤ) * S u = D * ∑ y, g y := uniform_readings u good g
      have vpos : 0 < (Fintype.card V : ℤ) := by
        change 0 < (Fintype.card (Fin 3 → Cube k) : ℤ)
        rw [array_card]
        exact pow_pos (by decide) _
      have lt : scale * S u < D := by
        apply lt_of_mul_lt_mul_left (a := (Fintype.card V : ℤ)) _ vpos.le
        calc
          (Fintype.card V : ℤ) * (scale * S u) = scale * ((Fintype.card V : ℤ) * S u) := by
            rw [mul_left_comm]
          _ = D * (scale * ∑ y, g y) := by rw [eqn, mul_left_comm]
          _ < D * (Fintype.card V : ℤ) := mul_lt_mul_of_pos_left input dpos
          _ = (Fintype.card V : ℤ) * D := mul_comm _ _
      simpa [bad, good] using lt.le
    · have one (M : X) : g (fun i => sampleMap M (u i)) ≤ 1 := by
        change boolSign (T' _) ≤ 1
        cases T' (fun i => sampleMap M (u i)) <;> decide
      have le : S u ≤ D := by
        calc
          S u ≤ ∑ _M : X, (1 : ℤ) := Finset.sum_le_sum (fun M _ => one M)
          _ = D := by simp [D]
      have scaled := mul_le_mul_of_nonneg_left le spos.le
      have total : scale*S u ≤ D + scale*D := by omega
      simpa [bad, good] using total
  have nuc : (Fintype.card U : ℤ) = N := array_card 3 m
  have upper : scale * (∑ u : U, S u) ≤ N*D + (scale*D) * ∑ u : U, bad u := by
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun u _ => pt u)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, nuc, ← Finset.mul_sum] at hh
    exact hh
  have few : (∑ u : U, bad u) ≤ (7 : ℤ) * 2^(2*m) := by
    simp only [bad, Finset.sum_boole]
    exact_mod_cast bad_readings_count m
  have err : scale * ((7 : ℤ) * 2^(2*m)) < N := by
    have coef : scale*7 < (2 : ℤ)^m := by
      change (2 : ℤ)^(A+1)*7 < 2^(A+4)
      rw [pow_succ, pow_add (2 : ℤ) A 4]
      calc
        (2 : ℤ)^A * 2 * 7 = 2^A * 14 := by rw [mul_assoc]; rfl
        _ < 2^A * 2^4 := mul_lt_mul_of_pos_left (by decide) (pow_pos (by decide) _)
    calc
      _ = (scale*7) * (2 : ℤ)^(2*m) := (mul_assoc ..).symm
      _ < 2^m * (2 : ℤ)^(2*m) := mul_lt_mul_of_pos_right coef (pow_pos (by decide) _)
      _ = N := by
        change 2^m * (2 : ℤ)^(2*m) = 2^(3*m)
        rw [← pow_add]
        exact congrArg (fun n : ℕ => (2 : ℤ)^n) (by omega)
  have small := (mul_le_mul_of_nonneg_left few spos.le).trans_lt err
  have finalBound : scale * (∑ u : U, S u) < 2*(N*D) := by
    calc
      _ ≤ N*D + (scale*D) * ∑ u : U, bad u := upper
      _ = N*D + (scale * ∑ u : U, bad u)*D := by rw [mul_right_comm scale D]
      _ < N*D + N*D := add_lt_add_right (mul_lt_mul_of_pos_right small dpos) _
      _ = 2*(N*D) := (two_mul (N*D)).symm
  have swap : (∑ M : X, F M) = ∑ u : U, S u := by
    change (∑ M : X, ∑ u : U, g (fun i => sampleMap M (u i))) =
      ∑ u : U, ∑ M : X, g (fun i => sampleMap M (u i))
    exact Finset.sum_comm
  have witness : ∃ M : X, (2 : ℤ)^A * F M < N := by
    by_contra! no
    have lower := Finset.sum_le_sum (s := Finset.univ) (fun M _ => no M)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, swap] at lower
    change D*N ≤ (2 : ℤ)^A * ∑ u : U, S u at lower
    change (2 : ℤ)^(A+1) * (∑ u : U, S u) < 2*(N*D) at finalBound
    rw [pow_succ] at finalBound
    have hge : 2 * (N * D) ≤ (2 : ℤ)^A * 2 * (∑ u : U, S u) := by
      calc
        2 * (N * D) = 2 * (D * N) := by rw [mul_comm N D]
        _ ≤ 2 * ((2 : ℤ)^A * ∑ u : U, S u) := mul_le_mul_of_nonneg_left lower (by decide)
        _ = (2 : ℤ)^A * 2 * (∑ u : U, S u) := by rw [← mul_assoc, mul_comm 2 ((2 : ℤ)^A)]
    exact not_lt_of_ge hge finalBound
  obtain ⟨M, hm⟩ := witness
  refine ⟨sampleMap M, sample_linear M, ?_⟩
  change (2 : ℤ)^A * F M < 2^(∑ _ : Fin 3, m)
  rwa [three_dims]

end PCSP45.F2Core
