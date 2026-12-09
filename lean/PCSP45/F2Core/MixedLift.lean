module

public import PCSP45.F2Core.Ranks
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace PCSP45.F2Core

open PCSP45.SpecGate PCSP45.Contracts
open scoped BigOperators ComplexConjugate

private theorem embedCyclic {a N : ℕ} [NeZero a] [NeZero N] (ha : a ∣ N) :
    ∃ f : ZMod a →+ ZMod N, Function.Injective f := by
  obtain ⟨d, rfl⟩ := ha
  have hd : 0 < d := by
    by_contra! h
    have hn := NeZero.ne (a * d)
    simp [show d = 0 by omega] at hn
  let f : ZMod a →+ ZMod (a * d) :=
    { toFun := fun x => ((x.val * d : ℕ) : ZMod (a * d))
      map_zero' := by simp
      map_add' := by
        intro x y
        rw [ZMod.val_add, ← Nat.mul_mod_mul_right d, ZMod.natCast_mod, Nat.add_mul,
          Nat.cast_add] }
  refine ⟨f, ?_⟩
  have bound (x : ZMod a) : x.val * d < a * d := Nat.mul_lt_mul_of_pos_right (ZMod.val_lt x) hd
  intro x y h
  have he := congrArg ZMod.val h
  change (((x.val * d : ℕ) : ZMod (a * d))).val =
    (((y.val * d : ℕ) : ZMod (a * d))).val at he
  rw [ZMod.val_natCast_of_lt (bound x), ZMod.val_natCast_of_lt (bound y)] at he
  exact ZMod.val_injective a (Nat.mul_right_cancel hd he)

/-- Realize the group in a power of a single cyclic group, including the trivial case. -/
theorem finite_abelian_two_group_embed (G : Type) [AddCommGroup G] [Fintype G]
    (e : ℕ) (hcard : Fintype.card G = 2 ^ e) :
    ∃ (k : ℕ) (ι : G →+ (Fin k → ZMod (2 ^ e))), k ≤ e ∧ Function.Injective ι := by
  classical
  obtain ⟨I, instI, a, ha, ⟨E⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  let : Fintype I := instI
  let (i : I) : NeZero (a i) := ⟨by have := ha i; omega⟩
  let A := E.trans (DirectSum.addEquivProd (fun i => ZMod (a i)))
  have hprod : ∏ i, a i = 2 ^ e := by
    simpa only [Fintype.card_pi, ZMod.card] using (Fintype.card_congr A.toEquiv).symm.trans hcard
  have hd (i : I) : a i ∣ 2 ^ e := hprod ▸ Finset.dvd_prod_of_mem a (Finset.mem_univ i)
  choose f hf using fun i => embedCyclic (hd i)
  let σ := Fintype.equivFin I
  let F : G →+ (Fin (Fintype.card I) → ZMod (2 ^ e)) :=
    { toFun := fun g j => f (σ.symm j) (A g (σ.symm j))
      map_zero' := by ext j; simp
      map_add' := by intro g h; ext j; simp }
  refine ⟨Fintype.card I, F, ?_, ?_⟩
  · apply (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).1
    rw [← hprod]
    simpa using (Finset.prod_le_prod (s := Finset.univ) (f := fun _ : I => 2)
      (g := a) (fun i _ => ha i))
  · intro g h he
    apply A.injective
    funext i
    apply hf i
    obtain ⟨j, rfl⟩ := σ.symm.surjective i
    exact congrFun he j

private def lowerBits (m j : ℕ) : Bool :=
  (List.finRange j).all (fun i => m.testBit i.val)

private theorem lowerBits_succ (m j : ℕ) :
    lowerBits m (j + 1) = (m.testBit 0 && lowerBits (m / 2) j) := by
  simp only [lowerBits, List.finRange_succ, List.all_cons, List.all_map,
    Function.comp_def, Fin.val_zero, Fin.val_succ, Nat.testBit_add_one]

private theorem bitAddCarry (m : ℕ) (b : Bool) (j : ℕ) :
    (m + b.toNat).testBit j = xor (m.testBit j) (b && lowerBits m j) := by
  induction j generalizing m b with
  | zero =>
    have h : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases h with h | h <;> cases b <;> simp [Nat.testBit_zero, lowerBits, Nat.add_mod, h]
  | succ j ih =>
    have half : (m + b.toNat) / 2 = m / 2 + (b && m.testBit 0).toNat := by
      cases b
      · simp
      · by_cases h : m % 2 = 1 <;> simp [Nat.testBit_zero, h] <;> omega
    rw [Nat.testBit_succ, half, ih, lowerBits_succ, Nat.testBit_succ, Bool.and_assoc]

theorem nat_bit_add_bit (m : ℕ) (b : Bool) (j : ℕ) :
    decide (((m + b.toNat) / 2 ^ j) % 2 = 1) =
      xor (decide ((m / 2 ^ j) % 2 = 1))
        (b && (List.finRange j).all (fun t => decide ((m / 2 ^ t.val) % 2 = 1))) := by
  simpa only [lowerBits, Nat.testBit_eq_decide_div_mod_eq] using bitAddCarry m b j

private theorem bitCost (l j : ℕ) : l + ∑ i : Fin j, l * 2 ^ i.val = l * 2 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← Nat.add_assoc, ih, pow_succ, ← Nat.mul_assoc]
    omega

private theorem degreeSumBits {α : Type*} {n : ℕ} (l : ℕ) (S : Finset α) (P : α → BoolOp n)
    (hp : ∀ a ∈ S, HasDegLe l (P a)) (j : ℕ) :
    HasDegLe (l * 2 ^ j) (fun x : Cube n => (∑ a ∈ S, (P a x).toNat).testBit j) := by
  classical
  induction S using Finset.induction_on generalizing j with
  | empty => simpa using (degree_const (m := n) (d := l * 2 ^ j) false)
  | insert a S ha ih =>
    let m (x : Cube n) := ∑ i ∈ S, (P i x).toNat
    have hb (t : ℕ) : HasDegLe (l * 2 ^ t) (fun x => (m x).testBit t) := by
      apply ih
      exact fun i hi => hp i (Finset.mem_insert_of_mem hi)
    have lo := degree_finsetProd (m := n) Finset.univ
      (fun (i : Fin j) x => (m x).testBit i.val) (fun i => l * 2 ^ i.val) (fun i _ => hb i)
    have hc (x : Cube n) : lowerBits (m x) j =
        finsetProd Finset.univ (fun i : Fin j => (m x).testBit i.val) := by
      apply Bool.eq_iff_iff.mpr
      simp [lowerBits, finsetProd, List.mem_finRange]
    have carry := degree_mul (hp a (Finset.mem_insert_self ..)) lo
    rw [bitCost] at carry
    have he (x : Cube n) : (∑ i ∈ insert a S, (P i x).toNat).testBit j =
        xor ((m x).testBit j)
          (P a x && finsetProd Finset.univ (fun i : Fin j => (m x).testBit i.val)) := by
      rw [Finset.sum_insert ha, Nat.add_comm, bitAddCarry]
      rw [← hc]
    simp only [he]
    exact degree_add (hb j) carry

theorem bit_degree_sum_boolOp {α : Type*} {n : ℕ} (l j : ℕ)
    (S : Finset α) (P : α → BoolOp n) (hp : ∀ a ∈ S, HasDegLe l (P a)) :
    HasDegLe (l * 2 ^ j)
      (fun x : Cube n => decide (((∑ a ∈ S, (P a x).toNat) / 2 ^ j) % 2 = 1)) := by
  simpa only [Nat.testBit_eq_decide_div_mod_eq] using degreeSumBits l S P hp j

/-- Repeated occurrences of a summand do not increase the degree of an individual bit. -/
theorem degree_weighted_sum_bit {α : Type*} [Fintype α] {n l : ℕ}
    (j : ℕ) (c : α → ℕ) (P : α → BoolOp n) (hp : ∀ a, HasDegLe l (P a)) :
    HasDegLe (l * 2 ^ j) (fun x => (∑ a, c a * (P a x).toNat).testBit j) := by
  classical
  have h := degreeSumBits l (Finset.univ : Finset ((a : α) × Fin (c a)))
    (fun a => P a.1) (fun a _ => hp a.1) j
  simpa only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] using h

private theorem degree_match_bit {n d : ℕ} {f : BoolOp n} (hf : HasDegLe d f) (b : Bool) :
    HasDegLe d (fun x => decide (f x = b)) := by
  cases b
  · have he (x : Cube n) : decide (f x = false) = xor (f x) true := by cases f x <;> rfl
    simp only [he]
    exact degree_add hf (degree_const true)
  · simpa using hf

/-- Fixing a residue is a conjunction of its low-bit tests. -/
theorem degree_cyclic_agreement {α : Type*} [Fintype α] {n l : ℕ} (e : ℕ)
    (c : α → ℕ) (P : α → BoolOp n) (hp : ∀ a, HasDegLe l (P a)) (v : ZMod (2 ^ e)) :
    HasDegLe (∑ j : Fin e, l * 2 ^ j.val)
      (fun x => decide (((∑ a, c a * (P a x).toNat : ℕ) : ZMod (2 ^ e)) = v)) := by
  classical
  let m (x : Cube n) := ∑ a, c a * (P a x).toNat
  have bits (x : Cube n) : ((m x : ℕ) : ZMod (2 ^ e)) = v ↔
      ∀ j : Fin e, (m x).testBit j.val = v.val.testBit j.val := by
    have hv : v.val % 2 ^ e = v.val := Nat.mod_eq_of_lt (ZMod.val_lt v)
    constructor
    · intro h j
      have ht := congrArg (fun z : ZMod (2 ^ e) => z.val.testBit j.val) h
      simpa [ZMod.val_natCast, Nat.testBit_mod_two_pow, j.isLt] using ht
    · intro h
      apply ZMod.val_injective _
      rw [ZMod.val_natCast, ← hv]
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_mod_two_pow]
      by_cases hi : i < e
      · rw [h ⟨i,hi⟩]
      · simp [hi]
  let f (j : Fin e) (x : Cube n) := decide ((m x).testBit j.val = v.val.testBit j.val)
  have prod := degree_finsetProd Finset.univ f (fun j => l * 2 ^ j.val)
    (fun j _ => degree_match_bit (degree_weighted_sum_bit j.val c P hp) _)
  have he (x : Cube n) : decide (((m x : ℕ) : ZMod (2 ^ e)) = v) =
      finsetProd Finset.univ (fun j => f j x) := by
    apply Bool.eq_iff_iff.mpr
    simp [finsetProd, f, bits]
  change HasDegLe _ (fun x => decide (((m x : ℕ) : ZMod (2 ^ e)) = v))
  simpa only [he] using prod

noncomputable def zeta (N : ℕ) [NeZero N] (x : ZMod N) : ℂ := ZMod.stdAddChar x

theorem zeta_exp (N : ℕ) [NeZero N] (x : ZMod N) :
    zeta N x = Complex.exp (2 * Real.pi * Complex.I * x.val / N) :=
  ZMod.toCircle_apply x

theorem zeta_add (N : ℕ) [NeZero N] (x y : ZMod N) :
    zeta N (x + y) = zeta N x * zeta N y := ZMod.stdAddChar.map_add_eq_mul x y

theorem zeta_zero (N : ℕ) [NeZero N] : zeta N 0 = 1 := ZMod.stdAddChar.map_zero_eq_one

theorem norm_zeta (N : ℕ) [NeZero N] (x : ZMod N) : ‖zeta N x‖ = 1 :=
  Circle.norm_coe (ZMod.toCircle x)

theorem star_zeta (N : ℕ) [NeZero N] (x : ZMod N) : conj (zeta N x) = zeta N (-x) := by
  change conj (ZMod.toCircle x : ℂ) = (ZMod.toCircle (-x) : ℂ)
  rw [← Circle.coe_inv_eq_conj, AddChar.map_neg_eq_inv]

theorem zeta_orthog (N : ℕ) [NeZero N] (c : ZMod N) :
    ∑ x : ZMod N, zeta N (c * x) = if c = 0 then (N : ℂ) else 0 := by
  split_ifs with hc
  · simp [hc, zeta_zero]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N hc)

theorem zeta_four_one : zeta 4 1 = Complex.I := by
  calc
    zeta 4 1 = Complex.exp ((Real.pi : ℂ) / 2 * Complex.I) := by
      rw [zeta_exp, show (1 : ZMod 4).val = 1 by decide]
      congr 1
      push_cast
      ring
    _ = Complex.I := Complex.exp_pi_div_two_mul_I

theorem zeta_four_two : zeta 4 2 = -1 := by
  rw [show (2 : ZMod 4) = 1 + 1 by decide, zeta_add, zeta_four_one, Complex.I_mul_I]

theorem zeta_four_three : zeta 4 3 = -Complex.I := by
  rw [show (3 : ZMod 4) = 2 + 1 by decide, zeta_add, zeta_four_two, zeta_four_one, neg_one_mul]

theorem zeta_two_bool (b : Bool) : zeta 2 (if b then 1 else 0) = (boolSign b : ℂ) := by
  cases b
  · simp [boolSign, zeta_zero]
  · change zeta 2 1 = ((-1 : ℤ) : ℂ)
    rw [zeta_exp, show (1 : ZMod 2).val = 1 by decide]
    push_cast
    rw [show 2 * (Real.pi : ℂ) * Complex.I * 1 / 2 = Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I]

section Fourier

variable {I : Type*} [Fintype I] (N : I → ℕ) [∀ i, NeZero (N i)]

/-- The character indexed by a row of native cyclic frequencies. -/
noncomputable def tableChar (χ t : (i : I) → ZMod (N i)) : ℂ :=
  ∏ i, zeta (N i) (χ i * t i)

theorem tableChar_zero (χ : (i : I) → ZMod (N i)) : tableChar N χ 0 = 1 := by
  simp [tableChar, zeta_zero]

theorem tableChar_add (χ t v : (i : I) → ZMod (N i)) :
    tableChar N χ (t + v) = tableChar N χ t * tableChar N χ v := by
  simp only [tableChar, Pi.add_apply, mul_add, zeta_add, Finset.prod_mul_distrib]

theorem tableChar_neg (χ t : (i : I) → ZMod (N i)) :
    tableChar N χ (-t) = conj (tableChar N χ t) := by
  simp only [tableChar, Pi.neg_apply, mul_neg, map_prod, star_zeta]

theorem norm_tableChar (χ t : (i : I) → ZMod (N i)) : ‖tableChar N χ t‖ = 1 := by
  simp [tableChar, norm_zeta]

variable [DecidableEq I]

theorem sum_tableChar (t : (i : I) → ZMod (N i)) :
    ∑ χ, tableChar N χ t = if t = 0 then ((∏ i, N i : ℕ) : ℂ) else 0 := by
  classical
  unfold tableChar
  simp_rw [mul_comm _ (t _)]
  rw [← Fintype.prod_sum (fun i (z : ZMod (N i)) => zeta (N i) (t i * z))]
  simp_rw [zeta_orthog]
  split_ifs with ht
  · simp [ht]
  · obtain ⟨i, hi⟩ : ∃ i, t i ≠ 0 := Classical.not_forall.mp (fun h => ht (funext h))
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

variable {Ω : Type*} [Fintype Ω]

private theorem tableFiberInversion (tab : Ω → (i : I) → ZMod (N i))
    (v : (i : I) → ZMod (N i)) :
    ((∏ i, N i : ℕ) : ℂ) * ((Finset.univ.filter (fun x => tab x = v)).card : ℂ) =
      ∑ χ, conj (tableChar N χ v) * ∑ x, tableChar N χ (tab x) := by
  classical
  symm
  simp_rw [Finset.mul_sum, ← tableChar_neg, ← tableChar_add]
  rw [Finset.sum_comm]
  simp_rw [sum_tableChar, neg_add_eq_zero]
  rw [Finset.natCast_card_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : tab x = v
  · simp [h]
  · simp [h, Ne.symm h]

theorem table_fourier_inversion (tab : Ω → (i : I) → ZMod (N i))
    (v w : (i : I) → ZMod (N i)) :
    ((∏ i, N i : ℕ) : ℂ) * (((Finset.univ.filter (fun x => tab x = v)).card : ℂ) -
      ((Finset.univ.filter (fun x => tab x = w)).card : ℂ)) =
      ∑ χ, (conj (tableChar N χ v) - conj (tableChar N χ w)) *
        ∑ x, tableChar N χ (tab x) := by
  rw [mul_sub, tableFiberInversion, tableFiberInversion, ← Finset.sum_sub_distrib]
  simp only [sub_mul]

omit [DecidableEq I] in
theorem tableChar_nondetecting {χ v w : (i : I) → ZMod (N i)}
    (h : tableChar N χ (w - v) = 1) :
    conj (tableChar N χ v) - conj (tableChar N χ w) = 0 := by
  have he : tableChar N χ w = tableChar N χ v := by
    calc
      _ = tableChar N χ ((w - v) + v) := by rw [sub_add_cancel]
      _ = _ := by rw [tableChar_add, h, one_mul]
  rw [he, sub_self]

omit [DecidableEq I] in
theorem tableChar_coeff_bound (χ v w : (i : I) → ZMod (N i)) :
    ‖conj (tableChar N χ v) - conj (tableChar N χ w)‖ ≤ 2 := by
  calc
    _ ≤ ‖conj (tableChar N χ v)‖ + ‖conj (tableChar N χ w)‖ := norm_sub_le ..
    _ = _ := by rw [Complex.norm_conj, Complex.norm_conj, norm_tableChar, norm_tableChar]; norm_num

/-- Fourier comparison with a fiber of known positive density. -/
theorem table_fiber_nonempty [Nonempty Ω] (D : ℕ)
    (tab : Ω → (i : I) → ZMod (N i)) (v w : (i : I) → ZMod (N i))
    (density : (Fintype.card Ω : ℝ) / 2 ^ D ≤
      ((Finset.univ.filter (fun x => tab x = v)).card : ℝ))
    (small : ∀ χ, tableChar N χ (w - v) ≠ 1 →
      ‖∑ x, tableChar N χ (tab x)‖ ≤ (Fintype.card Ω : ℝ) / 2 ^ (D + 2)) :
    ∃ x, tab x = w := by
  classical
  by_contra! hw
  let A := (Finset.univ.filter (fun x => tab x = v)).card
  let M := ∏ i, N i
  let K : ℝ := (Fintype.card Ω : ℝ) / 2 ^ (D + 2)
  have hM : 0 < (M : ℝ) := by
    exact_mod_cast Finset.prod_pos (fun i (_ : i ∈ Finset.univ) => Nat.pos_of_ne_zero (NeZero.ne (N i)))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hΩ : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcount : (Finset.univ.filter (fun x => tab x = w)).card = 0 := by simp [hw]
  have inv := table_fourier_inversion N tab v w
  rw [hcount, Nat.cast_zero, sub_zero] at inv
  have term (χ : (i : I) → ZMod (N i)) :
      ‖(conj (tableChar N χ v) - conj (tableChar N χ w)) *
        ∑ x, tableChar N χ (tab x)‖ ≤ 2 * K := by
    by_cases h : tableChar N χ (w - v) = 1
    · rw [tableChar_nondetecting N h, zero_mul, norm_zero]
      positivity
    · rw [norm_mul]
      exact mul_le_mul (tableChar_coeff_bound N χ v w) (small χ h) (norm_nonneg _) (by norm_num)
  have hb : (M : ℝ) * A ≤ (M : ℝ) * (2 * K) := by
    calc
      _ = ‖((M : ℕ) : ℂ) * (A : ℂ)‖ := by rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      _ ≤ _ := (congrArg norm inv).le.trans (norm_sum_le _ _)
      _ ≤ ∑ _ : ((i : I) → ZMod (N i)), 2 * K := Finset.sum_le_sum (fun χ _ => term χ)
      _ = _ := by simp [M, Fintype.card_pi, ZMod.card]
  have doomed := density.trans ((mul_le_mul_iff_right₀ hM).mp hb)
  change (Fintype.card Ω : ℝ) / 2 ^ D ≤ 2 * ((Fintype.card Ω : ℝ) / 2 ^ (D + 2)) at doomed
  rw [pow_add] at doomed
  have hp : 0 < (2 : ℝ) ^ D := by positivity
  field_simp at doomed
  linarith

end Fourier

abbrev SwitchBlocks {s : ℕ} (d : Fin s → ℕ) := (i : Fin s) → Cube (d i)

/-- Differentiate in the first block and recurse on the remaining blocks. -/
noncomputable def mixedMulDiff : (s : ℕ) → {d : Fin s → ℕ} →
    (SwitchBlocks d → ℂ) → SwitchBlocks d → SwitchBlocks d → ℂ
  | 0, _, f, _, u => f u
  | s + 1, _, f, h, u => mixedMulDiff s
      (fun z => f (Fin.cons (vAdd (u 0) (h 0)) z) * conj (f (Fin.cons (u 0) z)))
      (Fin.tail h) (Fin.tail u)

theorem mixedMulDiff_mul {s : ℕ} {d : Fin s → ℕ} (f g : SwitchBlocks d → ℂ)
    (h u : SwitchBlocks d) :
    mixedMulDiff s (fun z => f z * g z) h u = mixedMulDiff s f h u * mixedMulDiff s g h u := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [mixedMulDiff, map_mul]
    rw [← ih]
    apply congrArg (fun F : SwitchBlocks (fun i : Fin s => d i.succ) → ℂ =>
      mixedMulDiff s F (Fin.tail h) (Fin.tail u))
    funext z
    ring

theorem mixedMulDiff_one {s : ℕ} {d : Fin s → ℕ} (h u : SwitchBlocks d) :
    mixedMulDiff s (fun _ => 1) h u = 1 := by
  induction s with
  | zero => rfl
  | succ s ih => simpa [mixedMulDiff] using ih (Fin.tail h) (Fin.tail u)

theorem mixedMulDiff_prod {α : Type*} {s : ℕ} {d : Fin s → ℕ}
    (S : Finset α) (f : α → SwitchBlocks d → ℂ) (h u : SwitchBlocks d) :
    mixedMulDiff s (fun x => ∏ a ∈ S, f a x) h u = ∏ a ∈ S, mixedMulDiff s (f a) h u := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [mixedMulDiff_one]
  | insert a S ha ih => simp only [Finset.prod_insert ha, mixedMulDiff_mul, ih]

theorem mixedMulDiff_missing {s : ℕ} {d : Fin s → ℕ} (g : SwitchBlocks d → ℂ)
    (unit : ∀ x, ‖g x‖ = 1) (i : Fin s)
    (skip : ∀ x v, g (Function.update x i v) = g x) (h u : SwitchBlocks d) :
    mixedMulDiff s g h u = 1 := by
  induction s with
  | zero => exact i.elim0
  | succ s ih =>
    induction i using Fin.cases with
    | zero =>
      have same (z : SwitchBlocks (fun i : Fin s => d i.succ)) :
          g (Fin.cons (vAdd (u 0) (h 0)) z) = g (Fin.cons (u 0) z) := by
        simpa only [Fin.update_cons_zero] using skip (Fin.cons (u 0) z) (vAdd (u 0) (h 0))
      simp only [mixedMulDiff, same, Complex.mul_conj, Complex.normSq_eq_norm_sq, unit, one_pow,
        Complex.ofReal_one, mixedMulDiff_one]
    | succ i =>
      let F (z : SwitchBlocks (fun j : Fin s => d j.succ)) :=
        g (Fin.cons (vAdd (u 0) (h 0)) z) * conj (g (Fin.cons (u 0) z))
      change mixedMulDiff s F (Fin.tail h) (Fin.tail u) = 1
      refine ih F ?_ i ?_ (Fin.tail h) (Fin.tail u)
      · intro z
        simp only [F, norm_mul, Complex.norm_conj, unit, one_mul]
      · intro z v
        simp only [F, Fin.cons_update, skip]

private theorem complexBlockSum {α : Type*} [AddCommMonoid α] {s : ℕ}
    {d : Fin (s + 1) → ℕ} (f : SwitchBlocks d → α) :
    ∑ z, f z = ∑ x, ∑ y, f (Fin.cons x y) := by
  let E := Fin.consEquiv (fun i => Cube (d i))
  rw [← Fintype.sum_prod_type' (fun x y => f (Fin.cons x y))]
  exact (Fintype.sum_equiv E _ f (fun _ => rfl)).symm

private theorem complexBlockCard {s : ℕ} (d : Fin s → ℕ) :
    Fintype.card (SwitchBlocks d) = 2 ^ ∑ i, d i := by
  simp [SwitchBlocks, Fintype.card_pi, Finset.prod_pow_eq_pow_sum]

private theorem normSumSq {X : Type*} [Fintype X] (f : X → ℂ) :
    ‖∑ x, f x‖ ^ 2 ≤ (Fintype.card X : ℝ) * ∑ x, ‖f x‖ ^ 2 := by
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (by simpa only [Finset.card_univ] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun x => ‖f x‖)))

private theorem cubeCorrelation {n : ℕ} (f : Cube n → ℂ) :
    ‖∑ x, f x‖ ^ 2 = ∑ z : Cube n × Cube n, (f (vAdd z.2 z.1) * conj (f z.2)).re := by
  let shift (x : Cube n) : Cube n ≃ Cube n :=
    ⟨vAdd x, vAdd x, vAdd_cancel_left x, vAdd_cancel_left x⟩
  have hs (x : Cube n) : (∑ h, f (vAdd x h)) = ∑ y, f y :=
    Fintype.sum_equiv (shift x) _ f (fun _ => rfl)
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have each (x : Cube n) : (∑ h, (f (vAdd x h) * conj (f x)).re) =
      ((∑ y, f y) * conj (f x)).re := by rw [← Complex.re_sum, ← Finset.sum_mul, hs]
  simp_rw [each]
  rw [← Complex.re_sum, ← Finset.mul_sum, ← map_sum, Complex.mul_conj, Complex.ofReal_re,
    Complex.sq_norm]

private theorem signedPowerSum {X : Type*} [Fintype X] (f : X → ℝ) (k : ℕ) :
    (∑ x, f x) ^ (2 ^ k) ≤ (Fintype.card X : ℝ) ^ (2 ^ k - 1) * ∑ x, f x ^ (2 ^ k) := by
  cases k with
  | zero => simp
  | succ k =>
    let p := 2 ^ (k + 1)
    have hp : 0 < p := Nat.two_pow_pos _
    have even (t : ℝ) : |t| ^ p = t ^ p := by
      rw [show p = 2 ^ k * 2 from pow_succ .., pow_mul, pow_mul, ← abs_pow, sq_abs]
    calc
      _ = |∑ x, f x| ^ p := (even _).symm
      _ ≤ (∑ x, |f x|) ^ p := pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs ..) _
      _ ≤ _ := by
        have hh := pow_sum_le_card_mul_sum_pow (s := Finset.univ) (fun x _ => abs_nonneg (f x))
          (p - 1)
        simpa only [Nat.sub_add_cancel hp, Finset.card_univ, even] using hh

private def ReBlockBound (s : ℕ) : Prop :=
  ∀ (d : Fin s → ℕ) (g : SwitchBlocks d → ℂ) (T : SwitchBlocks d → ℝ),
    (∀ h u, (mixedMulDiff s g h u).re = T h) →
    (∑ u, g u).re ^ (2 ^ s) ≤ ((2 : ℝ) ^ ∑ i, d i) ^ (2 ^ s - 1) * ∑ h, T h

private theorem complexBlockStep {s : ℕ} (ih : ReBlockBound s)
    (d : Fin (s + 1) → ℕ) (g : SwitchBlocks d → ℂ) (T : SwitchBlocks d → ℝ)
    (phase : ∀ h u, (mixedMulDiff (s + 1) g h u).re = T h) :
    ‖∑ u, g u‖ ^ (2 ^ (s + 1)) ≤ ((2 : ℝ) ^ ∑ i, d i) ^ (2 ^ (s + 1) - 1) * ∑ h, T h := by
  classical
  let dt (i : Fin s) := d i.succ
  let X := Cube (d 0)
  let Y := SwitchBlocks dt
  let a : ℝ := 2 ^ d 0
  let b : ℝ := 2 ^ ∑ i, dt i
  let q := 2 ^ s
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hq : 0 < q := Nat.two_pow_pos _
  have hX : (Fintype.card X : ℝ) = a := by simp [X, Cube, a]
  have hY : (Fintype.card Y : ℝ) = b := by
    change (Fintype.card (SwitchBlocks dt) : ℝ) = 2 ^ ∑ i, dt i
    exact_mod_cast complexBlockCard dt
  let G (z : X × X) (y : Y) :=
    g (Fin.cons (vAdd z.2 z.1) y) * conj (g (Fin.cons z.2 y))
  let H (z : X × X) := (∑ y, G z y).re
  have splitSum : (∑ u, g u) = ∑ y : Y, ∑ x : X, g (Fin.cons x y) :=
    (complexBlockSum _).trans Finset.sum_comm
  have hcs : ‖∑ u, g u‖ ^ 2 ≤ b * ∑ z, H z := by
    rw [splitSum]
    apply (normSumSq _).trans_eq
    rw [hY]
    apply congrArg (b * ·)
    have corr (y : Y) : ‖∑ x : X, g (Fin.cons x y)‖ ^ 2 =
        ∑ z : X × X, (G z y).re := cubeCorrelation (fun x => g (Fin.cons x y))
    simp only [corr, H, Complex.re_sum]
    exact Finset.sum_comm
  have hg (z : X × X) : H z ^ q ≤ b ^ (q - 1) * ∑ h : Y, T (Fin.cons z.1 h) := by
    refine ih dt (G z) (fun h => T (Fin.cons z.1 h)) ?_
    intro h u
    simpa only [mixedMulDiff, Fin.tail_cons, Fin.cons_zero, G] using
      phase (Fin.cons z.1 h) (Fin.cons z.2 u)
  have hsum : (∑ z, H z ^ q) ≤ b ^ (q - 1) * (a * ∑ h, T h) := by
    apply (Finset.sum_le_sum (fun z _ => hg z)).trans_eq
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hX, ← Finset.mul_sum]
    exact congrArg (fun w => b ^ (q - 1) * (a * w)) (complexBlockSum T).symm
  have hj : (∑ z, H z) ^ q ≤ (a * a) ^ (q - 1) * ∑ z, H z ^ q := by
    simpa only [Fintype.card_prod, Nat.cast_mul, hX] using signedPowerSum H s
  have hpow : 2 ^ (s + 1) = 2 * q := by simp [q, pow_succ, Nat.mul_comm]
  have hd : (2 : ℝ) ^ ∑ i, d i = a * b := by rw [Fin.sum_univ_succ, pow_add]
  have h₁ : q - 1 + (q - 1) + 1 = 2 * q - 1 := by omega
  have h₂ : q + (q - 1) = 2 * q - 1 := by omega
  calc
    _ = (‖∑ u, g u‖ ^ 2) ^ q := by rw [hpow, pow_mul]
    _ ≤ (b * ∑ z, H z) ^ q := pow_le_pow_left₀ (sq_nonneg _) hcs _
    _ ≤ b ^ q * ((a * a) ^ (q - 1) * (b ^ (q - 1) * (a * ∑ h, T h))) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left
        (hj.trans (mul_le_mul_of_nonneg_left hsum (pow_nonneg (mul_nonneg ha ha) _)))
        (pow_nonneg hb _)
    _ = _ := by
      simp only [hd, hpow, mul_pow]
      calc
        _ = (a ^ (q - 1) * a ^ (q - 1) * a ^ 1) *
            (b ^ q * b ^ (q - 1)) * ∑ h, T h := by ring
        _ = _ := by simp only [← pow_add, h₁, h₂]

private theorem reBlockBound_all (s : ℕ) : ReBlockBound s := by
  induction s with
  | zero =>
    intro d g T h
    let u : SwitchBlocks d := fun i => i.elim0
    have hz : (g u).re ≤ T u := (h u u).le
    simpa only [Fintype.sum_subsingleton _ u, pow_zero, pow_one, Nat.sub_self, one_mul] using hz
  | succ s ih =>
    intro d g T h
    refine le_trans ?_ (complexBlockStep ih d g T h)
    rw [pow_succ' (2 : ℕ), pow_mul, pow_mul]
    apply pow_le_pow_left₀ (sq_nonneg _)
    rw [Complex.sq_norm, sq]
    exact Complex.re_sq_le_normSq (∑ u, g u)

/-- A positive number of disjoint differences bounds the modulus of the entire sum. -/
theorem block_cauchy_schwarz_complex {s : ℕ} (hs : 0 < s) (d : Fin s → ℕ)
    (g : SwitchBlocks d → ℂ) (T : SwitchBlocks d → Bool)
    (phase : ∀ h u, mixedMulDiff s g h u = (boolSign (T h) : ℂ)) :
    ‖∑ u, g u‖ ^ (2 ^ s) ≤ ((2 : ℝ) ^ ∑ i, d i) ^ (2 ^ s - 1) * (tensorBiasSum T : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  have h := complexBlockStep (reBlockBound_all k) d g (fun h => (boolSign (T h) : ℝ))
    (fun h u => by rw [phase]; simp)
  simpa only [tensorBiasSum, Int.cast_sum] using h

section ModFour

def b4 (b : Bool) : ZMod 4 := if b then 1 else 0

private def odd4 (z : ZMod 4) : Bool := decide (z.val % 2 = 1)

private def twiceBit (b : Bool) : ZMod 4 := if b then 2 else 0

private theorem odd4_add : ∀ x y : ZMod 4, odd4 (x + y) = xor (odd4 x) (odd4 y) := by decide

private theorem odd4_sum {α : Type*} (S : Finset α) (f : α → ZMod 4) :
    odd4 (∑ i ∈ S, f i) = finsetXor S (fun i => odd4 (f i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | insert i S hi ih => rw [Finset.sum_insert hi, odd4_add, ih, finsetXor_insert hi]

private theorem twiceBit_xor : ∀ b c, twiceBit (xor b c) = twiceBit b + twiceBit c := by decide

private theorem twiceBit_sum {α : Type*} (S : Finset α) (f : α → Bool) :
    twiceBit (finsetXor S f) = ∑ i ∈ S, twiceBit (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | insert i S hi ih => rw [finsetXor_insert hi, twiceBit_xor, ih, Finset.sum_insert hi]

private theorem zeta_sum {α : Type*} (N : ℕ) [NeZero N] (S : Finset α) (f : α → ZMod N) :
    zeta N (∑ i ∈ S, f i) = ∏ i ∈ S, zeta N (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [zeta_zero]
  | insert i S hi ih => rw [Finset.sum_insert hi, zeta_add, ih, Finset.prod_insert hi]

private theorem fourRootNorm (z : ZMod 4) :
    ‖1 + zeta 4 z‖ ^ 2 = if z = 0 then 4 else if odd4 z then 2 else 0 := by
  have enum : ∀ a : ZMod 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
  rcases enum z with rfl | rfl | rfl | rfl
  · norm_num [zeta_zero]
  · rw [zeta_four_one, Complex.sq_norm, Complex.normSq_apply]
    norm_num [show (1 : ZMod 4) ≠ 0 by decide, show odd4 1 = true by decide]
  · rw [zeta_four_two]
    norm_num [show (2 : ZMod 4) ≠ 0 by decide, show odd4 2 = false by decide]
  · rw [zeta_four_three, Complex.sq_norm, Complex.normSq_apply]
    norm_num [show (3 : ZMod 4) ≠ 0 by decide, show odd4 3 = true by decide]

private theorem complexDoubleCS {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → ℂ) (g : Y → ℂ) (K : X → Y → ℂ)
    (hf : ∀ x, ‖f x‖ = 1) (hg : ∀ y, ‖g y‖ = 1) :
    ‖∑ x, ∑ y, f x * g y * K x y‖ ^ 4 ≤
      (Fintype.card Y : ℝ) ^ 2 * (Fintype.card (X × X) : ℝ) *
        ∑ z : X × X, ‖∑ y, K z.1 y * conj (K z.2 y)‖ ^ 2 := by
  classical
  let L (x : X) (y : Y) := f x * K x y
  let H (z : X × X) := ∑ y, K z.1 y * conj (K z.2 y)
  let a (z : X × X) := f z.1 * conj (f z.2)
  have splitSum : (∑ x, ∑ y, f x * g y * K x y) = ∑ y, g y * ∑ x, L x y := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum, L]
    congr 1
    funext y
    apply Finset.sum_congr rfl
    intro x _
    ring
  have diagonal (y : Y) : ‖∑ x, L x y‖ ^ 2 =
      (∑ z : X × X, a z * (K z.1 y * conj (K z.2 y))).re := by
    calc
      _ = ((∑ x, L x y) * conj (∑ x, L x y)).re := by
        rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
      _ = _ := by
        apply congrArg Complex.re
        rw [Fintype.sum_prod_type, map_sum, Finset.sum_mul]
        simp only [Finset.mul_sum, L, a, map_mul]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro z _
        ring
  have energy : (∑ y, ‖∑ x, L x y‖ ^ 2) ≤ ∑ z, ‖H z‖ := by
    calc
      _ = (∑ z, a z * H z).re := by
        simp_rw [diagonal]
        rw [← Complex.re_sum, Finset.sum_comm]
        simp only [H, Finset.mul_sum]
      _ ≤ ‖∑ z, a z * H z‖ := Complex.re_le_norm _
      _ ≤ ∑ z, ‖a z * H z‖ := norm_sum_le _ _
      _ = _ := by simp [a, hf]
  have hcs : ‖∑ x, ∑ y, f x * g y * K x y‖ ^ 2 ≤
      (Fintype.card Y : ℝ) * ∑ z, ‖H z‖ := by
    rw [splitSum]
    apply (normSumSq _).trans
    simp_rw [norm_mul, hg, one_mul]
    exact mul_le_mul_of_nonneg_left energy (by positivity)
  calc
    _ = (‖∑ x, ∑ y, f x * g y * K x y‖ ^ 2) ^ 2 := by ring
    _ ≤ ((Fintype.card Y : ℝ) * ∑ z, ‖H z‖) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcs 2
    _ ≤ _ := by
      rw [mul_pow, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      simpa only [Finset.card_univ] using
        (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun z => ‖H z‖))

/-- Native bilinear phase on two independent Boolean switch blocks. -/
def switchBilinear {q : ℕ} (A : Fin q → Fin q → ZMod 4) (x y : Cube q) : ZMod 4 :=
  ∑ k, (∑ j, A j k * b4 (x j)) * b4 (y k)

private def switchRowDiff {q : ℕ} (A : Fin q → Fin q → ZMod 4) (x x' : Cube q)
    (k : Fin q) : ZMod 4 := ∑ j, A j k * (b4 (x j) - b4 (x' j))

private theorem rowDiffFactor {q : ℕ} (A : Fin q → Fin q → ZMod 4) (x x' : Cube q) :
    (∑ y : Cube q, zeta 4 (switchBilinear A x y) * conj (zeta 4 (switchBilinear A x' y))) =
      ∏ k, (1 + zeta 4 (switchRowDiff A x x' k)) := by
  classical
  have phase (y : Cube q) : switchBilinear A x y - switchBilinear A x' y =
      ∑ k, switchRowDiff A x x' k * b4 (y k) := by
    simp only [switchBilinear, switchRowDiff, mul_sub, Finset.sum_sub_distrib, sub_mul]
  simp_rw [star_zeta, ← zeta_add, ← sub_eq_add_neg, phase, zeta_sum]
  rw [← Fintype.prod_sum (fun i (v : Bool) => zeta 4 (switchRowDiff A x x' i * b4 v))]
  apply Finset.prod_congr rfl
  intro k _
  rw [Fintype.sum_bool]
  simp [b4, zeta_zero, add_comm]

private def switchRow {q : ℕ} (B : Fin q → Fin q → Bool) (x : Cube q) : Cube q :=
  fun k => finsetXor Finset.univ (fun j => x j && B j k)

private def rowCost (b : Bool) : ℝ := if b then 2 else 4

private theorem rowDiffCost {q : ℕ} (A : Fin q → Fin q → ZMod 4) (B : Fin q → Fin q → Bool)
    (hB : (∀ j k, odd4 (A j k) = B j k) ∨ (∀ j k, A j k = twiceBit (B j k)))
    (x x' : Cube q) (k : Fin q) :
    ‖1 + zeta 4 (switchRowDiff A x x' k)‖ ^ 2 ≤ rowCost (switchRow B (vAdd x x') k) := by
  rw [fourRootNorm]
  rcases hB with h | h
  · have law : ∀ (a : ZMod 4) (u v : Bool),
        odd4 (a * (b4 u - b4 v)) = (xor u v && odd4 a) := by decide
    have parity : odd4 (switchRowDiff A x x' k) = switchRow B (vAdd x x') k := by
      simp only [switchRowDiff, switchRow, vAdd, odd4_sum, law, h]
    rw [← parity]
    generalize switchRowDiff A x x' k = z
    by_cases hz : z = 0
    · subst z; norm_num [rowCost, odd4]
    · cases odd4 z <;> simp [hz, rowCost]
  · have law : ∀ a u v : Bool, twiceBit a * (b4 u - b4 v) = twiceBit (xor u v && a) := by decide
    have val : switchRowDiff A x x' k = twiceBit (switchRow B (vAdd x x') k) := by
      simp only [switchRowDiff, switchRow, vAdd, h, law, twiceBit_sum]
    rw [val]
    cases switchRow B (vAdd x x') k
    · norm_num [rowCost, twiceBit]
    · norm_num [rowCost, twiceBit, show (2 : ZMod 4) ≠ 0 by decide,
        show odd4 2 = false by decide]

private theorem sumRowCost {q : ℕ} (B : Fin q → Fin q → Bool) (inv : IsInvertibleMatrix B) :
    (∑ z : Cube q × Cube q, ∏ k, rowCost (switchRow B (vAdd z.1 z.2) k)) = 12 ^ q := by
  classical
  let E := Equiv.ofBijective (switchRow B) inv
  have one (x : Cube q) : (∑ y : Cube q, ∏ k, rowCost (switchRow B (vAdd x y) k)) = 6 ^ q := by
    let t : Cube q ≃ Cube q := ⟨vAdd x, vAdd x, vAdd_cancel_left x, vAdd_cancel_left x⟩
    calc
      _ = ∑ w : Cube q, ∏ k, rowCost (w k) := Fintype.sum_equiv (t.trans E) _ _ (fun _ => rfl)
      _ = ∏ _ : Fin q, ∑ b : Bool, rowCost b := (Fintype.prod_sum _).symm
      _ = _ := by norm_num [Fintype.sum_bool, rowCost]
  rw [Fintype.sum_prod_type]
  simp only [one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  norm_num [Cube, ← mul_pow]

/-- Both reductions of the native matrix give the same uniform fourth-moment bound. -/
theorem mod4_double_cs {q : ℕ} (A : Fin q → Fin q → ZMod 4) (B : Fin q → Fin q → Bool)
    (inv : IsInvertibleMatrix B)
    (hB : (∀ j k, decide ((A j k).val % 2 = 1) = B j k) ∨
      (∀ j k, A j k = if B j k then 2 else 0))
    (f g : Cube q → ℂ) (hf : ∀ x, ‖f x‖ = 1) (hg : ∀ y, ‖g y‖ = 1) :
    ‖(∑ x, ∑ y, f x * g y * zeta 4 (switchBilinear A x y)) /
      ((2 : ℂ) ^ q * 2 ^ q)‖ ^ 4 ≤ (3 / 4 : ℝ) ^ q := by
  classical
  let K (x y : Cube q) := zeta 4 (switchBilinear A x y)
  have mass : (∑ z : Cube q × Cube q, ‖∑ y, K z.1 y * conj (K z.2 y)‖ ^ 2) ≤ 12 ^ q := by
    rw [← sumRowCost B inv]
    apply Finset.sum_le_sum
    intro z _
    rw [show (∑ y, K z.1 y * conj (K z.2 y)) = _ from rowDiffFactor A z.1 z.2,
      Complex.norm_prod, ← Finset.prod_pow]
    apply Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _)
    exact fun i _ => rowDiffCost A B hB z.1 z.2 i
  have H := complexDoubleCS f g K hf hg
  have card : (Fintype.card (Cube q) : ℝ) = 2 ^ q := by simp [Cube]
  simp only [Fintype.card_prod, Nat.cast_mul, card] at H
  have bound := H.trans (mul_le_mul_of_nonneg_left mass (by positivity))
  rw [norm_div, norm_mul]
  simp only [norm_pow, Complex.norm_two]
  rw [div_pow]
  apply (div_le_iff₀ (by positivity)).2
  apply bound.trans_eq
  have swap (i j : ℕ) : ((2 : ℝ) ^ i) ^ j = (2 ^ j) ^ i := by
    rw [← pow_mul, Nat.mul_comm i j, pow_mul]
  calc
    ((2 : ℝ) ^ q) ^ 2 * (2 ^ q * 2 ^ q) * 12 ^ q =
        ((2 : ℝ) ^ 2 * (2 * 2) * 12) ^ q := by simp only [mul_pow, swap q 2]
    _ = ((3 / 4 : ℝ) * (2 * 2) ^ 4) ^ q := by norm_num
    _ = _ := by
      simp only [mul_pow, swap 4 q]

end ModFour

section RowDegrees

private theorem degree_unary_input {n : ℕ} (i : Fin n) (a b : Bool) :
    HasDegLe 1 (fun x : Cube n => if x i then a else b) := by
  have form (v : Bool) : (if v then a else b) = xor b ((xor a b) && v) := by
    cases a <;> cases b <;> cases v <;> rfl
  simp_rw [form]
  apply degree_add (degree_const _)
  cases xor a b
  · simpa using (degree_const (m := n) (d := 1) false)
  · simpa using degree_coord i

/-- Switch coordinate (i) between its two prescribed target slots. -/
def mixedSwitchInput {n r : ℕ} (p₀ p₁ : Fin n → Fin r) (y : Cube r) (x : Cube n) : Cube n :=
  fun i => if x i then y (p₁ i) else y (p₀ i)

theorem degree_fixed_anchor {n d : ℕ} {f : AnchoredOp n} (hf : IsNormAnchoredDegLe d f)
    (b : Bool) : HasDegLe d (fun x => f x b) := by
  apply degree_affine_comp hf.2 (cons b)
  intro i
  induction i using Fin.cases with
  | zero => exact degree_const b
  | succ i => exact degree_coord i

theorem degree_anchor_difference {n d : ℕ} {f : AnchoredOp n} (hf : IsNormAnchoredDegLe d f) :
    HasDegLe (d - 1) (fun x => xor (f x true) (f x false)) := by
  let F (z : Cube (n + 1)) := f (tail z) (z 0)
  have dr : HasDegLe (d - 1) (rawDiff (cons true vZero) F) := degree_rawDiff hf.2 _
  have h := degree_affine_comp dr (cons false) (fun i => Fin.cases
    (degree_const (m := n) (d := 1) false) (fun j => degree_coord j) i)
  simpa [rawDiff, F] using h

theorem polar_fixed_anchor {n s : ℕ} (hs : 0 < s) {f : AnchoredOp n}
    (hf : IsNormAnchoredDegLe s f) (b : Bool) (v : Fin s → Cube n) :
    polar s (fun x => f x b) v = polar s (ordSlice f) v := by
  cases b
  · rfl
  · have zero := polar_eq_false_of_deg_lt (degree_anchor_difference hf) (by omega : s - 1 < s) v
    rw [polar_add] at zero
    change polar s (fun x => f x true) v = polar s (fun x => f x false) v
    revert zero
    generalize polar s (fun x => f x true) v = a, polar s (fun x => f x false) v = b
    decide +revert

theorem degree_anchored_row {n r d : ℕ} {f : AnchoredOp n} (hf : IsNormAnchoredDegLe d f)
    (p₀ p₁ : Fin n → Fin r) (y : Cube r) :
    HasDegLe d (fun x => f (mixedSwitchInput p₀ p₁ y x) (parityOp r y)) :=
  degree_affine_comp (degree_fixed_anchor hf _) _ (fun i => degree_unary_input i _ _)

private theorem degree_native_row {α : Type*} [Fintype α] {n l : ℕ}
    (e : ℕ) (w : α → ZMod (2 ^ e)) (P : α → BoolOp n) (deg : ∀ i, HasDegLe l (P i))
    (t : ZMod (2 ^ e)) :
    HasDegLe (∑ j : Fin e, l * 2 ^ j.val)
      (fun x => decide ((∑ i, if P i x then w i else 0) = t)) := by
  have term (i : α) (x : Cube n) :
      ((w i).val : ZMod (2 ^ e)) * ((P i x).toNat : ZMod (2 ^ e)) =
        if P i x then w i else 0 := by cases h : P i x <;> simp
  simpa only [Nat.cast_sum, Nat.cast_mul, term] using
    degree_cyclic_agreement e (fun i => (w i).val) P deg t

theorem degree_cyclic_group_row {n r : ℕ} (e : ℕ) (w : Fin n → ZMod (2 ^ e))
    (p₀ p₁ : Fin n → Fin r) (y : Cube r) (t : ZMod (2 ^ e)) :
    HasDegLe (∑ j : Fin e, 2 ^ j.val)
      (fun x => decide ((∑ i, if mixedSwitchInput p₀ p₁ y x i then w i else 0) = t)) := by
  simpa only [one_mul] using degree_native_row e w (fun i x => mixedSwitchInput p₀ p₁ y x i)
    (fun i => degree_unary_input i _ _) t

private abbrev QuadTerms (n : ℕ) := Fin n ⊕ (Fin n × Fin n)

private def quadWeight {n : ℕ} (R : Mod4Quad n) (u : Bool) : QuadTerms n → ZMod 4
  | .inl i => R.linOrd i + if u then R.crossAnchor i else 0
  | .inr (i,j) => if i < j then R.quadOrd i j else 0

private def quadMon {n : ℕ} (x : Cube n) : QuadTerms n → Bool
  | .inl i => x i
  | .inr (i,j) => x i && x j

private theorem quadTerms_eval {n : ℕ} (R : Mod4Quad n) (x : Cube n) (u : Bool) :
    R.eval x u = (if u then R.linAnchor else 0) +
      ∑ i, if quadMon x i then quadWeight R u i else 0 := by
  classical
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have pair (i j : Fin n) :
      (if quadMon x (.inr (i,j)) then quadWeight R u (.inr (i,j)) else 0) =
        if i < j ∧ x i = true ∧ x j = true then R.quadOrd i j else 0 := by
    by_cases hij : i < j <;> cases hi : x i <;> cases hj : x j <;> simp [quadMon, quadWeight, *]
  have lin (i : Fin n) : (if quadMon x (.inl i) then quadWeight R u (.inl i) else 0) =
      (if x i then R.linOrd i else 0) + if u then (if x i then R.crossAnchor i else 0) else 0 := by
    cases hi : x i <;> cases u <;> simp [quadMon, quadWeight, hi]
  cases u <;> simp [Mod4Quad.eval, lin, pair, Finset.sum_add_distrib, add_assoc]

theorem degree_mod4_row {n r : ℕ} (R : Mod4Quad n) (p₀ p₁ : Fin n → Fin r)
    (y : Cube r) (u : Bool) (t : ZMod 4) :
    HasDegLe 6 (fun x => decide (R.eval (mixedSwitchInput p₀ p₁ y x) u = t)) := by
  let X := mixedSwitchInput p₀ p₁ y
  have h (i : QuadTerms n) : HasDegLe 2 (fun x => quadMon (X x) i) := by
    cases i with
    | inl i => exact degree_mono (degree_unary_input i _ _) (by decide)
    | inr ij => exact degree_mul (degree_unary_input ij.1 _ _) (degree_unary_input ij.2 _ _)
  have base := degree_native_row (n := n) 2 (quadWeight R u) (fun i x => quadMon (X x) i)
    h (t - (if u then R.linAnchor else 0))
  have cost : (∑ j : Fin 2, 2 * 2 ^ j.val) = 6 := by decide
  rw [cost] at base
  simp only [quadTerms_eval, add_comm (if u then R.linAnchor else 0), ← eq_sub_iff_add_eq]
  exact base

/-- The degree of a whole table test is the sum of the coordinate test degrees. -/
theorem degree_table_agreement {I : Type*} [Fintype I] {n : ℕ} {S : I → Type*}
    [∀ i, DecidableEq (S i)] [DecidableEq ((i : I) → S i)] (tab : Cube n → (i : I) → S i)
    (v : (i : I) → S i) (d : I → ℕ) (hd : ∀ i, HasDegLe (d i) (fun x => decide (tab x i = v i))) :
    HasDegLe (∑ i, d i) (fun x => decide (tab x = v)) := by
  classical
  have he (x : Cube n) :
      finsetProd Finset.univ (fun i => decide (tab x i = v i)) = decide (tab x = v) := by
    apply Bool.eq_iff_iff.mpr
    simp [finsetProd, funext_iff]
  simpa only [he] using degree_finsetProd Finset.univ (fun i x => decide (tab x i = v i))
    d (fun i _ => hd i)

/-- One positive table test supplies both a sparse initial realization and a fiber count. -/
theorem mixed_table_mass {I : Type*} [DecidableEq I] {n D : ℕ} (tab : Cube n → I) (t : I)
    (hd : HasDegLe D (fun x => decide (tab x = t))) (hit : ∃ x, tab x = t) :
    (∃ x, tab x = t ∧ wt x ≤ D) ∧ 2 ^ n ≤ 2 ^ D * (Finset.univ.filter (fun x => tab x = t)).card := by
  have h : ∃ x, decide (tab x = t) = true := by simpa using hit
  exact ⟨by simpa using anf_sparse_nonvanishing hd h, by simpa using anf_density_lower_bound hd h⟩

end RowDegrees

section Reservation

variable {n p s : ℕ}

private theorem putLabels {d : Fin s → ℕ} {U : Finset (Fin n)}
    (e : (i : Fin s) → Fin (d i) → Fin n) (outside : ∀ i j, e i j ∉ U)
    (dis : ∀ i j, i ≠ j → ∀ u v, e i u ≠ e j v)
    (label : Fin n → Fin p) (slots : Fin s → Fin p) {B : ℕ} (size : ∀ i, d i ≤ B) :
    ∃ (W : Finset (Fin n)) (l : Fin n → Fin p),
      U ⊆ W ∧ W.card ≤ U.card + s * B ∧ (∀ j ∈ U, l j = label j) ∧
      ∀ l' : Fin n → Fin p, (∀ j ∈ W, l' j = l j) → ∀ i j, l' (e i j) = slots i := by
  classical
  let group (i : Fin s) := Finset.univ.image (e i)
  let S := Finset.univ.biUnion group
  let l (j : Fin n) := if h : ∃ i, j ∈ group i then slots h.choose else label j
  have mem (i) (j) : e i j ∈ group i := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hS : S.card ≤ s * B := by
    have card (i) : (group i).card ≤ B := (Finset.card_image_le.trans
      (show (Finset.univ : Finset (Fin (d i))).card ≤ B by simpa using size i))
    simpa [S] using Finset.card_biUnion_le_card_mul Finset.univ group B (fun i _ => card i)
  refine ⟨U ∪ S,l,Finset.subset_union_left, (Finset.card_union_le ..).trans
    (Nat.add_le_add_left hS _), ?_, ?_⟩
  · intro j hj
    have h : ¬ ∃ i, j ∈ group i := by
      rintro ⟨i, hi⟩
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
      exact outside i k hj
    simp [l, h]
  · intro l' agree i j
    have hm : e i j ∈ S := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,mem i j⟩
    rw [agree _ (Finset.mem_union_right _ hm)]
    unfold l
    split
    next h =>
      apply congrArg slots
      by_contra hn
      obtain ⟨k,_,hk⟩ := Finset.mem_image.mp h.choose_spec
      exact dis _ _ hn k j hk
    next h => exact False.elim (h ⟨i,mem i j⟩)

private theorem reserveAll {α : Type*} [DecidableEq α] (C : Finset α)
    (U₀ : Finset (Fin n)) (l₀ : Fin n → Fin p) (K : ℕ)
    (Good : α → (Fin n → Fin p) → Prop)
    (step : ∀ c ∈ C, ∀ (U : Finset (Fin n)) (l : Fin n → Fin p),
      U.card ≤ U₀.card + C.card * K →
      ∃ (W : Finset (Fin n)) (l' : Fin n → Fin p), U ⊆ W ∧ W.card ≤ U.card + K ∧
        (∀ j ∈ U, l' j = l j) ∧ ∀ L, (∀ j ∈ W, L j = l' j) → Good c L) :
    ∃ L : Fin n → Fin p, (∀ j ∈ U₀, L j = l₀ j) ∧ ∀ c ∈ C, Good c L := by
  classical
  have aux (S : Finset α) (hS : S ⊆ C) :
      ∃ (U : Finset (Fin n)) (l : Fin n → Fin p), U₀ ⊆ U ∧
        U.card ≤ U₀.card + S.card * K ∧ (∀ j ∈ U₀, l j = l₀ j) ∧
        ∀ L, (∀ j ∈ U, L j = l j) → ∀ c ∈ S, Good c L := by
    induction S using Finset.induction_on with
    | empty => exact ⟨U₀,l₀,Finset.Subset.rfl,by simp,fun _ _ => rfl,by simp⟩
    | insert c S hc ih =>
      have sub : S ⊆ C := (Finset.subset_insert _ _).trans hS
      obtain ⟨U,l,h₀,hsize,hl,good⟩ := ih sub
      obtain ⟨W,l',hu,hw,hold,hnew⟩ := step c (hS (Finset.mem_insert_self ..)) U l
        (hsize.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Finset.card_le_card sub)) _))
      refine ⟨W,l',h₀.trans hu, ?_,fun j hj => (hold j (h₀ hj)).trans (hl j hj), ?_⟩
      · rw [Finset.card_insert_of_notMem hc, Nat.add_mul, Nat.one_mul]
        omega
      · intro L hL a ha
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · exact hnew L hL
        · exact good L (fun j hj => (hL j (hu hj)).trans (hold j hj)) a ha'
  obtain ⟨_,l,_,_,hl,good⟩ := aux C Finset.Subset.rfl
  exact ⟨l,hl,good l (fun _ _ => rfl)⟩

/-- Compress the base substitution, assign fresh labels for each detecting character,
and use the same distribution of switches for all Fourier coefficients. -/
theorem mixed_switch_lift {I : Type*} [Fintype I] [DecidableEq I]
    (N : I → ℕ) [∀ i, NeZero (N i)] (D K : ℕ)
    (readout : (Fin n → Fin p) → (i : I) → ZMod (N i)) (b : Fin p)
    (π₀ : Fin n → Fin p) (target : (i : I) → ZMod (N i))
    (degree : ∀ l : Fin n → Fin p, HasDegLe D (fun x : Cube n =>
      decide (readout (fun i => if x i then l i else b) = readout π₀)))
    (reserve : ∀ χ : (i : I) → ZMod (N i), tableChar N χ (target - readout π₀) ≠ 1 →
      ∀ (U : Finset (Fin n)) (l : Fin n → Fin p),
        U.card ≤ D + (∏ i, N i) * K →
        ∃ (W : Finset (Fin n)) (l' : Fin n → Fin p),
          U ⊆ W ∧ W.card ≤ U.card + K ∧ (∀ i ∈ U, l' i = l i) ∧
          ∀ L : Fin n → Fin p, (∀ i ∈ W, L i = l' i) →
            ‖∑ x : Cube n, tableChar N χ (readout (fun i => if x i then L i else b))‖ ≤
              2 ^ n / (2 : ℝ) ^ (D + 2)) :
    ∃ π, readout π = target := by
  classical
  let tab (l : Fin n → Fin p) (x : Cube n) := readout (fun i => if x i then l i else b)
  have initial : tab π₀ vOne = readout π₀ := by simp [tab, vOne]
  obtain ⟨x₀, hit, sparse⟩ := (mixed_table_mass (tab π₀) (readout π₀) (degree π₀)
    ⟨vOne, initial⟩).1
  let U₀ := Finset.univ.filter (fun i : Fin n => x₀ i = true)
  let C := Finset.univ.filter (fun χ => tableChar N χ (target - readout π₀) ≠ 1)
  have hC : C.card ≤ ∏ i, N i := by
    simpa only [Fintype.card_pi, ZMod.card] using Finset.card_le_univ C
  let Good (χ : (i : I) → ZMod (N i)) (l : Fin n → Fin p) :=
    ‖∑ x : Cube n, tableChar N χ (tab l x)‖ ≤ 2 ^ n / (2 : ℝ) ^ (D + 2)
  obtain ⟨l, hl, small⟩ := reserveAll C U₀ π₀ K Good (fun χ hχ U L hU =>
    reserve χ (Finset.mem_filter.mp hχ).2 U L (hU.trans
      (Nat.add_le_add sparse (Nat.mul_le_mul_right K hC))))
  have base : tab l x₀ = readout π₀ := by
    apply Eq.trans _ hit
    apply congrArg readout
    funext i
    by_cases hi : x₀ i = true
    · simp [hi, hl i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)]
    · simp [hi]
  have mass := (mixed_table_mass (tab l) (readout π₀) (degree l) ⟨x₀, base⟩).2
  have card : (Fintype.card (Cube n) : ℝ) = 2 ^ n := by simp [Cube]
  obtain ⟨x, hx⟩ := table_fiber_nonempty N D (tab l) (readout π₀) target (by
    rw [card, div_le_iff₀ (by positivity)]
    exact_mod_cast (by simpa only [Nat.mul_comm (2 ^ D)] using mass :
      2 ^ n ≤ (Finset.univ.filter (fun x => tab l x = readout π₀)).card * 2 ^ D))
    (fun χ hχ => by rw [card]; exact small χ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ⟩))
  exact ⟨_, hx⟩

end Reservation

section DisjointBlocks

variable {n p s : ℕ}

private def pushBits {k : ℕ} (e : Fin k → Fin n) (x : Cube k) : Cube n :=
  fun i => finsetXor Finset.univ (fun j => if e j = i then x j else false)

private theorem pushLinear {k : ℕ} (e : Fin k → Fin n) : IsLinearMap (pushBits e) := by
  intro u v
  funext i
  change finsetXor _ _ = xor (finsetXor _ _) (finsetXor _ _)
  rw [← finsetXor_xor]
  apply finsetXor_congr rfl
  intro j _
  by_cases h : e j = i <;> simp [h, vAdd]

private theorem pushAt {k : ℕ} {e : Fin k → Fin n} (he : Function.Injective e)
    (x : Cube k) (j : Fin k) : pushBits e x (e j) = x j := by
  simp only [pushBits, he.eq_iff, finsetXor_ite_eq, Finset.mem_univ, ↓reduceIte]

private theorem pushOutside {k : ℕ} {e : Fin k → Fin n} (x : Cube k) {i : Fin n}
    (h : ∀ j, e j ≠ i) : pushBits e x i = false := by simp [pushBits, h]

private theorem pushComp {k l : ℕ} {e : Fin k → Fin n} (he : Function.Injective e)
    (f : Fin l → Fin k) (x : Cube l) : pushBits e (pushBits f x) = pushBits (e ∘ f) x := by
  funext i
  by_cases hi : ∃ j, e j = i
  · obtain ⟨j, rfl⟩ := hi
    rw [pushAt he]
    simp [pushBits, he.eq_iff]
  · exact (pushOutside (e := e) (pushBits f x) (fun j hj => hi ⟨j,hj⟩)).trans
      (pushOutside (e := e ∘ f) x (fun j hj => hi ⟨f j,hj⟩)).symm

private theorem restrict_away {R : ℕ} (hs : 2 ≤ s)
    (U : Finset (Fin n)) (T : (Fin s → Cube n) → Bool) (ml : IsMultilinearForm T)
    (high : ∀ r < R + s * U.card, ¬ HasEssentialPRLe r T) :
    ∃ (m : ℕ) (inc : Fin m → Fin n), Function.Injective inc ∧ (∀ i, inc i ∉ U) ∧
      IsMultilinearForm (fun x : Fin s → Cube m => T (fun i => pushBits inc (x i))) ∧
      ∀ r < R, ¬ HasEssentialPRLe r (fun x : Fin s → Cube m => T (fun i => pushBits inc (x i))) := by
  classical
  let C := Uᶜ
  let q := C.equivFin
  let inc (i : Fin C.card) : Fin n := (q.symm i).val
  have inj : Function.Injective inc := Subtype.val_injective.comp q.symm.injective
  have outside (i) : inc i ∉ U := Finset.mem_compl.mp (q.symm i).property
  let proj (x : Cube n) : Cube C.card := fun i => x (inc i)
  have lin : IsLinearMap proj := fun _ _ => rfl
  have sectionEq (x : Cube n) : pushBits inc (proj x) = zeroOnSet U x := by
    funext i
    by_cases hi : i ∈ U
    · have miss (j : Fin C.card) : inc j ≠ i := by
        intro he
        exact outside j (he.symm ▸ hi)
      rw [pushOutside (e := inc) (proj x) miss]
      simp [zeroOnSet, hi]
    · let j := q ⟨i, Finset.mem_compl.mpr hi⟩
      have hj : inc j = i := by simp [j, inc]
      rw [← hj, pushAt inj]
      simp [proj, zeroOnSet, outside]
  let T' (x : Fin s → Cube C.card) := T (fun i => pushBits inc (x i))
  have ml' : IsMultilinearForm T' := multilinear_linear_comp ml (fun _ => pushLinear inc)
  have hsmall (r : ℕ) (hr : r < R) : ¬ HasEssentialPRLe r T' := by
    rintro ⟨M, mm, mr, agree⟩
    apply high (r + s * U.card) (by omega)
    apply epr_deletion_cost hs ml U
    refine ⟨fun x => M (fun i => proj (x i)), multilinear_linear_comp mm (fun _ => lin),
      partitionRank_linear_comp mr (A := fun _ => proj) (fun _ => lin), ?_⟩
    intro idx hidx
    let z (i : Fin s) := proj (stdBasis (idx i))
    change M z = T (fun i => zeroOnSet U (stdBasis (idx i)))
    simp_rw [← sectionEq]
    change M z = T' z
    by_cases hbad : ∃ i, idx i ∈ U
    · obtain ⟨i, hi⟩ := hbad
      have hz : z i = vZero := by
        funext j
        have hn : inc j ≠ idx i := fun h => outside j (h.symm ▸ hi)
        simp [z, proj, stdBasis, vZero, hn]
      rw [multilinear_zero_at mm hz, multilinear_zero_at ml' hz]
    · let idx' (i : Fin s) := q ⟨idx i, Finset.mem_compl.mpr (fun h => hbad ⟨i, h⟩)⟩
      have hi (i) : inc (idx' i) = idx i := by simp [idx', inc]
      have hinj : Function.Injective idx' := fun i j h => hidx <|
        (hi i).symm.trans ((congrArg inc h).trans (hi j))
      have hz : z = fun i => stdBasis (idx' i) := by
        funext i j
        change decide (inc j = idx i) = decide (j = idx' i)
        apply decide_eq_decide.mpr
        rw [← hi i, inj.eq_iff]
      rw [hz]
      exact agree idx' hinj
  exact ⟨C.card, inc, inj, outside, ml', hsmall⟩

private def RankWitness (s A R B : ℕ) : Prop :=
  ∀ (n : ℕ) (T : (Fin s → Cube n) → Bool), IsMultilinearForm T →
    (∀ r < R, ¬ HasEssentialPRLe r T) →
    ∃ (d : Fin s → ℕ) (e : (i : Fin s) → Fin (d i) → Fin n),
      (∀ i, d i ≤ B) ∧ (∀ i, Function.Injective (e i)) ∧
      (∀ i j, i ≠ j → ∀ u v, e i u ≠ e j v) ∧ HasAnalyticRankGt A (restrictTensor T e)

/- Apply the rank hypothesis in the coordinate space of the complement. A completion
there pulls back by projection and pays the deletion cost in the original space. -/
private theorem freshBlocks {A R B : ℕ} (hs : 2 ≤ s) (ar : RankWitness s A R B)
    (U : Finset (Fin n)) (T : (Fin s → Cube n) → Bool) (ml : IsMultilinearForm T)
    (high : ∀ r < R + s * U.card, ¬ HasEssentialPRLe r T) :
    ∃ (d : Fin s → ℕ) (e : (i : Fin s) → Fin (d i) → Fin n),
      (∀ i, d i ≤ B) ∧ (∀ i, Function.Injective (e i)) ∧ (∀ i j, e i j ∉ U) ∧
      (∀ i j, i ≠ j → ∀ u v, e i u ≠ e j v) ∧ HasAnalyticRankGt A (restrictTensor T e) := by
  obtain ⟨m, inc, inj, outside, ml', hsmall⟩ := restrict_away hs U T ml high
  let T' (x : Fin s → Cube m) := T (fun i => pushBits inc (x i))
  obtain ⟨d,e,hd,he,dis,ar'⟩ := ar m T' ml' hsmall
  refine ⟨d, fun i => inc ∘ e i, hd, fun i => inj.comp (he i), fun i j => outside _,
    fun i j hij u v heq => dis i j hij u v (inj heq), ?_⟩
  have heq : restrictTensor T' e = restrictTensor T (fun i => inc ∘ e i) := by
    funext x
    exact congrArg T (funext fun i => pushComp inj (e i) (x i))
  rwa [← heq]

/-- Obtain a nonsingular coordinate rectangle in the complement of the used set. -/
theorem fresh_invertible_rectangle (q : ℕ) (U : Finset (Fin n)) (T : (Fin 2 → Cube n) → Bool)
    (ml : IsMultilinearForm T) (high : ∀ r < 5 * q + 2 * U.card, ¬ HasEssentialPRLe r T) :
    ∃ f g : Fin q → Fin n, Function.Injective f ∧ Function.Injective g ∧
      (∀ j, f j ∉ U) ∧ (∀ j, g j ∉ U) ∧ (∀ i j, f i ≠ g j) ∧
      IsInvertibleMatrix (fun i j => T ![stdBasis (f i), stdBasis (g j)]) := by
  classical
  obtain ⟨m, inc, inj, outside, ml', hsmall⟩ := restrict_away (by decide : 2 ≤ 2) U T ml high
  obtain ⟨a,b,ha,hb,hab,inv⟩ := exists_disjoint_invertible_submatrix q m _ ml' hsmall
  have basis (i : Fin m) : pushBits inc (stdBasis i) = stdBasis (inc i) := by
    funext j
    by_cases hj : ∃ k, inc k = j
    · obtain ⟨k, rfl⟩ := hj
      rw [pushAt inj]
      simp [stdBasis, inj.eq_iff]
    · rw [pushOutside _ (fun k he => hj ⟨k, he⟩)]
      simp [stdBasis, show j ≠ inc i from fun he => hj ⟨i,he.symm⟩]
  refine ⟨inc ∘ a, inc ∘ b, inj.comp ha, inj.comp hb, fun i => outside _, fun i => outside _,
    fun i j h => hab i j (inj h), ?_⟩
  have atPair (i j : Fin q) :
      (fun k : Fin 2 => pushBits inc ((![stdBasis (a i), stdBasis (b j)] : Fin 2 → Cube m) k)) =
        ![stdBasis (inc (a i)), stdBasis (inc (b j))] := by
    funext k
    fin_cases k <;> apply basis
  simpa only [Function.comp_apply, atPair] using inv

private def blockOffset {n : ℕ} : (s : ℕ) → (Fin s → Cube n) → Cube n
  | 0, _ => vZero
  | s + 1, v => vAdd (v 0) (blockOffset s (Fin.tail v))

private def translateBlocks {d : Fin s → ℕ} (e : (i : Fin s) → Fin (d i) → Fin n)
    (x : Cube n) (u : SwitchBlocks d) : Cube n := vAdd x (blockOffset s (fun i => pushBits (e i) (u i)))

private theorem block_character_small {D : ℕ} (hs : 0 < s) {d : Fin s → ℕ}
    (e : (i : Fin s) → Fin (d i) → Fin n) (f : Cube n → ℂ) (T : SwitchBlocks d → Bool)
    (phase : ∀ x h u, mixedMulDiff s (fun z => f (translateBlocks e x z)) h u = (boolSign (T h) : ℂ))
    (ar : HasAnalyticRankGt (2 ^ s * (D + 2)) T) :
    ‖∑ x, f x‖ ≤ 2 ^ n / (2 : ℝ) ^ (D + 2) := by
  classical
  let B : ℝ := 2 ^ ∑ i, d i
  let K : ℝ := 2 ^ (D + 2)
  let q := 2 ^ s
  have hB : 0 < B := by dsimp [B]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hq : 0 < q := Nat.two_pow_pos s
  have cardB : (Fintype.card (SwitchBlocks d) : ℝ) = B := by
    change (Fintype.card (SwitchBlocks d) : ℝ) = 2 ^ ∑ i, d i
    exact_mod_cast complexBlockCard d
  have hr : K ^ q * (tensorBiasSum T : ℝ) < B := by
    have hr' : (2 : ℤ) ^ ((D + 2) * q) * tensorBiasSum T < 2 ^ ∑ i, d i := by
      rw [Nat.mul_comm (D + 2)]
      exact ar
    change ((2 : ℝ) ^ (D + 2)) ^ q * (tensorBiasSum T : ℝ) < (2 : ℝ) ^ ∑ i, d i
    rw [← pow_mul]
    exact_mod_cast hr'
  let g (x : Cube n) (z : SwitchBlocks d) := f (translateBlocks e x z)
  have localSum (x : Cube n) : K * ‖∑ z, g x z‖ ≤ B := by
    have hh := block_cauchy_schwarz_complex hs d (g x) T (phase x)
    apply le_of_pow_le_pow_left₀ (n := q) hq.ne' hB.le
    rw [mul_pow]
    calc
      _ ≤ K ^ q * (B ^ (q - 1) * (tensorBiasSum T : ℝ)) :=
        mul_le_mul_of_nonneg_left hh (pow_nonneg hK.le _)
      _ = B ^ (q - 1) * (K ^ q * (tensorBiasSum T : ℝ)) := by ring
      _ ≤ B ^ (q - 1) * B := mul_le_mul_of_nonneg_left hr.le (pow_nonneg hB.le _)
      _ = _ := by rw [← pow_succ, Nat.sub_add_cancel hq]
  have translate (z : SwitchBlocks d) : (∑ x, g x z) = ∑ y, f y := by
    let v := blockOffset s (fun i => pushBits (e i) (z i))
    let E : Cube n ≃ Cube n := ⟨(vAdd · v), (vAdd · v), (vAdd_cancel_right · v),
      (vAdd_cancel_right · v)⟩
    exact Fintype.sum_equiv E _ f (fun _ => rfl)
  have mass : (∑ x, ∑ z, g x z) = ((Fintype.card (SwitchBlocks d) : ℕ) : ℂ) * ∑ x, f x := by
    rw [Finset.sum_comm]
    simp [translate, nsmul_eq_mul]
  have total : B * (K * ‖∑ x, f x‖) ≤ B * 2 ^ n := by
    calc
      _ = K * ‖∑ x, ∑ z, g x z‖ := by rw [mass, norm_mul, Complex.norm_natCast, cardB]; ring
      _ ≤ K * ∑ x, ‖∑ z, g x z‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) hK.le
      _ = ∑ x, K * ‖∑ z, g x z‖ := Finset.mul_sum ..
      _ ≤ ∑ _ : Cube n, B := Finset.sum_le_sum (fun x _ => localSum x)
      _ = B * 2 ^ n := by simp [Cube, mul_comm]
  apply (le_div_iff₀ hK).2
  simpa only [mul_comm K] using (mul_le_mul_iff_right₀ hB).mp total

end DisjointBlocks

section Changes

/-- The difference of two Boolean coordinates in the native coefficient ring. -/
def slotDifference {r : ℕ} (b i : Fin r) (y : Cube r) : ZMod 4 := b4 (y i) - b4 (y b)

def slotProduct {r : ℕ} (b i j : Fin r) (y : Cube r) : ZMod 4 :=
  slotDifference b i y * slotDifference b j y

private theorem slotDifference_flip {r : ℕ} (b i : Fin r) (y : Cube r) :
    slotDifference b i (vAdd y vOne) = -slotDifference b i y := by
  unfold slotDifference vAdd vOne
  cases y i <;> cases y b <;> decide

theorem slotProduct_flip {r : ℕ} (b i j : Fin r) (y : Cube r) :
    slotProduct b i j (vAdd y vOne) = slotProduct b i j y := by
  simp only [slotProduct, slotDifference_flip, neg_mul_neg]

/-- On the slice with base coordinate zero the squares yield all linear monomials. -/
theorem mod4_change_span {r : ℕ} (b : Fin r) {E : Cube r → ZMod 4}
    (hE : IsValidMod4Change E) :
    ∃ a : Fin r → Fin r → ZMod 4,
      (∀ i, a b i = 0 ∧ a i b = 0) ∧
      ∀ y, E y = ∑ i, ∑ j, a i j * slotProduct b i j y := by
  classical
  obtain ⟨_, flip, l, q, eval⟩ := hE
  let a (i j : Fin r) : ZMod 4 :=
    (if i = b ∨ j = b then 0 else if i = j then l i else 0) +
    (if i = b ∨ j = b then 0 else if i < j then q i j else 0)
  let P (y : Cube r) := ∑ i, ∑ j, a i j * slotProduct b i j y
  have slice (y : Cube r) (hb : y b = false) : E y = P y := by
    have entry (i j : Fin r) : a i j * slotProduct b i j y =
        (if i = j then (if y i then l i else 0) else 0) +
        (if i < j ∧ y i = true ∧ y j = true then q i j else 0) := by
      by_cases hib : i = b
      · subst i; by_cases hjb : b = j
        · subst j; simp [a, slotProduct, slotDifference, hb]
        · simp [a, slotProduct, slotDifference, hb, hjb]
      · by_cases hjb : j = b
        · subst j; simp [a, slotProduct, slotDifference, hb, hib]
        · by_cases hij : i = j
          · subst j; cases hy : y i <;> simp [a, slotProduct, slotDifference, b4, *]
          · by_cases hlt : i < j <;> cases hi : y i <;> cases hj : y j <;>
              simp [a, slotProduct, slotDifference, b4, *]
    rw [eval]
    simp [P, entry, Finset.sum_add_distrib]
  refine ⟨a, fun i => by simp [a], ?_⟩
  intro y
  cases hb : y b with
  | false => exact slice y hb
  | true =>
    calc
      E y = E (vAdd y vOne) := (flip y).symm
      _ = P (vAdd y vOne) := slice _ (by simp [vAdd, vOne, hb])
      _ = _ := by simp only [P, slotProduct_flip]

theorem bitMask_span {r s : ℕ} (b : Fin r) (P : BoolOp r) (hd : HasDegLe s P)
    (hz : P vZero = false) (hc : ∀ y, P (vAdd y vOne) = P y) (y : Cube r) :
    P y = finsetXor ((Finset.univ : Finset (Finset (Fin r))).filter
      (fun S => S.Nonempty ∧ S.card ≤ s ∧ b ∉ S)) (fun S =>
        anfCoeff P S && decide (∀ i ∈ S, y i ≠ y b)) := by
  classical
  let z : Cube r := fun i => xor (y i) (y b)
  have norm : P z = P y := by
    cases hb : y b
    · have he : z = y := by funext i; simp [z, hb]
      rw [he]
    · have he : z = vAdd y vOne := by funext i; simp [z, vAdd, vOne, hb]
      rw [he, hc]
  let U := Finset.univ.filter (fun i => z i = true)
  have mem (i : Fin r) : i ∈ U ↔ y i ≠ y b := by
    cases hi : y i <;> cases hb : y b <;> simp [U, z, *]
  have emp : anfCoeff P ∅ = false := by
    have he : indSet (∅ : Finset (Fin r)) = vZero := by funext i; simp [indSet, vZero]
    simp [anfCoeff, he, hz]
  rw [← norm, ← anf_involution P z]
  have filtered : U.powerset.filter (fun S => anfCoeff P S = true) =
      (((Finset.univ : Finset (Finset (Fin r))).filter (fun S => S.Nonempty ∧ S.card ≤ s ∧ b ∉ S)).filter
        (fun S => (anfCoeff P S && decide (∀ i ∈ S, y i ≠ y b)) = true)) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨hsub, ha⟩
      have ne : S.Nonempty := by
        by_contra h
        have he := Finset.not_nonempty_iff_eq_empty.mp h
        simp only [he, emp, Bool.false_eq_true] at ha
      exact ⟨⟨ne, hd S ha, fun hb => (mem b).mp (hsub hb) rfl⟩, ha,
        fun i hi => (mem i).mp (hsub hi)⟩
    · rintro ⟨_, ha, hm⟩
      exact ⟨fun i hi => (mem i).mpr (hm i hi), ha⟩
  unfold finsetXor
  rw [filtered]

end Changes

section HigherPhases

variable {s n m p t : ℕ}

private def mixedBooleanDiff : (s : ℕ) → {d : Fin s → ℕ} →
    (SwitchBlocks d → Bool) → SwitchBlocks d → SwitchBlocks d → Bool
  | 0, _, f, _, u => f u
  | k + 1, _, f, h, u => mixedBooleanDiff k
      (fun z => rawDiff (h 0) (fun x => f (Fin.cons x z)) (u 0))
      (Fin.tail h) (Fin.tail u)

private theorem sign_diff (a b : Bool) :
    (boolSign a : ℂ) * conj (boolSign b : ℂ) = (boolSign (xor a b) : ℂ) := by
  cases a <;> cases b <;> norm_num [boolSign]

private theorem complex_bool_diff {d : Fin s → ℕ} (f : SwitchBlocks d → Bool)
    (h u : SwitchBlocks d) :
    mixedMulDiff s (fun z => (boolSign (f z) : ℂ)) h u =
      (boolSign (mixedBooleanDiff s f h u) : ℂ) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [mixedMulDiff, mixedBooleanDiff, sign_diff, rawDiff, ih]

private theorem mixedShift {k : ℕ} {d : Fin k → ℕ}
    (L : (i : Fin k) → Cube (d i) → Cube n) (lin : ∀ i, IsLinearMap (L i))
    (f : BoolOp n) (x : Cube n) (h u : SwitchBlocks d) :
    mixedBooleanDiff k (fun z => f (vAdd x (blockOffset k (fun i => L i (z i))))) h u =
      iterDiff k (fun i => L i (h i)) f (vAdd x (blockOffset k (fun i => L i (u i)))) := by
  induction k generalizing f x with
  | zero => rfl
  | succ k ih =>
    let L' (i : Fin k) := L i.succ
    let x' := vAdd x (L 0 (u 0))
    have arg (a v w z : Cube n) : vAdd a (vAdd (vAdd v w) z) = vAdd (vAdd (vAdd a v) z) w := by
      rw [vAdd_assoc v w z, vAdd_comm w z, ← vAdd_assoc a v, ← vAdd_assoc]
    have eqn (z : SwitchBlocks (fun i : Fin k => d i.succ)) :
        rawDiff (h 0) (fun v => f (vAdd x (blockOffset (k+1)
          (fun i => L i (Fin.cons (α := fun j => Cube (d j)) v z i))))) (u 0) =
        rawDiff (L 0 (h 0)) f (vAdd x' (blockOffset k (fun i => L' i (z i)))) := by
      simp only [rawDiff, blockOffset, Fin.cons_zero]
      rw [lin 0 (u 0) (h 0)]
      exact congrArg₂ xor (congrArg f (arg x (L 0 (u 0)) (L 0 (h 0)) _))
        (congrArg f (vAdd_assoc x (L 0 (u 0)) _).symm)
    change mixedBooleanDiff k _ (Fin.tail h) (Fin.tail u) = _
    rw [funext eqn, ih (d := fun i => d i.succ) (L := L') (lin := fun i => lin i.succ), iterDiff_rawDiff]
    simp only [iterDiff, blockOffset, x', L', vAdd_assoc]
    rfl

private theorem blockOffset_congr (k : ℕ) (v w : Fin k → Cube n) (j : Fin n)
    (he : ∀ i, v i j = w i j) : blockOffset k v j = blockOffset k w j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg₂ xor (he 0) (ih (Fin.tail v) (Fin.tail w) (fun i => he i.succ))

private theorem block_outside_update {d : Fin s → ℕ} (e : (i : Fin s) → Fin (d i) → Fin n)
    (x : Cube n) (z : SwitchBlocks d) (i : Fin s) (v : Cube (d i)) (j : Fin n)
    (out : ∀ k, e i k ≠ j) :
    translateBlocks e x (Function.update z i v) j = translateBlocks e x z j := by
  apply congrArg (xor (x j))
  apply blockOffset_congr
  intro a
  by_cases ha : a = i
  · subst a
    simp only [pushOutside _ out]
  · rw [Function.update_of_ne ha]

private theorem missing_pair {d : Fin s → ℕ} (hs : 2 < s)
    (e : (i : Fin s) → Fin (d i) → Fin n)
    (dis : ∀ i j, i ≠ j → ∀ u v, e i u ≠ e j v) (a b : Fin n) :
    ∃ i, (∀ k, e i k ≠ a) ∧ (∀ k, e i k ≠ b) := by
  classical
  let owner (j : Fin n) : Fin s :=
    if h : ∃ i, ∃ k, e i k = j then h.choose else ⟨0, by omega⟩
  have owns {i : Fin s} {k : Fin (d i)} (j : Fin n) (he : e i k = j) : owner j = i := by
    have hit : ∃ t, ∃ l, e t l = j := ⟨i,k,he⟩
    simp only [owner, hit, ↓reduceDIte]
    obtain ⟨l,hl⟩ := hit.choose_spec
    by_contra hn
    exact dis _ _ hn l k (hl.trans he.symm)
  let U : Finset (Fin s) := {owner a, owner b}
  have small : U.card ≤ 2 := Finset.card_le_two
  have ne : U ≠ Finset.univ := by
    intro h
    simpa [h] using (lt_of_le_of_lt small hs : U.card < s)
  obtain ⟨i, hi⟩ := Classical.not_forall.mp (fun eqn => ne (Finset.eq_univ_iff_forall.mpr eqn))
  exact ⟨i, fun k h => hi (by simp [U, owns a h]), fun k h => hi (by simp [U, owns b h])⟩

/-- A native phase reading at most two switch coordinates disappears after three or more
disjoint block differences. Its order in the character group is unrestricted. -/
private theorem mixedMulDiff_local_pair {d : Fin s → ℕ} (hs : 2 < s)
    (e : (i : Fin s) → Fin (d i) → Fin n)
    (dis : ∀ i j, i ≠ j → ∀ u v, e i u ≠ e j v) (a b : Fin n) (φ : Bool → Bool → ℂ)
    (unit : ∀ v w, ‖φ v w‖ = 1) (x : Cube n) (h u : SwitchBlocks d) :
    mixedMulDiff s (fun z => φ (translateBlocks e x z a) (translateBlocks e x z b)) h u = 1 := by
  obtain ⟨i,ha,hb⟩ := missing_pair hs e dis a b
  apply mixedMulDiff_missing _ (fun _ => unit _ _) i
  intro z v
  rw [block_outside_update e x z i v a ha, block_outside_update e x z i v b hb]

end HigherPhases

section HigherLifting

variable {n p s t m : ℕ}

private def switchMap (b : Fin p) (label : Fin n → Fin p) (x : Cube n) (i : Fin n) : Fin p :=
  if x i then label i else b

private def rowInput (b : Fin p) (label : Fin n → Fin p) (y : Cube p) (x : Cube n) : Cube n :=
  fun i => y (switchMap b label x i)

private def rowMask (b : Fin p) (slots : Fin s → Fin p) (y : Cube p) : Bool :=
  decide (∀ i, y (slots i) ≠ y b)

private theorem paddedSlots {S : Finset (Fin p)} (hn : S.Nonempty) (hs : S.card ≤ s) :
    ∃ slots : Fin s → Fin p, ∀ i, i ∈ S ↔ ∃ j, slots j = i := by
  classical
  obtain ⟨c, hc⟩ := hn
  let e := S.equivFin.symm
  let slots (i : Fin s) : Fin p := if h : i.val < S.card then (e ⟨i.val,h⟩).val else c
  refine ⟨slots, fun i => ⟨fun hi => ?_, ?_⟩⟩
  · let j := S.equivFin ⟨i,hi⟩
    refine ⟨j.castLE hs, ?_⟩
    change (if h : j.val < S.card then (e ⟨j.val,h⟩).val else c) = i
    split
    · exact congrArg Subtype.val (S.equivFin.symm_apply_apply ⟨i,hi⟩)
    next h => exact False.elim (h j.isLt)
  · rintro ⟨j, rfl⟩
    unfold slots
    split
    · exact (e _).property
    · exact hc

private theorem xorFilter {α : Type*} (S : Finset α) (P : α → Prop) [DecidablePred P]
    (f : α → Bool) :
    finsetXor (S.filter P) f = finsetXor S (fun i => if P i then f i else false) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    have hfilter : j ∉ S.filter P := fun h => hj (Finset.mem_filter.mp h).1
    rw [Finset.filter_insert, finsetXor_insert hj]
    by_cases hp : P j
    · simp only [hp, ↓reduceIte, finsetXor_insert hfilter, ih]
    · simp only [hp, ↓reduceIte, Bool.false_xor, ih]

private theorem xorWitness {α : Type*} {S : Finset α} {f : α → Bool}
    (h : finsetXor S f = true) : ∃ j ∈ S, f j = true := by
  by_contra hn
  have he : finsetXor S f = finsetXor S (fun _ => false) := by
    apply finsetXor_congr rfl
    intro j hj
    cases hh : f j
    · rfl
    · exact False.elim (hn ⟨j, hj, hh⟩)
  simp [he] at h

private theorem monomialDetected (b : Fin p) (y : Fin m → Cube p) (w : Cube m)
    (P : BoolOp p) (hd : HasDegLe s P) (hz : P vZero = false)
    (hc : ∀ x, P (vAdd x vOne) = P x)
    (hit : finsetXor Finset.univ (fun j => w j && P (y j)) = true) :
    ∃ slots : Fin s → Fin p, finsetXor Finset.univ (fun j => w j && rowMask b slots (y j)) = true := by
  classical
  let dif (z : Cube p) : Cube p := fun i => xor (z i) (z b)
  have norm (z : Cube p) : P (dif z) = P z := by
    cases hb : z b
    · exact congrArg P (funext (fun i => by simp [dif, hb]))
    · rw [← hc z]
      exact congrArg P (funext (fun i => by simp [dif, hb, vAdd, vOne]))
  let ok (S : Finset (Fin p)) (j : Fin m) := ∀ i ∈ S, y j i ≠ y j b
  have expand (j : Fin m) : P (y j) = finsetXor Finset.univ
      (fun S : Finset (Fin p) => if ok S j then anfCoeff P S else false) := by
    rw [← norm, ← anf_involution P (dif (y j))]
    have powers : (Finset.univ.filter (fun i => dif (y j) i = true)).powerset =
        Finset.univ.filter (fun S => ok S j) := by
      ext S
      simp only [Finset.mem_powerset, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h i hi
        have he := (Finset.mem_filter.mp (h hi)).2
        intro eqn
        simp [dif, eqn] at he
      · intro h i hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hn := h i hi
        cases h₁ : y j i <;> cases h₂ : y j b <;> simp_all [dif]
    rw [powers, xorFilter]
  let term (j : Fin m) (S : Finset (Fin p)) := w j && (if ok S j then anfCoeff P S else false)
  have hit' : finsetXor Finset.univ (fun S => finsetXor Finset.univ (fun j => term j S)) = true := by
    rw [← finsetXor_comm]
    simpa only [term, finsetXor_and_const_left, ← expand] using hit
  obtain ⟨S, _, hS⟩ := xorWitness hit'
  have active : anfCoeff P S = true := by
    obtain ⟨j, _, hj⟩ := xorWitness hS
    by_cases h : ok S j <;> simp [term, h] at hj
    exact hj.2
  have hn : S.Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    have h0 : indSet (∅ : Finset (Fin p)) = vZero := by funext i; simp [indSet, vZero]
    simp [he, anfCoeff, h0, hz] at active
  obtain ⟨slots, rangeEq⟩ := paddedSlots hn (hd S active)
  refine ⟨slots, ?_⟩
  refine Eq.trans ?_ hS
  apply finsetXor_congr rfl
  intro j _
  have ho : ok S j ↔ ∀ i, y j (slots i) ≠ y j b := by
    constructor
    · exact fun h i => h _ ((rangeEq _).mpr ⟨i,rfl⟩)
    · intro h i hi
      obtain ⟨v,rfl⟩ := (rangeEq i).mp hi
      exact h v
  by_cases h : ok S j
  · simp [term, h, active, rowMask, ho.mp h]
  · have off : rowMask b slots (y j) = false := decide_eq_false (fun hv => h (ho.mpr hv))
    simp only [term, h, ↓reduceIte, off]

private def coeffs (χ : Cube m) (tag : Fin m → Cube t) (mask : Cube m) : Cube t :=
  fun h => finsetXor Finset.univ (fun j => (χ j && tag j h) && mask j)

private def changeTable (tag : Fin m → Cube t) (y : Fin m → Cube p)
    (E : Fin t → BoolOp p) : Cube m :=
  fun j => finsetXor Finset.univ (fun h => tag j h && E h (y j))

private theorem detectSlots (b : Fin p) (tag : Fin m → Cube t) (y : Fin m → Cube p)
    (E : Fin t → BoolOp p) (hE : ∀ h, HasDegLe s (E h) ∧ E h vZero = false ∧
      ∀ z, E h (vAdd z vOne) = E h z)
    (χ : Cube m) (det : dotF2 χ (changeTable tag y E) = true) :
    ∃ slots : Fin s → Fin p, ∃ h, coeffs χ tag (fun j => rowMask b slots (y j)) h = true := by
  have det' : finsetXor Finset.univ (fun h => finsetXor Finset.univ
      (fun j => (χ j && tag j h) && E h (y j))) = true := by
    rw [finsetXor_comm]
    simpa only [Bool.and_assoc, finsetXor_and_const_left] using
      (show finsetXor Finset.univ (fun j => χ j && finsetXor Finset.univ
        (fun h => tag j h && E h (y j))) = true from det)
  obtain ⟨h, _, hh⟩ := xorWitness det'
  obtain ⟨slots, hs⟩ := monomialDetected b y (fun j => χ j && tag j h) (E h)
    (hE h).1 (hE h).2.1 (hE h).2.2 hh
  exact ⟨slots,h,hs⟩

private def polarCombination (lam : Cube t) (V : Fin t → BoolOp n) (x : Fin s → Cube n) : Bool :=
  finsetXor Finset.univ (fun h => lam h && polar s (V h) x)

private theorem combinationML (lam : Cube t) (V : Fin t → BoolOp n)
    (hd : ∀ h, HasDegLe s (V h)) : IsMultilinearForm (polarCombination (s := s) lam V) := by
  refine multilinear_finsetXor Finset.univ (fun h xs => lam h && polar s (V h) xs) ?_
  intro h _
  cases lam h
  · simp [IsMultilinearForm]
  · simpa using polar_isMultilinear s (V h) (hd h)

private def switchTable (P : Fin m → BoolOp n) (y : Fin m → Cube p) (b : Fin p)
    (label : Fin n → Fin p) (x : Cube n) : Cube m := fun j => P j (rowInput b label (y j) x)

private theorem iterWeighted (k : ℕ) (v : Fin k → Cube n) (P : Fin m → BoolOp n)
    (w : Cube m) (x : Cube n) :
    iterDiff k v (fun z => dotF2 w (fun j => P j z)) x =
      finsetXor Finset.univ (fun j => w j && iterDiff k v (P j) x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [iterDiff, rawDiff, ih, ← finsetXor_xor]
    apply finsetXor_congr rfl
    intro j _
    cases w j <;> simp

private theorem iterAffine {k : ℕ} (v : Fin k → Cube n) (A L : Cube n → Cube m)
    (h : ∀ x u, A (vAdd x u) = vAdd (A x) (L u)) (f : BoolOp m) (x : Cube n) :
    iterDiff k v (fun z => f (A z)) x = iterDiff k (fun i => L (v i)) f (A x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [iterDiff, rawDiff, ih, h]

private theorem phaseDerivative {d : Fin s → ℕ} (e : (i : Fin s) → Fin (d i) → Fin n)
    (b : Fin p) (slots : Fin s → Fin p) (label : Fin n → Fin p)
    (assigned : ∀ i j, label (e i j) = slots i)
    (P : Fin m → BoolOp n) (V : Fin t → BoolOp n) (tag : Fin m → Cube t)
    (y : Fin m → Cube p) (χ : Cube m) (deg : ∀ j, HasDegLe s (P j))
    (top : ∀ j v, polar s (P j) v = polarCombination (tag j) V v)
    (h : SwitchBlocks d) (x : Cube n) :
    iterDiff s (fun i => pushBits (e i) (h i))
      (fun z => dotF2 χ (switchTable P y b label z)) x =
      restrictTensor (polarCombination (coeffs χ tag (fun j => rowMask b slots (y j))) V) e h := by
  classical
  let v (i : Fin s) := pushBits (e i) (h i)
  let mask (j : Fin m) := rowMask b slots (y j)
  have each (j : Fin m) :
      iterDiff s v (fun z => P j (rowInput b label (y j) z)) x =
        (mask j && polar s (P j) v) := by
    let A := rowInput b label (y j)
    let L (u : Cube n) : Cube n := fun i => (xor (y j (label i)) (y j b)) && u i
    have aff (z u : Cube n) : A (vAdd z u) = vAdd (A z) (L u) := by
      funext i
      have toggle (g : Bool → Bool) (a c : Bool) :
          g (xor a c) = xor (g a) ((xor (g true) (g false)) && c) := by
        cases a <;> cases c <;>
          simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true] <;>
          cases g false <;> cases g true <;> rfl
      exact toggle (fun on => y j (if on then label i else b)) (z i) (u i)
    have scale (i : Fin s) : L (v i) = if y j (slots i) ≠ y j b then v i else vZero := by
      funext k
      by_cases hk : ∃ z, e i z = k
      · obtain ⟨z,rfl⟩ := hk
        have bit (a c w : Bool) : ((xor a c) && w) = (if a ≠ c then w else false) := by
          cases a <;> cases c <;> cases w <;> rfl
        change ((xor (y j (label (e i z))) (y j b)) && v i (e i z)) = _
        rw [assigned i z, bit]
        by_cases hb : y j (slots i) ≠ y j b
        · simp [hb]
        · simp [hb, vZero]
      · have hz : v i k = false := pushOutside _ (fun z he => hk ⟨z,he⟩)
        by_cases hb : y j (slots i) ≠ y j b <;> simp [L, hz, hb, vZero]
    rw [iterAffine v A L aff, iterDiff_eq_polar _ (deg j)]
    by_cases hm : ∀ i, y j (slots i) ≠ y j b
    · have on : mask j = true := decide_eq_true hm
      have dirs : (fun i => L (v i)) = v := by
        funext i
        have hsi := scale i
        simp [hm i] at hsi
        exact hsi
      rw [dirs, on, Bool.true_and]
    · obtain ⟨i, hi⟩ := Classical.not_forall.mp hm
      have hz : L (v i) = vZero := by
        have hsi := scale i
        simp [hi] at hsi
        exact hsi
      have off : mask j = false := decide_eq_false hm
      rw [multilinear_zero_at (polar_isMultilinear s _ (deg j)) (x := fun l => L (v l)) hz,
        off, Bool.false_and]
  change iterDiff s v (fun z => dotF2 χ (fun j => P j (rowInput b label (y j) z))) x =
    polarCombination (coeffs χ tag mask) V v
  rw [iterWeighted]
  simp_rw [each, top]
  unfold polarCombination coeffs
  let term (j : Fin m) (i : Fin t) := ((χ j && tag j i) && mask j) && polar s (V i) v
  have transpose : finsetXor Finset.univ (fun j => finsetXor Finset.univ (term j)) =
      finsetXor Finset.univ (fun i => (finsetXor Finset.univ
        (fun j => (χ j && tag j i) && mask j)) && polar s (V i) v) := by
    rw [finsetXor_comm]
    exact finsetXor_congr rfl (fun i _ => finsetXor_and_const_right _ _ _)
  rw [← transpose]
  dsimp only [term]
  apply finsetXor_congr rfl
  intro j _
  cases χ j <;> cases mask j <;> simp

private theorem basisPair (i : Fin t) (v : Cube t) :
    finsetXor Finset.univ (fun h => stdBasis i h && v h) = v i := by
  have he (h : Fin t) : (stdBasis i h && v h) = if h = i then v h else false := by
    by_cases hh : h = i <;> simp [stdBasis, hh]
  simp only [he, finsetXor_ite_eq, Finset.mem_univ, ↓reduceIte]

private abbrev cyclicUnion {I J : Type*} (N : I → ℕ) (M : J → ℕ) : I ⊕ J → ℕ := Sum.elim N M

private instance cyclicUnion_neZero {I J : Type*} {N : I → ℕ} {M : J → ℕ}
    [hN : ∀ i, NeZero (N i)] [hM : ∀ j, NeZero (M j)] (z : I ⊕ J) :
    NeZero (cyclicUnion N M z) := by cases z with
    | inl i => exact hN i
    | inr j => exact hM j

private def joinValues {I J : Type*} {N : I → ℕ} {M : J → ℕ}
    (v : (i : I) → ZMod (N i)) (w : (j : J) → ZMod (M j)) :
    (z : I ⊕ J) → ZMod (cyclicUnion N M z)
  | .inl i => v i
  | .inr j => w j

private theorem joinValues_eq {I J : Type*} {N : I → ℕ} {M : J → ℕ}
    {v v' : (i : I) → ZMod (N i)} {w w' : (j : J) → ZMod (M j)} :
    joinValues v w = joinValues v' w' ↔ v = v' ∧ w = w' := by
  constructor
  · intro h
    exact ⟨funext (fun i => congrFun h (.inl i)), funext (fun j => congrFun h (.inr j))⟩
  · rintro ⟨rfl,rfl⟩; rfl

private theorem char_join {I J : Type*} [Fintype I] [Fintype J]
    {N : I → ℕ} {M : J → ℕ} [∀ i, NeZero (N i)] [∀ j, NeZero (M j)]
    (χ : (z : I ⊕ J) → ZMod (cyclicUnion N M z))
    (v : (i : I) → ZMod (N i)) (w : (j : J) → ZMod (M j)) :
    tableChar (cyclicUnion N M) χ (joinValues v w) =
      tableChar N (fun i => χ (.inl i)) v * tableChar M (fun j => χ (.inr j)) w := by
  unfold tableChar
  rw [Fintype.prod_sum_type]
  rfl

private def binaryResidue (b : Bool) : ZMod 2 := if b then 1 else 0

private def binaryRow (x : Cube m) (j : Fin m) : ZMod 2 := binaryResidue (x j)

private theorem binaryRow_injective : Function.Injective (binaryRow (m := m)) := by
  intro x y h
  funext j
  have he := congrFun h j
  change binaryResidue (x j) = binaryResidue (y j) at he
  cases hx : x j <;> cases hy : y j <;> simp_all [binaryResidue]

private theorem signXorProd {α : Type*} (S : Finset α) (f : α → Bool) :
    (boolSign (finsetXor S f) : ℂ) = ∏ j ∈ S, (boolSign (f j) : ℂ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [boolSign]
  | insert j S hj ih =>
    rw [finsetXor_insert hj, boolSign_xor, Int.cast_mul, ih, Finset.prod_insert hj]

private theorem char_binary (χ : Fin m → ZMod 2) (v : Cube m) :
    tableChar (fun _ : Fin m => 2) χ (binaryRow v) =
      (boolSign (dotF2 (fun j => decide (χ j = 1)) v) : ℂ) := by
  have one (a : ZMod 2) (b : Bool) :
      zeta 2 (a * binaryResidue b) = (boolSign (decide (a = 1) && b) : ℂ) := by
    rcases (show ∀ c : ZMod 2, c = 0 ∨ c = 1 by decide) a with rfl | rfl
    · simp [zeta_zero, boolSign]
    · simpa only [one_mul, decide_true, Bool.true_and, binaryResidue] using zeta_two_bool b
  simp only [tableChar, binaryRow, one, dotF2, signXorProd]

private theorem transferDegree {n d : ℕ} {f g : BoolOp n} (hf : HasDegLe d f)
    (same : ∀ x, g x = f x) : HasDegLe d g :=
  (congrArg (HasDegLe d) (funext same)).mpr hf

private theorem mixed_classical_lift {I : Type*} [Fintype I] [DecidableEq I]
    (s p m t : ℕ) (hs : 2 ≤ s) (ar : DisjointSubtensorARHyp s)
    (N : I → ℕ) [∀ i, NeZero (N i)] (d₀ : ℕ) (b : Fin p) :
    ∃ R : ℕ, ∀ (n : ℕ) (bg : (Fin n → Fin p) → (i : I) → ZMod (N i))
      (P : Fin m → BoolOp n) (row : Fin m → Cube p) (V : Fin t → BoolOp n)
      (tag : Fin m → Cube t) (π₀ : Fin n → Fin p) (E : Fin t → BoolOp p),
      (∀ L, HasDegLe d₀ (fun x => decide (bg (switchMap b L x) = bg π₀))) →
      (∀ {d : Fin s → ℕ} (e : (i : Fin s) → Fin (d i) → Fin n),
        (∀ i j, i ≠ j → ∀ u v, e i u ≠ e j v) →
        ∀ L χ x h u, mixedMulDiff s (fun z => tableChar N χ (bg (switchMap b L (translateBlocks e x z))))
          h u = 1) →
      (∀ j, HasDegLe s (P j)) → (∀ i, HasDegLe s (V i)) →
      (∀ j v, polar s (P j) v = polarCombination (tag j) V v) →
      (∀ lam : Cube t, (∃ i, lam i = true) → ∀ a < R,
        ¬ HasEssentialPRLe a (polarCombination (s := s) lam V)) →
      (∀ i, HasDegLe s (E i) ∧ E i vZero = false ∧ ∀ y, E i (vAdd y vOne) = E i y) →
      ∃ π, bg π = bg π₀ ∧ ∀ j,
        minor (P j) π (row j) = xor (minor (P j) π₀ (row j)) (changeTable tag row E j) := by
  classical
  let D := d₀ + m * s
  let A := 2 ^ s * (D + 2)
  obtain ⟨R,B,hAR⟩ := ar A
  let M := cyclicUnion N (fun _ : Fin m => 2)
  let K := s * B
  refine ⟨R + s * (D + (∏ i, M i) * K), ?_⟩
  intro n bg P row V tag π₀ E degBg kill degP degV top high valid
  let readings (π : Fin n → Fin p) : Cube m := fun j => minor (P j) π (row j)
  let readout (π : Fin n → Fin p) := joinValues (bg π) (binaryRow (readings π))
  let δ := changeTable tag row E
  let target := joinValues (bg π₀) (binaryRow (vAdd (readings π₀) δ))
  have degree (l : Fin n → Fin p) :
      HasDegLe D (fun x => decide (readout (switchMap b l x) = readout π₀)) := by
    have rowDeg (j : Fin m) : HasDegLe s (fun x => readings (switchMap b l x) j) := by
      apply degree_affine_comp (degP j) (rowInput b l (row j))
      intro i
      have eqn (x : Cube n) : rowInput b l (row j) x i =
          (if x i then row j (l i) else row j b) := by
        cases h : x i <;> simp [rowInput, switchMap, h]
      exact transferDegree (degree_unary_input i (row j (l i)) (row j b)) eqn
    have hc := degree_table_agreement (S := fun _ : Fin m => Bool)
      (fun x => readings (switchMap b l x)) (readings π₀) (fun _ => s)
      (fun j => degree_match_bit (rowDeg j) (readings π₀ j))
    have both := degree_mul (degBg l) hc
    have cost : d₀ + (∑ _ : Fin m, s) = D := by
      simp only [D, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [cost] at both
    apply transferDegree both
    intro x
    apply Bool.eq_iff_iff.mpr
    simp only [mulF, Bool.and_eq_true, decide_eq_true_eq, readout, joinValues_eq,
      binaryRow_injective.eq_iff]
  obtain ⟨π,hit⟩ := mixed_switch_lift M D K readout b π₀ target degree (by
    intro χ detect U l used
    let χ₀ (i : I) := χ (.inl i)
    let χ₁ (j : Fin m) : ZMod 2 := χ (.inr j)
    let w : Cube m := fun j => decide (χ₁ j = 1)
    have diff : target - readout π₀ = joinValues (N := N) 0 (binaryRow δ) := by
      funext i
      cases i with
      | inl i => exact sub_self _
      | inr j =>
        change binaryResidue (xor (readings π₀ j) (δ j)) - binaryResidue (readings π₀ j) =
          binaryResidue (δ j)
        cases readings π₀ j <;> cases δ j <;> decide
    have det : dotF2 w δ = true := by
      cases he : dotF2 w δ
      · exfalso
        apply detect
        rw [diff, char_join χ 0 (binaryRow δ)]
        change tableChar N χ₀ 0 * tableChar (fun _ => 2) χ₁ (binaryRow δ) = 1
        rw [tableChar_zero N χ₀, one_mul, char_binary]
        change (boolSign (dotF2 w δ) : ℂ) = 1
        simp [he, boolSign]
      · rfl
    obtain ⟨slots,hn⟩ := detectSlots b tag row E valid w det
    let lam := coeffs w tag (fun j => rowMask b slots (row j))
    let T := polarCombination (s := s) lam V
    have ml : IsMultilinearForm T := combinationML lam V degV
    have rank : ∀ a < R + s * U.card, ¬ HasEssentialPRLe a T := fun a ha =>
      high lam hn a (ha.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_left s used) R))
    obtain ⟨d,e,hd,_,outside,dis,ar'⟩ := freshBlocks (A := A) (R := R) (B := B) hs hAR U T ml rank
    obtain ⟨W,l',sub,sz,old,assigned⟩ := putLabels e outside dis l slots hd
    refine ⟨W,l',sub,sz,old,fun L agree => ?_⟩
    refine block_character_small (D := D) (by omega : 0 < s) e
      (fun v => tableChar M χ (readout (switchMap b L v))) (restrictTensor T e) ?_ ar'
    intro x h u
    let F := fun x => dotF2 w (switchTable P row b L x)
    have char (v : Cube n) : tableChar M χ (readout (switchMap b L v)) =
        tableChar N χ₀ (bg (switchMap b L v)) * (boolSign (F v) : ℂ) := by
      exact (char_join χ (bg (switchMap b L v)) (binaryRow (readings (switchMap b L v)))).trans
        (congrArg (tableChar N χ₀ (bg (switchMap b L v)) * ·) (char_binary χ₁ _))
    simp only [char, mixedMulDiff_mul, kill e dis L χ₀ x h u, one_mul, complex_bool_diff]
    apply congrArg (fun b => (boolSign b : ℂ))
    rw [show mixedBooleanDiff s (fun z => F (translateBlocks e x z)) h u =
      iterDiff s (fun i => pushBits (e i) (h i)) F (translateBlocks e x u) from
      mixedShift (fun i => pushBits (e i)) (fun i => pushLinear (e i)) F x h u]
    exact phaseDerivative e b slots L (assigned L agree) P V tag row w degP top h _)
  have he := joinValues_eq.mp hit
  exact ⟨π, he.1, congrFun (binaryRow_injective he.2)⟩

end HigherLifting

section Background

variable {n p g a : ℕ}

private theorem embed_uniform (G : Type) [AddCommGroup G] [Fintype G] (g : ℕ)
    (powCard : ∃ e : ℕ, Fintype.card G = 2 ^ e) (bound : Fintype.card G ≤ g) :
    ∃ F : G →+ (Fin g → ZMod (2 ^ g)), Function.Injective F := by
  classical
  obtain ⟨e,he⟩ := powCard
  have hge : e ≤ g := Nat.lt_two_pow_self.le.trans (he ▸ bound)
  obtain ⟨k,A,hk,hA⟩ := finite_abelian_two_group_embed G e he
  obtain ⟨i,hi⟩ := embedCyclic (Nat.pow_dvd_pow 2 hge)
  let coord (x : G) (j : Fin g) : ZMod (2 ^ g) := if h : j.val < k then i (A x ⟨j.val,h⟩) else 0
  let F : G →+ (Fin g → ZMod (2 ^ g)) :=
    { toFun := coord
      map_zero' := by funext j; by_cases h : j.val < k <;> simp [coord, h]
      map_add' := by intro x y; funext j; by_cases h : j.val < k <;> simp [coord, h] }
  refine ⟨F, fun x y h => hA (funext fun j => hi ?_)⟩
  have hh := congrFun h (j.castLE (hk.trans hge))
  simpa [F, coord, j.isLt] using hh

private abbrev NativeIndex (p g a : ℕ) := (Fin g × Cube p) ⊕ (Fin a × Cube p)

private abbrev nativeMod (p g a : ℕ) : NativeIndex p g a → ℕ :=
  cyclicUnion (fun _ => 2 ^ g) (fun _ => 4)

private def nativeRead (w : Fin n → Fin g → ZMod (2 ^ g)) (R : Fin a → Mod4Quad n)
    (π : Fin n → Fin p) : (j : NativeIndex p g a) → ZMod (nativeMod p g a j) :=
  joinValues
    (fun z : Fin g × Cube p => ∑ i, if z.2 (π i) then w i z.1 else 0)
    (fun z : Fin a × Cube p => ∑ i : QuadTerms n,
      if quadMon (fun j => z.2 (π j)) i then quadWeight (R z.1) (parityOp p z.2) i else 0)

private def backgroundCost (p g a : ℕ) (i : NativeIndex p g a) : ℕ :=
  i.elim (fun _ => ∑ j : Fin g, 2 ^ j.val) (fun _ => 6)

private theorem row_input_eq (b : Fin p) (L : Fin n → Fin p) (y : Cube p) (x : Cube n) :
    (fun i => y (switchMap b L x i)) = mixedSwitchInput (fun _ => b) L y x := by
  funext i
  cases h : x i <;> simp [switchMap, mixedSwitchInput, h]

private theorem nativeDegree (w : Fin n → Fin g → ZMod (2 ^ g)) (R : Fin a → Mod4Quad n)
    (b : Fin p) (L π₀ : Fin n → Fin p) :
    HasDegLe (∑ j, backgroundCost p g a j)
      (fun x => decide (nativeRead w R (switchMap b L x) = nativeRead w R π₀)) := by
  classical
  apply degree_table_agreement
  intro j
  cases j with
  | inl z =>
    obtain ⟨i,y⟩ := z
    let t : ZMod (2 ^ g) := ∑ j, if y (π₀ j) then w j i else 0
    apply transferDegree (degree_cyclic_group_row g (fun j => w j i) (fun _ => b) L y t)
    intro x
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    change ((∑ j, if y (switchMap b L x j) then w j i else 0) = t) ↔ _
    have row (j : Fin n) : y (switchMap b L x j) = mixedSwitchInput (fun _ => b) L y x j :=
      congrFun (row_input_eq b L y x) j
    simp only [row]
  | inr z =>
    obtain ⟨i,y⟩ := z
    let u := parityOp p y
    let base : Cube n := fun j => y (π₀ j)
    apply transferDegree (degree_mod4_row (R i) (fun _ => b) L y u ((R i).eval base u))
    intro x
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    change ((∑ k, if quadMon (fun j => y (switchMap b L x j)) k then quadWeight (R i) u k else 0) =
      ∑ k, if quadMon base k then quadWeight (R i) u k else 0) ↔ _
    rw [row_input_eq, quadTerms_eval, quadTerms_eval, add_right_inj]

private theorem diff_prod_one {α : Type*} [Fintype α] {s : ℕ} {d : Fin s → ℕ}
    (f : α → SwitchBlocks d → ℂ) (h u : SwitchBlocks d)
    (hf : ∀ i, mixedMulDiff s (f i) h u = 1) :
    mixedMulDiff s (fun z => ∏ i, f i z) h u = 1 := by
  exact (mixedMulDiff_prod Finset.univ f h u).trans (by simp only [hf, Finset.prod_const_one])

private theorem nativeDiff {s : ℕ} (hs : 2 < s) (w : Fin n → Fin g → ZMod (2 ^ g))
    (R : Fin a → Mod4Quad n) (b : Fin p) {d : Fin s → ℕ}
    (e : (i : Fin s) → Fin (d i) → Fin n) (dis : ∀ i j, i ≠ j → ∀ u v, e i u ≠ e j v)
    (L : Fin n → Fin p) (χ : (i : NativeIndex p g a) → ZMod (nativeMod p g a i))
    (x : Cube n) (h u : SwitchBlocks d) :
    mixedMulDiff s (fun z => tableChar (nativeMod p g a) χ
      (nativeRead w R (switchMap b L (translateBlocks e x z)))) h u = 1 := by
  classical
  simp only [nativeRead, nativeMod, char_join]
  simp only [tableChar, mixedMulDiff_mul]
  refine (congrArg₂ (· * ·) ?_ ?_).trans (one_mul (1 : ℂ))
  · apply diff_prod_one
    rintro ⟨i,y⟩
    let c : ZMod (2 ^ g) := χ (.inl (i,y))
    have hfac : (fun z => zeta (2 ^ g) (c *
        ∑ j, if y (switchMap b L (translateBlocks e x z) j) then w j i else 0)) =
        (fun z => ∏ j, zeta (2 ^ g) (c *
          if y (switchMap b L (translateBlocks e x z) j) then w j i else 0)) := by
      funext z
      rw [Finset.mul_sum, zeta_sum]
    change mixedMulDiff s (fun z => zeta (2 ^ g) (c *
      ∑ j, if y (switchMap b L (translateBlocks e x z) j) then w j i else 0)) h u = 1
    rw [hfac]
    apply diff_prod_one
    intro j
    let φ (v : Bool) (_ : Bool) : ℂ :=
      zeta (2 ^ g) (c * (if y (if v then L j else b) then w j i else 0))
    exact mixedMulDiff_local_pair hs e dis j j φ (fun _ _ => norm_zeta ..) x h u
  · apply diff_prod_one
    rintro ⟨i,y⟩
    let c : ZMod 4 := χ (.inr (i,y))
    have hfac : (fun z => zeta 4 (c *
        ∑ j, if quadMon (fun k => y (switchMap b L (translateBlocks e x z) k)) j then
          quadWeight (R i) (parityOp p y) j else 0)) =
        (fun z => ∏ j, zeta 4 (c *
          if quadMon (fun k => y (switchMap b L (translateBlocks e x z) k)) j then
            quadWeight (R i) (parityOp p y) j else 0)) := by
      funext z
      rw [Finset.mul_sum, zeta_sum]
    change mixedMulDiff s (fun z => zeta 4 (c *
      ∑ j, if quadMon (fun k => y (switchMap b L (translateBlocks e x z) k)) j then
        quadWeight (R i) (parityOp p y) j else 0)) h u = 1
    rw [hfac]
    apply diff_prod_one
    intro j
    cases j with
    | inl k =>
      let φ (v : Bool) (_ : Bool) : ℂ :=
        zeta 4 (c * (if y (if v then L k else b) then quadWeight (R i) (parityOp p y) (.inl k) else 0))
      exact mixedMulDiff_local_pair hs e dis k k φ (fun _ _ => norm_zeta ..) x h u
    | inr ij =>
      let φ (v v' : Bool) : ℂ := zeta 4 (c *
        (if y (if v then L ij.1 else b) && y (if v' then L ij.2 else b) then quadWeight (R i) (parityOp p y) (.inr ij) else 0))
      exact mixedMulDiff_local_pair hs e dis ij.1 ij.2 φ (fun _ _ => norm_zeta ..) x h u

private theorem unpack_native {G : Type} [AddCommGroup G] (F : G →+ (Fin g → ZMod (2 ^ g)))
    (inj : Function.Injective F) (w : Fin n → G) (wA : G) (R : Fin a → Mod4Quad n)
    (π π₀ : Fin n → Fin p) (hit : nativeRead (fun j => F (w j)) R π = nativeRead (fun j => F (w j)) R π₀) :
    (∀ y : Cube p, (∑ i, if y (π i) then w i else 0) + (if parityOp p y then wA else 0) =
        (∑ i, if y (π₀ i) then w i else 0) + (if parityOp p y then wA else 0)) ∧
    ∀ i y, (R i).eval (fun j => y (π j)) (parityOp p y) =
      (R i).eval (fun j => y (π₀ j)) (parityOp p y) := by
  classical
  constructor
  · intro y
    apply congrArg (· + (if parityOp p y then wA else 0))
    apply inj
    funext i
    have e := congrFun hit (.inl (i,y))
    have row (π' : Fin n → Fin p) : F (∑ j, if y (π' j) then w j else 0) i =
        ∑ j, if y (π' j) then F (w j) i else 0 := by
      rw [map_sum, Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro j _
      cases h : y (π' j) <;> simp
    rw [row, row]
    exact e
  · intro i y
    rw [quadTerms_eval, quadTerms_eval]
    apply congrArg (fun t : ZMod 4 => (if parityOp p y then (R i).linAnchor else 0) + t)
    exact congrFun hit (.inr (i,y))

end Background

private theorem higherAnchoredLift {L : Type} [Fintype L] [DecidableEq L]
    (s r g a t : ℕ) (hs : 2 < s) (b : Fin r) (ar : DisjointSubtensorARHyp s) :
    ∃ Rk : ℕ, ∀ (n : ℕ) (G : Type) [AddCommGroup G] [Fintype G],
      (∃ e : ℕ, Fintype.card G = 2 ^ e) → Fintype.card G ≤ g →
      ∀ (w : Fin n → G) (wA : G) (R : Fin a → Mod4Quad n)
        (low : L → AnchoredOp n) (V : Fin t → AnchoredOp n),
      (∀ j, IsNormAnchoredDegLe (s - 1) (low j)) → (∀ j, IsNormAnchoredDegLe s (V j)) →
      (∀ lam : Cube t, (∃ h, lam h = true) → ∀ rk < Rk,
        ¬ HasEssentialPRLe rk (fun z => finsetXor Finset.univ (fun j => lam j && polar s (ordSlice (V j)) z))) →
      ∀ (π₀ : Fin n → Fin r) (E : Fin t → BoolOp r),
      (∀ j, HasDegLe s (E j) ∧ E j vZero = false ∧ ∀ y, E j (vAdd y vOne) = E j y) →
      ∃ π : Fin n → Fin r,
        (∀ y : Cube r, (∑ i, if y (π i) then w i else 0) + (if parityOp r y then wA else 0) =
          (∑ i, if y (π₀ i) then w i else 0) + (if parityOp r y then wA else 0)) ∧
        (∀ j y, (R j).eval (fun i => y (π i)) (parityOp r y) =
          (R j).eval (fun i => y (π₀ i)) (parityOp r y)) ∧
        (∀ j y, low j (fun i => y (π i)) (parityOp r y) =
          low j (fun i => y (π₀ i)) (parityOp r y)) ∧
        (∀ j y, V j (fun i => y (π i)) (parityOp r y) =
          xor (V j (fun i => y (π₀ i)) (parityOp r y)) (E j y)) := by
  classical
  let J := (L ⊕ Fin t) × Cube r
  let key := Fintype.equivFin J
  let kind (j : Fin (Fintype.card J)) := (key.symm j).1
  let row (j : Fin (Fintype.card J)) := (key.symm j).2
  let tag (j : Fin (Fintype.card J)) : Cube t := (kind j).elim (fun _ => vZero) stdBasis
  obtain ⟨Rk,lift⟩ := mixed_classical_lift s r (Fintype.card J) t hs.le ar (nativeMod r g a)
    (∑ i, backgroundCost r g a i) b
  refine ⟨Rk, ?_⟩
  intro n G _ _ hg hbound w wA R low V hlow hV high π₀ E hE
  obtain ⟨F,inj⟩ := embed_uniform G g hg hbound
  let bg := nativeRead (p := r) (fun i => F (w i)) R
  let P (j : Fin (Fintype.card J)) (x : Cube n) :=
    ((kind j).elim low V) x (parityOp r (row j))
  let ordinary (i : Fin t) := ordSlice (V i)
  have deg (j) : HasDegLe s (P j) := by
    cases hj : kind j with
    | inl i =>
      simpa [P, hj] using
        degree_mono (degree_fixed_anchor (hlow i) (parityOp r (row j))) (Nat.sub_le s 1)
    | inr i =>
      simpa [P, hj] using degree_fixed_anchor (hV i) (parityOp r (row j))
  have top (j) (v : Fin s → Cube n) : polar s (P j) v = polarCombination (tag j) ordinary v := by
    cases hj : kind j with
    | inl i =>
      simp only [P, tag, hj, Sum.elim_inl, polarCombination, vZero, Bool.false_and, finsetXor_false]
      exact polar_eq_false_of_deg_lt (degree_fixed_anchor (hlow i) _) (by omega) v
    | inr i =>
      calc
        polar s (P j) v = polar s (ordSlice (V i)) v := by
          simpa only [P, hj, Sum.elim_inr] using
            polar_fixed_anchor (by omega : 0 < s) (hV i) (parityOp r (row j)) v
        _ = _ := by
          simpa only [tag, hj, Sum.elim_inr, polarCombination, ordinary] using
            (basisPair i (fun h => polar s (ordSlice (V h)) v)).symm
  obtain ⟨π,hbg,hrows⟩ := lift n bg P row ordinary tag π₀ E
    (fun l => nativeDegree (fun i => F (w i)) R b l π₀)
    (fun {d} e dis => nativeDiff (d := d) hs (fun i => F (w i)) R b e dis)
    deg (fun j => degree_fixed_anchor (hV j) false) top high hE
  obtain ⟨hgroup,hquad⟩ := unpack_native F inj w wA R π π₀ hbg
  refine ⟨π,hgroup,hquad,?_,?_⟩
  · intro j y
    simpa [P, kind, tag, row, minor, changeTable, vZero] using hrows (key (.inl j,y))
  · intro j y
    simpa [P, kind, tag, row, minor, changeTable, basisPair] using hrows (key (.inr j,y))

theorem lem_mixed_lift3 : LemMixedLift3Stmt := by
  intro ar r g aR aQ aC hr _
  exact higherAnchoredLift (L := Fin aQ) 3 r g aR aC (by decide) ⟨0, by omega⟩ ar

theorem lem_mixed_lift4 : LemMixedLift4Stmt := by
  intro ar r g aR aQ aC aF hr _
  obtain ⟨rk,lift⟩ := higherAnchoredLift (L := Fin aQ ⊕ Fin aC) 4 r g aR aF (by decide)
    ⟨0, by omega⟩ ar
  refine ⟨rk, ?_⟩
  intro n G _ _ hg hc w wA R Q C F hQ hC hF high π₀ E hE
  let low := Sum.elim Q C
  have hlow (j : Fin aQ ⊕ Fin aC) : IsNormAnchoredDegLe 3 (low j) := by
    cases j with
    | inl i => exact ⟨(hQ i).1, degree_mono (hQ i).2 (by decide)⟩
    | inr i => exact hC i
  obtain ⟨π,hg',hr',hl,hf⟩ := lift n G hg hc w wA R low F hlow hF high π₀ E hE
  exact ⟨π,hg',hr',fun i => hl (.inl i),fun i => hl (.inr i),hf⟩

section Rectangles

variable {n p q : ℕ}

private def alternSum {H : Type*} [AddCommGroup H] (f : Bool → Bool → H) : H :=
  f true true - f false true - f true false + f false false

private def alternRatio (f : Bool → Bool → ℂ) : ℂ :=
  (f true true / f false true) / (f true false / f false false)

private theorem ratio_prod {α : Type*} (S : Finset α) (f : α → Bool → Bool → ℂ) :
    alternRatio (fun a b => ∏ i ∈ S, f i a b) = ∏ i ∈ S, alternRatio (f i) := by
  simp only [alternRatio, Finset.prod_div_distrib]

private theorem ratio_mul (f g : Bool → Bool → ℂ) :
    alternRatio (fun i j => f i j * g i j) = alternRatio f * alternRatio g := by
  simp only [alternRatio, div_eq_mul_inv, mul_inv_rev]
  ring

private theorem ratio_zeta (N : ℕ) [NeZero N] (f : Bool → Bool → ZMod N) :
    alternRatio (fun i j => zeta N (f i j)) = zeta N (alternSum f) := by
  simp only [alternRatio, alternSum, zeta, sub_eq_add_neg, AddChar.map_add_eq_mul,
    AddChar.map_neg_eq_inv, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

private theorem altSum_sum {H α : Type*} [AddCommGroup H] (S : Finset α) (f : α → Bool → Bool → H) :
    alternSum (fun a b => ∑ i ∈ S, f i a b) = ∑ i ∈ S, alternSum (f i) := by
  simp only [alternSum, Finset.sum_add_distrib, Finset.sum_sub_distrib]

private theorem altSum_scale (m : ZMod 4) (f : Bool → Bool → ZMod 4) :
    alternSum (fun a b => m * f a b) = m * alternSum f := by simp [alternSum, mul_add, mul_sub]

private theorem frozen_cube_constant {H : Type*} (f : Cube q → H)
    (edges : ∀ x i, f (Function.update x i true) = f (Function.update x i false)) :
    ∀ x, f x = f vZero := by
  classical
  intro x
  let clear (S : Finset (Fin q)) : Cube q := fun i => if i ∈ S then false else x i
  have allS (S : Finset (Fin q)) : f (clear S) = f x := by
    induction S using Finset.induction_on with
    | empty => simp [clear]
    | insert i S hi ih =>
      have h₀ : clear (insert i S) = Function.update (clear S) i false := by
        funext j
        by_cases he : j = i <;> simp [clear, Function.update, he]
      rw [h₀, ← ih]
      have h₁ : Function.update (clear S) i (clear S i) = clear S := Function.update_eq_self ..
      cases he : clear S i
      · exact congrArg f (by simpa only [he] using h₁)
      · rw [← edges, ← he, h₁]
  have eqZero : clear Finset.univ = vZero := by funext i; simp [clear, vZero]
  exact (allS Finset.univ).symm.trans (congrArg f eqZero)

private def pinGrid {X : Type*} (F : Cube q → Cube q → X) (x y : Cube q) (j k : Fin q) :
    Bool → Bool → X := fun a b => F (Function.update x j a) (Function.update y k b)

private theorem rectangular_factor (F K : Cube q → Cube q → ℂ)
    (hF : ∀ x y, ‖F x y‖ = 1) (hK : ∀ x y, ‖K x y‖ = 1)
    (cross : ∀ x y j k, alternRatio (pinGrid F x y j k) = alternRatio (pinGrid K x y j k)) :
    ∃ f g : Cube q → ℂ, (∀ x, ‖f x‖ = 1) ∧ (∀ y, ‖g y‖ = 1) ∧
      ∀ x y, F x y = f x * g y * K x y := by
  let C (x y : Cube q) := F x y / K x y
  have unit (x y) : ‖C x y‖ = 1 := by simp [C, hF, hK]
  have nz (x y) : C x y ≠ 0 := norm_ne_zero_iff.mp (by rw [unit]; exact one_ne_zero)
  have kn (x y) : K x y ≠ 0 := norm_ne_zero_iff.mp (by rw [hK]; exact one_ne_zero)
  have fnz (x y) : F x y ≠ 0 := norm_ne_zero_iff.mp (by rw [hF]; exact one_ne_zero)
  have edges (x y : Cube q) (j k : Fin q) :
      C (Function.update x j true) (Function.update y k true) /
          C (Function.update x j false) (Function.update y k true) =
      C (Function.update x j true) (Function.update y k false) /
          C (Function.update x j false) (Function.update y k false) := by
    have hc := cross x y j k
    simp only [alternRatio, pinGrid] at hc
    dsimp only [C]
    field_simp [kn, fnz] at hc ⊢
    linear_combination hc
  have horiz (x : Cube q) (j : Fin q) := frozen_cube_constant
    (fun y => C (Function.update x j true) y / C (Function.update x j false) y)
    (fun y k => edges x y j k)
  have allx (y : Cube q) := frozen_cube_constant (fun x => C x y / C x vZero) (by
    intro x j
    have h := horiz x j y
    field_simp [nz] at h ⊢
    linear_combination h)
  refine ⟨fun x => C x vZero, fun y => C vZero y / C vZero vZero,
    fun x => unit x _, fun y => by simp [unit], ?_⟩
  intro x y
  have he := (div_eq_iff (nz x vZero)).mp (allx y x)
  calc
    F x y = C x y * K x y := (div_mul_cancel₀ _ (kn x y)).symm
    _ = _ := by rw [he]; ring

private theorem switchBilinear_rectangle (A : Fin q → Fin q → ZMod 4) (x y : Cube q) (j k : Fin q) :
    alternSum (pinGrid (switchBilinear A) x y j k) = A j k := by
  classical
  have entry (a b : Fin q) : alternSum (fun u v =>
      A a b * b4 (Function.update x j u a) * b4 (Function.update y k v b)) =
      if b = k then (if a = j then A a b else 0) else 0 := by
    by_cases ha : a = j <;> by_cases hb : b = k <;>
      simp [alternSum, Function.update, b4, *]
  change alternSum (fun u v =>
      ∑ b, (∑ a, A a b * b4 (Function.update x j u a)) * b4 (Function.update y k v b)) = A j k
  simp_rw [Finset.sum_mul, altSum_sum, entry]
  simp

private def nativeEntry (R : Mod4Quad n) (i j : Fin n) : ZMod 4 :=
  if i < j then R.quadOrd i j else if j < i then R.quadOrd j i else 0

private theorem entry_mod_two (R : Mod4Quad n) (i j : Fin n) (ij : i ≠ j) :
    odd4 (nativeEntry R i j) = R.ordBinForm ![stdBasis i, stdBasis j] := by
  classical
  have ce : (if i < j then R.quadOrd i j else R.quadOrd j i) = nativeEntry R i j := by
    rcases lt_or_gt_of_ne ij with h | h
    · simp [nativeEntry, h]
    · simp [nativeEntry, h, h.not_gt]
  have he (v : Fin n × Fin n) :
      (decide (v.1 ≠ v.2) &&
          decide ((if v.1 < v.2 then R.quadOrd v.1 v.2 else R.quadOrd v.2 v.1).val % 2 = 1) &&
          stdBasis i v.1 && stdBasis j v.2) =
        if v = (i,j) then odd4 (nativeEntry R i j) else false := by
    obtain ⟨u,v⟩ := v
    by_cases hu : u = i
    · subst u
      by_cases hv : v = j
      · subst v; simp [stdBasis, ij, ce, odd4]
      · simp [stdBasis, hv]
    · simp [stdBasis, hu]
  change odd4 (nativeEntry R i j) = finsetXor Finset.univ (fun v : Fin n × Fin n =>
    decide (v.1 ≠ v.2) &&
      decide ((if v.1 < v.2 then R.quadOrd v.1 v.2 else R.quadOrd v.2 v.1).val % 2 = 1) &&
      stdBasis i v.1 && stdBasis j v.2)
  simp only [he, finsetXor_ite_eq, Finset.mem_univ, ↓reduceIte]

private def assignGrid (π : Fin n → Fin p) (j k : Fin n) (b i₁ i₂ : Fin p) (u v : Bool) :
    Fin n → Fin p :=
  Function.update (Function.update π j (if u then i₁ else b)) k (if v then i₂ else b)

private theorem native_quad_rectangle (R : Mod4Quad n) (π : Fin n → Fin p)
    (j k : Fin n) (jk : j ≠ k) (b i₁ i₂ : Fin p) (y : Cube p) (u : Bool) :
    alternSum (fun v w => R.eval (fun l => y (assignGrid π j k b i₁ i₂ v w l)) u) =
      nativeEntry R j k * slotProduct b i₁ i₂ y := by
  classical
  let X (v w : Bool) (l : Fin n) := y (assignGrid π j k b i₁ i₂ v w l)
  let coeff (i l : Fin n) := if i < l then R.quadOrd i l else 0
  have unary (l : Fin n) (c : ZMod 4) : alternSum (fun v w => if X v w l then c else 0) = 0 := by
    by_cases hl : l = j <;> by_cases hk : l = k <;> simp [alternSum, X, assignGrid, Function.update, *]
  let base (l : Fin n) := b4 (X false false l)
  let left (l : Fin n) : ZMod 4 := if l = j then slotDifference b i₁ y else 0
  let right (l : Fin n) : ZMod 4 := if l = k then slotDifference b i₂ y else 0
  have step (i : Fin p) (v : Bool) : b4 (y (if v then i else b)) =
      b4 (y b) + slotDifference b i y * b4 v := by
    cases v
    · change b4 (y b) = b4 (y b) + slotDifference b i y * 0
      ring
    · change b4 (y i) = b4 (y b) + (b4 (y i) - b4 (y b)) * 1
      ring
  have value (l : Fin n) (v w : Bool) :
      b4 (X v w l) = base l + left l * b4 v + right l * b4 w := by
    by_cases hj : l = j
    · subst l
      simpa [base, left, right, X, assignGrid, jk] using step i₁ v
    · by_cases hk : l = k
      · subst l
        simpa [base, left, right, X, assignGrid, jk.symm] using step i₂ w
      · simp [base, left, right, X, assignGrid, hj, hk]
  have asProduct (c : ZMod 4) (a b' : Bool) :
      (if a && b' then c else 0) = c * b4 a * b4 b' := by cases a <;> cases b' <;> simp [b4]
  have gate (P Q : Prop) [Decidable P] [Decidable Q] (c a b' : ZMod 4) :
      c * ((if P then a else 0) * (if Q then b' else 0)) =
      (if P ∧ Q then c else 0) * (a * b') := by
    by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]
  have bi (i l : Fin n) : alternSum (fun v w =>
        if X v w i && X v w l then coeff i l else 0) =
      ((if i = j ∧ l = k then coeff i l else 0) +
        (if i = k ∧ l = j then coeff i l else 0)) * slotProduct b i₁ i₂ y := by
    calc
      _ = coeff i l * (left i * right l + right i * left l) := by
        simp only [alternSum, asProduct, value, show b4 true = 1 by rfl, show b4 false = 0 by rfl]
        ring
      _ = _ := by
        rw [mul_add, add_mul, mul_comm (right i) (left l)]
        apply congrArg₂ (· + ·)
        · exact gate (i = j) (l = k) _ _ _
        · dsimp only [left, right, slotProduct]
          simpa only [and_comm (a := l = j) (b := i = k)] using
            gate (l = j) (i = k) (coeff i l) (slotDifference b i₁ y) (slotDifference b i₂ y)
  have eval' (v w : Bool) : R.eval (X v w) u = (if u then R.linAnchor else 0) +
      (∑ l, if X v w l then quadWeight R u (.inl l) else 0) +
      (∑ i, ∑ l, if X v w i && X v w l then coeff i l else 0) := by
    rw [quadTerms_eval, Fintype.sum_sum_type, Fintype.sum_prod_type, ← add_assoc]
    rfl
  have add (f g : Bool → Bool → ZMod 4) :
      alternSum (fun a b => f a b + g a b) = alternSum f + alternSum g := by unfold alternSum; ring
  change alternSum (fun v w => R.eval (X v w) u) = _
  simp_rw [eval', add, altSum_sum, unary, bi]
  have cv : coeff j k + coeff k j = nativeEntry R j k := by
    rcases lt_or_gt_of_ne jk with hj | hk
    · simp [coeff, nativeEntry, hj, hj.not_gt]
    · simp [coeff, nativeEntry, hk, hk.not_gt]
  simp [alternSum, Finset.sum_add_distrib, ← Finset.sum_mul, ite_and, Finset.sum_ite_irrel, cv]

private theorem difference_parity {r : ℕ} (b i j : Fin r) (y : Cube r) :
    odd4 (slotProduct b i j y) = decide (y i ≠ y b ∧ y j ≠ y b) := by
  unfold slotProduct slotDifference
  cases y i <;> cases y j <;> cases y b <;> decide

private theorem classical_quad_rectangle {Q : AnchoredOp n} (deg : IsNormAnchoredDegLe 2 Q)
    (π : Fin n → Fin p) (j k : Fin n) (jk : j ≠ k) (b i₁ i₂ : Fin p) (y : Cube p) (u : Bool) :
    alternSum (fun v w => twiceBit (Q (fun l => y (assignGrid π j k b i₁ i₂ v w l)) u)) =
      twiceBit (odd4 (slotProduct b i₁ i₂ y) && polar 2 (ordSlice Q) ![stdBasis j, stdBasis k]) := by
  let X (v w : Bool) (l : Fin n) := y (assignGrid π j k b i₁ i₂ v w l)
  let f : BoolOp n := fun z => Q z u
  let d₁ : Cube n := if y i₁ = y b then vZero else stdBasis j
  let d₂ : Cube n := if y i₂ = y b then vZero else stdBasis k
  have edge₁ (w) : vAdd (X false w) d₁ = X true w := by
    have kj : k ≠ j := jk.symm
    funext l
    by_cases hl : l = j <;> by_cases hk : l = k <;> cases h₁ : y i₁ <;> cases hb : y b <;>
      simp [X, d₁, assignGrid, Function.update, vAdd, vZero, stdBasis, *]
  have edge₂ (v) : vAdd (X v false) d₂ = X v true := by
    funext l
    by_cases hl : l = j <;> by_cases hk : l = k <;> cases h₂ : y i₂ <;> cases hb : y b <;>
      simp [X, d₂, assignGrid, Function.update, vAdd, vZero, stdBasis, *]
  have raw := iterDiff_eq_polar (![d₁,d₂] : Fin 2 → Cube n) (degree_fixed_anchor deg u) (X false false)
  change xor (xor (f (vAdd (vAdd (X false false) d₁) d₂)) (f (vAdd (X false false) d₁)))
      (xor (f (vAdd (X false false) d₂)) (f (X false false))) = _ at raw
  rw [edge₁, edge₂, edge₂, polar_fixed_anchor (by decide) deg] at raw
  have law : ∀ a b c d : Bool, twiceBit a - twiceBit b - twiceBit c + twiceBit d =
      twiceBit (xor (xor a c) (xor b d)) := by decide
  change twiceBit (f (X true true)) - twiceBit (f (X false true)) -
      twiceBit (f (X true false)) + twiceBit (f (X false false)) = _
  rw [law, raw]
  by_cases h₁ : y i₁ = y b
  · have zero := multilinear_zero_at (polar_isMultilinear 2 (ordSlice Q) (degree_fixed_anchor deg false))
        (i := (0 : Fin 2)) (x := ![d₁,d₂]) (show d₁ = vZero by simp [d₁,h₁])
    simp only [zero, difference_parity, h₁, ne_self_iff_false, false_and, decide_false, Bool.false_and]
  · by_cases h₂ : y i₂ = y b
    · have zero := multilinear_zero_at (polar_isMultilinear 2 (ordSlice Q) (degree_fixed_anchor deg false))
          (i := (1 : Fin 2)) (x := ![d₁,d₂]) (show d₂ = vZero by simp [d₂,h₂])
      simp only [zero, difference_parity, h₂, ne_self_iff_false, and_false, decide_false, Bool.false_and]
    · rw [difference_parity]
      simp [d₁, d₂, h₁, h₂]

end Rectangles

section QuadraticFrequencies

variable {r aR aQ : ℕ}

private theorem mask_pair {b : Fin r} {S : Finset (Fin r)}
    (hne : S.Nonempty) (hcard : S.card ≤ 2) :
    ∃ i j : Fin r, ∀ y : Cube r, decide (∀ u ∈ S, y u ≠ y b) = odd4 (slotProduct b i j y) := by
  have card := Finset.card_pos.mpr hne
  rcases (show S.card = 1 ∨ S.card = 2 by omega) with one | two
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp one
    exact ⟨i,i,fun y => by simp [difference_parity]⟩
  · obtain ⟨i,j,_,rfl⟩ := Finset.card_eq_two.mp two
    exact ⟨i,j,fun y => by simp [difference_parity]⟩

private def freq (χ : Cube r → ZMod 4) (b i j : Fin r) : ZMod 4 :=
  ∑ y, χ y * slotProduct b i j y

private theorem mod4_detection {b : Fin r} (χ : Cube r → ZMod 4) {E : Cube r → ZMod 4}
    (he : IsValidMod4Change E) (zero : ∀ i j, freq χ b i j = 0) : ∑ y, χ y * E y = 0 := by
  obtain ⟨a,_,ha⟩ := mod4_change_span b he
  simp_rw [ha, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  simpa only [freq, Finset.mul_sum, mul_left_comm (a i j)] using
    congrArg (a i j * ·) (zero i j) |>.trans (mul_zero _)

private theorem odd4_mul : ∀ x y : ZMod 4, odd4 (x * y) = (odd4 x && odd4 y) := by decide

private theorem even_detection {b : Fin r} (χ : Cube r → ZMod 4) {E : BoolOp r}
    (hE : HasDegLe 2 E ∧ E vZero = false ∧ ∀ y, E (vAdd y vOne) = E y)
    (zero : ∀ i j, odd4 (freq χ b i j) = false) : ∑ y, χ y * twiceBit (E y) = 0 := by
  classical
  have expand (y : Cube r) := bitMask_span b E hE.1 hE.2.1 hE.2.2 y
  simp_rw [expand, twiceBit_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro T hT
  obtain ⟨hne,hcard,_⟩ := (Finset.mem_filter.mp hT).2
  obtain ⟨i,j,mask⟩ := mask_pair (b := b) hne hcard
  cases he : anfCoeff E T
  · simp [twiceBit]
  · simp only [Bool.true_and, mask]
    have law : ∀ c d : ZMod 4, c * twiceBit (odd4 d) = twiceBit (odd4 (c * d)) := by decide
    simp_rw [law, ← twiceBit_sum, ← odd4_sum]
    change twiceBit (odd4 (freq χ b i j)) = 0
    rw [zero]; rfl

private theorem joint_detection (b : Fin r) (cR : Fin aR → Cube r → ZMod 4)
    (cQ : Fin aQ → Cube r → ZMod 4) (ER : Fin aR → Cube r → ZMod 4) (EQ : Fin aQ → BoolOp r)
    (hR : ∀ h, IsValidMod4Change (ER h)) (hQ : ∀ l, HasDegLe 2 (EQ l) ∧ EQ l vZero = false ∧
      ∀ y, EQ l (vAdd y vOne) = EQ l y)
    (det : (∑ h, ∑ y, cR h y * ER h y) + (∑ l, ∑ y, cQ l y * twiceBit (EQ l y)) ≠ 0) :
    ∃ i j, (∃ h, freq (cR h) b i j ≠ 0) ∨ (∃ l, odd4 (freq (cQ l) b i j) = true) := by
  by_contra! hn
  apply det
  have h₁ (h : Fin aR) := mod4_detection (cR h) (hR h) (fun i j => (hn i j).1 h)
  have h₂ (l : Fin aQ) := even_detection (cQ l) (hQ l) (fun i j => by
    have h := (hn i j).2 l
    cases he : odd4 (freq (cQ l) b i j) <;> simp_all)
  simp [h₁, h₂]

private def mixedEntry {n : ℕ} (R : Fin aR → Mod4Quad n) (Q : Fin aQ → AnchoredOp n)
    (m : Fin aR → ZMod 4) (v : Fin aQ → ZMod 4) (j k : Fin n) : ZMod 4 :=
  (∑ h, m h * nativeEntry (R h) j k) +
  (∑ l, v l * twiceBit (polar 2 (ordSlice (Q l)) ![stdBasis j,stdBasis k]))

private def jointPolar {n : ℕ} (R : Fin aR → Mod4Quad n) (Q : Fin aQ → AnchoredOp n)
    (α : Cube aR) (β : Cube aQ) (xs : Fin 2 → Cube n) : Bool :=
  xor (finsetXor Finset.univ (fun h => α h && (R h).ordBinForm xs))
      (finsetXor Finset.univ (fun l => β l && polar 2 (ordSlice (Q l)) xs))

private theorem entry_classes {n : ℕ} (R : Fin aR → Mod4Quad n) (Q : Fin aQ → AnchoredOp n)
    (m : Fin aR → ZMod 4) (v : Fin aQ → ZMod 4)
    (hit : (∃ h, m h ≠ 0) ∨ (∃ l, odd4 (v l) = true)) :
    ∃ (α : Cube aR) (β : Cube aQ), ((∃ h, α h = true) ∨ (∃ l, β l = true)) ∧
      ((∀ j k, j ≠ k → odd4 (mixedEntry R Q m v j k) =
        jointPolar R Q α β ![stdBasis j, stdBasis k]) ∨
       (∀ j k, j ≠ k → mixedEntry R Q m v j k =
        twiceBit (jointPolar R Q α β ![stdBasis j, stdBasis k]))) := by
  classical
  by_cases odd : ∃ h, odd4 (m h) = true
  · refine ⟨fun h => odd4 (m h), fun _ => false, Or.inl odd, Or.inl ?_⟩
    intro j k hj
    have law : ∀ (c : ZMod 4) b, odd4 (c * twiceBit b) = false := by decide
    simp only [mixedEntry, jointPolar, odd4_add, odd4_sum, law, odd4_mul, entry_mod_two _ _ _ hj,
      Bool.false_and, finsetXor_false, Bool.xor_false]
  · let α (h : Fin aR) := decide (m h = 2)
    let β (l : Fin aQ) := odd4 (v l)
    have even (h : Fin aR) : odd4 (m h) = false := by
      cases he : odd4 (m h)
      · rfl
      · exact (odd ⟨h,he⟩).elim
    have law₁ : ∀ c a : ZMod 4, odd4 c = false →
        c * a = twiceBit (decide (c = 2) && odd4 a) := by decide
    have law₂ : ∀ (c : ZMod 4) b, c * twiceBit b = twiceBit (odd4 c && b) := by decide
    refine ⟨α, β, ?_, Or.inr ?_⟩
    · rcases hit with ⟨h,mh⟩ | qh
      · have nz : ∀ c : ZMod 4, odd4 c = false → c ≠ 0 → c = 2 := by decide
        exact Or.inl ⟨h, decide_eq_true (nz _ (even h) mh)⟩
      · exact Or.inr qh
    · intro j k hj
      simp only [mixedEntry, jointPolar, α, β, twiceBit_xor, twiceBit_sum,
        law₁ _ _ (even _), law₂, entry_mod_two _ _ _ hj]

end QuadraticFrequencies

section QuadraticTables

variable {n r g aR aQ : ℕ}

private abbrev QuadIndex (r g aR aQ : ℕ) :=
  (Fin g × Cube r) ⊕ ((Fin aR × Cube r) ⊕ (Fin aQ × Cube r))

private abbrev quadMod (r g aR aQ : ℕ) : QuadIndex r g aR aQ → ℕ :=
  cyclicUnion (fun _ => 2 ^ g) (cyclicUnion (fun _ => 4) (fun _ => 4))

private abbrev QFreq (r g aR aQ : ℕ) :=
  (z : QuadIndex r g aR aQ) → ZMod (quadMod r g aR aQ z)

private def joinedQuadTable (G : Fin g × Cube r → ZMod (2 ^ g)) (R : Fin aR → Cube r → ZMod 4)
    (Q : Fin aQ → Cube r → ZMod 4) : QFreq r g aR aQ :=
  joinValues G (joinValues (fun z => R z.1 z.2) (fun z => Q z.1 z.2))

private def groupRead (w : Fin n → Fin g → ZMod (2 ^ g)) (π : Fin n → Fin r)
    (z : Fin g × Cube r) : ZMod (2 ^ g) := ∑ j, if z.2 (π j) then w j z.1 else 0

private def levelTwoRead (w : Fin n → Fin g → ZMod (2 ^ g)) (R : Fin aR → Mod4Quad n)
    (Q : Fin aQ → AnchoredOp n) (π : Fin n → Fin r) : QFreq r g aR aQ :=
  joinedQuadTable (groupRead w π)
    (fun h y => (R h).eval (fun i => y (π i)) (parityOp r y))
    (fun l y => twiceBit (Q l (fun i => y (π i)) (parityOp r y)))

private def cR (χ : QFreq r g aR aQ) (h : Fin aR) (y : Cube r) : ZMod 4 :=
  χ (.inr (.inl (h,y)))

private def cQ (χ : QFreq r g aR aQ) (l : Fin aQ) (y : Cube r) : ZMod 4 :=
  χ (.inr (.inr (l,y)))

private theorem quadCharExpand (χ : QFreq r g aR aQ) (G : Fin g × Cube r → ZMod (2 ^ g))
    (R : Fin aR → Cube r → ZMod 4) (Q : Fin aQ → Cube r → ZMod 4) :
    tableChar (quadMod r g aR aQ) χ (joinedQuadTable G R Q) =
      tableChar (fun _ => 2 ^ g) (fun i => χ (.inl i)) G *
      zeta 4 ((∑ h, ∑ y, cR χ h y * R h y) + (∑ l, ∑ y, cQ χ l y * Q l y)) := by
  unfold joinedQuadTable quadMod
  rw [char_join (N := fun _ : Fin g × Cube r => 2 ^ g)
    (M := cyclicUnion (fun _ : Fin aR × Cube r => 4) (fun _ : Fin aQ × Cube r => 4)) χ G]
  rw [char_join (N := fun _ : Fin aR × Cube r => 4) (M := fun _ : Fin aQ × Cube r => 4)
    (fun z => χ (.inr z))]
  simp only [tableChar, Fintype.prod_prod_type, zeta_add, zeta_sum, cR, cQ]

private def quadCost (r g aR aQ : ℕ) : QuadIndex r g aR aQ → ℕ :=
  Sum.elim (fun _ => ∑ j : Fin g, 2 ^ j.val) (Sum.elim (fun _ => 6) (fun _ => 2))

private theorem levelTwoDegree (w : Fin n → Fin g → ZMod (2 ^ g)) (R : Fin aR → Mod4Quad n)
    (Q : Fin aQ → AnchoredOp n) (hQ : ∀ j, IsNormAnchoredDegLe 2 (Q j))
    (b : Fin r) (L π₀ : Fin n → Fin r) :
    HasDegLe (∑ i, quadCost r g aR aQ i)
      (fun x => decide (levelTwoRead w R Q (switchMap b L x) = levelTwoRead w R Q π₀)) := by
  apply degree_table_agreement
  intro j
  rcases j with ⟨i,y⟩ | (⟨i,y⟩ | ⟨i,y⟩)
  · let t : ZMod (2 ^ g) := groupRead w π₀ (i,y)
    apply transferDegree (degree_cyclic_group_row g (fun j => w j i) (fun _ => b) L y t)
    intro x
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    change ((∑ j, if y (switchMap b L x j) then w j i else 0) = t) ↔ _
    have row (j : Fin n) : y (switchMap b L x j) = mixedSwitchInput (fun _ => b) L y x j :=
      congrFun (row_input_eq b L y x) j
    simp only [row]
  · let u := parityOp r y
    let t := (R i).eval (fun j => y (π₀ j)) u
    apply transferDegree (degree_mod4_row (R i) (fun _ => b) L y u t)
    intro x
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    change ((R i).eval (fun j => y (switchMap b L x j)) u = t) ↔ _
    rw [row_input_eq]
  · let u := parityOp r y
    let t := Q i (fun j => y (π₀ j)) u
    apply transferDegree (degree_match_bit (degree_anchored_row (hQ i) (fun _ => b) L y) t)
    intro x
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    change (twiceBit (Q i (fun j => y (switchMap b L x j)) u) = twiceBit t) ↔ _
    have inj : Function.Injective twiceBit := by decide
    rw [row_input_eq, inj.eq_iff]

private theorem gridGroup (w : Fin n → Fin g → ZMod (2 ^ g)) (χ : Fin g × Cube r → ZMod (2 ^ g))
    (π : Fin n → Fin r) (j k : Fin n) (jk : j ≠ k) (b i₁ i₂ : Fin r) :
    alternRatio (fun v z => tableChar (fun _ => 2 ^ g) χ
      (groupRead w (assignGrid π j k b i₁ i₂ v z))) = 1 := by
  classical
  have term (i : Fin g × Cube r) (l : Fin n) :
      alternSum (fun v z => χ i * (if i.2 (assignGrid π j k b i₁ i₂ v z l) then w l i.1 else 0)) = 0 := by
    by_cases hj : l = j <;> by_cases hk : l = k <;>
      simp [alternSum, assignGrid, Function.update, *]
  simp only [tableChar, groupRead, Finset.mul_sum, zeta_sum, ratio_prod, ratio_zeta, term,
    zeta_zero, Finset.prod_const_one]

private theorem quadGrid (w : Fin n → Fin g → ZMod (2 ^ g)) (R : Fin aR → Mod4Quad n)
    (Q : Fin aQ → AnchoredOp n) (hQ : ∀ l, IsNormAnchoredDegLe 2 (Q l))
    (χ : QFreq r g aR aQ) (π : Fin n → Fin r) (j k : Fin n) (jk : j ≠ k) (b i₁ i₂ : Fin r) :
    alternRatio (fun v z => tableChar _ χ (levelTwoRead w R Q (assignGrid π j k b i₁ i₂ v z))) =
      zeta 4 (mixedEntry R Q (fun h => freq (cR χ h) b i₁ i₂)
        (fun l => freq (cQ χ l) b i₁ i₂) j k) := by
  classical
  have add (f g : Bool → Bool → ZMod 4) :
      alternSum (fun u v => f u v + g u v) = alternSum f + alternSum g := by unfold alternSum; ring
  have law : ∀ (p : ZMod 4) b, twiceBit (odd4 p && b) = p * twiceBit b := by decide
  simp only [levelTwoRead, quadCharExpand, ratio_mul]
  rw [gridGroup w (fun i => χ (.inl i)) π j k jk b i₁ i₂, one_mul, ratio_zeta]
  simp only [add, altSum_sum, altSum_scale, native_quad_rectangle _ _ _ _ jk,
    classical_quad_rectangle (hQ _) _ _ _ jk, law]
  apply congrArg (zeta 4)
  unfold mixedEntry freq
  simp only [Finset.sum_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro y _
    ring
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro y _
    ring

private theorem jointPolarML (R : Fin aR → Mod4Quad n) (Q : Fin aQ → AnchoredOp n)
    (hQ : ∀ l, IsNormAnchoredDegLe 2 (Q l)) (a : Cube aR) (b : Cube aQ) :
    IsMultilinearForm (jointPolar R Q a b) := by
  apply multilinear_add_forms
  · apply multilinear_finsetXor
    intro h _
    cases hh : a h
    · simp [IsMultilinearForm]
    · simp only [Bool.true_and, Mod4Quad.ordBinForm, carryBinForm]
      apply multilinear_finsetXor
      intro z _ i x u v
      have left : ∀ c p q r : Bool, (c && xor p q && r) = xor (c && p && r) (c && q && r) := by decide
      have right : ∀ c p q : Bool, (c && xor p q) = xor (c && p) (c && q) := by decide
      fin_cases i
      · simpa [vAdd, Function.update] using left
          (decide (z.1 ≠ z.2) && decide ((if z.1 < z.2 then (R h).quadOrd z.1 z.2
            else (R h).quadOrd z.2 z.1).val % 2 = 1)) (u z.1) (v z.1) (x 1 z.2)
      · simp [vAdd, Function.update, right]
  · apply multilinear_finsetXor
    intro l _
    cases hh : b l
    · simp [IsMultilinearForm]
    · simpa using polar_isMultilinear 2 (ordSlice (Q l)) (degree_fixed_anchor (hQ l) false)

end QuadraticTables

section QuadraticBlocks

variable {n r q aR aQ g : ℕ}

/-- Fill two disjoint coordinate sets with independent switch vectors. -/
private def fillPair (f g : Fin q → Fin n) (z : Cube n) (x y : Cube q) : Cube n :=
  vAdd (vAdd z (pushBits f (vAdd (fun j => z (f j)) x)))
    (pushBits g (vAdd (fun k => z (g k)) y))

private theorem fill_left (f g : Fin q → Fin n) (hf : Function.Injective f)
    (dis : ∀ i j, f i ≠ g j) (z : Cube n) (x y : Cube q) (i : Fin q) :
    fillPair f g z x y (f i) = x i := by
  unfold fillPair
  change xor (xor _ (pushBits f _ (f i))) (pushBits g _ (f i)) = _
  rw [pushAt hf, pushOutside _ (fun j => (dis i j).symm)]
  simp [vAdd]

private theorem fill_right (f g : Fin q → Fin n) (hg : Function.Injective g)
    (dis : ∀ i j, f i ≠ g j) (z : Cube n) (x y : Cube q) (i : Fin q) :
    fillPair f g z x y (g i) = y i := by
  unfold fillPair
  change xor (xor _ (pushBits f _ (g i))) (pushBits g _ (g i)) = _
  rw [pushAt hg, pushOutside _ (fun j => dis j i)]
  simp [vAdd]

private theorem assigned_grid (f g : Fin q → Fin n) (hf : Function.Injective f)
    (hg : Function.Injective g) (dis : ∀ i j, f i ≠ g j)
    (b i₁ i₂ : Fin r) (L : Fin n → Fin r) (h₁ : ∀ i, L (f i) = i₁) (h₂ : ∀ i, L (g i) = i₂)
    (z : Cube n) (x y : Cube q) (j k : Fin q) (v w : Bool) :
    switchMap b L (fillPair f g z (Function.update x j v) (Function.update y k w)) =
      assignGrid (switchMap b L (fillPair f g z x y)) (f j) (g k) b i₁ i₂ v w := by
  classical
  funext l
  by_cases hl : ∃ t, f t = l
  · obtain ⟨t,rfl⟩ := hl
    by_cases ht : t = j
    · subst t
      simp [assignGrid, switchMap, fill_left f g hf dis, dis, h₁]
    · have ne := hf.ne ht
      simp [assignGrid, switchMap, fill_left f g hf dis, ht, ne, dis]
  · by_cases hr : ∃ t, g t = l
    · obtain ⟨t,rfl⟩ := hr
      by_cases ht : t = k
      · subst t
        simp [assignGrid, switchMap, fill_right f g hg dis, h₂]
      · have ne := hg.ne ht
        simp [assignGrid, switchMap, fill_right f g hg dis, ht, ne, (dis j t).symm]
    · have hf' : ∀ i, f i ≠ l := fun i e => hl ⟨i,e⟩
      have hg' : ∀ i, g i ≠ l := fun i e => hr ⟨i,e⟩
      simp [assignGrid, switchMap, Function.update_of_ne (hf' j).symm,
        Function.update_of_ne (hg' k).symm, fillPair, vAdd, pushOutside _ hf', pushOutside _ hg']

private theorem fill_average (f g : Fin q → Fin n) (P : Cube n → ℂ) :
    (∑ z : Cube n, ∑ x : Cube q, ∑ y : Cube q, P (fillPair f g z x y)) =
      ((2 : ℂ) ^ q * 2 ^ q) * ∑ z, P z := by
  classical
  let shift {k : ℕ} (w : Cube k) : Cube k ≃ Cube k := ⟨vAdd w, vAdd w, vAdd_cancel_left w, vAdd_cancel_left w⟩
  have reindex {k : ℕ} (w : Cube k) (F : Cube k → ℂ) : (∑ x, F (vAdd w x)) = ∑ x, F x :=
    Fintype.sum_equiv (shift w) _ F (fun _ => rfl)
  have orient (z : Cube n) : (∑ x, ∑ y, P (fillPair f g z x y)) =
      ∑ x, ∑ y, P (vAdd (vAdd z (pushBits f x)) (pushBits g y)) := by
    let U (x : Cube q) := vAdd z (pushBits f x)
    let shiftF : Cube q := fun j => z (f j)
    let shiftG : Cube q := fun j => z (g j)
    calc
      _ = ∑ x : Cube q, ∑ y : Cube q, P (vAdd (U (vAdd shiftF x)) (pushBits g y)) := by
        apply Finset.sum_congr rfl
        intro x _
        exact reindex shiftG (fun a => P (vAdd (U (vAdd shiftF x)) (pushBits g a)))
      _ = _ := reindex shiftF (fun x => ∑ y, P (vAdd (U x) (pushBits g y)))
  have each (x y : Cube q) : (∑ z, P (vAdd (vAdd z (pushBits f x)) (pushBits g y))) = ∑ z, P z := by
    simp_rw [vAdd_assoc, vAdd_comm _ (vAdd (pushBits f x) (pushBits g y))]
    apply reindex
  simp_rw [orient]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (f := fun z y => P (vAdd (vAdd z (pushBits f _)) (pushBits g y))), each]
  simp [Cube, nsmul_eq_mul, mul_assoc]

private theorem decay (D : ℕ) (q : ℕ) (hq : q = 10 * (D + 2) + 1) :
    (3 / 4 : ℝ) ^ q ≤ ((1 : ℝ) / 2 ^ (D + 2)) ^ 4 := by
  rw [hq, pow_succ, pow_mul]
  calc
    _ ≤ ((3 / 4 : ℝ) ^ 10) ^ (D + 2) := mul_le_of_le_one_right (by positivity) (by norm_num)
    _ ≤ ((1 / 2 : ℝ) ^ 4) ^ (D + 2) :=
      pow_le_pow_left₀ (by positivity) (by norm_num) _
    _ = _ := by rw [← pow_mul, Nat.mul_comm 4, pow_mul, div_pow, one_pow]

private theorem quadratic_character_small (D : ℕ) (hq : q = 10 * (D + 2) + 1)
    (f g' : Fin q → Fin n) (hf : Function.Injective f) (hg : Function.Injective g')
    (dis : ∀ i j, f i ≠ g' j) (b i₁ i₂ : Fin r) (L : Fin n → Fin r)
    (h₁ : ∀ i, L (f i) = i₁) (h₂ : ∀ i, L (g' i) = i₂)
    (w : Fin n → Fin g → ZMod (2 ^ g)) (R : Fin aR → Mod4Quad n) (Q : Fin aQ → AnchoredOp n)
    (hQ : ∀ l, IsNormAnchoredDegLe 2 (Q l)) (χ : QFreq r g aR aQ)
    (A : Fin q → Fin q → ZMod 4) (B : Fin q → Fin q → Bool)
    (entry : ∀ j k, A j k = mixedEntry R Q (fun h => freq (cR χ h) b i₁ i₂)
        (fun l => freq (cQ χ l) b i₁ i₂) (f j) (g' k))
    (inv : IsInvertibleMatrix B) (cls : (∀ j k, odd4 (A j k) = B j k) ∨
      (∀ j k, A j k = twiceBit (B j k))) :
    ‖∑ x : Cube n, tableChar _ χ (levelTwoRead w R Q (switchMap b L x))‖ ≤
      2 ^ n / (2 : ℝ) ^ (D + 2) := by
  classical
  let P (x : Cube n) := tableChar _ χ (levelTwoRead w R Q (switchMap b L x))
  let W : ℝ := 2 ^ q * 2 ^ q
  let K : ℝ := 2 ^ (D + 2)
  have posW : 0 < W := by dsimp [W]; positivity
  have posK : 0 < K := by dsimp [K]; positivity
  have cond (z : Cube n) : ‖∑ x, ∑ y, P (fillPair f g' z x y)‖ ≤ W / K := by
    let F (x y : Cube q) := P (fillPair f g' z x y)
    let Z (x y : Cube q) := zeta 4 (switchBilinear A x y)
    have cross (x y : Cube q) (j k : Fin q) :
        alternRatio (pinGrid F x y j k) = alternRatio (pinGrid Z x y j k) := by
      change alternRatio (fun v u => tableChar _ χ (levelTwoRead w R Q (switchMap b L
        (fillPair f g' z (Function.update x j v) (Function.update y k u))))) =
        alternRatio (fun v u => zeta 4 (pinGrid (switchBilinear A) x y j k v u))
      simp only [assigned_grid f g' hf hg dis b i₁ i₂ L h₁ h₂, quadGrid w R Q hQ χ _ _ _ (dis j k),
        ratio_zeta, switchBilinear_rectangle, entry]
    obtain ⟨f₁,f₂,hf₁,hf₂,form⟩ := rectangular_factor F Z (fun _ _ => norm_tableChar ..)
      (fun _ _ => norm_zeta ..) cross
    have raw := mod4_double_cs A B inv cls f₁ f₂ hf₁ hf₂
    change ‖∑ x, ∑ y, F x y‖ ≤ W / K
    have normed : (‖∑ x, ∑ y, F x y‖ / W) ^ 4 ≤ (3 / 4 : ℝ) ^ q := by
      simpa only [form, Z, norm_div, norm_mul, norm_pow, Complex.norm_two, W] using raw
    have small : ‖∑ x, ∑ y, F x y‖ / W ≤ 1 / K := le_of_pow_le_pow_left₀
      (by decide : 4 ≠ 0) (by positivity) (normed.trans (decay D q hq))
    rw [div_le_div_iff₀ posW posK, one_mul] at small
    exact (le_div_iff₀ posK).2 small
  have mass := congrArg norm (fill_average f g' P)
  simp only [norm_mul, norm_pow, Complex.norm_two] at mass
  have bound : W * ‖∑ x, P x‖ ≤ 2 ^ n * (W / K) := by
    calc
      _ = _ := mass.symm
      _ ≤ _ := norm_sum_le _ _
      _ ≤ ∑ _ : Cube n, W / K := Finset.sum_le_sum (fun z _ => cond z)
      _ = _ := by simp [Cube, nsmul_eq_mul]
  apply (mul_le_mul_iff_right₀ posW).mp
  calc
    _ ≤ (2 : ℝ) ^ n * (W / K) := bound
    _ = W * (2 ^ n / K) := by ring

end QuadraticBlocks

theorem lem_mixed_lift2 : LemMixedLift2Stmt := by
  classical
  intro r g aR aQ hr _
  let b : Fin r := ⟨0, by omega⟩
  let N := quadMod r g aR aQ
  let D := ∑ i, quadCost r g aR aQ i
  let q := 10 * (D + 2) + 1
  let K := 2 * q
  refine ⟨5 * q + 2 * (D + (∏ i, N i) * K), ?_⟩
  intro n G _ _ hp hg w wA R Q hQ high π₀ ER EQ hER hEQ
  obtain ⟨ι,inj⟩ := embed_uniform G g hp hg
  let w' (i : Fin n) := ι (w i)
  let readout := levelTwoRead (r := r) w' R Q
  let delta := joinedQuadTable (g := g) 0 ER (fun l y => twiceBit (EQ l y))
  let target := readout π₀ + delta
  obtain ⟨π,hit⟩ := mixed_switch_lift N D K readout b π₀ target
    (fun l => levelTwoDegree w' R Q hQ b l π₀) (by
      intro χ detect U old used
      have det : (∑ h, ∑ y, cR χ h y * ER h y) +
          (∑ l, ∑ y, cQ χ l y * twiceBit (EQ l y)) ≠ 0 := by
        intro he
        apply detect
        rw [show target - readout π₀ = delta by dsimp [target]; abel]
        change tableChar (quadMod r g aR aQ) χ (joinedQuadTable 0 ER (fun l y => twiceBit (EQ l y))) = 1
        rw [quadCharExpand]
        let χG : Fin g × Cube r → ZMod (2 ^ g) := fun x => χ (.inl x)
        change tableChar (fun _ => 2 ^ g) χG 0 *
          zeta 4 ((∑ h, ∑ y, cR χ h y * ER h y) + ∑ l, ∑ y, cQ χ l y * twiceBit (EQ l y)) = 1
        rw [tableChar_zero (fun _ => 2 ^ g) χG, he, zeta_zero, one_mul]
      obtain ⟨i₁,i₂,hn⟩ := joint_detection b (cR χ) (cQ χ) ER EQ hER hEQ det
      let m (h : Fin aR) := freq (cR χ h) b i₁ i₂
      let v (l : Fin aQ) := freq (cQ χ l) b i₁ i₂
      obtain ⟨α,β,hnz,cls⟩ := entry_classes R Q m v hn
      let T := jointPolar R Q α β
      have rank : ∀ a < 5 * q + 2 * U.card, ¬ HasEssentialPRLe a T := fun a ha =>
        high α β hnz a (ha.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_left 2 used) _))
      obtain ⟨f,g',hf,hg',freef,freeg,dis,inv⟩ := fresh_invertible_rectangle q U T
        (jointPolarML R Q hQ α β) rank
      let e : (i : Fin 2) → Fin q → Fin n := ![f,g']
      have outside (i : Fin 2) (j : Fin q) : e i j ∉ U := by fin_cases i <;> first | exact freef j | exact freeg j
      have sep (i j : Fin 2) (ne : i ≠ j) (v w : Fin q) : e i v ≠ e j w := by
        fin_cases i <;> fin_cases j
        · exact (ne rfl).elim
        · exact dis v w
        · exact (dis w v).symm
        · exact (ne rfl).elim
      obtain ⟨W,new,hsub,size,hold,assigned⟩ := putLabels (d := fun _ : Fin 2 => q)
        e outside sep old ![i₁,i₂] (B := q) (fun _ => le_rfl)
      refine ⟨W,new,hsub,size,hold,fun L hL => ?_⟩
      let A (j k : Fin q) := mixedEntry R Q m v (f j) (g' k)
      let B (j k : Fin q) := T ![stdBasis (f j),stdBasis (g' k)]
      apply quadratic_character_small D rfl f g' hf hg' dis b i₁ i₂ L (assigned L hL 0)
        (assigned L hL 1) w' R Q hQ χ A B (fun _ _ => rfl) inv
      exact cls.imp (fun h j k => h _ _ (dis j k)) (fun h j k => h _ _ (dis j k)))
  refine ⟨π, ?_, ?_, ?_⟩
  · intro y
    apply congrArg (· + (if parityOp r y then wA else 0))
    apply inj
    funext i
    have mapRow (L : Fin n → Fin r) : ι (∑ j, if y (L j) then w j else 0) i = groupRead w' L (i,y) := by
      change ι (∑ j, if y (L j) then w j else 0) i = ∑ j, if y (L j) then ι (w j) i else 0
      rw [map_sum, Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro j _
      cases h : y (L j) <;> simp
    rw [mapRow, mapRow]
    have h := congrFun hit (.inl (i,y))
    change groupRead w' π (i,y) = groupRead w' π₀ (i,y) + 0 at h
    simpa only [add_zero] using h
  · intro h y
    exact congrFun hit (.inr (.inl (h,y)))
  · intro l y
    have h := congrFun hit (.inr (.inr (l,y)))
    have it : Function.Injective twiceBit := by decide
    apply it
    rw [twiceBit_xor]
    exact h

end PCSP45.F2Core

end
