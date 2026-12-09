module

public import PCSP45.SpecGate
public import PCSP45.Contracts
public import PCSP45.Examples.Common
public import PCSP45.Examples.GroupDescent
public import PCSP45.Examples.QuinticP

@[expose] public section

/-!
# Proposition 7.3 (`prop:twenty`): The Mixed Quintic `B_{N, m}`

Proves `PropMixedTwentyStmt` unconditionally inside the Lean 4 kernel:
1. For `N ≡ 7 mod 8`, `4 ∣ m`, `m ≥ 4`, `mixedB N m` is pinned, has exact algebraic degree `5`,
   and has no width-20 block-symmetric minor (via a gate-merging `(20, 21) → (5, 6)` reduction
   to `QuinticP.quinticP_no_twoBlockSym`).
2. For every `R`, `m = 4 * (6 * R + 1)` gives essential partition rank `≥ R` simultaneously for
   `matchingBinForm m` (order 2), `polar 3 (disjointCubicSum m)` (order 3), and
   `polar 4 (disjointQuarticSum m)` (order 4), via restriction to `diagTensor s m` and Lovett's
   inequality.
3. For every `B`, `MixedBFamily` fails injective one-arrow choice at list bound `B` (combining
   `QuinticP.build_padded_and_map` on the clock block with mod-4 quadruplication of touched edges
   and mod-2 duplication of touched cubic/quartic tuples).
4. Every operation in `MixedBFamily` lies in `InAvoidLevel (16 * classCap 16 5) 5` (marking the
   two gate slots reduces every avoiding minor into `QuinticPFamily`, which lies in `𝒟_4`).
-/

namespace PCSP45.Examples.MixedTwenty

open PCSP45.SpecGate
open PCSP45.Contracts
open PCSP45.Examples.Common
open PCSP45.Examples.GroupDescent
open PCSP45.Examples.QuinticP

/-! ## 1. Pinning and Exact Algebraic Degree 5 -/

theorem mixedB_isPinned {N m : ℕ} (hN : N % 8 = 7) : IsPinned (mixedB N m) := by
  have hP := quinticP_isPinned hN
  constructor
  · change xor (quinticP N vZero) (xor false false && _) = false
    simpa using hP.1
  · change xor (quinticP N vOne) (xor true true && _) = true
    simpa using hP.2

private def edgeBit (m : ℕ) (x : Cube (2 * m)) (i : Fin m) : Bool :=
  x ⟨2 * i.val, by omega⟩ && x ⟨2 * i.val + 1, by omega⟩

private theorem matchingSum_eq_wt (m : ℕ) (x : Cube (2 * m)) :
    matchingSum m x = ((wt (edgeBit m x) : ℕ) : ZMod 4) := by
  unfold matchingSum wt edgeBit
  have h1 : (∑ i : Fin m,
      if x ⟨2 * i.val, by omega⟩ = true ∧ x ⟨2 * i.val + 1, by omega⟩ = true
      then (1 : ZMod 4) else 0) =
      ∑ i : Fin m,
      if (x ⟨2 * i.val, by omega⟩ && x ⟨2 * i.val + 1, by omega⟩) = true
      then (1 : ZMod 4) else 0 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [Bool.and_eq_true]
  rw [h1, Finset.sum_boole]

private theorem b1_mod4_eq_choose2 (w : ℕ) :
    decide (((w : ZMod 4).val / 2) % 2 = 1) = decide (Nat.choose w 2 % 2 = 1) := by
  have hval : (w : ZMod 4).val = w % 4 := ZMod.val_natCast 4 w
  have hmod : Nat.choose w 2 % 2 = Nat.choose (w % 4) 2 % 2 :=
    choose_mod2_mod_two_pow 2 2 w (by decide)
  rw [hval, hmod]
  have hcases : w % 4 = 0 ∨ w % 4 = 1 ∨ w % 4 = 2 ∨ w % 4 = 3 := by omega
  rcases hcases with h | h | h | h <;> rw [h] <;> decide

private theorem b1R_eq_elemSym2 (m : ℕ) (x : Cube (2 * m)) :
    decide ((matchingSum m x).val / 2 % 2 = 1) = elemSym 2 (edgeBit m x) := by
  rw [matchingSum_eq_wt, b1_mod4_eq_choose2]
  rfl

private theorem hasDegLe_b1R (m : ℕ) :
    HasDegLe 4 (fun x : Cube (2 * m) => decide ((matchingSum m x).val / 2 % 2 = 1)) := by
  have hEq : (fun x : Cube (2 * m) => decide ((matchingSum m x).val / 2 % 2 = 1)) =
      (fun x : Cube (2 * m) => finsetXor Finset.univ (fun S : Finset (Fin m) =>
        decide (S.card = 2) && decide (∀ i ∈ S, edgeBit m x i = true))) := by
    funext x
    rw [b1R_eq_elemSym2, anf_eval (elemSym 2) (edgeBit m x)]
    refine finsetXor_congr rfl (fun S _ => ?_)
    rw [anfCoeff_elemSym]
  rw [hEq]
  refine hasDegLe_finsetXor Finset.univ _ (fun S _ => ?_)
  by_cases h2 : S.card = 2
  · obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp h2
    have hterm : (fun x : Cube (2 * m) =>
        decide (({a, b} : Finset (Fin m)).card = 2) &&
          decide (∀ i ∈ ({a, b} : Finset (Fin m)), edgeBit m x i = true)) =
        (fun x : Cube (2 * m) => (x ⟨2 * a.val, by omega⟩ && x ⟨2 * a.val + 1, by omega⟩) &&
          (x ⟨2 * b.val, by omega⟩ && x ⟨2 * b.val + 1, by omega⟩)) := by
      funext x
      have hcard2 : ({a, b} : Finset (Fin m)).card = 2 := by
        simpa using h2
      simp only [hcard2, decide_true, Bool.true_and, edgeBit]
      by_cases ha0 : x ⟨2 * a.val, by omega⟩ = true <;>
        by_cases ha1 : x ⟨2 * a.val + 1, by omega⟩ = true <;>
        by_cases hb0 : x ⟨2 * b.val, by omega⟩ = true <;>
        by_cases hb1 : x ⟨2 * b.val + 1, by omega⟩ = true <;>
        simp_all
    rw [hterm]
    exact hasDegLe_mul
      (hasDegLe_mul (hasDegLe_coord ⟨2 * a.val, by omega⟩) (hasDegLe_coord ⟨2 * a.val + 1, by omega⟩))
      (hasDegLe_mul (hasDegLe_coord ⟨2 * b.val, by omega⟩) (hasDegLe_coord ⟨2 * b.val + 1, by omega⟩))
  · have hzero : (fun x : Cube (2 * m) =>
        decide (S.card = 2) && decide (∀ i ∈ S, edgeBit m x i = true)) =
        (fun _ => false) := by
      funext x; simp [h2]
    rw [hzero]
    exact hasDegLe_const false

private theorem hasDegLe_disjointCubicSum (m : ℕ) : HasDegLe 3 (disjointCubicSum m) := by
  unfold disjointCubicSum
  refine hasDegLe_finsetXor Finset.univ _ (fun i _ => ?_)
  exact hasDegLe_mul
    (hasDegLe_mul (hasDegLe_coord ⟨3 * i.val, by omega⟩) (hasDegLe_coord ⟨3 * i.val + 1, by omega⟩))
    (hasDegLe_coord ⟨3 * i.val + 2, by omega⟩)

private theorem hasDegLe_disjointQuarticSum (m : ℕ) : HasDegLe 4 (disjointQuarticSum m) := by
  unfold disjointQuarticSum
  refine hasDegLe_finsetXor Finset.univ _ (fun i _ => ?_)
  exact hasDegLe_mul
    (hasDegLe_mul
      (hasDegLe_mul (hasDegLe_coord ⟨4 * i.val, by omega⟩) (hasDegLe_coord ⟨4 * i.val + 1, by omega⟩))
      (hasDegLe_coord ⟨4 * i.val + 2, by omega⟩))
    (hasDegLe_coord ⟨4 * i.val + 3, by omega⟩)

theorem mixedB_hasExactDeg5 {N m : ℕ} (hN : N % 8 = 7) : HasExactDeg 5 (mixedB N m) := by
  have hPdeg := quinticP_hasExactDeg5 hN
  constructor
  · -- Degree at most 5
    have hP5 : HasDegLe 5 (fun x : Cube (mixedBArity N m) =>
        quinticP N (fun i => x ⟨i.val, by unfold mixedBArity; omega⟩)) :=
      hasDegLe_minor hPdeg.1 (fun i => ⟨i.val, by unfold mixedBArity; omega⟩)
    have hgate : HasDegLe 1 (fun x : Cube (mixedBArity N m) =>
        xor (x ⟨N + 1, by unfold mixedBArity; omega⟩)
            (x ⟨N + 2, by unfold mixedBArity; omega⟩)) :=
      hasDegLe_xor (hasDegLe_coord ⟨N + 1, by unfold mixedBArity; omega⟩)
                   (hasDegLe_coord ⟨N + 2, by unfold mixedBArity; omega⟩)
    have hb1 : HasDegLe 4 (fun x : Cube (mixedBArity N m) =>
        decide ((matchingSum m (fun i => x ⟨(N + 1) + 2 + i.val, by unfold mixedBArity; omega⟩)).val / 2 % 2 = 1)) :=
      hasDegLe_minor (hasDegLe_b1R m) (fun i => ⟨(N + 1) + 2 + i.val, by unfold mixedBArity; omega⟩)
    have hc : HasDegLe 4 (fun x : Cube (mixedBArity N m) =>
        disjointCubicSum m (fun i => x ⟨(N + 1) + 2 + 2 * m + i.val, by unfold mixedBArity; omega⟩)) :=
      hasDegLe_mono
        (hasDegLe_minor (hasDegLe_disjointCubicSum m)
          (fun i => ⟨(N + 1) + 2 + 2 * m + i.val, by unfold mixedBArity; omega⟩))
        (by omega)
    have hf : HasDegLe 4 (fun x : Cube (mixedBArity N m) =>
        disjointQuarticSum m (fun i => x ⟨(N + 1) + 2 + 2 * m + 3 * m + i.val, by unfold mixedBArity; omega⟩)) :=
      hasDegLe_minor (hasDegLe_disjointQuarticSum m)
        (fun i => ⟨(N + 1) + 2 + 2 * m + 3 * m + i.val, by unfold mixedBArity; omega⟩)
    have hprod : HasDegLe 5 (fun x : Cube (mixedBArity N m) =>
        xor (x ⟨N + 1, by unfold mixedBArity; omega⟩) (x ⟨N + 2, by unfold mixedBArity; omega⟩) &&
        xor (xor (decide ((matchingSum m (fun i => x ⟨(N + 1) + 2 + i.val, by unfold mixedBArity; omega⟩)).val / 2 % 2 = 1))
                 (disjointCubicSum m (fun i => x ⟨(N + 1) + 2 + 2 * m + i.val, by unfold mixedBArity; omega⟩)))
            (disjointQuarticSum m (fun i => x ⟨(N + 1) + 2 + 2 * m + 3 * m + i.val, by unfold mixedBArity; omega⟩))) :=
      hasDegLe_mul hgate (hasDegLe_xor (hasDegLe_xor hb1 hc) hf)
    exact hasDegLe_xor hP5 hprod
  · -- Degree-5 monomial witness inside the clock block
    obtain ⟨S₀, hS₀card, hS₀coeff⟩ := hPdeg.2
    let emb : Fin (N + 1) ↪ Fin (mixedBArity N m) :=
      ⟨fun i => ⟨i.val, by unfold mixedBArity; omega⟩,
       fun a b h => Fin.ext (by have hv := congrArg Fin.val h; exact hv)⟩
    refine ⟨S₀.map emb, by rw [Finset.card_map, hS₀card], ?_⟩
    rw [← hS₀coeff]
    unfold anfCoeff
    refine (finsetXor_bij (fun T _ => T.map emb) ?_ ?_ ?_ ?_).symm
    · intro T hT
      exact Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.mem_powerset.mp hT))
    · intro T₁ _ T₂ _ hEq
      ext i
      have : emb i ∈ T₁.map emb ↔ emb i ∈ T₂.map emb := by rw [hEq]
      simpa using this
    · intro U hU
      have hUsub := Finset.mem_powerset.mp hU
      let T₀ : Finset (Fin (N + 1)) := Finset.univ.filter (fun i => emb i ∈ U)
      refine ⟨T₀, Finset.mem_powerset.mpr (fun i hi => ?_), ?_⟩
      · have hmem := hUsub (Finset.mem_filter.mp hi).2
        rcases Finset.mem_map.mp hmem with ⟨j, hj, hje⟩
        have : j = i := emb.injective hje
        subst this; exact hj
      · ext x
        simp only [Finset.mem_map, T₀, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hx
          rcases Finset.mem_map.mp (hUsub hx) with ⟨i, _, rfl⟩
          exact ⟨i, hx, rfl⟩
    · intro T _
      have ha : indSet (T.map emb) ⟨N + 1, by unfold mixedBArity; omega⟩ = false := by
        simp only [indSet, decide_eq_false_iff_not, Finset.mem_map]
        rintro ⟨i, _, hi⟩
        have hlt := i.isLt
        have hval : i.val = N + 1 := congrArg Fin.val hi
        omega
      have hb : indSet (T.map emb) ⟨N + 2, by unfold mixedBArity; omega⟩ = false := by
        simp only [indSet, decide_eq_false_iff_not, Finset.mem_map]
        rintro ⟨i, _, hi⟩
        have hlt := i.isLt
        have hval : i.val = N + 2 := congrArg Fin.val hi
        omega
      have hclock : (fun i : Fin (N + 1) =>
          indSet (T.map emb) ⟨i.val, by unfold mixedBArity; omega⟩) = indSet T := by
        funext i
        change decide (emb i ∈ T.map emb) = decide (i ∈ T)
        simp
      simp [mixedB, ha, hb, hclock]

/-! ## 2. Missing Width 20 via Gate-Merging `(20, 21) → (5, 6)` Projection -/

private def base41 (x : Fin 41) : Fin 11 :=
  if h1 : x.val < 20 then ⟨x.val / 4, by omega⟩
  else if h2 : x.val < 35 then ⟨(x.val - 20) / 3, by omega⟩
  else ⟨5 + (x.val - 35), by omega⟩

private theorem widthLeftWt_base41 (y : Cube 11) :
    widthLeftWt 20 (fun j : Fin 41 => y (base41 j)) = 4 * leftBlockWt 5 6 y := by
  unfold widthLeftWt leftBlockWt
  have hbij : (Finset.univ.filter (fun j : Fin 41 => j.val < 20 ∧ y (base41 j) = true)).card =
      ((Finset.univ.filter (fun k : Fin 11 => k.val < 5 ∧ y k = true)) ×ˢ
        (Finset.univ : Finset (Fin 4))).card := by
    refine Finset.card_bij
      (fun j hj => (⟨j.val / 4, by have := (Finset.mem_filter.mp hj).2.1; omega⟩,
                    ⟨j.val % 4, Nat.mod_lt _ (by omega)⟩))
      ?_ ?_ ?_
    · intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      have hbase : base41 j = ⟨j.val / 4, by omega⟩ := by
        simp [base41, hj'.1]
      rw [hbase] at hj'
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      exact ⟨by omega, hj'.2⟩
    · intro a _ b _ hEq
      have h1 := congrArg (fun p : Fin 11 × Fin 4 => p.1.val) hEq
      have h2 := congrArg (fun p : Fin 11 × Fin 4 => p.2.val) hEq
      dsimp at h1 h2
      exact Fin.ext (by omega)
    · intro p hp
      have hp1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
      have hlt : 4 * p.1.val + p.2.val < 20 := by have := p.2.isLt; omega
      refine ⟨⟨4 * p.1.val + p.2.val, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hbase : base41 ⟨4 * p.1.val + p.2.val, by omega⟩ = p.1 := by
          simp only [base41, dite_eq_left hlt]
          exact Fin.ext (by have := p.2.isLt; dsimp; omega)
        exact ⟨hlt, by rw [hbase]; exact hp1.2⟩
      · exact Prod.ext (Fin.ext (by have := p.2.isLt; dsimp; omega))
                       (Fin.ext (by have := p.2.isLt; dsimp; omega))
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]

private theorem widthRightWt_base41 (y : Cube 11) :
    widthRightWt 20 (fun j : Fin 41 => y (base41 j)) =
      3 * leftBlockWt 5 6 y + rightBlockWt 5 6 y := by
  unfold widthRightWt leftBlockWt rightBlockWt
  let A : Finset (Fin 41) := Finset.univ.filter (fun j => 20 ≤ j.val ∧ j.val < 35 ∧ y (base41 j) = true)
  let B : Finset (Fin 41) := Finset.univ.filter (fun j => 35 ≤ j.val ∧ y (base41 j) = true)
  have hU : Finset.univ.filter (fun j : Fin 41 => 20 ≤ j.val ∧ y (base41 j) = true) = A ∪ B := by
    ext j; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h20, hy⟩; by_cases h35 : j.val < 35
      · exact Or.inl ⟨h20, h35, hy⟩
      · exact Or.inr ⟨by omega, hy⟩
    · rintro (⟨h20, _, hy⟩ | ⟨h35, hy⟩) <;> exact ⟨by omega, hy⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro j hA hB
    have := (Finset.mem_filter.mp hA).2; have := (Finset.mem_filter.mp hB).2; omega
  have hAcard : A.card = 3 * (Finset.univ.filter (fun k : Fin 11 => k.val < 5 ∧ y k = true)).card := by
    have hbij : A.card =
        ((Finset.univ.filter (fun k : Fin 11 => k.val < 5 ∧ y k = true)) ×ˢ
          (Finset.univ : Finset (Fin 3))).card := by
      refine Finset.card_bij
        (fun j hj => (⟨(j.val - 20) / 3, by have := (Finset.mem_filter.mp hj).2; omega⟩,
                      ⟨(j.val - 20) % 3, Nat.mod_lt _ (by omega)⟩))
        ?_ ?_ ?_
      · intro j hj
        have hj' := (Finset.mem_filter.mp hj).2
        have hnot20 : ¬ j.val < 20 := by omega
        have hbase : base41 j = ⟨(j.val - 20) / 3, by omega⟩ := by
          simp [base41, hnot20, hj'.2.1]
        rw [hbase] at hj'
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        exact ⟨by omega, hj'.2.2⟩
      · intro a ha b hb hEq
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        have h1 := congrArg (fun p : Fin 11 × Fin 3 => p.1.val) hEq
        have h2 := congrArg (fun p : Fin 11 × Fin 3 => p.2.val) hEq
        dsimp at h1 h2
        exact Fin.ext (by omega)
      · intro p hp
        have hp1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
        have hlt35 : 20 + 3 * p.1.val + p.2.val < 35 := by have := p.2.isLt; omega
        have hnot20 : ¬ 20 + 3 * p.1.val + p.2.val < 20 := by omega
        refine ⟨⟨20 + 3 * p.1.val + p.2.val, by omega⟩, ?_, ?_⟩
        · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          have hbase : base41 ⟨20 + 3 * p.1.val + p.2.val, by omega⟩ = p.1 := by
            simp only [base41, dite_eq_right hnot20, dite_eq_left hlt35]
            exact Fin.ext (by have := p.2.isLt; dsimp; omega)
          exact ⟨by omega, hlt35, by rw [hbase]; exact hp1.2⟩
        · exact Prod.ext (Fin.ext (by have := p.2.isLt; dsimp; omega))
                         (Fin.ext (by have := p.2.isLt; dsimp; omega))
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
  have hBcard : B.card = (Finset.univ.filter (fun k : Fin 11 => 5 ≤ k.val ∧ y k = true)).card := by
    refine Finset.card_bij
      (fun j hj => ⟨5 + (j.val - 35), by have := j.isLt; have := (Finset.mem_filter.mp hj).2; omega⟩)
      ?_ ?_ ?_
    · intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      have hnot20 : ¬ j.val < 20 := by omega
      have hnot35 : ¬ j.val < 35 := by omega
      have hbase : base41 j = ⟨5 + (j.val - 35), by have := j.isLt; omega⟩ := by
        simp [base41, hnot20, hnot35]
      rw [hbase] at hj'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by omega, hj'.2⟩
    · intro a ha b hb hEq
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      have hv := congrArg Fin.val hEq; dsimp at hv
      exact Fin.ext (by omega)
    · intro k hk
      have hk' := (Finset.mem_filter.mp hk).2
      have hlt41 : 35 + (k.val - 5) < 41 := by have := k.isLt; omega
      have hnot20 : ¬ 35 + (k.val - 5) < 20 := by omega
      have hnot35 : ¬ 35 + (k.val - 5) < 35 := by omega
      refine ⟨⟨35 + (k.val - 5), hlt41⟩, ?_, Fin.ext (by dsimp; omega)⟩
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      have hbase : base41 ⟨35 + (k.val - 5), hlt41⟩ = k := by
        simp only [base41, dite_eq_right hnot20, dite_eq_right hnot35]
        exact Fin.ext (by dsimp; omega)
      exact ⟨by omega, by rw [hbase]; exact hk'.2⟩
  rw [hU, Finset.card_union_of_disjoint hdisj, hAcard, hBcard]

theorem mixedB_noWidth20 {N m : ℕ} (hN : N % 8 = 7)
    (π : Fin (mixedBArity N m) → Fin 41) :
    ¬ IsBlockSym 20 (minor (mixedB N m) π) := by
  intro hsym
  let ga : Fin 41 := π ⟨N + 1, by unfold mixedBArity; omega⟩
  let gb : Fin 41 := π ⟨N + 2, by unfold mixedBArity; omega⟩
  let p1 : Fin 41 := if ga.val < 20 then ⟨0, by omega⟩ else ⟨20, by omega⟩
  let σ1 : Equiv.Perm (Fin 41) := Equiv.swap ga p1
  let gb' : Fin 41 := σ1 gb
  let p2 : Fin 41 :=
    if gb'.val < 20 then (if gb' = ⟨0, by omega⟩ then ⟨0, by omega⟩ else ⟨1, by omega⟩)
    else (if gb' = ⟨20, by omega⟩ then ⟨20, by omega⟩ else ⟨21, by omega⟩)
  let σ2 : Equiv.Perm (Fin 41) := Equiv.swap gb' p2
  let σ : Equiv.Perm (Fin 41) := σ1.trans σ2
  let τ : Fin 41 → Fin 11 := fun j => base41 (σ j)
  have hσ1_block : ∀ j : Fin 41, (σ1 j).val < 20 ↔ j.val < 20 := by
    intro j
    by_cases hj1 : j = ga
    · subst hj1; simp only [σ1, Equiv.swap_apply_left, p1]; split_ifs <;> simp_all
    · by_cases hj2 : j = p1
      · subst hj2; simp only [σ1, Equiv.swap_apply_right, p1]; split_ifs <;> simp_all
      · simp [σ1, Equiv.swap_apply_of_ne_of_ne hj1 hj2]
  have hσ2_block : ∀ j : Fin 41, (σ2 j).val < 20 ↔ j.val < 20 := by
    intro j
    by_cases hj1 : j = gb'
    · subst hj1; simp only [σ2, Equiv.swap_apply_left, p2]; split_ifs <;> simp_all
    · by_cases hj2 : j = p2
      · subst hj2; simp only [σ2, Equiv.swap_apply_right, p2]; split_ifs <;> simp_all
      · simp [σ2, Equiv.swap_apply_of_ne_of_ne hj1 hj2]
  have hσ_block : ∀ j : Fin 41, (σ j).val < 20 ↔ j.val < 20 := fun j =>
    (hσ2_block (σ1 j)).trans (hσ1_block j)
  have hτ_ga : τ ga = 0 := by
    have h1 : σ1 ga = p1 := Equiv.swap_apply_left ga p1
    have h2 : σ2 p1 = p1 := by
      by_cases hga : ga.val < 20
      · have hp1 : p1 = ⟨0, by omega⟩ := by simp [p1, hga]
        rw [hp1]
        by_cases hgb0 : gb' = ⟨0, by omega⟩
        · have hp2 : p2 = ⟨0, by omega⟩ := by simp [p2, hgb0]
          simp [σ2, hgb0, hp2]
        · have hp2_ne : p2 ≠ ⟨0, by omega⟩ := by
            simp only [p2]; split_ifs <;> intro h <;> (have hv := congrArg Fin.val h; dsimp at hv; omega)
          exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hgb0) (Ne.symm hp2_ne)
      · have hp1 : p1 = ⟨20, by omega⟩ := by simp [p1, hga]
        rw [hp1]
        by_cases hgb20 : gb' = ⟨20, by omega⟩
        · have hp2 : p2 = ⟨20, by omega⟩ := by simp [p2, hgb20]
          simp [σ2, hgb20, hp2]
        · have hp2_ne : p2 ≠ ⟨20, by omega⟩ := by
            simp only [p2]; split_ifs <;> intro h <;> (have hv := congrArg Fin.val h; dsimp at hv; omega)
          exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hgb20) (Ne.symm hp2_ne)
    change base41 (σ2 (σ1 ga)) = 0
    rw [h1, h2]
    dsimp [p1]; split_ifs <;> decide
  have hτ_gb : τ gb = 0 := by
    change base41 (σ2 gb') = 0
    rw [Equiv.swap_apply_left]
    dsimp [p2]; split_ifs <;> decide
  -- For any `y : Cube 11`, `widthLeftWt 20 (y ∘ τ)` and `widthRightWt 20 (y ∘ τ)` match `base41`.
  have hwtL : ∀ y : Cube 11,
      widthLeftWt 20 (fun j : Fin 41 => y (τ j)) = 4 * leftBlockWt 5 6 y := by
    intro y
    rw [← widthLeftWt_base41 y]
    unfold widthLeftWt
    refine Finset.card_bij (fun j _ => σ j) ?_ ?_ ?_
    · intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hσ_block j).mpr hj'.1, hj'.2⟩
    · intro a _ b _ h; exact σ.injective h
    · intro k hk
      have hk' := (Finset.mem_filter.mp hk).2
      refine ⟨σ.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, σ.apply_symm_apply k⟩
      · exact (hσ_block (σ.symm k)).mp (by simpa using hk'.1)
      · simpa [τ] using hk'.2
  have hwtR : ∀ y : Cube 11,
      widthRightWt 20 (fun j : Fin 41 => y (τ j)) = 3 * leftBlockWt 5 6 y + rightBlockWt 5 6 y := by
    intro y
    rw [← widthRightWt_base41 y]
    unfold widthRightWt
    refine Finset.card_bij (fun j _ => σ j) ?_ ?_ ?_
    · intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      have hge : 20 ≤ (σ j).val := by
        by_contra hlt
        exact absurd ((hσ_block j).mp (by omega)) (by omega)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge, hj'.2⟩
    · intro a _ b _ h; exact σ.injective h
    · intro k hk
      have hk' := (Finset.mem_filter.mp hk).2
      have hge : 20 ≤ (σ.symm k).val := by
        by_contra hlt
        have := (hσ_block (σ.symm k)).mpr (by omega)
        simp only [Equiv.apply_symm_apply] at this
        omega
      refine ⟨σ.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge, ?_⟩, σ.apply_symm_apply k⟩
      simpa [τ] using hk'.2
  -- Pulling `minor (mixedB N m) π` back along `τ` kills `(a ⊕ b)` and gives a `(5, 6)`-symmetric minor of `quinticP N`.
  let πP : Fin (N + 1) → Fin (5 + 6) := fun i => τ (π ⟨i.val, by unfold mixedBArity; omega⟩)
  apply quinticP_no_twoBlockSym hN (by omega : 5 ≤ 5) (by omega : 5 ≤ 6) πP
  intro x y hL hR
  have hkill : ∀ z : Cube 11, minor (quinticP N) πP z = minor (mixedB N m) π (fun j => z (τ j)) := by
    intro z
    change quinticP N (fun i => z (τ (π ⟨i.val, by unfold mixedBArity; omega⟩))) =
      mixedB N m (fun k => z (τ (π k)))
    unfold mixedB
    have ha : τ (π ⟨N + 1, by unfold mixedBArity; omega⟩) = 0 := hτ_ga
    have hb : τ (π ⟨N + 2, by unfold mixedBArity; omega⟩) = 0 := hτ_gb
    simp [ha, hb]
  rw [hkill x, hkill y]
  exact hsym (fun j => x (τ j)) (fun j => y (τ j))
    (by rw [hwtL x, hwtL y, hL])
    (by rw [hwtR x, hwtR y, hL, hR])

/-! ## 3. Unbounded Essential Partition Rank at Orders `s = 2, 3, 4` -/

private theorem epr_numeric_bound {s R r : ℕ} (hs : s = 2 ∨ s = 3 ∨ s = 4) (hr : r < R) :
    (2 : ℤ) ^ r * ((2 : ℤ) ^ s - 2) ^ (4 * (6 * R + 1)) <
      (2 : ℤ) ^ (s * (4 * (6 * R + 1))) := by
  set a : ℤ := (2 : ℤ) ^ s - 2
  set b : ℤ := (2 : ℤ) ^ s
  have ha_pos : 0 < a := by rcases hs with rfl | rfl | rfl <;> decide
  have hab : a < b := by rcases hs with rfl | rfl | rfl <;> decide
  have h6 : (2 : ℤ) * a ^ 6 ≤ b ^ 6 := by rcases hs with rfl | rfl | rfl <;> decide
  have hpow6 : ∀ k : ℕ, (2 : ℤ) ^ k * a ^ (6 * k) ≤ b ^ (6 * k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have heq1 : 6 * (k + 1) = 6 * k + 6 := by omega
      rw [heq1, pow_succ, pow_add, pow_add]
      calc (2 : ℤ) ^ k * 2 * (a ^ (6 * k) * a ^ 6)
          = ((2 : ℤ) ^ k * a ^ (6 * k)) * (2 * a ^ 6) := by ring
        _ ≤ b ^ (6 * k) * b ^ 6 :=
          mul_le_mul ih h6 (by positivity) (by positivity)
  have hrle : (2 : ℤ) ^ r ≤ (2 : ℤ) ^ R :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt hr)
  have hm_split : 4 * (6 * R + 1) = 6 * R + (18 * R + 4) := by omega
  have hpow_rhs : (2 : ℤ) ^ (s * (4 * (6 * R + 1))) = b ^ (4 * (6 * R + 1)) := by
    rw [pow_mul]
  rw [hpow_rhs, hm_split, pow_add a (6 * R) (18 * R + 4), pow_add b (6 * R) (18 * R + 4)]
  have htail : a ^ (18 * R + 4) < b ^ (18 * R + 4) :=
    pow_lt_pow_left₀ hab (le_of_lt ha_pos) (by omega)
  have hlead : (2 : ℤ) ^ r * a ^ (6 * R) ≤ b ^ (6 * R) :=
    le_trans (mul_le_mul_of_nonneg_right hrle (by positivity)) (hpow6 R)
  have hpos_b : 0 < b ^ (6 * R) := by positivity
  calc (2 : ℤ) ^ r * (a ^ (6 * R) * a ^ (18 * R + 4))
      = ((2 : ℤ) ^ r * a ^ (6 * R)) * a ^ (18 * R + 4) := by ring
    _ ≤ b ^ (6 * R) * a ^ (18 * R + 4) :=
        mul_le_mul_of_nonneg_right hlead (by positivity)
    _ < b ^ (6 * R) * b ^ (18 * R + 4) :=
        mul_lt_mul_of_pos_left htail hpos_b

-- Order 2: `matchingBinForm m`

private theorem matchingBinForm_isMultilinear (m : ℕ) : IsMultilinearForm (matchingBinForm m) := by
  intro ν x u v
  unfold matchingBinForm
  rw [← finsetXor_xor]
  refine finsetXor_congr rfl (fun i _ => ?_)
  let p0 : Fin (2 * m) := ⟨2 * i.val, by omega⟩
  let p1 : Fin (2 * m) := ⟨2 * i.val + 1, by omega⟩
  have hν : ν = 0 ∨ ν = 1 := by fin_cases ν <;> simp
  rcases hν with rfl | rfl
  · simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), vAdd]
    change xor ((xor (u p0) (v p0)) && x 1 p1) ((xor (u p1) (v p1)) && x 1 p0) =
      xor (xor (u p0 && x 1 p1) (u p1 && x 1 p0)) (xor (v p0 && x 1 p1) (v p1 && x 1 p0))
    cases u p0 <;> cases v p0 <;> cases u p1 <;> cases v p1 <;> cases x 1 p1 <;> cases x 1 p0 <;> decide
  · simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), vAdd]
    change xor (x 0 p0 && (xor (u p1) (v p1))) (x 0 p1 && (xor (u p0) (v p0))) =
      xor (xor (x 0 p0 && u p1) (x 0 p1 && u p0)) (xor (x 0 p0 && v p1) (x 0 p1 && v p0))
    cases x 0 p0 <;> cases x 0 p1 <;> cases u p1 <;> cases v p1 <;> cases u p0 <;> cases v p0 <;> decide

private theorem matchingBinForm_epr_lb {R r : ℕ} (hr : r < R) :
    ¬ HasEssentialPRLe r (matchingBinForm (4 * (6 * R + 1))) := by
  set m := 4 * (6 * R + 1)
  let emb : (ν : Fin 2) → Fin m → Fin (2 * m) :=
    fun ν i => ⟨2 * i.val + ν.val, by have := i.isLt; have := ν.isLt; omega⟩
  have hdisj : ∀ ν₁ ν₂ : Fin 2, ν₁ ≠ ν₂ → ∀ j₁ j₂ : Fin m, emb ν₁ j₁ ≠ emb ν₂ j₂ := by
    intro ν₁ ν₂ hne j₁ j₂ hEq
    have hv := congrArg Fin.val hEq; dsimp [emb] at hv
    have h1 := ν₁.isLt; have h2 := ν₂.isLt
    exact hne (Fin.ext (by omega))
  have hrest : restrictTensor (matchingBinForm m) emb = diagTensor 2 m := by
    funext x
    unfold restrictTensor matchingBinForm diagTensor
    refine finsetXor_congr rfl (fun i _ => ?_)
    have h00 : finsetXor Finset.univ (fun j : Fin m =>
        if emb 0 j = ⟨2 * i.val, by omega⟩ then x 0 j else false) = x 0 i := by
      rw [finsetXor_subset_of_zero (Finset.singleton_subset_iff.mpr (Finset.mem_univ i))]
      · rw [finsetXor_singleton]; simp [emb]
      · intro j _ hj
        have hne : emb 0 j ≠ ⟨2 * i.val, by omega⟩ := by
          intro h; apply Finset.notMem_singleton.mp hj
          have hv := congrArg Fin.val h; dsimp [emb] at hv; exact Fin.ext (by omega)
        simp [hne]
    have h01 : finsetXor Finset.univ (fun j : Fin m =>
        if emb 0 j = ⟨2 * i.val + 1, by omega⟩ then x 0 j else false) = false := by
      have hcongr : finsetXor Finset.univ (fun j : Fin m =>
          if emb 0 j = ⟨2 * i.val + 1, by omega⟩ then x 0 j else false) =
          finsetXor Finset.univ (fun _ : Fin m => false) :=
        finsetXor_congr rfl (fun j _ => by
          have hne : emb 0 j ≠ ⟨2 * i.val + 1, by omega⟩ := by
            intro h; have hv := congrArg Fin.val h; dsimp [emb] at hv; omega
          exact ite_eq_right hne)
      rw [hcongr]; exact finsetXor_const_false _
    have h10 : finsetXor Finset.univ (fun j : Fin m =>
        if emb 1 j = ⟨2 * i.val, by omega⟩ then x 1 j else false) = false := by
      have hcongr : finsetXor Finset.univ (fun j : Fin m =>
          if emb 1 j = ⟨2 * i.val, by omega⟩ then x 1 j else false) =
          finsetXor Finset.univ (fun _ : Fin m => false) :=
        finsetXor_congr rfl (fun j _ => by
          have hne : emb 1 j ≠ ⟨2 * i.val, by omega⟩ := by
            intro h; have hv := congrArg Fin.val h; dsimp [emb] at hv; omega
          exact ite_eq_right hne)
      rw [hcongr]; exact finsetXor_const_false _
    have h11 : finsetXor Finset.univ (fun j : Fin m =>
        if emb 1 j = ⟨2 * i.val + 1, by omega⟩ then x 1 j else false) = x 1 i := by
      rw [finsetXor_subset_of_zero (Finset.singleton_subset_iff.mpr (Finset.mem_univ i))]
      · rw [finsetXor_singleton]; simp [emb]
      · intro j _ hj
        have hne : emb 1 j ≠ ⟨2 * i.val + 1, by omega⟩ := by
          intro h; apply Finset.notMem_singleton.mp hj
          have hv := congrArg Fin.val h; dsimp [emb] at hv; exact Fin.ext (by omega)
        simp [hne]
    dsimp only
    rw [h00, h01, h10, h11]
    cases hx0 : x 0 i <;> cases hx1 : x 1 i <;> simp [Fin.forall_fin_two, hx0, hx1]
  intro hepr
  have hpr := hasPartitionRankLe_restrictTensor_of_essential (matchingBinForm_isMultilinear m) emb hdisj hepr
  rw [hrest] at hpr
  exact diagTensor_not_hasPartitionRankLe (by omega : 2 ≤ 2)
    (epr_numeric_bound (Or.inl rfl) hr) hpr

-- General polar algebra for disjoint `k`-monomials (covers both `s = 3` and `s = 4` cleanly!)

private theorem rawDiff_comm {n : ℕ} (h1 h2 : Cube n) (f : BoolOp n) :
    rawDiff h1 (rawDiff h2 f) = rawDiff h2 (rawDiff h1 f) := by
  funext x
  unfold rawDiff
  have hadd : vAdd (vAdd x h1) h2 = vAdd (vAdd x h2) h1 := by
    rw [vAdd_assoc, vAdd_comm h1 h2, ← vAdd_assoc]
  rw [hadd]
  cases f (vAdd (vAdd x h2) h1) <;> cases f (vAdd x h1) <;> cases f (vAdd x h2) <;> cases f x <;> decide

private theorem rawDiff_xor {n : ℕ} (h : Cube n) (f g : BoolOp n) :
    rawDiff h (fun x => xor (f x) (g x)) = fun x => xor (rawDiff h f x) (rawDiff h g x) := by
  funext x; unfold rawDiff; dsimp only
  cases f (vAdd x h) <;> cases g (vAdd x h) <;> cases f x <;> cases g x <;> decide

private theorem rawDiff_const_and {n : ℕ} (h : Cube n) (c : Bool) (f : BoolOp n) :
    rawDiff h (fun x => c && f x) = fun x => c && rawDiff h f x := by
  funext x; unfold rawDiff; cases c <;> simp

private theorem rawDiff_trans {n : ℕ} (h h0 : Cube n) (f : BoolOp n) :
    rawDiff h (fun x => f (vAdd x h0)) = fun x => rawDiff h f (vAdd x h0) := by
  funext x; unfold rawDiff; dsimp only
  have : vAdd (vAdd x h) h0 = vAdd (vAdd x h0) h := by
    rw [vAdd_assoc, vAdd_comm h h0, ← vAdd_assoc]
  rw [this]

private theorem iterDiff_succ_right {n : ℕ} : ∀ (s : ℕ) (hs : Fin (s + 1) → Cube n) (f : BoolOp n),
    iterDiff (s + 1) hs f = iterDiff s (fun i => hs i.succ) (rawDiff (hs 0) f)
  | 0, _, _ => rfl
  | s + 1, hs, f => by
    change rawDiff (hs 0) (iterDiff (s + 1) (fun i => hs i.succ) f) =
      rawDiff (hs (Fin.succ 0)) (iterDiff s (fun i => hs i.succ.succ) (rawDiff (hs 0) f))
    rw [iterDiff_succ_right s (fun i => hs i.succ) f]
    have hpush : ∀ (t : ℕ) (h : Cube n) (gs : Fin t → Cube n) (g : BoolOp n),
        rawDiff h (iterDiff t gs g) = iterDiff t gs (rawDiff h g) := by
      intro t
      induction t with
      | zero => intros; rfl
      | succ t ih =>
        intro h gs g
        change rawDiff h (rawDiff (gs 0) (iterDiff t (fun i => gs i.succ) g)) =
          rawDiff (gs 0) (iterDiff t (fun i => gs i.succ) (rawDiff h g))
        rw [rawDiff_comm, ih]
    rw [hpush, rawDiff_comm]
    exact (hpush _ _ _ _).symm

private theorem iterDiff_xor {n : ℕ} : ∀ (s : ℕ) (hs : Fin s → Cube n) (f g : BoolOp n) (x : Cube n),
    iterDiff s hs (fun z => xor (f z) (g z)) x = xor (iterDiff s hs f x) (iterDiff s hs g x)
  | 0, _, _, _, _ => rfl
  | s + 1, hs, f, g, x => by
    unfold iterDiff
    have heq : iterDiff s (fun i => hs i.succ) (fun z => xor (f z) (g z)) =
        fun z => xor (iterDiff s (fun i => hs i.succ) f z) (iterDiff s (fun i => hs i.succ) g z) :=
      funext (fun z => iterDiff_xor s _ f g z)
    rw [heq, rawDiff_xor]

private theorem iterDiff_const_and {n : ℕ} : ∀ (s : ℕ) (hs : Fin s → Cube n) (c : Bool) (f : BoolOp n) (x : Cube n),
    iterDiff s hs (fun z => c && f z) x = (c && iterDiff s hs f x)
  | 0, _, _, _, _ => rfl
  | s + 1, hs, c, f, x => by
    unfold iterDiff
    have heq : iterDiff s (fun i => hs i.succ) (fun z => c && f z) =
        fun z => c && iterDiff s (fun i => hs i.succ) f z :=
      funext (fun z => iterDiff_const_and s _ c f z)
    rw [heq, rawDiff_const_and]

private theorem iterDiff_trans {n : ℕ} : ∀ (s : ℕ) (hs : Fin s → Cube n) (h0 : Cube n) (f : BoolOp n) (x : Cube n),
    iterDiff s hs (fun z => f (vAdd z h0)) x = iterDiff s hs f (vAdd x h0)
  | 0, _, _, _, _ => rfl
  | s + 1, hs, h0, f, x => by
    unfold iterDiff
    have heq : iterDiff s (fun i => hs i.succ) (fun z => f (vAdd z h0)) =
        fun z => iterDiff s (fun i => hs i.succ) f (vAdd z h0) :=
      funext (fun z => iterDiff_trans s _ h0 f z)
    rw [heq, rawDiff_trans]

private theorem polar_finsetXor {α : Type*} {n : ℕ} (s : ℕ) (S : Finset α)
    (F : α → BoolOp n) (hs : Fin s → Cube n) :
    polar s (fun x => finsetXor S (fun a => F a x)) hs =
      finsetXor S (fun a => polar s (F a) hs) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h0 : ∀ (t : ℕ) (gs : Fin t → Cube n) (x : Cube n),
        iterDiff t gs (fun _ => false) x = false := by
      intro t; induction t with
      | zero => intros; rfl
      | succ t ih =>
        intro gs x; change xor (iterDiff t _ _ _) (iterDiff t _ _ _) = false
        rw [ih, ih]; rfl
    unfold polar
    have heq : (fun x : Cube n => finsetXor (∅ : Finset α) (fun a => F a x)) = (fun _ => false) := by
      funext x; exact finsetXor_empty _
    rw [heq, h0, finsetXor_empty]
  | insert a S ha ih =>
    have heq : (fun x : Cube n => finsetXor (insert a S) (fun b => F b x)) =
        (fun x => xor (F a x) (finsetXor S (fun b => F b x))) := by
      funext x; exact finsetXor_insert ha _
    unfold polar at ih ⊢
    rw [heq, iterDiff_xor, ih, finsetXor_insert ha]

/-- Inductive product-by-coordinate rule for `iterDiff`: if `iterDiff (s + 1) _ g = false`
everywhere, then `iterDiff (s + 1)` of `z a && g z` is constant in `x` and equals the Laplace
expansion along `a`. -/
private theorem iterDiff_coord_and_of_vanish {n : ℕ} :
    ∀ (s : ℕ) (a : Fin n) (g : BoolOp n),
      (∀ (hs' : Fin (s + 1) → Cube n) (y : Cube n), iterDiff (s + 1) hs' g y = false) →
      ∀ (hs : Fin (s + 1) → Cube n) (x : Cube n),
        iterDiff (s + 1) hs (fun z => z a && g z) x =
          finsetXor Finset.univ (fun ν : Fin (s + 1) =>
            hs ν a && polar s g (fun i => hs (ν.succAbove i)))
  | 0, a, g, hg, hs, x => by
    have hconst : ∀ y : Cube n, g y = g vZero := by
      intro y
      have h1 := hg (fun _ => y) vZero
      change xor (g (vAdd vZero y)) (g vZero) = false at h1
      rw [zero_vAdd] at h1
      cases hy : g y <;> cases hz : g vZero <;> simp_all
    change xor ((vAdd x (hs 0)) a && g (vAdd x (hs 0))) (x a && g x) = _
    rw [hconst (vAdd x (hs 0)), hconst x]
    have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by ext i; fin_cases i; simp
    rw [huniv, finsetXor_singleton]
    dsimp [polar, iterDiff]
    simp only [vAdd]
    cases x a <;> cases hs 0 a <;> cases g vZero <;> decide
  | s + 1, a, g, hg, hs, x => by
    rw [iterDiff_succ_right (s + 1) hs]
    have hraw : rawDiff (hs 0) (fun z => z a && g z) =
        fun z => xor (z a && rawDiff (hs 0) g z) (hs 0 a && g (vAdd z (hs 0))) := by
      funext z; unfold rawDiff; simp only [vAdd]
      cases z a <;> cases hs 0 a <;> cases g (vAdd z (hs 0)) <;> cases g z <;> decide
    rw [hraw, iterDiff_xor, iterDiff_const_and, iterDiff_trans]
    -- First term: apply IH to `g' := rawDiff (hs 0) g`.
    have hg' : ∀ (hs' : Fin (s + 1) → Cube n) (y : Cube n),
        iterDiff (s + 1) hs' (rawDiff (hs 0) g) y = false := by
      intro hs' y
      have := hg (Fin.cons (hs 0) hs') y
      rw [iterDiff_succ_right (s + 1) (Fin.cons (hs 0) hs') g] at this
      simpa using this
    rw [iterDiff_coord_and_of_vanish s a (rawDiff (hs 0) g) hg' (fun i => hs i.succ) x]
    -- Second term: `iterDiff (s + 1) (tail hs) g` is constant in its argument.
    have hconst : iterDiff (s + 1) (fun i => hs i.succ) g (vAdd x (hs 0)) =
        polar (s + 1) g (fun i => hs i.succ) := by
      have hvan := hg (Fin.cons (vAdd x (hs 0)) (fun i => hs i.succ)) vZero
      change xor (iterDiff (s + 1) (fun i => hs i.succ) g (vAdd vZero (vAdd x (hs 0))))
                 (iterDiff (s + 1) (fun i => hs i.succ) g vZero) = false at hvan
      rw [zero_vAdd] at hvan
      unfold polar
      cases h1 : iterDiff (s + 1) (fun i => hs i.succ) g (vAdd x (hs 0)) <;>
        cases h2 : iterDiff (s + 1) (fun i => hs i.succ) g vZero <;> simp_all
    rw [hconst]
    -- Combine `ν = 0` and `ν = μ.succ` into `Finset.univ : Finset (Fin (s + 2))`.
    have huniv : (Finset.univ : Finset (Fin (s + 2))) =
        insert 0 (Finset.univ.map ⟨Fin.succ, Fin.succ_injective (s + 1)⟩) := by
      ext ν; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, true_and, true_iff]
      refine Fin.cases (Or.inl rfl) (fun μ => Or.inr ⟨μ, rfl⟩) ν
    have hnot0 : (0 : Fin (s + 2)) ∉ Finset.univ.map ⟨Fin.succ, Fin.succ_injective (s + 1)⟩ := by
      simp
    rw [huniv, finsetXor_insert hnot0, Bool.xor_comm]
    congr 1
    · refine finsetXor_bij (fun μ _ => μ.succ)
        (fun μ _ => Finset.mem_map.mpr ⟨μ, Finset.mem_univ μ, rfl⟩)
        (fun _ _ _ _ h => Fin.succ_injective (s + 1) h)
        (fun ν hν => by
          rcases Finset.mem_map.mp hν with ⟨μ, _, rfl⟩
          exact ⟨μ, Finset.mem_univ μ, rfl⟩)
        (fun μ _ => ?_)
      congr 1
      unfold polar
      have hcons : Fin.cons (hs 0) (fun i : Fin s => hs (μ.succAbove i).succ) =
          fun i : Fin (s + 1) => hs (μ.succ.succAbove i) := by
        funext i
        refine Fin.cases (by simp) (fun j => ?_) i
        simp [Fin.succ_succAbove_succ]
      rw [← hcons]
      exact (congrFun (iterDiff_succ_right s (Fin.cons (hs 0) (fun i => hs (μ.succAbove i).succ)) g) vZero).symm

private def monomialProd {n k : ℕ} (idx : Fin k → Fin n) : BoolOp n :=
  fun x => decide (∀ j : Fin k, x (idx j) = true)

private theorem monomialProd_succ {n k : ℕ} (idx : Fin (k + 1) → Fin n) :
    monomialProd idx = fun x => x (idx 0) && monomialProd (fun j => idx j.succ) x := by
  funext x
  simp only [monomialProd]
  by_cases h0 : x (idx 0) = true
  · simp only [h0, Bool.true_and]
    by_cases hrest : ∀ j : Fin k, x (idx j.succ) = true
    · simp only [decide_eq_true hrest, decide_eq_true_eq]
      intro j; exact Fin.cases h0 hrest j
    · simp only [decide_eq_false hrest, decide_eq_false_iff_not]
      intro hall; exact hrest (fun j => hall j.succ)
  · have h0f : x (idx 0) = false := by cases h : x (idx 0) <;> simp_all
    simp only [h0f, Bool.false_and, decide_eq_false_iff_not]
    intro hall; exact h0 (hall 0)

private theorem iterDiff_monomialProd_vanish {n : ℕ} :
    ∀ (k : ℕ) (idx : Fin k → Fin n) (hs : Fin (k + 1) → Cube n) (x : Cube n),
      iterDiff (k + 1) hs (monomialProd idx) x = false
  | 0, idx, hs, x => by
    have hconst : monomialProd idx = fun _ => true := by
      funext z; simp [monomialProd]
    rw [hconst]; rfl
  | k + 1, idx, hs, x => by
    rw [monomialProd_succ]
    change xor (iterDiff (k + 1) (fun i => hs i.succ) (fun z => z (idx 0) && monomialProd (fun j => idx j.succ) z) (vAdd x (hs 0)))
               (iterDiff (k + 1) (fun i => hs i.succ) (fun z => z (idx 0) && monomialProd (fun j => idx j.succ) z) x) = false
    rw [iterDiff_coord_and_of_vanish k (idx 0) _ (iterDiff_monomialProd_vanish k (fun j => idx j.succ)),
        iterDiff_coord_and_of_vanish k (idx 0) _ (iterDiff_monomialProd_vanish k (fun j => idx j.succ))]
    exact bool_xor_self _

private theorem polar_monomialProd_succ {n k : ℕ} (idx : Fin (k + 1) → Fin n)
    (hs : Fin (k + 1) → Cube n) :
    polar (k + 1) (monomialProd idx) hs =
      finsetXor Finset.univ (fun ν : Fin (k + 1) =>
        hs ν (idx 0) && polar k (monomialProd (fun j => idx j.succ)) (fun i => hs (ν.succAbove i))) := by
  unfold polar
  rw [monomialProd_succ]
  exact iterDiff_coord_and_of_vanish k (idx 0) _ (iterDiff_monomialProd_vanish k _) hs vZero

private theorem polar_monomialProd_isMultilinear {n : ℕ} :
    ∀ (k : ℕ) (idx : Fin k → Fin n), IsMultilinearForm (polar k (monomialProd idx))
  | 0, _ => fun ν => Fin.elim0 ν
  | k + 1, idx => by
    intro μ hs u v
    rw [polar_monomialProd_succ, polar_monomialProd_succ, polar_monomialProd_succ, ← finsetXor_xor]
    refine finsetXor_congr rfl (fun ν _ => ?_)
    by_cases hν : ν = μ
    · subst hν
      have hnot : ∀ (w : Cube n) (i : Fin k),
          Function.update hs ν w (ν.succAbove i) = hs (ν.succAbove i) := fun w i =>
        Function.update_of_ne (Fin.succAbove_ne ν i) w hs
      simp only [Function.update_self, hnot, vAdd]
      cases u (idx 0) <;> cases v (idx 0) <;>
        cases polar k (monomialProd (fun j => idx j.succ)) (fun i => hs (ν.succAbove i)) <;> decide
    · have hne : μ ≠ ν := Ne.symm hν
      obtain ⟨j0, hj0⟩ := Fin.exists_succAbove_eq hne
      have hhead : ∀ w : Cube n, Function.update hs μ w ν = hs ν := fun w =>
        Function.update_of_ne hν w hs
      have htail : ∀ w : Cube n,
          (fun i : Fin k => Function.update hs μ w (ν.succAbove i)) =
          Function.update (fun i : Fin k => hs (ν.succAbove i)) j0 w := by
        intro w; funext i
        by_cases hi : i = j0
        · subst hi; simp [hj0]
        · have hne' : ν.succAbove i ≠ μ := by
            rw [← hj0]; exact fun h => hi (Fin.succAbove_right_injective h)
          simp [hi, hne']
      rw [hhead (vAdd u v), hhead u, hhead v, htail (vAdd u v), htail u, htail v]
      rw [polar_monomialProd_isMultilinear k (fun j => idx j.succ) j0]
      cases hs ν (idx 0) <;> simp

private theorem polar_monomialProd_diag {n : ℕ} :
    ∀ (k : ℕ) (idx : Fin k → Fin n) (hs : Fin k → Cube n),
      (∀ ν μ : Fin k, ν ≠ μ → hs ν (idx μ) = false) →
      polar k (monomialProd idx) hs = decide (∀ ν : Fin k, hs ν (idx ν) = true)
  | 0, _, _, _ => by simp [polar, iterDiff, monomialProd]
  | k + 1, idx, hs, hdiag => by
    rw [polar_monomialProd_succ]
    rw [finsetXor_subset_of_zero (Finset.singleton_subset_iff.mpr (Finset.mem_univ (0 : Fin (k + 1))))]
    · rw [finsetXor_singleton]
      have hsucc : (fun i : Fin k => hs ((0 : Fin (k + 1)).succAbove i)) = fun i => hs i.succ := by
        funext i; simp
      rw [hsucc, polar_monomialProd_diag k (fun j => idx j.succ) (fun i => hs i.succ)
          (fun ν μ hne => hdiag ν.succ μ.succ (fun h => hne (Fin.succ_injective _ h)))]
      by_cases h0 : hs 0 (idx 0) = true
      · simp only [h0, Bool.true_and]
        by_cases hrest : ∀ i : Fin k, hs i.succ (idx i.succ) = true
        · rw [decide_eq_true hrest, eq_comm, decide_eq_true_eq]
          intro ν; exact Fin.cases h0 hrest ν
        · rw [decide_eq_false hrest, eq_comm, decide_eq_false_iff_not]
          intro hall; exact hrest (fun i => hall i.succ)
      · have h0f : hs 0 (idx 0) = false := by cases h : hs 0 (idx 0) <;> simp_all
        rw [h0f, Bool.false_and, eq_comm, decide_eq_false_iff_not]
        intro hall; exact h0 (hall 0)
    · intro ν _ hν
      have hne : ν ≠ 0 := Finset.notMem_singleton.mp hν
      rw [hdiag ν 0 hne]; rfl

private theorem disjointCubicSum_epr_lb {R r : ℕ} (hr : r < R) :
    ¬ HasEssentialPRLe r (polar 3 (disjointCubicSum (4 * (6 * R + 1)))) := by
  set m := 4 * (6 * R + 1)
  let idx (i : Fin m) : Fin 3 → Fin (3 * m) :=
    fun ν => ⟨3 * i.val + ν.val, by have := i.isLt; have := ν.isLt; omega⟩
  have hEq : disjointCubicSum m = fun x => finsetXor Finset.univ (fun i : Fin m => monomialProd (idx i) x) := by
    funext x; unfold disjointCubicSum
    refine finsetXor_congr rfl (fun i _ => ?_)
    unfold monomialProd
    cases h0 : x ⟨3 * i.val, by omega⟩ <;>
      cases h1 : x ⟨3 * i.val + 1, by omega⟩ <;>
      cases h2 : x ⟨3 * i.val + 2, by omega⟩ <;>
      simp [Fin.forall_fin_succ, idx, h0, h1, h2]
  have hpol : ∀ hs, polar 3 (disjointCubicSum m) hs =
      finsetXor Finset.univ (fun i : Fin m => polar 3 (monomialProd (idx i)) hs) := fun hs => by
    rw [hEq]; exact polar_finsetXor 3 Finset.univ (fun i => monomialProd (idx i)) hs
  have hml : IsMultilinearForm (polar 3 (disjointCubicSum m)) := by
    intro ν hs u v
    rw [hpol, hpol, hpol, ← finsetXor_xor]
    refine finsetXor_congr rfl (fun i _ => polar_monomialProd_isMultilinear 3 (idx i) ν hs u v)
  let emb : (ν : Fin 3) → Fin m → Fin (3 * m) :=
    fun ν i => ⟨3 * i.val + ν.val, by have := i.isLt; have := ν.isLt; omega⟩
  have hdisj : ∀ ν₁ ν₂ : Fin 3, ν₁ ≠ ν₂ → ∀ j₁ j₂ : Fin m, emb ν₁ j₁ ≠ emb ν₂ j₂ := by
    intro ν₁ ν₂ hne j₁ j₂ hEq'
    have hv := congrArg Fin.val hEq'; dsimp [emb] at hv
    have h1 := ν₁.isLt; have h2 := ν₂.isLt
    exact hne (Fin.ext (by omega))
  have hrest : restrictTensor (polar 3 (disjointCubicSum m)) emb = diagTensor 3 m := by
    funext x
    change polar 3 (disjointCubicSum m) (fun ν => embedVec (emb ν) (x ν)) = diagTensor 3 m x
    rw [hpol]; unfold diagTensor
    refine finsetXor_congr rfl (fun i _ => ?_)
    have hev : ∀ (ν μ : Fin 3), embedVec (emb ν) (x ν) (idx i μ) =
        if ν = μ then x ν i else false := by
      intro ν μ
      unfold embedVec
      by_cases hνμ : ν = μ
      · subst hνμ
        rw [ite_eq_left rfl, finsetXor_subset_of_zero (Finset.singleton_subset_iff.mpr (Finset.mem_univ i))]
        · rw [finsetXor_singleton]; simp [emb, idx]
        · intro j _ hj
          have hne : emb ν j ≠ idx i ν := by
            intro h; apply Finset.notMem_singleton.mp hj
            have hv := congrArg Fin.val h; dsimp [emb, idx] at hv; exact Fin.ext (by omega)
          simp [hne]
      · rw [ite_eq_right hνμ]
        have hcongr : finsetXor Finset.univ (fun j : Fin m => if emb ν j = idx i μ then x ν j else false) =
            finsetXor Finset.univ (fun _ : Fin m => false) :=
          finsetXor_congr rfl (fun j _ => ite_eq_right (fun h => hdisj ν μ hνμ j i h))
        rw [hcongr]; exact finsetXor_const_false _
    rw [polar_monomialProd_diag 3 (idx i) _ (fun ν μ hne => by rw [hev ν μ, ite_eq_right hne])]
    exact decide_eq_decide.mpr (forall_congr' (fun ν => by rw [hev ν ν, ite_eq_left rfl]))
  intro hepr
  have hpr := hasPartitionRankLe_restrictTensor_of_essential hml emb hdisj hepr
  rw [hrest] at hpr
  exact diagTensor_not_hasPartitionRankLe (by omega : 2 ≤ 3)
    (epr_numeric_bound (Or.inr (Or.inl rfl)) hr) hpr

private theorem disjointQuarticSum_epr_lb {R r : ℕ} (hr : r < R) :
    ¬ HasEssentialPRLe r (polar 4 (disjointQuarticSum (4 * (6 * R + 1)))) := by
  set m := 4 * (6 * R + 1)
  let idx (i : Fin m) : Fin 4 → Fin (4 * m) :=
    fun ν => ⟨4 * i.val + ν.val, by have := i.isLt; have := ν.isLt; omega⟩
  have hEq : disjointQuarticSum m = fun x => finsetXor Finset.univ (fun i : Fin m => monomialProd (idx i) x) := by
    funext x; unfold disjointQuarticSum
    refine finsetXor_congr rfl (fun i _ => ?_)
    unfold monomialProd
    cases h0 : x ⟨4 * i.val, by omega⟩ <;>
      cases h1 : x ⟨4 * i.val + 1, by omega⟩ <;>
      cases h2 : x ⟨4 * i.val + 2, by omega⟩ <;>
      cases h3 : x ⟨4 * i.val + 3, by omega⟩ <;>
      simp [Fin.forall_fin_succ, idx, h0, h1, h2, h3]
  have hpol : ∀ hs, polar 4 (disjointQuarticSum m) hs =
      finsetXor Finset.univ (fun i : Fin m => polar 4 (monomialProd (idx i)) hs) := fun hs => by
    rw [hEq]; exact polar_finsetXor 4 Finset.univ (fun i => monomialProd (idx i)) hs
  have hml : IsMultilinearForm (polar 4 (disjointQuarticSum m)) := by
    intro ν hs u v
    rw [hpol, hpol, hpol, ← finsetXor_xor]
    refine finsetXor_congr rfl (fun i _ => polar_monomialProd_isMultilinear 4 (idx i) ν hs u v)
  let emb : (ν : Fin 4) → Fin m → Fin (4 * m) :=
    fun ν i => ⟨4 * i.val + ν.val, by have := i.isLt; have := ν.isLt; omega⟩
  have hdisj : ∀ ν₁ ν₂ : Fin 4, ν₁ ≠ ν₂ → ∀ j₁ j₂ : Fin m, emb ν₁ j₁ ≠ emb ν₂ j₂ := by
    intro ν₁ ν₂ hne j₁ j₂ hEq'
    have hv := congrArg Fin.val hEq'; dsimp [emb] at hv
    have h1 := ν₁.isLt; have h2 := ν₂.isLt
    exact hne (Fin.ext (by omega))
  have hrest : restrictTensor (polar 4 (disjointQuarticSum m)) emb = diagTensor 4 m := by
    funext x
    change polar 4 (disjointQuarticSum m) (fun ν => embedVec (emb ν) (x ν)) = diagTensor 4 m x
    rw [hpol]; unfold diagTensor
    refine finsetXor_congr rfl (fun i _ => ?_)
    have hev : ∀ (ν μ : Fin 4), embedVec (emb ν) (x ν) (idx i μ) =
        if ν = μ then x ν i else false := by
      intro ν μ
      unfold embedVec
      by_cases hνμ : ν = μ
      · subst hνμ
        rw [ite_eq_left rfl, finsetXor_subset_of_zero (Finset.singleton_subset_iff.mpr (Finset.mem_univ i))]
        · rw [finsetXor_singleton]; simp [emb, idx]
        · intro j _ hj
          have hne : emb ν j ≠ idx i ν := by
            intro h; apply Finset.notMem_singleton.mp hj
            have hv := congrArg Fin.val h; dsimp [emb, idx] at hv; exact Fin.ext (by omega)
          simp [hne]
      · rw [ite_eq_right hνμ]
        have hcongr : finsetXor Finset.univ (fun j : Fin m => if emb ν j = idx i μ then x ν j else false) =
            finsetXor Finset.univ (fun _ : Fin m => false) :=
          finsetXor_congr rfl (fun j _ => ite_eq_right (fun h => hdisj ν μ hνμ j i h))
        rw [hcongr]; exact finsetXor_const_false _
    rw [polar_monomialProd_diag 4 (idx i) _ (fun ν μ hne => by rw [hev ν μ, ite_eq_right hne])]
    exact decide_eq_decide.mpr (forall_congr' (fun ν => by rw [hev ν ν, ite_eq_left rfl]))
  intro hepr
  have hpr := hasPartitionRankLe_restrictTensor_of_essential hml emb hdisj hepr
  rw [hrest] at hpr
  exact diagTensor_not_hasPartitionRankLe (by omega : 2 ≤ 4)
    (epr_numeric_bound (Or.inr (Or.inr rfl)) hr) hpr

theorem mixedB_unbounded_epr (R : ℕ) :
    ∃ m : ℕ, 4 ∣ m ∧ 4 ≤ m ∧
      (∀ r < R, ¬ HasEssentialPRLe r (matchingBinForm m)) ∧
      (∀ r < R, ¬ HasEssentialPRLe r (polar 3 (disjointCubicSum m))) ∧
      (∀ r < R, ¬ HasEssentialPRLe r (polar 4 (disjointQuarticSum m))) :=
  ⟨4 * (6 * R + 1), ⟨6 * R + 1, rfl⟩, by omega,
   fun _ hr => matchingBinForm_epr_lb hr,
   fun _ hr => disjointCubicSum_epr_lb hr,
   fun _ hr => disjointQuarticSum_epr_lb hr⟩

/-! ## 4. Failure of Injective One-Arrow Choice for `MixedBFamily` -/

private theorem andOp_mem_mixedBFamily {p : ℕ} (hp : 3 ≤ p) :
    MixedBFamily p (fun y : Cube p => y ⟨0, by omega⟩ && y ⟨1, by omega⟩) := by
  obtain ⟨_, N, hN, πP, hπP⟩ := andOp_mem_quinticPFamily hp
  let π : Fin (mixedBArity N 4) → Fin p := fun k =>
    if hk : k.val < N + 1 then πP ⟨k.val, hk⟩ else ⟨0, by omega⟩
  refine ⟨by omega, N, 4, hN, ⟨1, rfl⟩, by omega, π, ?_⟩
  funext y
  dsimp only [minor, mixedB]
  have ha : π ⟨N + 1, by unfold mixedBArity; omega⟩ = ⟨0, by omega⟩ := by
    simp only [π]; exact dite_eq_right (by omega)
  have hb : π ⟨N + 2, by unfold mixedBArity; omega⟩ = ⟨0, by omega⟩ := by
    simp only [π]; exact dite_eq_right (by omega)
  have hclk : (fun i : Fin (N + 1) => y (π ⟨i.val, by unfold mixedBArity; omega⟩)) =
      fun i => y (πP i) := by
    funext i; simp only [π, dite_eq_left i.isLt]
  rw [ha, hb, hclk]
  simpa [minor] using congrFun hπP y

/-- Pad `A ⊆ Fin (4 * (B + 1))` (with `|A| ≤ B`) so that each `i ∈ A` is preserved and appears
4 times total, while remaining indices map to `(u0, u0)` in a multiple of 4, making `matchingSum = 0`. -/
private theorem build_zero_matching_map {B p : ℕ}
    (A : Finset (Fin (4 * (B + 1)))) (hA : A.card ≤ B) (u0 : Fin p)
    (target : Fin (4 * (B + 1)) → Fin 2 → Fin p) :
    ∃ φ : Fin (4 * (B + 1)) → Fin 2 → Fin p,
      (∀ i ∈ A, ∀ ν, φ i ν = target i ν) ∧
      (∀ y : Cube p,
        matchingSum (4 * (B + 1))
          (fun j : Fin (2 * (4 * (B + 1))) =>
            y (φ ⟨j.val / 2, by omega⟩ ⟨j.val % 2, Nat.mod_lt _ (by omega)⟩)) = 0) := by
  classical
  let m := 4 * (B + 1)
  let k := A.card
  have hkB : k ≤ B := hA
  let rest : Finset (Fin m) := Finset.univ \ A
  have hrest_card : rest.card = m - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]
  let eA : Fin k ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let eR : Fin (m - k) ≃ rest := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hrest_card])).symm
  let φ : Fin m → Fin 2 → Fin p := fun i ν =>
    if hi : i ∈ A then target i ν
    else
      let r := (eR.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).val
      if hr : r < 3 * k then target (eA ⟨r / 3, by omega⟩).1 ν else u0
  refine ⟨φ, fun i hi ν => by simp only [φ, dite_eq_left hi], fun y => ?_⟩
  have hedge : ∀ i : Fin m,
      (if y (φ ⟨(2 * i.val) / 2, by omega⟩ ⟨(2 * i.val) % 2, Nat.mod_lt _ (by omega)⟩) = true ∧
          y (φ ⟨(2 * i.val + 1) / 2, by omega⟩ ⟨(2 * i.val + 1) % 2, Nat.mod_lt _ (by omega)⟩) = true
       then (1 : ZMod 4) else 0) =
      (if y (φ i 0) = true ∧ y (φ i 1) = true then (1 : ZMod 4) else 0) := fun i => by
    have h0a : (⟨(2 * i.val) / 2, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
    have h0b : (⟨(2 * i.val) % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = 0 := Fin.ext (by dsimp; omega)
    have h1a : (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
    have h1b : (⟨(2 * i.val + 1) % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = 1 := Fin.ext (by dsimp; omega)
    rw [h0a, h0b, h1a, h1b]
  unfold matchingSum
  rw [Finset.sum_congr rfl (fun i _ => hedge i)]
  let val (i : Fin m) : ZMod 4 := if y (φ i 0) = true ∧ y (φ i 1) = true then 1 else 0
  let tval (t : Fin k) : ZMod 4 :=
    if y (target (eA t).1 0) = true ∧ y (target (eA t).1 1) = true then 1 else 0
  have hpart : (∑ i : Fin m, val i) = (∑ i ∈ A, val i) + (∑ i ∈ rest, val i) := by
    have hunion : A ∪ rest = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ A)
    rw [← hunion, Finset.sum_union Finset.disjoint_sdiff]
  rw [hpart]
  have hsumA : (∑ i ∈ A, val i) = ∑ t : Fin k, tval t := by
    rw [← Finset.sum_coe_sort A]
    refine Fintype.sum_equiv eA.symm _ _ (fun x => ?_)
    simp [val, tval, φ, x.2]
  have hsumR : (∑ i ∈ rest, val i) =
      ∑ r : Fin (m - k),
        if hr : r.val < 3 * k then tval ⟨r.val / 3, by omega⟩
        else (if y u0 = true then (1 : ZMod 4) else 0) := by
    rw [← Finset.sum_coe_sort rest]
    refine Fintype.sum_equiv eR.symm _ _ (fun x => ?_)
    have hnotA : x.1 ∉ A := (Finset.mem_sdiff.mp x.2).2
    by_cases hr : (eR.symm x).val < 3 * k
    · simp only [val, tval, φ, dite_eq_right hnotA, dite_eq_left hr]
    · simp only [val, φ, dite_eq_right hnotA, dite_eq_right hr, and_self]
  let Ipad : Finset (Fin (m - k)) := Finset.univ.filter (fun r => r.val < 3 * k)
  let Iu0 : Finset (Fin (m - k)) := Finset.univ.filter (fun r => 3 * k ≤ r.val)
  have hU : Ipad ∪ Iu0 = Finset.univ := by
    ext r; simp only [Ipad, Iu0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  have hdisj : Disjoint Ipad Iu0 := by
    rw [Finset.disjoint_left]; intro r h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hsumPad : (∑ r ∈ Ipad,
      if hr : r.val < 3 * k then tval ⟨r.val / 3, by omega⟩
      else (if y u0 = true then (1 : ZMod 4) else 0)) =
      3 * ∑ t : Fin k, tval t := by
    have hEq : (∑ r ∈ Ipad,
        if hr : r.val < 3 * k then tval ⟨r.val / 3, by omega⟩
        else (if y u0 = true then (1 : ZMod 4) else 0)) =
        ∑ q : Fin k × Fin 3, tval q.1 := by
      refine Finset.sum_bij
        (fun r hr => (⟨r.val / 3, by have := (Finset.mem_filter.mp hr).2; omega⟩,
                      ⟨r.val % 3, Nat.mod_lt _ (by omega)⟩))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro a _ b _ hEq'
        have h1 := congrArg (fun q : Fin k × Fin 3 => q.1.val) hEq'
        have h2 := congrArg (fun q : Fin k × Fin 3 => q.2.val) hEq'
        dsimp at h1 h2; exact Fin.ext (by omega)
      · intro q _
        have hlt : 3 * q.1.val + q.2.val < 3 * k := by have := q.1.isLt; have := q.2.isLt; omega
        refine ⟨⟨3 * q.1.val + q.2.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
          Prod.ext (Fin.ext (by have := q.2.isLt; dsimp; omega))
                   (Fin.ext (by have := q.2.isLt; dsimp; omega))⟩
      · intro r hr
        have hlt := (Finset.mem_filter.mp hr).2
        simp only [dite_eq_left hlt]
    rw [hEq, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    simp [Finset.sum_const, nsmul_eq_mul]
  have hsumU0 : (∑ r ∈ Iu0,
      if hr : r.val < 3 * k then tval ⟨r.val / 3, by omega⟩
      else (if y u0 = true then (1 : ZMod 4) else 0)) = 0 := by
    have hcongr : ∀ r ∈ Iu0,
        (if hr : r.val < 3 * k then tval ⟨r.val / 3, by omega⟩
         else (if y u0 = true then (1 : ZMod 4) else 0)) =
        (if y u0 = true then (1 : ZMod 4) else 0) := fun r hr => by
      have hge := (Finset.mem_filter.mp hr).2
      have hnot : ¬ r.val < 3 * k := by omega
      simp [dite_eq_right hnot]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    have hcard : Iu0.card = m - 4 * k := by
      have hEq : Iu0 = Finset.univ.filter (fun r : Fin (m - k) => 3 * k ≤ r.val ∧ r.val < m - k) := by
        ext r; simp only [Iu0, Finset.mem_filter, Finset.mem_univ, true_and, iff_self_and]; intro _; exact r.isLt
      rw [hEq]
      have hbij : (Finset.univ.filter (fun r : Fin (m - k) => 3 * k ≤ r.val ∧ r.val < m - k)).card =
          (Finset.univ : Finset (Fin (m - 4 * k))).card := by
        refine Finset.card_bij
          (fun r hr => ⟨r.val - 3 * k, by have := (Finset.mem_filter.mp hr).2; omega⟩)
          (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro a ha b hb hEq'
          have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
          have hv := congrArg Fin.val hEq'; dsimp at hv; exact Fin.ext (by omega)
        · intro t _
          refine ⟨⟨3 * k + t.val, by have := t.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by have := t.isLt; dsimp; omega⟩,
            Fin.ext (by dsimp; omega)⟩
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    rw [hcard]
    have h4z : ((m - 4 * k : ℕ) : ZMod 4) = 0 := by
      rw [← ZMod.natCast_mod]
      have : (m - 4 * k) % 4 = 0 := by omega
      rw [this]; rfl
    rw [h4z, zero_mul]
  rw [hsumA, hsumR, ← hU, Finset.sum_union hdisj, hsumPad, hsumU0, add_zero]
  have h4 : (1 + 3 : ZMod 4) = 0 := by decide
  calc (∑ t : Fin k, tval t) + 3 * ∑ t : Fin k, tval t
      = (1 + 3) * ∑ t : Fin k, tval t := by ring
    _ = 0 := by rw [h4, zero_mul]

/-- Pad `A ⊆ Fin (4 * (B + 1))` (with `|A| ≤ B`) so that each `i ∈ A` is duplicated once and
remaining indices (an even number!) map to constant `u0`, making `finsetXor` vanish identically. -/
private theorem build_zero_xor_block_map {B p s : ℕ} (hs : 1 ≤ s)
    (A : Finset (Fin (4 * (B + 1)))) (hA : A.card ≤ B) (u0 : Fin p)
    (target : Fin (4 * (B + 1)) → Fin s → Fin p) :
    ∃ φ : Fin (4 * (B + 1)) → Fin s → Fin p,
      (∀ i ∈ A, ∀ ν, φ i ν = target i ν) ∧
      (∀ y : Cube p,
        finsetXor Finset.univ
          (fun i : Fin (4 * (B + 1)) => decide (∀ ν : Fin s, y (φ i ν) = true)) = false) := by
  classical
  let m := 4 * (B + 1)
  let k := A.card
  have hkB : k ≤ B := hA
  let rest : Finset (Fin m) := Finset.univ \ A
  have hrest_card : rest.card = m - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]
  let eA : Fin k ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let eR : Fin (m - k) ≃ rest := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hrest_card])).symm
  let φ : Fin m → Fin s → Fin p := fun i ν =>
    if hi : i ∈ A then target i ν
    else
      let r := (eR.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).val
      if hr : r < k then target (eA ⟨r, hr⟩).1 ν else u0
  refine ⟨φ, fun i hi ν => by simp only [φ, dite_eq_left hi], fun y => ?_⟩
  let val (i : Fin m) : Bool := decide (∀ ν : Fin s, y (φ i ν) = true)
  let tval (t : Fin k) : Bool := decide (∀ ν : Fin s, y (target (eA t).1 ν) = true)
  have hpart : finsetXor Finset.univ val = xor (finsetXor A val) (finsetXor rest val) := by
    have hunion : A ∪ rest = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ A)
    rw [← hunion, finsetXor_union Finset.disjoint_sdiff]
  rw [hpart]
  have hAeq : finsetXor A val = finsetXor Finset.univ tval := by
    refine finsetXor_bij (fun i hi => eA.symm ⟨i, hi⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb h => congrArg Subtype.val (eA.symm.injective h))
      (fun t _ => ⟨(eA t).1, (eA t).2, eA.symm_apply_apply t⟩)
      (fun i hi => by
        have heq : (eA (eA.symm ⟨i, hi⟩)).1 = i := congrArg Subtype.val (eA.apply_symm_apply ⟨i, hi⟩)
        simp only [val, tval, φ, dite_eq_left hi, heq])
  let Ipad : Finset (Fin (m - k)) := Finset.univ.filter (fun r => r.val < k)
  let Iu0 : Finset (Fin (m - k)) := Finset.univ.filter (fun r => k ≤ r.val)
  have hReq : finsetXor rest val =
      finsetXor Finset.univ (fun r : Fin (m - k) =>
        if hr : r.val < k then tval ⟨r.val, hr⟩ else y u0) := by
    refine finsetXor_bij (fun i hi => eR.symm ⟨i, hi⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb h => congrArg Subtype.val (eR.symm.injective h))
      (fun r _ => ⟨(eR r).1, (eR r).2, eR.symm_apply_apply r⟩)
      (fun i hi => by
        have hnotA : i ∉ A := (Finset.mem_sdiff.mp hi).2
        simp only [val, φ, dite_eq_right hnotA]
        split_ifs with hr
        · rfl
        · cases hy : y u0
          · rw [decide_eq_false_iff_not]; intro hall; exact Bool.noConfusion (hall ⟨0, hs⟩)
          · rw [decide_eq_true_eq]; intro _; rfl)
  have hU : Ipad ∪ Iu0 = Finset.univ := by
    ext r; simp only [Ipad, Iu0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  have hdisj : Disjoint Ipad Iu0 := by
    rw [Finset.disjoint_left]; intro r h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hPad : finsetXor Ipad (fun r : Fin (m - k) =>
      if hr : r.val < k then tval ⟨r.val, hr⟩ else y u0) =
      finsetXor Finset.univ tval := by
    refine finsetXor_bij (fun r hr => ⟨r.val, (Finset.mem_filter.mp hr).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (by have hv := congrArg Fin.val h; exact hv))
      (fun t _ => ⟨⟨t.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩, Fin.ext rfl⟩)
      (fun r hr => by have hlt := (Finset.mem_filter.mp hr).2; simp only [dite_eq_left hlt])
  have hU0 : finsetXor Iu0 (fun r : Fin (m - k) =>
      if hr : r.val < k then tval ⟨r.val, hr⟩ else y u0) = false := by
    have hcongr : finsetXor Iu0 (fun r : Fin (m - k) =>
        if hr : r.val < k then tval ⟨r.val, hr⟩ else y u0) =
        finsetXor Iu0 (fun _ => y u0) :=
      finsetXor_congr rfl (fun r hr => by
        have hge := (Finset.mem_filter.mp hr).2
        have hnot : ¬ r.val < k := by omega
        simp [dite_eq_right hnot])
    rw [hcongr]
    cases hy : y u0
    · exact finsetXor_const_false _
    · unfold finsetXor
      have hfilt : Iu0.filter (fun _ => true = true) = Iu0 := by ext r; simp
      rw [hfilt, decide_eq_false_iff_not]
      have hcard : Iu0.card = m - 2 * k := by
        have hbij : Iu0.card = (Finset.univ : Finset (Fin (m - 2 * k))).card := by
          refine Finset.card_bij
            (fun r hr => ⟨r.val - k, by have := r.isLt; have := (Finset.mem_filter.mp hr).2; omega⟩)
            (fun _ _ => Finset.mem_univ _) ?_ ?_
          · intro a ha b hb hEq'
            have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
            have hv := congrArg Fin.val hEq'; dsimp at hv; exact Fin.ext (by omega)
          · intro t _
            refine ⟨⟨k + t.val, by have := t.isLt; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩
        rw [hbij, Finset.card_univ, Fintype.card_fin]
      rw [hcard]; omega
  rw [hAeq, hReq, ← hU, finsetXor_union hdisj, hPad, hU0]
  simp

theorem mixedB_no_injectiveOneArrow (B : ℕ) :
    ¬ HasInjectiveOneArrowChoice MixedBFamily B := by
  classical
  rintro ⟨I, hcard, hov⟩
  let p := 2 * B + 5
  let N := 8 * B + 15
  let m := 4 * (B + 1)
  let g : BoolOp p := fun y => y ⟨0, by omega⟩ && y ⟨1, by omega⟩
  have hg_mem : MixedBFamily p g := andOp_mem_mixedBFamily (by omega)
  have hf_mem : MixedBFamily (mixedBArity N m) (mixedB N m) :=
    ⟨by unfold mixedBArity; omega, N, m, by omega, ⟨B + 1, rfl⟩, by omega, id, rfl⟩
  let S := I (mixedBArity N m) (mixedB N m)
  let T := I p g
  have hScard : S.card ≤ B := hcard _ _ hf_mem
  have hTcard : T.card ≤ B := hcard p g hg_mem
  let s0 : Fin p := ⟨0, by omega⟩
  let s1 : Fin p := ⟨1, by omega⟩
  let U : Finset (Fin p) := Finset.univ \ (T ∪ {s0, s1})
  have hUcard : B + 3 ≤ U.card := by
    have h1 : (T ∪ {s0, s1}).card ≤ B + 2 := by
      calc (T ∪ {s0, s1}).card ≤ T.card + ({s0, s1} : Finset (Fin p)).card := Finset.card_union_le _ _
        _ ≤ B + 2 := by have := Finset.card_le_two (a := s0) (b := s1); omega
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
  let U' := U.erase u0
  have hU'card : B + 2 ≤ U'.card := by rw [Finset.card_erase_of_mem hu0]; omega
  -- Inject ALL of `S` into `U'` (disjoint from `T ∪ {s0, s1, u0}`).
  let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let eU' : Fin U'.card ≃ U' := (Fintype.equivFinOfCardEq (Fintype.card_coe U')).symm
  let dAll : Fin (mixedBArity N m) → Fin p := fun k =>
    if hk : k ∈ S then (eU' ⟨(eS.symm ⟨k, hk⟩).val, by omega⟩).1 else u0
  have hdAll_mem : ∀ k ∈ S, dAll k ∈ U' := fun k hk => by
    simp only [dAll, dite_eq_left hk]; exact (eU' _).2
  have hdAll_inj : Set.InjOn dAll (S : Set (Fin (mixedBArity N m))) := by
    intro a ha b hb hEq
    have ha' : a ∈ S := ha; have hb' : b ∈ S := hb
    simp only [dAll, dite_eq_left ha', dite_eq_left hb'] at hEq
    have hsub := eU'.injective (Subtype.ext hEq)
    have hval := congrArg Fin.val hsub
    exact congrArg Subtype.val (eS.symm.injective (Fin.ext hval))
  have hu0_notT : u0 ∉ T := by
    have h := (Finset.mem_sdiff.mp hu0).2
    simp only [Finset.mem_union, not_or] at h; exact h.1
  have hdAll_props : ∀ k ∈ S, dAll k ∉ T ∧ dAll k ≠ u0 := fun k hk => by
    have hm := hdAll_mem k hk
    have hne := (Finset.mem_erase.mp hm).1
    have hU := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hm).2).2
    simp only [Finset.mem_union, not_or] at hU
    exact ⟨hU.1, hne⟩
  -- 1. Clock block (`0 .. N`) via `QuinticP.build_padded_and_map`.
  let Mclk : Finset (Fin N) :=
    Finset.univ.filter (fun i : Fin N => (⟨i.val + 1, by unfold mixedBArity; omega⟩ : Fin (mixedBArity N m)) ∈ S)
  have hMclk : Mclk.card ≤ B := by
    have hinj : Mclk.card ≤ S.card := by
      refine Finset.card_le_card_of_injOn
        (fun i : Fin N => (⟨i.val + 1, by unfold mixedBArity; omega⟩ : Fin (mixedBArity N m)))
        (fun i hi => (Finset.mem_filter.mp hi).2)
        (fun a _ b _ h => Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
    omega
  obtain ⟨πP, hπP0, hπPM, hπP_minor⟩ :=
    build_padded_and_map Mclk hMclk s0 s1 u0
      (fun i => dAll ⟨i.val + 1, by unfold mixedBArity; omega⟩)
  -- 2. Matching block (`2 * m` bits): touched edges `AR`.
  let rIdx (i : Fin m) (ν : Fin 2) : Fin (mixedBArity N m) :=
    ⟨(N + 1) + 2 + (2 * i.val + ν.val), by unfold mixedBArity; have := i.isLt; have := ν.isLt; omega⟩
  let AR : Finset (Fin m) := Finset.univ.filter (fun i => rIdx i 0 ∈ S ∨ rIdx i 1 ∈ S)
  have hAR : AR.card ≤ B := by
    have hle : AR.card ≤ S.card := by
      refine Finset.card_le_card_of_injOn
        (fun i : Fin m => if rIdx i 0 ∈ S then rIdx i 0 else rIdx i 1)
        (fun i hi => by
          dsimp only
          rcases (Finset.mem_filter.mp hi).2 with h0 | h1
          · rw [ite_eq_left h0]; exact h0
          · by_cases h0 : rIdx i 0 ∈ S
            · rw [ite_eq_left h0]; exact h0
            · rw [ite_eq_right h0]; exact h1)
        (fun a _ b _ hEq => by
          dsimp only at hEq
          have hv := congrArg Fin.val hEq
          split_ifs at hv <;> (dsimp [rIdx] at hv; exact Fin.ext (by omega)))
    omega
  obtain ⟨φR, hφR_A, hφR_zero⟩ :=
    build_zero_matching_map AR hAR u0 (fun i ν => dAll (rIdx i ν))
  -- 3. Cubic block (`3 * m` bits): touched triples `AC`.
  let cIdx (i : Fin m) (ν : Fin 3) : Fin (mixedBArity N m) :=
    ⟨(N + 1) + 2 + 2 * m + (3 * i.val + ν.val), by unfold mixedBArity; have := i.isLt; have := ν.isLt; omega⟩
  let AC : Finset (Fin m) := Finset.univ.filter (fun i => ∃ ν : Fin 3, cIdx i ν ∈ S)
  have hAC : AC.card ≤ B := by
    have hle : AC.card ≤ S.card := by
      refine Finset.card_le_card_of_injOn
        (fun i : Fin m => if cIdx i 0 ∈ S then cIdx i 0 else if cIdx i 1 ∈ S then cIdx i 1 else cIdx i 2)
        (fun i hi => by
          dsimp only
          obtain ⟨ν, hν⟩ := (Finset.mem_filter.mp hi).2
          by_cases h0 : cIdx i 0 ∈ S
          · rw [ite_eq_left h0]; exact h0
          · rw [ite_eq_right h0]
            by_cases h1 : cIdx i 1 ∈ S
            · rw [ite_eq_left h1]; exact h1
            · rw [ite_eq_right h1]
              have hν2 : ν = 2 := by fin_cases ν <;> simp_all
              rwa [← hν2])
        (fun a _ b _ hEq => by
          dsimp only at hEq
          have hv := congrArg Fin.val hEq
          split_ifs at hv <;> (dsimp [cIdx] at hv; exact Fin.ext (by omega)))
    omega
  obtain ⟨φC, hφC_A, hφC_zero⟩ :=
    build_zero_xor_block_map (by omega : 1 ≤ 3) AC hAC u0 (fun i ν => dAll (cIdx i ν))
  -- 4. Quartic block (`4 * m` bits): touched quadruples `AF`.
  let fIdx (i : Fin m) (ν : Fin 4) : Fin (mixedBArity N m) :=
    ⟨(N + 1) + 2 + 2 * m + 3 * m + (4 * i.val + ν.val), by unfold mixedBArity; have := i.isLt; have := ν.isLt; omega⟩
  let AF : Finset (Fin m) := Finset.univ.filter (fun i => ∃ ν : Fin 4, fIdx i ν ∈ S)
  have hAF : AF.card ≤ B := by
    have hle : AF.card ≤ S.card := by
      refine Finset.card_le_card_of_injOn
        (fun i : Fin m =>
          if fIdx i 0 ∈ S then fIdx i 0
          else if fIdx i 1 ∈ S then fIdx i 1
          else if fIdx i 2 ∈ S then fIdx i 2 else fIdx i 3)
        (fun i hi => by
          dsimp only
          obtain ⟨ν, hν⟩ := (Finset.mem_filter.mp hi).2
          by_cases h0 : fIdx i 0 ∈ S
          · rw [ite_eq_left h0]; exact h0
          · rw [ite_eq_right h0]
            by_cases h1 : fIdx i 1 ∈ S
            · rw [ite_eq_left h1]; exact h1
            · rw [ite_eq_right h1]
              by_cases h2 : fIdx i 2 ∈ S
              · rw [ite_eq_left h2]; exact h2
              · rw [ite_eq_right h2]
                have hν3 : ν = 3 := by fin_cases ν <;> simp_all
                rwa [← hν3])
        (fun a _ b _ hEq => by
          dsimp only at hEq
          have hv := congrArg Fin.val hEq
          split_ifs at hv <;> (dsimp [fIdx] at hv; exact Fin.ext (by omega)))
    omega
  obtain ⟨φF, hφF_A, hφF_zero⟩ :=
    build_zero_xor_block_map (by omega : 1 ≤ 4) AF hAF u0 (fun i ν => dAll (fIdx i ν))
  -- Assemble the full substitution `π : Fin (mixedBArity N m) → Fin p`.
  let π : Fin (mixedBArity N m) → Fin p := fun k =>
    if h1 : k.val < N + 1 then πP ⟨k.val, h1⟩
    else if h2 : k.val < (N + 1) + 2 then dAll k
    else if h3 : k.val < (N + 1) + 2 + 2 * m then
      let off := k.val - ((N + 1) + 2)
      φR ⟨off / 2, by omega⟩ ⟨off % 2, Nat.mod_lt _ (by omega)⟩
    else if h4 : k.val < (N + 1) + 2 + 2 * m + 3 * m then
      let off := k.val - ((N + 1) + 2 + 2 * m)
      φC ⟨off / 3, by omega⟩ ⟨off % 3, Nat.mod_lt _ (by omega)⟩
    else
      let off := k.val - ((N + 1) + 2 + 2 * m + 3 * m)
      φF ⟨off / 4, by have := k.isLt; unfold mixedBArity at this; omega⟩
         ⟨off % 4, Nat.mod_lt _ (by omega)⟩
  -- Check `π` on `0` and on every `k ∈ S` with `k.val ≠ 0`.
  have hπ_zero : π ⟨0, by unfold mixedBArity; omega⟩ = u0 := by
    simp only [π, dite_eq_left (by omega : 0 < N + 1)]
    exact hπP0
  have hπ_S_pos : ∀ k ∈ S, k.val ≠ 0 → π k = dAll k := by
    intro k hkS hk0
    by_cases h1 : k.val < N + 1
    · simp only [π, dite_eq_left h1]
      let i : Fin N := ⟨k.val - 1, by omega⟩
      have hiM : i ∈ Mclk := by
        simp only [Mclk, Finset.mem_filter, Finset.mem_univ, true_and]
        have hEq : (⟨i.val + 1, by unfold mixedBArity; omega⟩ : Fin (mixedBArity N m)) = k :=
          Fin.ext (by dsimp [i]; omega)
        rwa [hEq]
      have hsucc : (⟨k.val, h1⟩ : Fin (N + 1)) = i.succ := Fin.ext (by dsimp [i]; omega)
      rw [hsucc, hπPM i hiM]
      congr 1; exact Fin.ext (by dsimp [i]; omega)
    · by_cases h2 : k.val < (N + 1) + 2
      · simp only [π, dite_eq_right h1, dite_eq_left h2]
      · by_cases h3 : k.val < (N + 1) + 2 + 2 * m
        · simp only [π, dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]
          set off := k.val - ((N + 1) + 2)
          let i : Fin m := ⟨off / 2, by omega⟩
          let ν : Fin 2 := ⟨off % 2, Nat.mod_lt _ (by omega)⟩
          have hrk : rIdx i ν = k := Fin.ext (by dsimp [rIdx, i, ν, off]; omega)
          have hiA : i ∈ AR := by
            simp only [AR, Finset.mem_filter, Finset.mem_univ, true_and]
            rcases (by omega : off % 2 = 0 ∨ off % 2 = 1) with h0 | h1
            · have hν0 : ν = 0 := Fin.ext h0
              exact Or.inl (by rw [← hν0, hrk]; exact hkS)
            · have hν1 : ν = 1 := Fin.ext h1
              exact Or.inr (by rw [← hν1, hrk]; exact hkS)
          rw [hφR_A i hiA ν, hrk]
        · by_cases h4 : k.val < (N + 1) + 2 + 2 * m + 3 * m
          · simp only [π, dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_left h4]
            set off := k.val - ((N + 1) + 2 + 2 * m)
            let i : Fin m := ⟨off / 3, by omega⟩
            let ν : Fin 3 := ⟨off % 3, Nat.mod_lt _ (by omega)⟩
            have hck : cIdx i ν = k := Fin.ext (by dsimp [cIdx, i, ν, off]; omega)
            have hiA : i ∈ AC := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ν, by rwa [hck]⟩
            rw [hφC_A i hiA ν, hck]
          · simp only [π, dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4]
            set off := k.val - ((N + 1) + 2 + 2 * m + 3 * m)
            let i : Fin m := ⟨off / 4, by have := k.isLt; unfold mixedBArity at this; omega⟩
            let ν : Fin 4 := ⟨off % 4, Nat.mod_lt _ (by omega)⟩
            have hfk : fIdx i ν = k := Fin.ext (by dsimp [fIdx, i, ν, off]; omega)
            have hiA : i ∈ AF := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ν, by rwa [hfk]⟩
            rw [hφF_A i hiA ν, hfk]
  -- Check `minor (mixedB N m) π = g`.
  have hminor : minor (mixedB N m) π = g := by
    funext y
    dsimp only [minor, mixedB]
    have hclk : (fun i : Fin (N + 1) => y (π ⟨i.val, by unfold mixedBArity; omega⟩)) =
        fun i => y (πP i) := by
      funext i; simp only [π, dite_eq_left i.isLt]; rfl
    have hR : matchingSum m (fun j : Fin (2 * m) => y (π ⟨(N + 1) + 2 + j.val, by unfold mixedBArity; omega⟩)) = 0 := by
      have harg : (fun j : Fin (2 * m) => y (π ⟨(N + 1) + 2 + j.val, by unfold mixedBArity; omega⟩)) =
          fun j : Fin (2 * m) => y (φR ⟨j.val / 2, by omega⟩ ⟨j.val % 2, Nat.mod_lt _ (by omega)⟩) := by
        funext j
        have h1 : ¬ ((N + 1) + 2 + j.val < N + 1) := by omega
        have h2 : ¬ ((N + 1) + 2 + j.val < (N + 1) + 2) := by omega
        have h3 : (N + 1) + 2 + j.val < (N + 1) + 2 + 2 * m := by have := j.isLt; omega
        simp only [π, dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]
        congr 2 <;> exact Fin.ext (by dsimp; omega)
      rw [harg]; exact hφR_zero y
    have hC : disjointCubicSum m (fun j : Fin (3 * m) =>
        y (π ⟨(N + 1) + 2 + 2 * m + j.val, by unfold mixedBArity; omega⟩)) = false := by
      have hEq : disjointCubicSum m (fun j : Fin (3 * m) =>
          y (π ⟨(N + 1) + 2 + 2 * m + j.val, by unfold mixedBArity; omega⟩)) =
          finsetXor Finset.univ (fun i : Fin m => decide (∀ ν : Fin 3, y (φC i ν) = true)) := by
        unfold disjointCubicSum
        refine finsetXor_congr rfl (fun i _ => ?_)
        have hbit : ∀ ν : Fin 3,
            π ⟨(N + 1) + 2 + 2 * m + (3 * i.val + ν.val), by unfold mixedBArity; have := i.isLt; have := ν.isLt; omega⟩ =
              φC i ν := fun ν => by
          have h1 : ¬ ((N + 1) + 2 + 2 * m + (3 * i.val + ν.val) < N + 1) := by omega
          have h2 : ¬ ((N + 1) + 2 + 2 * m + (3 * i.val + ν.val) < (N + 1) + 2) := by omega
          have h3 : ¬ ((N + 1) + 2 + 2 * m + (3 * i.val + ν.val) < (N + 1) + 2 + 2 * m) := by omega
          have h4 : (N + 1) + 2 + 2 * m + (3 * i.val + ν.val) < (N + 1) + 2 + 2 * m + 3 * m := by
            have := i.isLt; have := ν.isLt; omega
          simp only [π, dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_left h4]
          have ha : (⟨((N + 1) + 2 + 2 * m + (3 * i.val + ν.val) - ((N + 1) + 2 + 2 * m)) / 3, by omega⟩ : Fin m) = i :=
            Fin.ext (by have := ν.isLt; dsimp; omega)
          have hb : (⟨((N + 1) + 2 + 2 * m + (3 * i.val + ν.val) - ((N + 1) + 2 + 2 * m)) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = ν :=
            Fin.ext (by have := ν.isLt; dsimp; omega)
          rw [ha, hb]
        have hb0 : π ⟨(N + 1) + 2 + 2 * m + 3 * i.val, by unfold mixedBArity; have := i.isLt; omega⟩ = φC i 0 := by
          simpa using hbit 0
        have hb1 : π ⟨(N + 1) + 2 + 2 * m + (3 * i.val + 1), by unfold mixedBArity; have := i.isLt; omega⟩ = φC i 1 := by
          simpa using hbit 1
        have hb2 : π ⟨(N + 1) + 2 + 2 * m + (3 * i.val + 2), by unfold mixedBArity; have := i.isLt; omega⟩ = φC i 2 := by
          simpa using hbit 2
        dsimp only
        rw [hb0, hb1, hb2]
        cases h0 : y (φC i 0) <;> cases h1 : y (φC i 1) <;> cases h2 : y (φC i 2) <;>
          simp [Fin.forall_fin_succ, h0, h1, h2]
      rw [hEq]; exact hφC_zero y
    have hF : disjointQuarticSum m (fun j : Fin (4 * m) =>
        y (π ⟨(N + 1) + 2 + 2 * m + 3 * m + j.val, by unfold mixedBArity; omega⟩)) = false := by
      have hEq : disjointQuarticSum m (fun j : Fin (4 * m) =>
          y (π ⟨(N + 1) + 2 + 2 * m + 3 * m + j.val, by unfold mixedBArity; omega⟩)) =
          finsetXor Finset.univ (fun i : Fin m => decide (∀ ν : Fin 4, y (φF i ν) = true)) := by
        unfold disjointQuarticSum
        refine finsetXor_congr rfl (fun i _ => ?_)
        have hbit : ∀ ν : Fin 4,
            π ⟨(N + 1) + 2 + 2 * m + 3 * m + (4 * i.val + ν.val), by unfold mixedBArity; have := i.isLt; have := ν.isLt; omega⟩ =
              φF i ν := fun ν => by
          have h1 : ¬ ((N + 1) + 2 + 2 * m + 3 * m + (4 * i.val + ν.val) < N + 1) := by omega
          have h2 : ¬ ((N + 1) + 2 + 2 * m + 3 * m + (4 * i.val + ν.val) < (N + 1) + 2) := by omega
          have h3 : ¬ ((N + 1) + 2 + 2 * m + 3 * m + (4 * i.val + ν.val) < (N + 1) + 2 + 2 * m) := by omega
          have h4 : ¬ ((N + 1) + 2 + 2 * m + 3 * m + (4 * i.val + ν.val) < (N + 1) + 2 + 2 * m + 3 * m) := by omega
          simp only [π, dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4]
          have ha : (⟨((N + 1) + 2 + 2 * m + 3 * m + (4 * i.val + ν.val) - ((N + 1) + 2 + 2 * m + 3 * m)) / 4, by omega⟩ : Fin m) = i :=
            Fin.ext (by have := ν.isLt; dsimp; omega)
          have hb : (⟨((N + 1) + 2 + 2 * m + 3 * m + (4 * i.val + ν.val) - ((N + 1) + 2 + 2 * m + 3 * m)) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = ν :=
            Fin.ext (by have := ν.isLt; dsimp; omega)
          rw [ha, hb]
        have hb0 : π ⟨(N + 1) + 2 + 2 * m + 3 * m + 4 * i.val, by unfold mixedBArity; have := i.isLt; omega⟩ = φF i 0 := by
          simpa using hbit 0
        have hb1 : π ⟨(N + 1) + 2 + 2 * m + 3 * m + (4 * i.val + 1), by unfold mixedBArity; have := i.isLt; omega⟩ = φF i 1 := by
          simpa using hbit 1
        have hb2 : π ⟨(N + 1) + 2 + 2 * m + 3 * m + (4 * i.val + 2), by unfold mixedBArity; have := i.isLt; omega⟩ = φF i 2 := by
          simpa using hbit 2
        have hb3 : π ⟨(N + 1) + 2 + 2 * m + 3 * m + (4 * i.val + 3), by unfold mixedBArity; have := i.isLt; omega⟩ = φF i 3 := by
          simpa using hbit 3
        dsimp only
        rw [hb0, hb1, hb2, hb3]
        cases h0 : y (φF i 0) <;> cases h1 : y (φF i 1) <;> cases h2 : y (φF i 2) <;> cases h3 : y (φF i 3) <;>
          simp [Fin.forall_fin_succ, h0, h1, h2, h3]
      rw [hEq]; exact hφF_zero y
    rw [hclk, hR, hC, hF]
    have hb1z : decide ((0 : ZMod 4).val / 2 % 2 = 1) = false := by decide
    rw [hb1z]
    simpa [minor, g, s0, s1] using congrFun hπP_minor y
  -- Check `Set.InjOn π S` and derive contradiction with `hov`.
  have hInjOn : Set.InjOn π (S : Set (Fin (mixedBArity N m))) := by
    intro a ha b hb hEq
    have ha' : a ∈ S := ha; have hb' : b ∈ S := hb
    by_cases ha0 : a.val = 0
    · have ha_eq : a = ⟨0, by unfold mixedBArity; omega⟩ := Fin.ext ha0
      by_cases hb0 : b.val = 0
      · exact Fin.ext (ha0.trans hb0.symm)
      · rw [ha_eq, hπ_zero, hπ_S_pos b hb' hb0] at hEq
        exact absurd hEq.symm (hdAll_props b hb').2
    · by_cases hb0 : b.val = 0
      · have hb_eq : b = ⟨0, by unfold mixedBArity; omega⟩ := Fin.ext hb0
        rw [hb_eq, hπ_zero, hπ_S_pos a ha' ha0] at hEq
        exact absurd hEq (hdAll_props a ha').2
      · rw [hπ_S_pos a ha' ha0, hπ_S_pos b hb' hb0] at hEq
        exact hdAll_inj ha' hb' hEq
  obtain ⟨a, haS, hπaT⟩ := hov _ p (mixedB N m) g π hf_mem hg_mem hminor hInjOn
  by_cases ha0 : a.val = 0
  · have ha_eq : a = ⟨0, by unfold mixedBArity; omega⟩ := Fin.ext ha0
    rw [ha_eq, hπ_zero] at hπaT
    exact hu0_notT hπaT
  · rw [hπ_S_pos a haS ha0] at hπaT
    exact (hdAll_props a haS).1 hπaT

/-! ## 5. Uniform Avoiding-Minor Level `𝒟_5` for `MixedBFamily` -/

theorem mixedBFamily_inAvoidLevel :
    ∃ B L : ℕ, ∀ n f, MixedBFamily n f → InAvoidLevel B L f := by
  refine ⟨16 * classCap 16 5, 5, ?_⟩
  rintro n _ ⟨_, N, m, hN, _, _, π, rfl⟩
  let S : Finset (Fin n) :=
    {π ⟨N + 1, by unfold mixedBArity; omega⟩, π ⟨N + 2, by unfold mixedBArity; omega⟩}
  refine ⟨S, ?_, ?_⟩
  · have h2 : S.card ≤ 2 := Finset.card_le_two
    have hbig : 2 ≤ 16 * classCap 16 5 := by unfold classCap; omega
    omega
  · intro p h ⟨hp, σ, hσS, hσeval⟩
    let π' : Fin (N + 1) → Fin p := fun i =>
      match σ (π ⟨i.val, by unfold mixedBArity; omega⟩) with
      | some j => j
      | none => ⟨0, hp⟩
    have hh_eq : minor (quinticP N) π' = h := by
      funext y
      have hev := hσeval y (y ⟨0, hp⟩)
      rw [← hev]
      dsimp only [minor, mixedB]
      have ha : σ (π ⟨N + 1, by unfold mixedBArity; omega⟩) = none :=
        hσS _ (Finset.mem_insert_self _ _)
      have hb : σ (π ⟨N + 2, by unfold mixedBArity; omega⟩) = none :=
        hσS _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      simp only [ha, hb, Bool.xor_self, Bool.false_and, Bool.xor_false]
      congr 1; funext i; dsimp [π']; cases σ (π ⟨i.val, by unfold mixedBArity; omega⟩) <;> rfl
    exact quinticPFamily_inAvoidLevel ⟨hp, N, hN, π', hh_eq⟩

/-! ## 6. Main Export (`PropMixedTwentyStmt`) -/

/-- **Proposition 7.3 (`prop:twenty`)**: Complete unconditional proof of `PropMixedTwentyStmt`. -/
theorem prop_mixed_twenty : PropMixedTwentyStmt :=
  ⟨fun _ _ hN _ _ =>
    ⟨mixedB_isPinned hN,
     mixedB_hasExactDeg5 hN,
     fun π => mixedB_noWidth20 hN π⟩,
   mixedB_unbounded_epr,
   mixedB_no_injectiveOneArrow,
   mixedBFamily_inAvoidLevel⟩

end PCSP45.Examples.MixedTwenty
