module

public import PCSP45.SpecGate
public import PCSP45.Contracts
public import PCSP45.Quartic.F2Tools
public import PCSP45.Quartic.Mod8Carry
public import PCSP45.Quartic.DisjointReadings
public import PCSP45.Quartic.Incidence
public import PCSP45.Quartic.Pfaffian

@[expose] public section

/-!
# Section 5: Quartic Structure Theorem, Mod-8 Weight Expansion, and Low-Rank Carry Elimination

This module exports the three Section 5 results (unconditional):
1. `PCSP45.Quartic.th_quartic_structure : ThQuarticStructureStmt` (Theorem 5.1)
2. `PCSP45.Quartic.mod8_weight_expansion : Mod8WeightExpansionStmt` (eq. (4))
3. `PCSP45.Quartic.lem_eliminate_carry : LemEliminateCarryStmt` (Lemma 5.2)
-/

namespace PCSP45.Quartic

open PCSP45.SpecGate PCSP45.Contracts

private theorem finsetXor_append {a b : ℕ} (f : Fin a → Bool) (g : Fin b → Bool) :
    finsetXor Finset.univ (Fin.append f g) =
      xor (finsetXor Finset.univ f) (finsetXor Finset.univ g) := by
  apply b2z_inj
  rw [b2z_finsetXor, b2z_xor, b2z_finsetXor, b2z_finsetXor, Fin.sum_univ_add]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by simp [Fin.append_left]
  · exact Finset.sum_congr rfl fun j _ => by simp [Fin.append_right]

private theorem finsetXor_pad {a b : ℕ} (h : a ≤ b) (f : Fin a → Bool) :
    finsetXor Finset.univ (fun i : Fin b => if hi : i.val < a then f ⟨i.val, hi⟩ else false) =
      finsetXor Finset.univ f := by
  apply b2z_inj
  rw [b2z_finsetXor, b2z_finsetXor]
  have split : b = a + (b - a) := (Nat.add_sub_of_le h).symm
  let e : Fin b ≃ Fin (a + (b - a)) := finCongr split
  rw [← e.symm.sum_comp (fun i : Fin b => b2z (if hi : i.val < a then f ⟨i.val, hi⟩ else false))]
  rw [Fin.sum_univ_add]
  have h1 : (∑ i : Fin a,
      b2z (if hi : (e.symm (Fin.castAdd (b - a) i)).val < a
        then f ⟨(e.symm (Fin.castAdd (b - a) i)).val, hi⟩ else false)) =
      ∑ i : Fin a, b2z (f i) := by
    apply Finset.sum_congr rfl
    intro i _
    have hv : (e.symm (Fin.castAdd (b - a) i)).val = i.val := by simp [e]
    have hi : (e.symm (Fin.castAdd (b - a) i)).val < a := hv.symm ▸ i.isLt
    simp only [dite_eq_left hi]
    congr 2
  have h2 : (∑ j : Fin (b - a),
      b2z (if hi : (e.symm (Fin.natAdd a j)).val < a
        then f ⟨(e.symm (Fin.natAdd a j)).val, hi⟩ else false)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have hv : (e.symm (Fin.natAdd a j)).val = a + j.val := by simp [e]
    have hnot : ¬ (e.symm (Fin.natAdd a j)).val < a := by omega
    simp [hnot]
  rw [h1, h2, add_zero]

private theorem polar_four_false {n : ℕ} (xs : Fin 4 → Cube n) :
    polar 4 (fun _ => false) xs = false :=
  polar_eq_zero_of_deg_lt xs (degree_false (n := n) (d := 0)) (by decide)

private theorem xor_isMultilinearForm {s n : ℕ} {T₁ T₂ : (Fin s → Cube n) → Bool}
    (h₁ : IsMultilinearForm T₁) (h₂ : IsMultilinearForm T₂) :
    IsMultilinearForm (fun xs => xor (T₁ xs) (T₂ xs)) := by
  intro ν xs u v
  dsimp only
  rw [h₁ ν xs u v, h₂ ν xs u v]
  apply b2z_inj
  simp only [b2z_xor]
  abel

private theorem xor_isSymmetricForm {s n : ℕ} {T₁ T₂ : (Fin s → Cube n) → Bool}
    (h₁ : IsSymmetricForm T₁) (h₂ : IsSymmetricForm T₂) :
    IsSymmetricForm (fun xs => xor (T₁ xs) (T₂ xs)) := by
  intro σ xs
  dsimp only
  rw [h₁ σ xs, h₂ σ xs]

private theorem xor_isAlternatingForm {s n : ℕ} {T₁ T₂ : (Fin s → Cube n) → Bool}
    (h₁ : IsAlternatingForm T₁) (h₂ : IsAlternatingForm T₂) :
    IsAlternatingForm (fun xs => xor (T₁ xs) (T₂ xs)) := by
  intro xs i j hij he
  dsimp only
  rw [h₁ xs i j hij he, h₂ xs i j hij he]
  rfl

private theorem isBilin_xor_local {n : ℕ} {B₁ B₂ : Cube n → Cube n → Bool}
    (h₁ : IsBilin B₁) (h₂ : IsBilin B₂) :
    IsBilin (fun x y => xor (B₁ x y) (B₂ x y)) := by
  constructor
  · intro x y z
    dsimp only
    rw [h₁.1, h₂.1]
    apply b2z_inj
    simp only [b2z_xor]
    abel
  · intro x y z
    dsimp only
    rw [h₁.2, h₂.2]
    apply b2z_inj
    simp only [b2z_xor]
    abel

private theorem th_quartic_decomp (R : ℕ) :
    ∃ b : ℕ, ∀ (n : ℕ) (H : BoolOp n),
      HasDegLe 4 H → HasEssentialPRLe R (polar 4 H) → HasQuarticDecomp b H := by
  obtain ⟨Dbound, hExtract⟩ := extract_pairings_and_residual R
  obtain ⟨bRes, cRes, hRes⟩ := decompose_residual_four_form Dbound
  let b0 := 4 * R + (4 * R) * (4 * R)
  refine ⟨((b0 + bRes) + cRes) + 1, ?_⟩
  intro n H hdeg hepr
  obtain ⟨r, S, μbar, d, D, hr, hd, hS, hμ, hvanish⟩ := hExtract n H hdeg hepr
  -- Residual alternating 4-form T_res = polar 4 H ⊕ pairingTensor S μbar
  let Tres : (Fin 4 → Cube n) → Bool := fun xs => xor (polar 4 H xs) (pairingTensor S μbar xs)
  have hTres_ml : IsMultilinearForm Tres :=
    xor_isMultilinearForm (polar_isMultilinear hdeg) (pairingTensor_isMultilinear S μbar (fun k => (hS k).1))
  have hTres_sym : IsSymmetricForm Tres :=
    xor_isSymmetricForm (polar_isSymmetric H) (pairingTensor_isSymmetric S μbar hS hμ)
  have hTres_alt : IsAlternatingForm Tres :=
    xor_isAlternatingForm (polar_isAlternating H (by decide)) (pairingTensor_isAlternating S μbar hS hμ)
  -- Step 1: Decompose residual Tres into bRes products + cRes colorwise e_4 terms
  obtain ⟨G1, P1, dG1, dP1, col, h1_deg, hTres_eq⟩ :=
    hRes n Tres d D hd hTres_ml hTres_sym hTres_alt hvanish
  -- Step 2: Convert each colorwise e_4 into a Pfaffian and combine them
  choose Bcol hBcol_bil hBcol_alt hBcol_eq using fun γ : Fin cRes =>
    polar4_colorMask_elemSym4_eq_pfaffian (col γ)
  obtain ⟨Bres, G2, P2, hBres_bil, hBres_alt, h2_deg, hBres_eq⟩ :=
    combine_pfaffians Bcol hBcol_bil hBcol_alt
  -- Step 3: Expand pairingTensor S μbar into one Pfaffian + (r + r*r) quadratic products
  obtain ⟨Bpair, G0raw, P0raw, hBpair_bil, hBpair_alt, h0raw_deg, hPair_eq⟩ :=
    expand_symPairingTensor S μbar hS hμ
  -- Step 4: Combine Bpair and Bres into a single alternating form Btot + 1 quadratic product
  let Btot : Cube n → Cube n → Bool := fun x y => xor (Bpair x y) (Bres x y)
  have hBtot_bil : IsBilin Btot := isBilin_xor_local hBpair_bil hBres_bil
  have hBtot_alt : ∀ x, Btot x x = false := fun x => by simp [Btot, hBpair_alt, hBres_alt]
  let G3 : BoolOp n := quadOfAlt Bpair
  let P3 : BoolOp n := quadOfAlt Bres
  have hPf_comb (xs : Fin 4 → Cube n) :
      xor (pfaffian Bpair xs) (pfaffian Bres xs) =
        xor (pfaffian Btot xs) (polar 4 (fun x => G3 x && P3 x) xs) := by
    have h := pfaffian_xor Bpair Bres hBpair_bil hBpair_alt hBres_bil hBres_alt xs
    apply b2z_inj
    have hz := congrArg b2z h
    simp only [b2z_xor] at hz ⊢
    change b2z (pfaffian Bpair xs) + b2z (pfaffian Bres xs) =
      b2z (pfaffian Btot xs) + b2z (polar 4 (fun x => G3 x && P3 x) xs)
    have hB : b2z (pfaffian Btot xs) =
        (b2z (pfaffian Bpair xs) + b2z (pfaffian Bres xs)) +
          b2z (polar 4 (fun x => G3 x && P3 x) xs) := hz
    rw [hB, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  -- Step 5: Integrate pfaffian Btot as polar 4 (e_4 ∘ A)
  obtain ⟨m, A, hA_eq⟩ := exists_linear_pullback_pfaffian Btot hBtot_bil hBtot_alt
  -- Step 6: Pad (G0raw, P0raw) to length b0 and concatenate all product lists
  have hr_le : r + r * r ≤ b0 :=
    Nat.add_le_add hr (Nat.mul_le_mul hr hr)
  let G0 : Fin b0 → BoolOp n := fun i =>
    if hi : i.val < r + r * r then G0raw ⟨i.val, hi⟩ else fun _ => false
  let P0 : Fin b0 → BoolOp n := fun i =>
    if hi : i.val < r + r * r then P0raw ⟨i.val, hi⟩ else fun _ => false
  have h0_deg (i : Fin b0) : HasDegLe 2 (G0 i) ∧ HasDegLe 2 (P0 i) := by
    by_cases hi : i.val < r + r * r
    · simp only [G0, P0, dite_eq_left hi]
      exact h0raw_deg ⟨i.val, hi⟩
    · simp only [G0, P0, dite_eq_right hi]
      exact ⟨degree_false, degree_false⟩
  let G01 : Fin (b0 + bRes) → BoolOp n := Fin.append G0 G1
  let P01 : Fin (b0 + bRes) → BoolOp n := Fin.append P0 P1
  let dG01 : Fin (b0 + bRes) → ℕ := Fin.append (fun _ => 2) dG1
  let dP01 : Fin (b0 + bRes) → ℕ := Fin.append (fun _ => 2) dP1
  let G012 : Fin ((b0 + bRes) + cRes) → BoolOp n := Fin.append G01 G2
  let P012 : Fin ((b0 + bRes) + cRes) → BoolOp n := Fin.append P01 P2
  let dG012 : Fin ((b0 + bRes) + cRes) → ℕ := Fin.append dG01 (fun _ => 2)
  let dP012 : Fin ((b0 + bRes) + cRes) → ℕ := Fin.append dP01 (fun _ => 2)
  let G : Fin (((b0 + bRes) + cRes) + 1) → BoolOp n := Fin.append G012 (fun _ => G3)
  let P : Fin (((b0 + bRes) + cRes) + 1) → BoolOp n := Fin.append P012 (fun _ => P3)
  let dG : Fin (((b0 + bRes) + cRes) + 1) → ℕ := Fin.append dG012 (fun _ => 2)
  let dP : Fin (((b0 + bRes) + cRes) + 1) → ℕ := Fin.append dP012 (fun _ => 2)
  have hGP_deg (ν : Fin (((b0 + bRes) + cRes) + 1)) :
      1 ≤ dG ν ∧ 1 ≤ dP ν ∧ dG ν + dP ν ≤ 4 ∧ HasDegLe (dG ν) (G ν) ∧ HasDegLe (dP ν) (P ν) := by
    refine Fin.addCases ?_ ?_ ν
    · intro ν12
      simp only [G, P, dG, dP, Fin.append_left]
      refine Fin.addCases ?_ ?_ ν12
      · intro ν01
        simp only [G012, P012, dG012, dP012, Fin.append_left]
        refine Fin.addCases ?_ ?_ ν01
        · intro i
          simp only [G01, P01, dG01, dP01, Fin.append_left]
          exact ⟨by decide, by decide, by decide, (h0_deg i).1, (h0_deg i).2⟩
        · intro j
          simp only [G01, P01, dG01, dP01, Fin.append_right]
          exact h1_deg j
      · intro γ
        simp only [G012, P012, dG012, dP012, Fin.append_right]
        exact ⟨by decide, by decide, by decide, (h2_deg γ).1, (h2_deg γ).2⟩
    · intro _
      simp only [G, P, dG, dP, Fin.append_right]
      exact ⟨by decide, by decide, by decide, degree_quadOfAlt Bpair, degree_quadOfAlt Bres⟩
  -- Step 7: Show polar 4 H = polar 4 H'
  let H' : BoolOp n := fun x =>
    xor (elemSym 4 (fun j => dotF2 (A j) x))
        (finsetXor Finset.univ (fun ν => G ν x && P ν x))
  have hH'_deg : HasDegLe 4 H' := by
    apply degree_xor
    · exact degree_comp_linear (isLinearMap_linMapOfMatrix A) degree_elemSym
    · apply degree_finsetXor
      intro ν _
      obtain ⟨_, _, hsum, hGν, hPν⟩ := hGP_deg ν
      exact degree_mono hsum (degree_mul hGν hPν)
  have hpolar_eq : polar 4 H = polar 4 H' := by
    funext xs
    have h0_sum :
        finsetXor Finset.univ (fun i : Fin b0 => polar 4 (fun x => G0 i x && P0 i x) xs) =
        finsetXor Finset.univ (fun i : Fin (r + r * r) => polar 4 (fun x => G0raw i x && P0raw i x) xs) := by
      have heq : (fun i : Fin b0 => polar 4 (fun x => G0 i x && P0 i x) xs) =
          (fun i : Fin b0 => if hi : i.val < r + r * r
            then polar 4 (fun x => G0raw ⟨i.val, hi⟩ x && P0raw ⟨i.val, hi⟩ x) xs else false) := by
        funext i
        by_cases hi : i.val < r + r * r
        · simp [G0, P0, hi]
        · simp only [G0, P0, dite_eq_right hi, Bool.false_and]
          exact polar_four_false xs
      rw [heq]
      exact finsetXor_pad hr_le (fun i => polar 4 (fun x => G0raw i x && P0raw i x) xs)
    have hprod_split :
        finsetXor Finset.univ (fun ν => polar 4 (fun x => G ν x && P ν x) xs) =
          xor (xor (xor
            (finsetXor Finset.univ (fun i : Fin (r + r * r) => polar 4 (fun x => G0raw i x && P0raw i x) xs))
            (finsetXor Finset.univ (fun j : Fin bRes => polar 4 (fun x => G1 j x && P1 j x) xs)))
            (finsetXor Finset.univ (fun γ : Fin cRes => polar 4 (fun x => G2 γ x && P2 γ x) xs)))
            (polar 4 (fun x => G3 x && P3 x) xs) := by
      have hGapp : (fun ν => polar 4 (fun x => G ν x && P ν x) xs) =
          Fin.append (fun ν12 => polar 4 (fun x => G012 ν12 x && P012 ν12 x) xs)
                     (fun _ : Fin 1 => polar 4 (fun x => G3 x && P3 x) xs) := by
        funext ν
        refine Fin.addCases (fun i => by simp [G, P]) (fun j => by simp [G, P]) ν
      have hG012app : (fun ν12 => polar 4 (fun x => G012 ν12 x && P012 ν12 x) xs) =
          Fin.append (fun ν01 => polar 4 (fun x => G01 ν01 x && P01 ν01 x) xs)
                     (fun γ => polar 4 (fun x => G2 γ x && P2 γ x) xs) := by
        funext ν12
        refine Fin.addCases (fun i => by simp [G012, P012]) (fun j => by simp [G012, P012]) ν12
      have hG01app : (fun ν01 => polar 4 (fun x => G01 ν01 x && P01 ν01 x) xs) =
          Fin.append (fun i => polar 4 (fun x => G0 i x && P0 i x) xs)
                     (fun j => polar 4 (fun x => G1 j x && P1 j x) xs) := by
        funext ν01
        refine Fin.addCases (fun i => by simp [G01, P01]) (fun j => by simp [G01, P01]) ν01
      rw [hGapp, finsetXor_append, hG012app, finsetXor_append, hG01app, finsetXor_append, h0_sum]
      have hfin1 : finsetXor Finset.univ (fun _ : Fin 1 => polar 4 (fun x => G3 x && P3 x) xs) =
          polar 4 (fun x => G3 x && P3 x) xs := by
        apply b2z_inj; simp
      rw [hfin1]
    have hH'_pol : polar 4 H' xs =
        xor (pfaffian Btot xs)
            (finsetXor Finset.univ (fun ν => polar 4 (fun x => G ν x && P ν x) xs)) := by
      simp only [H', polar_xor, polar_finsetXor, ← hA_eq xs]
    have hRes_pol : Tres xs =
        xor (finsetXor Finset.univ (fun j : Fin bRes => polar 4 (fun x => G1 j x && P1 j x) xs))
            (xor (pfaffian Bres xs)
                 (finsetXor Finset.univ (fun γ : Fin cRes => polar 4 (fun x => G2 γ x && P2 γ x) xs))) := by
      rw [hTres_eq xs]
      congr 1
      rw [← hBres_eq xs]
      exact finsetXor_congr fun γ _ => hBcol_eq γ xs
    have hPair_pol : pairingTensor S μbar xs =
        xor (pfaffian Bpair xs)
            (finsetXor Finset.univ (fun i : Fin (r + r * r) => polar 4 (fun x => G0raw i x && P0raw i x) xs)) :=
      hPair_eq xs
    -- Combine: polar 4 H xs = Tres xs ⊕ pairingTensor S μbar xs
    have hH_split : polar 4 H xs = xor (Tres xs) (pairingTensor S μbar xs) := by
      simp [Tres]
    rw [hH_split, hRes_pol, hPair_pol, hH'_pol, hprod_split]
    apply b2z_inj
    have hc := congrArg b2z (hPf_comb xs)
    simp only [b2z_xor] at hc ⊢
    calc
      _ = (b2z (pfaffian Bpair xs) + b2z (pfaffian Bres xs)) +
            (b2z (finsetXor Finset.univ (fun i : Fin (r + r * r) => polar 4 (fun x => G0raw i x && P0raw i x) xs)) +
             b2z (finsetXor Finset.univ (fun j : Fin bRes => polar 4 (fun x => G1 j x && P1 j x) xs)) +
             b2z (finsetXor Finset.univ (fun γ : Fin cRes => polar 4 (fun x => G2 γ x && P2 γ x) xs))) := by ring
      _ = _ := by rw [hc]; ring
  -- Step 8: Define C = H ⊕ H' (degree ≤ 3!)
  let C : BoolOp n := fun x => xor (H x) (H' x)
  have hC_deg : HasDegLe 3 C := hasDegLe_of_polar_eq hdeg hH'_deg hpolar_eq
  refine ⟨C, m, A, G, P, dG, dP, hC_deg, hGP_deg, ?_⟩
  intro x
  simp only [C, H']
  cases H x <;> cases elemSym 4 (fun j => dotF2 (A j) x) <;>
    cases finsetXor Finset.univ (fun ν => G ν x && P ν x) <;> rfl

/-- **Theorem 5.1** (`th:quartic`, Quartic structure): 100% unconditional. -/
theorem th_quartic_structure : ThQuarticStructureStmt := by
  refine ⟨?_, ?_, th_quartic_decomp, hasPartitionRankLe_of_hasQuarticDecomp⟩
  · intro R
    obtain ⟨b, hb⟩ := th_quartic_decomp R
    exact ⟨3 + 6 * b, fun n H hdeg hepr =>
      hasPartitionRankLe_of_hasQuarticDecomp b n H (hb n H hdeg hepr)⟩
  · intro R n H hdeg hpr
    exact ⟨polar 4 H, polar_isMultilinear hdeg, hpr, fun _ _ => rfl⟩

end PCSP45.Quartic
