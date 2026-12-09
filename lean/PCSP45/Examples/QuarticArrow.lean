module

public import PCSP45.SpecGate
public import PCSP45.Contracts
public import PCSP45.Examples.Common

@[expose] public section

/-!
# Proposition 2.1 (`prop:quartic-arrow`): Quartic Template Defeating Ordinary One-Arrow Choice

Proves `PropQuarticArrowStmt` unconditionally inside the Lean 4 kernel:
- Constructs the explicit finite 4-relation Boolean promise template `quarticTemplate` encoding
  pins (`{0}`, `{1}`), width-4 exclusion on `2^9` coordinates, and degree-`≤ 4` exclusion via
  affine-to-even-weight preservation on `2^5` coordinates.
- Shows `MissesWidth 4 (Pol quarticTemplate)` and `∀ n f, Pol quarticTemplate n f → HasDegLe 4 f`.
- Shows the quartic family `quarticPN N` (for `8 ∣ N`) and unary/projected `proj0` belong to
  `Pol quarticTemplate`, certifying `¬ IsBlockSym 4 (minor (quarticPN N) π)` via a pure-kernel
  finite-state DP over `(ℤ/4)²` using pure constructor `Mask16` bitmasks.
- Uses the singleton/complement property of population A in `quarticPN N` to defeat ordinary
  one-arrow choice at every list budget `B`.
-/

namespace PCSP45.Examples.QuarticArrow

open PCSP45.SpecGate
open PCSP45.Contracts
open PCSP45.Examples.Common

/-! ## 1. Pure-Constructor `(ℤ/4)²` and `Mask16` Kernel Arithmetic -/

inductive Z4 where
  | z0 | z1 | z2 | z3
  deriving DecidableEq, BEq

def Z4.add : Z4 → Z4 → Z4
  | .z0, b => b
  | .z1, .z0 => .z1 | .z1, .z1 => .z2 | .z1, .z2 => .z3 | .z1, .z3 => .z0
  | .z2, .z0 => .z2 | .z2, .z1 => .z3 | .z2, .z2 => .z0 | .z2, .z3 => .z1
  | .z3, .z0 => .z3 | .z3, .z1 => .z0 | .z3, .z2 => .z1 | .z3, .z3 => .z2

def Z4.neg : Z4 → Z4
  | .z0 => .z0 | .z1 => .z3 | .z2 => .z2 | .z3 => .z1

def Z4.b0 : Z4 → Bool
  | .z0 => false | .z1 => true | .z2 => false | .z3 => true

def Z4.b1 : Z4 → Bool
  | .z0 => false | .z1 => false | .z2 => true | .z3 => true

def Z4.fromNat (n : ℕ) : Z4 :=
  match n % 4 with
  | 0 => .z0
  | 1 => .z1
  | 2 => .z2
  | _ => .z3

def Z4.ofZMod4 (x : ZMod 4) : Z4 := Z4.fromNat x.val

def Z4.toZMod4 : Z4 → ZMod 4
  | .z0 => 0 | .z1 => 1 | .z2 => 2 | .z3 => 3

theorem Z4.ofZMod4_zero : Z4.ofZMod4 0 = .z0 := by decide
theorem Z4.ofZMod4_one : Z4.ofZMod4 1 = .z1 := by decide
theorem Z4.ofZMod4_add (x y : ZMod 4) : Z4.ofZMod4 (x + y) = Z4.add (Z4.ofZMod4 x) (Z4.ofZMod4 y) := by
  revert x y; decide
theorem Z4.ofZMod4_neg (x : ZMod 4) : Z4.ofZMod4 (-x) = Z4.neg (Z4.ofZMod4 x) := by
  revert x; decide
theorem Z4.ofZMod4_toZMod4 (x : Z4) : Z4.ofZMod4 (Z4.toZMod4 x) = x := by
  cases x <;> decide
theorem Z4.toZMod4_ofZMod4 (x : ZMod 4) : Z4.toZMod4 (Z4.ofZMod4 x) = x := by
  revert x; decide

structure G16 where
  a : Z4
  b : Z4
  deriving DecidableEq, BEq

def G16.zero : G16 := ⟨.z0, .z0⟩
def G16.add (x y : G16) : G16 := ⟨x.a.add y.a, x.b.add y.b⟩
def G16.neg (x : G16) : G16 := ⟨x.a.neg, x.b.neg⟩

def g0  : G16 := ⟨.z0, .z0⟩
def g1  : G16 := ⟨.z0, .z1⟩
def g2  : G16 := ⟨.z0, .z2⟩
def g3  : G16 := ⟨.z0, .z3⟩
def g4  : G16 := ⟨.z1, .z0⟩
def g5  : G16 := ⟨.z1, .z1⟩
def g6  : G16 := ⟨.z1, .z2⟩
def g7  : G16 := ⟨.z1, .z3⟩
def g8  : G16 := ⟨.z2, .z0⟩
def g9  : G16 := ⟨.z2, .z1⟩
def g10 : G16 := ⟨.z2, .z2⟩
def g11 : G16 := ⟨.z2, .z3⟩
def g12 : G16 := ⟨.z3, .z0⟩
def g13 : G16 := ⟨.z3, .z1⟩
def g14 : G16 := ⟨.z3, .z2⟩
def g15 : G16 := ⟨.z3, .z3⟩

def allG16 : List G16 :=
  [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15]

theorem mem_allG16 (g : G16) : g ∈ allG16 := by
  rcases g with ⟨a, b⟩
  cases a <;> cases b <;> simp [allG16, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15]

theorem G16.add_comm (x y : G16) : x.add y = y.add x := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem G16.add_assoc (x y z : G16) : (x.add y).add z = x.add (y.add z) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; rcases z with ⟨e, f⟩
  have h1 : ∀ u v w : Z4, (u.add v).add w = u.add (v.add w) := by
    intro u v w; cases u <;> cases v <;> cases w <;> rfl
  simp only [G16.add, h1]

theorem G16.zero_add (x : G16) : G16.zero.add x = x := by
  rcases x with ⟨a, b⟩; cases a <;> cases b <;> rfl

theorem G16.add_zero (x : G16) : x.add G16.zero = x := by
  rcases x with ⟨a, b⟩; cases a <;> cases b <;> rfl

theorem G16.add_neg_self (x : G16) : x.add x.neg = G16.zero := by
  rcases x with ⟨a, b⟩; cases a <;> cases b <;> rfl

theorem G16.add_neg_cancel_right (x y : G16) : (x.add y).add y.neg = x := by
  rw [G16.add_assoc, G16.add_neg_self, G16.add_zero]

theorem G16.neg_add_cancel_right (x y : G16) : (x.add y.neg).add y = x := by
  rw [G16.add_assoc, G16.add_comm y.neg y, G16.add_neg_self, G16.add_zero]

theorem G16.eq_neg_of_add_eq_zero {x y : G16} (h : x.add y = G16.zero) : x = y.neg := by
  calc x = x.add G16.zero := (G16.add_zero x).symm
    _ = x.add (y.add y.neg) := by rw [G16.add_neg_self]
    _ = (x.add y).add y.neg := (G16.add_assoc x y y.neg).symm
    _ = y.neg := by rw [h, G16.zero_add]

theorem G16.neg_add (x y : G16) : (x.add y).neg = x.neg.add y.neg := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  have h : ∀ u v : Z4, (u.add v).neg = u.neg.add v.neg := by
    intro u v; cases u <;> cases v <;> rfl
  simp only [G16.add, G16.neg, h]

/-- Quartic decoder `A(u, v) = x ⊕ xy ⊕ qh` (gate off) and `B(u, v) = A(u, v) ⊕ (1 ⊕ q ⊕ xq)` (gate on). -/
def evalA (g : G16) : Bool :=
  let x := g.a.b0
  let q := g.a.b1
  let y := g.b.b0
  let h := g.b.b1
  xor (xor x (x && y)) (q && h)

def evalB (g : G16) : Bool :=
  let x := g.a.b0
  let q := g.a.b1
  xor (evalA g) (xor (xor true q) (x && q))

def evalQ (g : G16) (z : Bool) : Bool :=
  if z then evalB g else evalA g

/-- 4-bit row mask. -/
structure Row4 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  deriving DecidableEq, BEq

def r0  : Row4 := ⟨false, false, false, false⟩
def r1  : Row4 := ⟨true,  false, false, false⟩
def r2  : Row4 := ⟨false, true,  false, false⟩
def r3  : Row4 := ⟨true,  true,  false, false⟩
def r4  : Row4 := ⟨false, false, true,  false⟩
def r5  : Row4 := ⟨true,  false, true,  false⟩
def r6  : Row4 := ⟨false, true,  true,  false⟩
def r7  : Row4 := ⟨true,  true,  true,  false⟩
def r8  : Row4 := ⟨false, false, false, true⟩
def r9  : Row4 := ⟨true,  false, false, true⟩
def r10 : Row4 := ⟨false, true,  false, true⟩
def r11 : Row4 := ⟨true,  true,  false, true⟩
def r12 : Row4 := ⟨false, false, true,  true⟩
def r13 : Row4 := ⟨true,  false, true,  true⟩
def r14 : Row4 := ⟨false, true,  true,  true⟩
def r15 : Row4 := ⟨true,  true,  true,  true⟩

def Row4.mem (r : Row4) : Z4 → Bool
  | .z0 => r.b0 | .z1 => r.b1 | .z2 => r.b2 | .z3 => r.b3

def Row4.or (r s : Row4) : Row4 :=
  ⟨r.b0 || s.b0, r.b1 || s.b1, r.b2 || s.b2, r.b3 || s.b3⟩

def Row4.subset (r s : Row4) : Bool :=
  (!r.b0 || s.b0) && (!r.b1 || s.b1) && (!r.b2 || s.b2) && (!r.b3 || s.b3)

def Row4.shift (r : Row4) : Z4 → Row4
  | .z0 => r
  | .z1 => ⟨r.b3, r.b0, r.b1, r.b2⟩
  | .z2 => ⟨r.b2, r.b3, r.b0, r.b1⟩
  | .z3 => ⟨r.b1, r.b2, r.b3, r.b0⟩

def Row4.singleton : Z4 → Row4
  | .z0 => r1 | .z1 => r2 | .z2 => r4 | .z3 => r8

/-- 16-bit subset mask on `(ℤ/4)²` represented by four 4-bit rows. -/
structure Mask16 where
  row0 : Row4
  row1 : Row4
  row2 : Row4
  row3 : Row4
  deriving DecidableEq, BEq

abbrev m4 := Mask16.mk

def Mask16.empty : Mask16 := m4 r0 r0 r0 r0

def Mask16.singleton (g : G16) : Mask16 :=
  match g.a with
  | .z0 => m4 (Row4.singleton g.b) r0 r0 r0
  | .z1 => m4 r0 (Row4.singleton g.b) r0 r0
  | .z2 => m4 r0 r0 (Row4.singleton g.b) r0
  | .z3 => m4 r0 r0 r0 (Row4.singleton g.b)

def Mask16.mem (m : Mask16) (g : G16) : Bool :=
  match g.a with
  | .z0 => m.row0.mem g.b
  | .z1 => m.row1.mem g.b
  | .z2 => m.row2.mem g.b
  | .z3 => m.row3.mem g.b

def Mask16.or (m1 m2 : Mask16) : Mask16 :=
  m4 (m1.row0.or m2.row0) (m1.row1.or m2.row1) (m1.row2.or m2.row2) (m1.row3.or m2.row3)

def Mask16.subset (m1 m2 : Mask16) : Bool :=
  m1.row0.subset m2.row0 && m1.row1.subset m2.row1 &&
  m1.row2.subset m2.row2 && m1.row3.subset m2.row3

def Mask16.shift (m : Mask16) (v : G16) : Mask16 :=
  let s0 := m.row0.shift v.b
  let s1 := m.row1.shift v.b
  let s2 := m.row2.shift v.b
  let s3 := m.row3.shift v.b
  match v.a with
  | .z0 => m4 s0 s1 s2 s3
  | .z1 => m4 s3 s0 s1 s2
  | .z2 => m4 s2 s3 s0 s1
  | .z3 => m4 s1 s2 s3 s0

def Mask16.conv (m1 m2 : Mask16) : Mask16 :=
  allG16.foldl (fun acc g1 => if m1.mem g1 then acc.or (m2.shift g1) else acc) Mask16.empty

theorem Mask16.mem_empty (g : G16) : Mask16.empty.mem g = false := by
  rcases g with ⟨a, b⟩; cases a <;> cases b <;> rfl

theorem Mask16.mem_singleton (v g : G16) : (Mask16.singleton v).mem g = decide (g = v) := by
  rcases v with ⟨a, b⟩; rcases g with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem Mask16.mem_or (m1 m2 : Mask16) (g : G16) :
    (m1.or m2).mem g = (m1.mem g || m2.mem g) := by
  rcases g with ⟨a, b⟩; cases a <;> cases b <;> rfl

private theorem Row4.subset_iff (r s : Row4) :
    r.subset s = true ↔ ∀ b : Z4, r.mem b = true → s.mem b = true := by
  rcases r with ⟨r0, r1, r2, r3⟩; rcases s with ⟨s0, s1, s2, s3⟩
  simp only [Row4.subset, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ b hb
    cases b
    · rcases h0 with h0 | h0
      · rw [Row4.mem, h0] at hb; cases hb
      · exact h0
    · rcases h1 with h1 | h1
      · rw [Row4.mem, h1] at hb; cases hb
      · exact h1
    · rcases h2 with h2 | h2
      · rw [Row4.mem, h2] at hb; cases hb
      · exact h2
    · rcases h3 with h3 | h3
      · rw [Row4.mem, h3] at hb; cases hb
      · exact h3
  · intro h
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · cases hr : r0
      · exact Or.inl rfl
      · exact Or.inr (h .z0 hr)
    · cases hr : r1
      · exact Or.inl rfl
      · exact Or.inr (h .z1 hr)
    · cases hr : r2
      · exact Or.inl rfl
      · exact Or.inr (h .z2 hr)
    · cases hr : r3
      · exact Or.inl rfl
      · exact Or.inr (h .z3 hr)

theorem Mask16.subset_iff (m1 m2 : Mask16) :
    m1.subset m2 = true ↔ ∀ g : G16, m1.mem g = true → m2.mem g = true := by
  rcases m1 with ⟨a0, a1, a2, a3⟩; rcases m2 with ⟨b0, b1, b2, b3⟩
  simp only [Mask16.subset, Bool.and_eq_true, Row4.subset_iff]
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ ⟨a, b⟩ hg
    cases a
    · exact h0 b hg
    · exact h1 b hg
    · exact h2 b hg
    · exact h3 b hg
  · intro h
    exact ⟨⟨⟨fun b => h ⟨.z0, b⟩, fun b => h ⟨.z1, b⟩⟩, fun b => h ⟨.z2, b⟩⟩, fun b => h ⟨.z3, b⟩⟩

theorem Mask16.mem_shift (m : Mask16) (v g : G16) :
    (m.shift v).mem g = m.mem (g.add v.neg) := by
  rcases v with ⟨va, vb⟩; rcases g with ⟨ga, gb⟩
  cases va <;> cases vb <;> cases ga <;> cases gb <;> rfl

theorem Mask16.mem_shift_iff (m : Mask16) (v g : G16) :
    (m.shift v).mem g = true ↔ ∃ g', m.mem g' = true ∧ g'.add v = g := by
  rw [Mask16.mem_shift]
  constructor
  · intro h; exact ⟨g.add v.neg, h, G16.neg_add_cancel_right g v⟩
  · rintro ⟨g', hg', rfl⟩; rwa [G16.add_neg_cancel_right]

theorem Mask16.mem_conv_iff (m1 m2 : Mask16) (g : G16) :
    (m1.conv m2).mem g = true ↔
      ∃ g1 g2 : G16, m1.mem g1 = true ∧ m2.mem g2 = true ∧ g1.add g2 = g := by
  have hfold : ∀ (l : List G16) (acc : Mask16),
      (l.foldl (fun a g1 => if m1.mem g1 then a.or (m2.shift g1) else a) acc).mem g = true ↔
        acc.mem g = true ∨ ∃ g1 ∈ l, m1.mem g1 = true ∧ (m2.shift g1).mem g = true := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x l ih =>
      intro acc
      simp only [List.foldl_cons, ih]
      by_cases hx : m1.mem x = true
      · simp only [hx, ite_true, Mask16.mem_or, Bool.or_eq_true, List.mem_cons]
        constructor
        · rintro ((ha | hsh) | ⟨g1, hg1, h1, h2⟩)
          · exact Or.inl ha
          · exact Or.inr ⟨x, Or.inl rfl, hx, hsh⟩
          · exact Or.inr ⟨g1, Or.inr hg1, h1, h2⟩
        · rintro (ha | ⟨g1, rfl | hg1, h1, h2⟩)
          · exact Or.inl (Or.inl ha)
          · exact Or.inl (Or.inr h2)
          · exact Or.inr ⟨g1, hg1, h1, h2⟩
      · have hxf : m1.mem x = false := by cases h : m1.mem x <;> simp_all
        simp only [hxf, Bool.false_eq_true, ite_false, List.mem_cons]
        constructor
        · rintro (ha | ⟨g1, hg1, h1, h2⟩)
          · exact Or.inl ha
          · exact Or.inr ⟨g1, Or.inr hg1, h1, h2⟩
        · rintro (ha | ⟨g1, rfl | hg1, h1, h2⟩)
          · exact Or.inl ha
          · exact absurd h1 hx
          · exact Or.inr ⟨g1, hg1, h1, h2⟩
  unfold Mask16.conv
  rw [hfold, Mask16.mem_empty]
  simp only [Bool.false_eq_true, false_or]
  constructor
  · rintro ⟨g1, _, h1, h2⟩
    obtain ⟨g2, h2m, hadd⟩ := (Mask16.mem_shift_iff m2 g1 g).mp h2
    exact ⟨g1, g2, h1, h2m, (G16.add_comm g1 g2).trans hadd⟩
  · rintro ⟨g1, g2, h1, h2, hadd⟩
    refine ⟨g1, mem_allG16 g1, h1, (Mask16.mem_shift_iff m2 g1 g).mpr ⟨g2, h2, (G16.add_comm g2 g1).trans hadd⟩⟩

/-! ## 2. Color Masks and Pure-Kernel DP Certificates -/

def cmask0 : Mask16 := m4 r0 r2 r1 r4
def cmask1 : Mask16 := m4 r15 r8 r2 r2
def cmask2 : Mask16 := m4 r0 r1 r8 r1
def cmask3 : Mask16 := m4 r0 r4 r4 r8
def amask0 : Mask16 := m4 r15 r10 r3 r6
def amask1 : Mask16 := m4 r0 r5 r12 r9
def bmask0 : Mask16 := m4 r0 r5 r3 r9
def bmask1 : Mask16 := m4 r15 r10 r12 r6

def isMono (m : Mask16) : Bool :=
  m.subset cmask0 || m.subset cmask1 || m.subset cmask2 || m.subset cmask3

def pairAgree (mOff mOn : Mask16) : Bool :=
  (mOff.subset amask0 && mOn.subset bmask0) || (mOff.subset amask1 && mOn.subset bmask1)

private theorem cmask0_mem (g : G16) : cmask0.mem g = decide (evalA g = false ∧ evalB g.neg = false) := by
  rcases g with ⟨a, b⟩; cases a <;> cases b <;> decide
private theorem cmask1_mem (g : G16) : cmask1.mem g = decide (evalA g = false ∧ evalB g.neg = true) := by
  rcases g with ⟨a, b⟩; cases a <;> cases b <;> decide
private theorem cmask2_mem (g : G16) : cmask2.mem g = decide (evalA g = true ∧ evalB g.neg = false) := by
  rcases g with ⟨a, b⟩; cases a <;> cases b <;> decide
private theorem cmask3_mem (g : G16) : cmask3.mem g = decide (evalA g = true ∧ evalB g.neg = true) := by
  rcases g with ⟨a, b⟩; cases a <;> cases b <;> decide
private theorem amask0_mem (g : G16) : amask0.mem g = decide (evalA g = false) := by
  rcases g with ⟨a, b⟩; cases a <;> cases b <;> decide
private theorem amask1_mem (g : G16) : amask1.mem g = decide (evalA g = true) := by
  rcases g with ⟨a, b⟩; cases a <;> cases b <;> decide
private theorem bmask0_mem (g : G16) : bmask0.mem g = decide (evalB g = false) := by
  rcases g with ⟨a, b⟩; cases a <;> cases b <;> decide
private theorem bmask1_mem (g : G16) : bmask1.mem g = decide (evalB g = true) := by
  rcases g with ⟨a, b⟩; cases a <;> cases b <;> decide

theorem isMono_of_const {m : Mask16} (cA cB : Bool)
    (h : ∀ g : G16, m.mem g = true → evalA g = cA ∧ evalB g.neg = cB) :
    isMono m = true := by
  unfold isMono
  cases cA <;> cases cB
  · have : m.subset cmask0 = true := (Mask16.subset_iff m cmask0).mpr (fun g hg => by rw [cmask0_mem]; simp [h g hg])
    simp [this]
  · have : m.subset cmask1 = true := (Mask16.subset_iff m cmask1).mpr (fun g hg => by rw [cmask1_mem]; simp [h g hg])
    simp [this]
  · have : m.subset cmask2 = true := (Mask16.subset_iff m cmask2).mpr (fun g hg => by rw [cmask2_mem]; simp [h g hg])
    simp [this]
  · have : m.subset cmask3 = true := (Mask16.subset_iff m cmask3).mpr (fun g hg => by rw [cmask3_mem]; simp [h g hg])
    simp [this]

theorem pairAgree_of_const {mOff mOn : Mask16} (c : Bool)
    (hOff : ∀ g : G16, mOff.mem g = true → evalA g = c)
    (hOn : ∀ g : G16, mOn.mem g = true → evalB g = c) :
    pairAgree mOff mOn = true := by
  unfold pairAgree
  cases c
  · have h1 : mOff.subset amask0 = true := (Mask16.subset_iff mOff amask0).mpr (fun g hg => by rw [amask0_mem]; simp [hOff g hg])
    have h2 : mOn.subset bmask0 = true := (Mask16.subset_iff mOn bmask0).mpr (fun g hg => by rw [bmask0_mem]; simp [hOn g hg])
    simp [h1, h2]
  · have h1 : mOff.subset amask1 = true := (Mask16.subset_iff mOff amask1).mpr (fun g hg => by rw [amask1_mem]; simp [hOff g hg])
    have h2 : mOn.subset bmask1 = true := (Mask16.subset_iff mOn bmask1).mpr (fun g hg => by rw [bmask1_mem]; simp [hOn g hg])
    simp [h1, h2]

structure St2 where
  l1 : Mask16
  tot : G16
  deriving DecidableEq, BEq

structure St3 where
  l1 : Mask16
  l2 : Mask16
  tot : G16
  deriving DecidableEq, BEq

structure St4 where
  l1 : Mask16
  l2 : Mask16
  l3 : Mask16
  tot : G16
  deriving DecidableEq, BEq

structure St5 where
  l1 : Mask16
  l2 : Mask16
  l3 : Mask16
  l4 : Mask16
  tot : G16
  deriving DecidableEq, BEq

def S2Bucket : G16 → List St2
  | ⟨.z0, .z0⟩ => [⟨m4 r1 r0 r0 r0, g0⟩, ⟨m4 r4 r0 r0 r0, g0⟩, ⟨m4 r10 r0 r0 r0, g0⟩, ⟨m4 r0 r0 r1 r0, g0⟩, ⟨m4 r0 r0 r4 r0, g0⟩, ⟨m4 r0 r1 r0 r1, g0⟩, ⟨m4 r0 r8 r0 r2, g0⟩]
  | ⟨.z0, .z1⟩ => [⟨m4 r3 r0 r0 r0, g1⟩, ⟨m4 r12 r0 r0 r0, g1⟩, ⟨m4 r0 r4 r0 r8, g1⟩]
  | ⟨.z0, .z2⟩ => [⟨m4 r2 r0 r0 r0, g2⟩, ⟨m4 r5 r0 r0 r0, g2⟩, ⟨m4 r8 r0 r0 r0, g2⟩, ⟨m4 r0 r0 r2 r0, g2⟩, ⟨m4 r0 r0 r8 r0, g2⟩]
  | ⟨.z0, .z3⟩ => [⟨m4 r6 r0 r0 r0, g3⟩, ⟨m4 r9 r0 r0 r0, g3⟩, ⟨m4 r0 r2 r0 r4, g3⟩]
  | ⟨.z1, .z0⟩ => [⟨m4 r2 r8 r0 r0, g4⟩]
  | ⟨.z1, .z1⟩ => [⟨m4 r4 r8 r0 r0, g5⟩, ⟨m4 r0 r0 r4 r8, g5⟩]
  | ⟨.z1, .z2⟩ => [⟨m4 r8 r8 r0 r0, g6⟩, ⟨m4 r0 r0 r2 r2, g6⟩, ⟨m4 r0 r0 r1 r4, g6⟩]
  | ⟨.z1, .z3⟩ => [⟨m4 r1 r8 r0 r0, g7⟩, ⟨m4 r0 r0 r8 r1, g7⟩]
  | ⟨.z2, .z0⟩ => [⟨m4 r0 r1 r0 r0, g8⟩, ⟨m4 r0 r4 r0 r0, g8⟩, ⟨m4 r8 r0 r2 r0, g8⟩, ⟨m4 r0 r0 r0 r1, g8⟩, ⟨m4 r0 r0 r0 r4, g8⟩]
  | ⟨.z2, .z1⟩ => [⟨m4 r1 r0 r2 r0, g9⟩]
  | ⟨.z2, .z2⟩ => [⟨m4 r0 r2 r0 r0, g10⟩, ⟨m4 r0 r8 r0 r0, g10⟩, ⟨m4 r2 r0 r2 r0, g10⟩, ⟨m4 r0 r0 r0 r2, g10⟩, ⟨m4 r0 r0 r0 r8, g10⟩]
  | ⟨.z2, .z3⟩ => [⟨m4 r4 r0 r2 r0, g11⟩]
  | ⟨.z3, .z0⟩ => [⟨m4 r0 r8 r2 r0, g12⟩, ⟨m4 r0 r4 r4 r0, g12⟩, ⟨m4 r8 r0 r0 r2, g12⟩]
  | ⟨.z3, .z1⟩ => [⟨m4 r0 r2 r1 r0, g13⟩, ⟨m4 r1 r0 r0 r2, g13⟩]
  | ⟨.z3, .z2⟩ => [⟨m4 r2 r0 r0 r2, g14⟩]
  | ⟨.z3, .z3⟩ => [⟨m4 r0 r1 r8 r0, g15⟩, ⟨m4 r4 r0 r0 r2, g15⟩]
def S2All : List St2 := allG16.flatMap S2Bucket

def S3Bucket : G16 → List St3
  | ⟨.z0, .z0⟩ => [⟨m4 r1 r0 r0 r0, m4 r1 r0 r0 r0, g0⟩, ⟨m4 r5 r0 r0 r0, m4 r5 r0 r0 r0, g0⟩, ⟨m4 r6 r0 r0 r0, m4 r12 r0 r0 r0, g0⟩, ⟨m4 r11 r0 r0 r0, m4 r11 r0 r0 r0, g0⟩, ⟨m4 r12 r0 r0 r0, m4 r6 r0 r0 r0, g0⟩, ⟨m4 r1 r8 r0 r2, m4 r1 r8 r0 r2, g0⟩]
  | ⟨.z0, .z1⟩ => [⟨m4 r3 r0 r0 r0, m4 r3 r0 r0 r0, g1⟩, ⟨m4 r6 r0 r0 r0, m4 r9 r0 r0 r0, g1⟩, ⟨m4 r8 r0 r0 r0, m4 r4 r0 r0 r0, g1⟩, ⟨m4 r10 r0 r0 r0, m4 r5 r0 r0 r0, g1⟩, ⟨m4 r13 r0 r0 r0, m4 r14 r0 r0 r0, g1⟩]
  | ⟨.z0, .z2⟩ => [⟨m4 r3 r0 r0 r0, m4 r6 r0 r0 r0, g2⟩, ⟨m4 r4 r0 r0 r0, m4 r1 r0 r0 r0, g2⟩, ⟨m4 r5 r0 r0 r0, m4 r5 r0 r0 r0, g2⟩, ⟨m4 r9 r0 r0 r0, m4 r12 r0 r0 r0, g2⟩, ⟨m4 r14 r0 r0 r0, m4 r11 r0 r0 r0, g2⟩, ⟨m4 r1 r0 r2 r0, m4 r4 r0 r2 r0, g2⟩]
  | ⟨.z0, .z3⟩ => [⟨m4 r2 r0 r0 r0, m4 r4 r0 r0 r0, g3⟩, ⟨m4 r7 r0 r0 r0, m4 r14 r0 r0 r0, g3⟩, ⟨m4 r9 r0 r0 r0, m4 r9 r0 r0 r0, g3⟩, ⟨m4 r10 r0 r0 r0, m4 r5 r0 r0 r0, g3⟩, ⟨m4 r12 r0 r0 r0, m4 r3 r0 r0 r0, g3⟩, ⟨m4 r0 r0 r2 r2, m4 r0 r4 r4 r0, g3⟩]
  | ⟨.z1, .z0⟩ => [⟨m4 r0 r0 r0 r1, m4 r0 r0 r1 r0, g4⟩]
  | ⟨.z1, .z1⟩ => [⟨m4 r0 r2 r1 r0, m4 r1 r0 r0 r2, g5⟩, ⟨m4 r0 r0 r0 r8, m4 r0 r0 r4 r0, g5⟩]
  | ⟨.z1, .z2⟩ => [⟨m4 r0 r0 r0 r4, m4 r0 r0 r1 r0, g6⟩]
  | ⟨.z1, .z3⟩ => [⟨m4 r1 r8 r0 r0, m4 r1 r8 r0 r0, g7⟩, ⟨m4 r0 r0 r0 r2, m4 r0 r0 r4 r0, g7⟩]
  | ⟨.z2, .z0⟩ => [⟨m4 r0 r0 r1 r0, m4 r1 r0 r0 r0, g8⟩, ⟨m4 r4 r0 r0 r2, m4 r0 r0 r4 r8, g8⟩]
  | ⟨.z2, .z1⟩ => [⟨m4 r8 r8 r0 r0, m4 r0 r4 r4 r0, g9⟩, ⟨m4 r1 r0 r2 r0, m4 r1 r0 r2 r0, g9⟩, ⟨m4 r0 r0 r8 r0, m4 r4 r0 r0 r0, g9⟩]
  | ⟨.z2, .z2⟩ => [⟨m4 r0 r0 r4 r0, m4 r1 r0 r0 r0, g10⟩]
  | ⟨.z2, .z3⟩ => [⟨m4 r0 r0 r2 r0, m4 r4 r0 r0 r0, g11⟩]
  | ⟨.z3, .z0⟩ => [⟨m4 r0 r1 r0 r0, m4 r0 r0 r1 r0, g12⟩]
  | ⟨.z3, .z1⟩ => [⟨m4 r0 r8 r0 r0, m4 r0 r0 r4 r0, g13⟩, ⟨m4 r1 r0 r0 r2, m4 r1 r0 r0 r2, g13⟩]
  | ⟨.z3, .z2⟩ => [⟨m4 r0 r4 r0 r0, m4 r0 r0 r1 r0, g14⟩, ⟨m4 r0 r0 r8 r1, m4 r4 r8 r0 r0, g14⟩]
  | ⟨.z3, .z3⟩ => [⟨m4 r0 r2 r0 r0, m4 r0 r0 r4 r0, g15⟩]
def S3All : List St3 := allG16.flatMap S3Bucket

def S4Bucket : G16 → List St4
  | ⟨.z0, .z0⟩ => [⟨m4 r1 r0 r0 r0, m4 r1 r0 r0 r0, m4 r1 r0 r0 r0, g0⟩, ⟨m4 r2 r0 r0 r0, m4 r4 r0 r0 r0, m4 r8 r0 r0 r0, g0⟩, ⟨m4 r4 r0 r0 r0, m4 r1 r0 r0 r0, m4 r4 r0 r0 r0, g0⟩, ⟨m4 r5 r0 r0 r0, m4 r5 r0 r0 r0, m4 r5 r0 r0 r0, g0⟩, ⟨m4 r7 r0 r0 r0, m4 r14 r0 r0 r0, m4 r13 r0 r0 r0, g0⟩, ⟨m4 r8 r0 r0 r0, m4 r4 r0 r0 r0, m4 r2 r0 r0 r0, g0⟩, ⟨m4 r10 r0 r0 r0, m4 r5 r0 r0 r0, m4 r10 r0 r0 r0, g0⟩, ⟨m4 r11 r0 r0 r0, m4 r11 r0 r0 r0, m4 r11 r0 r0 r0, g0⟩, ⟨m4 r13 r0 r0 r0, m4 r14 r0 r0 r0, m4 r7 r0 r0 r0, g0⟩, ⟨m4 r14 r0 r0 r0, m4 r11 r0 r0 r0, m4 r14 r0 r0 r0, g0⟩, ⟨m4 r0 r1 r0 r0, m4 r0 r0 r1 r0, m4 r0 r0 r0 r1, g0⟩, ⟨m4 r0 r2 r0 r0, m4 r0 r0 r4 r0, m4 r0 r0 r0 r8, g0⟩, ⟨m4 r0 r4 r0 r0, m4 r0 r0 r1 r0, m4 r0 r0 r0 r4, g0⟩, ⟨m4 r0 r8 r0 r0, m4 r0 r0 r4 r0, m4 r0 r0 r0 r2, g0⟩, ⟨m4 r0 r0 r1 r0, m4 r1 r0 r0 r0, m4 r0 r0 r1 r0, g0⟩, ⟨m4 r0 r0 r2 r0, m4 r4 r0 r0 r0, m4 r0 r0 r8 r0, g0⟩, ⟨m4 r0 r0 r4 r0, m4 r1 r0 r0 r0, m4 r0 r0 r4 r0, g0⟩, ⟨m4 r0 r0 r8 r0, m4 r4 r0 r0 r0, m4 r0 r0 r2 r0, g0⟩, ⟨m4 r0 r0 r0 r1, m4 r0 r0 r1 r0, m4 r0 r1 r0 r0, g0⟩, ⟨m4 r0 r0 r0 r2, m4 r0 r0 r4 r0, m4 r0 r8 r0 r0, g0⟩, ⟨m4 r1 r8 r0 r2, m4 r1 r8 r0 r2, m4 r1 r8 r0 r2, g0⟩, ⟨m4 r0 r0 r0 r4, m4 r0 r0 r1 r0, m4 r0 r4 r0 r0, g0⟩, ⟨m4 r0 r0 r0 r8, m4 r0 r0 r4 r0, m4 r0 r2 r0 r0, g0⟩]
  | ⟨.z0, .z1⟩ => [⟨m4 r3 r0 r0 r0, m4 r3 r0 r0 r0, m4 r3 r0 r0 r0, g1⟩, ⟨m4 r6 r0 r0 r0, m4 r12 r0 r0 r0, m4 r9 r0 r0 r0, g1⟩, ⟨m4 r7 r0 r0 r0, m4 r15 r0 r0 r0, m4 r11 r0 r0 r0, g1⟩, ⟨m4 r9 r0 r0 r0, m4 r12 r0 r0 r0, m4 r6 r0 r0 r0, g1⟩, ⟨m4 r11 r0 r0 r0, m4 r15 r0 r0 r0, m4 r7 r0 r0 r0, g1⟩, ⟨m4 r12 r0 r0 r0, m4 r3 r0 r0 r0, m4 r12 r0 r0 r0, g1⟩, ⟨m4 r13 r0 r0 r0, m4 r15 r0 r0 r0, m4 r14 r0 r0 r0, g1⟩, ⟨m4 r14 r0 r0 r0, m4 r15 r0 r0 r0, m4 r13 r0 r0 r0, g1⟩]
  | ⟨.z0, .z2⟩ => [⟨m4 r3 r0 r0 r0, m4 r7 r0 r0 r0, m4 r6 r0 r0 r0, g2⟩, ⟨m4 r5 r0 r0 r0, m4 r5 r0 r0 r0, m4 r5 r0 r0 r0, g2⟩, ⟨m4 r6 r0 r0 r0, m4 r13 r0 r0 r0, m4 r3 r0 r0 r0, g2⟩, ⟨m4 r9 r0 r0 r0, m4 r13 r0 r0 r0, m4 r12 r0 r0 r0, g2⟩, ⟨m4 r10 r0 r0 r0, m4 r5 r0 r0 r0, m4 r10 r0 r0 r0, g2⟩, ⟨m4 r12 r0 r0 r0, m4 r7 r0 r0 r0, m4 r9 r0 r0 r0, g2⟩, ⟨m4 r15 r0 r0 r0, m4 r15 r0 r0 r0, m4 r15 r0 r0 r0, g2⟩, ⟨m4 r1 r0 r2 r0, m4 r5 r0 r2 r0, m4 r4 r0 r2 r0, g2⟩]
  | ⟨.z0, .z3⟩ => [⟨m4 r3 r0 r0 r0, m4 r6 r0 r0 r0, m4 r12 r0 r0 r0, g3⟩, ⟨m4 r6 r0 r0 r0, m4 r9 r0 r0 r0, m4 r6 r0 r0 r0, g3⟩, ⟨m4 r7 r0 r0 r0, m4 r15 r0 r0 r0, m4 r14 r0 r0 r0, g3⟩, ⟨m4 r9 r0 r0 r0, m4 r9 r0 r0 r0, m4 r9 r0 r0 r0, g3⟩, ⟨m4 r11 r0 r0 r0, m4 r15 r0 r0 r0, m4 r13 r0 r0 r0, g3⟩, ⟨m4 r12 r0 r0 r0, m4 r6 r0 r0 r0, m4 r3 r0 r0 r0, g3⟩, ⟨m4 r13 r0 r0 r0, m4 r15 r0 r0 r0, m4 r11 r0 r0 r0, g3⟩, ⟨m4 r14 r0 r0 r0, m4 r15 r0 r0 r0, m4 r7 r0 r0 r0, g3⟩]
  | ⟨.z1, .z0⟩ => []
  | ⟨.z1, .z1⟩ => []
  | ⟨.z1, .z2⟩ => []
  | ⟨.z1, .z3⟩ => [⟨m4 r1 r8 r0 r0, m4 r1 r8 r0 r0, m4 r1 r8 r0 r0, g7⟩]
  | ⟨.z2, .z0⟩ => []
  | ⟨.z2, .z1⟩ => [⟨m4 r1 r0 r2 r0, m4 r1 r0 r2 r0, m4 r1 r0 r2 r0, g9⟩]
  | ⟨.z2, .z2⟩ => []
  | ⟨.z2, .z3⟩ => []
  | ⟨.z3, .z0⟩ => [⟨m4 r8 r8 r0 r0, m4 r0 r4 r4 r0, m4 r0 r0 r2 r2, g12⟩, ⟨m4 r0 r0 r2 r2, m4 r0 r4 r4 r0, m4 r8 r8 r0 r0, g12⟩]
  | ⟨.z3, .z1⟩ => [⟨m4 r0 r2 r1 r0, m4 r1 r0 r0 r2, m4 r0 r2 r1 r0, g13⟩, ⟨m4 r1 r0 r0 r2, m4 r1 r0 r0 r2, m4 r1 r0 r0 r2, g13⟩]
  | ⟨.z3, .z2⟩ => []
  | ⟨.z3, .z3⟩ => []
def S4All : List St4 := allG16.flatMap S4Bucket

def S5Bucket : G16 → List St5
  | ⟨.z0, .z0⟩ => [⟨m4 r1 r0 r0 r0, m4 r1 r0 r0 r0, m4 r1 r0 r0 r0, m4 r1 r0 r0 r0, g0⟩, ⟨m4 r3 r0 r0 r0, m4 r6 r0 r0 r0, m4 r12 r0 r0 r0, m4 r9 r0 r0 r0, g0⟩, ⟨m4 r5 r0 r0 r0, m4 r5 r0 r0 r0, m4 r5 r0 r0 r0, m4 r5 r0 r0 r0, g0⟩, ⟨m4 r6 r0 r0 r0, m4 r13 r0 r0 r0, m4 r7 r0 r0 r0, m4 r12 r0 r0 r0, g0⟩, ⟨m4 r7 r0 r0 r0, m4 r15 r0 r0 r0, m4 r15 r0 r0 r0, m4 r13 r0 r0 r0, g0⟩, ⟨m4 r9 r0 r0 r0, m4 r12 r0 r0 r0, m4 r6 r0 r0 r0, m4 r3 r0 r0 r0, g0⟩, ⟨m4 r11 r0 r0 r0, m4 r11 r0 r0 r0, m4 r11 r0 r0 r0, m4 r11 r0 r0 r0, g0⟩, ⟨m4 r11 r0 r0 r0, m4 r15 r0 r0 r0, m4 r15 r0 r0 r0, m4 r11 r0 r0 r0, g0⟩, ⟨m4 r12 r0 r0 r0, m4 r7 r0 r0 r0, m4 r13 r0 r0 r0, m4 r6 r0 r0 r0, g0⟩, ⟨m4 r13 r0 r0 r0, m4 r15 r0 r0 r0, m4 r15 r0 r0 r0, m4 r7 r0 r0 r0, g0⟩, ⟨m4 r14 r0 r0 r0, m4 r15 r0 r0 r0, m4 r15 r0 r0 r0, m4 r14 r0 r0 r0, g0⟩, ⟨m4 r15 r0 r0 r0, m4 r15 r0 r0 r0, m4 r15 r0 r0 r0, m4 r15 r0 r0 r0, g0⟩, ⟨m4 r1 r8 r0 r2, m4 r1 r8 r0 r2, m4 r1 r8 r0 r2, m4 r1 r8 r0 r2, g0⟩]
  | ⟨.z0, .z1⟩ => [⟨m4 r2 r0 r0 r0, m4 r4 r0 r0 r0, m4 r8 r0 r0 r0, m4 r1 r0 r0 r0, g1⟩, ⟨m4 r3 r0 r0 r0, m4 r3 r0 r0 r0, m4 r3 r0 r0 r0, m4 r3 r0 r0 r0, g1⟩, ⟨m4 r6 r0 r0 r0, m4 r9 r0 r0 r0, m4 r6 r0 r0 r0, m4 r9 r0 r0 r0, g1⟩, ⟨m4 r7 r0 r0 r0, m4 r14 r0 r0 r0, m4 r13 r0 r0 r0, m4 r11 r0 r0 r0, g1⟩, ⟨m4 r7 r0 r0 r0, m4 r15 r0 r0 r0, m4 r15 r0 r0 r0, m4 r11 r0 r0 r0, g1⟩, ⟨m4 r9 r0 r0 r0, m4 r13 r0 r0 r0, m4 r14 r0 r0 r0, m4 r6 r0 r0 r0, g1⟩, ⟨m4 r10 r0 r0 r0, m4 r5 r0 r0 r0, m4 r10 r0 r0 r0, m4 r5 r0 r0 r0, g1⟩, ⟨m4 r11 r0 r0 r0, m4 r15 r0 r0 r0, m4 r15 r0 r0 r0, m4 r7 r0 r0 r0, g1⟩, ⟨m4 r12 r0 r0 r0, m4 r7 r0 r0 r0, m4 r11 r0 r0 r0, m4 r12 r0 r0 r0, g1⟩, ⟨m4 r13 r0 r0 r0, m4 r15 r0 r0 r0, m4 r15 r0 r0 r0, m4 r14 r0 r0 r0, g1⟩, ⟨m4 r14 r0 r0 r0, m4 r15 r0 r0 r0, m4 r15 r0 r0 r0, m4 r13 r0 r0 r0, g1⟩, ⟨m4 r15 r0 r0 r0, m4 r15 r0 r0 r0, m4 r15 r0 r0 r0, m4 r15 r0 r0 r0, g1⟩]
  | ⟨.z0, .z2⟩ => [⟨m4 r3 r0 r0 r0, m4 r7 r0 r0 r0, m4 r7 r0 r0 r0, m4 r6 r0 r0 r0, g2⟩, ⟨m4 r4 r0 r0 r0, m4 r1 r0 r0 r0, m4 r4 r0 r0 r0, m4 r1 r0 r0 r0, g2⟩, ⟨m4 r5 r0 r0 r0, m4 r5 r0 r0 r0, m4 r5 r0 r0 r0, m4 r5 r0 r0 r0, g2⟩, ⟨m4 r6 r0 r0 r0, m4 r12 r0 r0 r0, m4 r9 r0 r0 r0, m4 r3 r0 r0 r0, g2⟩, ⟨m4 r7 r0 r0 r0, m4 r15 r0 r0 r0, m4 r15 r0 r0 r0, m4 r7 r0 r0 r0, g2⟩, ⟨m4 r9 r0 r0 r0, m4 r13 r0 r0 r0, m4 r13 r0 r0 r0, m4 r12 r0 r0 r0, g2⟩, ⟨m4 r11 r0 r0 r0, m4 r15 r0 r0 r0, m4 r15 r0 r0 r0, m4 r14 r0 r0 r0, g2⟩, ⟨m4 r12 r0 r0 r0, m4 r6 r0 r0 r0, m4 r3 r0 r0 r0, m4 r9 r0 r0 r0, g2⟩, ⟨m4 r13 r0 r0 r0, m4 r15 r0 r0 r0, m4 r15 r0 r0 r0, m4 r13 r0 r0 r0, g2⟩, ⟨m4 r14 r0 r0 r0, m4 r11 r0 r0 r0, m4 r14 r0 r0 r0, m4 r11 r0 r0 r0, g2⟩, ⟨m4 r14 r0 r0 r0, m4 r15 r0 r0 r0, m4 r15 r0 r0 r0, m4 r11 r0 r0 r0, g2⟩, ⟨m4 r15 r0 r0 r0, m4 r15 r0 r0 r0, m4 r15 r0 r0 r0, m4 r15 r0 r0 r0, g2⟩, ⟨m4 r1 r0 r2 r0, m4 r5 r0 r2 r0, m4 r5 r0 r2 r0, m4 r4 r0 r2 r0, g2⟩]
  | ⟨.z0, .z3⟩ => [⟨m4 r3 r0 r0 r0, m4 r7 r0 r0 r0, m4 r14 r0 r0 r0, m4 r12 r0 r0 r0, g3⟩, ⟨m4 r6 r0 r0 r0, m4 r13 r0 r0 r0, m4 r11 r0 r0 r0, m4 r6 r0 r0 r0, g3⟩, ⟨m4 r7 r0 r0 r0, m4 r15 r0 r0 r0, m4 r15 r0 r0 r0, m4 r14 r0 r0 r0, g3⟩, ⟨m4 r8 r0 r0 r0, m4 r4 r0 r0 r0, m4 r2 r0 r0 r0, m4 r1 r0 r0 r0, g3⟩, ⟨m4 r9 r0 r0 r0, m4 r9 r0 r0 r0, m4 r9 r0 r0 r0, m4 r9 r0 r0 r0, g3⟩, ⟨m4 r10 r0 r0 r0, m4 r5 r0 r0 r0, m4 r10 r0 r0 r0, m4 r5 r0 r0 r0, g3⟩, ⟨m4 r11 r0 r0 r0, m4 r15 r0 r0 r0, m4 r15 r0 r0 r0, m4 r13 r0 r0 r0, g3⟩, ⟨m4 r12 r0 r0 r0, m4 r3 r0 r0 r0, m4 r12 r0 r0 r0, m4 r3 r0 r0 r0, g3⟩, ⟨m4 r13 r0 r0 r0, m4 r14 r0 r0 r0, m4 r7 r0 r0 r0, m4 r11 r0 r0 r0, g3⟩, ⟨m4 r13 r0 r0 r0, m4 r15 r0 r0 r0, m4 r15 r0 r0 r0, m4 r11 r0 r0 r0, g3⟩, ⟨m4 r14 r0 r0 r0, m4 r15 r0 r0 r0, m4 r15 r0 r0 r0, m4 r7 r0 r0 r0, g3⟩, ⟨m4 r15 r0 r0 r0, m4 r15 r0 r0 r0, m4 r15 r0 r0 r0, m4 r15 r0 r0 r0, g3⟩]
  | ⟨.z1, .z0⟩ => [⟨m4 r0 r1 r0 r0, m4 r0 r0 r1 r0, m4 r0 r0 r0 r1, m4 r1 r0 r0 r0, g4⟩]
  | ⟨.z1, .z1⟩ => [⟨m4 r0 r2 r0 r0, m4 r0 r0 r4 r0, m4 r0 r0 r0 r8, m4 r1 r0 r0 r0, g5⟩, ⟨m4 r0 r2 r1 r0, m4 r1 r0 r0 r2, m4 r0 r2 r1 r0, m4 r1 r0 r0 r2, g5⟩]
  | ⟨.z1, .z2⟩ => [⟨m4 r0 r4 r0 r0, m4 r0 r0 r1 r0, m4 r0 r0 r0 r4, m4 r1 r0 r0 r0, g6⟩]
  | ⟨.z1, .z3⟩ => [⟨m4 r0 r8 r0 r0, m4 r0 r0 r4 r0, m4 r0 r0 r0 r2, m4 r1 r0 r0 r0, g7⟩, ⟨m4 r1 r8 r0 r0, m4 r1 r8 r0 r0, m4 r1 r8 r0 r0, m4 r1 r8 r0 r0, g7⟩]
  | ⟨.z2, .z0⟩ => [⟨m4 r0 r0 r1 r0, m4 r1 r0 r0 r0, m4 r0 r0 r1 r0, m4 r1 r0 r0 r0, g8⟩]
  | ⟨.z2, .z1⟩ => [⟨m4 r0 r0 r2 r0, m4 r4 r0 r0 r0, m4 r0 r0 r8 r0, m4 r1 r0 r0 r0, g9⟩, ⟨m4 r1 r0 r2 r0, m4 r1 r0 r2 r0, m4 r1 r0 r2 r0, m4 r1 r0 r2 r0, g9⟩]
  | ⟨.z2, .z2⟩ => [⟨m4 r0 r0 r4 r0, m4 r1 r0 r0 r0, m4 r0 r0 r4 r0, m4 r1 r0 r0 r0, g10⟩]
  | ⟨.z2, .z3⟩ => [⟨m4 r0 r0 r8 r0, m4 r4 r0 r0 r0, m4 r0 r0 r2 r0, m4 r1 r0 r0 r0, g11⟩]
  | ⟨.z3, .z0⟩ => [⟨m4 r0 r0 r0 r1, m4 r0 r0 r1 r0, m4 r0 r1 r0 r0, m4 r1 r0 r0 r0, g12⟩]
  | ⟨.z3, .z1⟩ => [⟨m4 r0 r0 r0 r2, m4 r0 r0 r4 r0, m4 r0 r8 r0 r0, m4 r1 r0 r0 r0, g13⟩, ⟨m4 r1 r0 r0 r2, m4 r1 r0 r0 r2, m4 r1 r0 r0 r2, m4 r1 r0 r0 r2, g13⟩]
  | ⟨.z3, .z2⟩ => [⟨m4 r0 r0 r0 r4, m4 r0 r0 r1 r0, m4 r0 r4 r0 r0, m4 r1 r0 r0 r0, g14⟩]
  | ⟨.z3, .z3⟩ => [⟨m4 r0 r0 r0 r8, m4 r0 r0 r4 r0, m4 r0 r2 r0 r0, m4 r1 r0 r0 r0, g15⟩]
def S5All : List St5 := allG16.flatMap S5Bucket

def checkStep2 : Bool :=
  allG16.all fun tot =>
  allG16.all fun v =>
    let l1 := (Mask16.singleton tot).or (Mask16.singleton v)
    if isMono l1 then
      let ntot := tot.add v
      (S2Bucket ntot).elem ⟨l1, ntot⟩
    else true

def checkStep3 : Bool :=
  S2All.all fun s =>
  allG16.all fun v =>
    let l1 := s.l1.or (Mask16.singleton v)
    let l2 := (Mask16.singleton s.tot).or (s.l1.shift v)
    if isMono l1 && isMono l2 then
      let ntot := s.tot.add v
      (S3Bucket ntot).elem ⟨l1, l2, ntot⟩
    else true

def checkStep4 : Bool :=
  S3All.all fun s =>
  allG16.all fun v =>
    let l1 := s.l1.or (Mask16.singleton v)
    let l2 := s.l2.or (s.l1.shift v)
    let l3 := (Mask16.singleton s.tot).or (s.l2.shift v)
    if isMono l1 && isMono l2 && isMono l3 then
      let ntot := s.tot.add v
      (S4Bucket ntot).elem ⟨l1, l2, l3, ntot⟩
    else true

def checkStep5 : Bool :=
  S4All.all fun s =>
  allG16.all fun v =>
    let l1 := s.l1.or (Mask16.singleton v)
    let l2 := s.l2.or (s.l1.shift v)
    let l3 := s.l3.or (s.l2.shift v)
    let l4 := (Mask16.singleton s.tot).or (s.l3.shift v)
    if isMono l1 && isMono l2 && isMono l3 && isMono l4 then
      let ntot := s.tot.add v
      (S5Bucket ntot).elem ⟨l1, l2, l3, l4, ntot⟩
    else true

def pairOk35 (sA : St3) (sB : St5) : Bool :=
  let wg := (sA.tot.add sB.tot).neg
  let l0A := Mask16.singleton G16.zero
  let l3A := Mask16.singleton sA.tot
  -- Check b = 0 first (zero convolutions!)
  pairAgree sA.l1 (l0A.shift wg) &&
  pairAgree sA.l2 (sA.l1.shift wg) &&
  pairAgree l3A (sA.l2.shift wg) &&
  -- Check b = 5 second (zero convolutions!)
  let wgB := wg.add sB.tot
  pairAgree (sA.l1.shift sB.tot) (l0A.shift wgB) &&
  pairAgree (sA.l2.shift sB.tot) (sA.l1.shift wgB) &&
  pairAgree (l3A.shift sB.tot) (sA.l2.shift wgB) &&
  -- Check b = 2
  pairAgree (sA.l1.conv sB.l2) ((l0A.conv sB.l2).shift wg) &&
  pairAgree (sA.l2.conv sB.l2) ((sA.l1.conv sB.l2).shift wg) &&
  pairAgree (l3A.conv sB.l2) ((sA.l2.conv sB.l2).shift wg) &&
  -- Check b = 3
  pairAgree (sA.l1.conv sB.l3) ((l0A.conv sB.l3).shift wg) &&
  pairAgree (sA.l2.conv sB.l3) ((sA.l1.conv sB.l3).shift wg) &&
  pairAgree (l3A.conv sB.l3) ((sA.l2.conv sB.l3).shift wg)

def pairOk44 (sA : St4) (sB : St4) : Bool :=
  let wg := (sA.tot.add sB.tot).neg
  let l0A := Mask16.singleton G16.zero
  let l4A := Mask16.singleton sA.tot
  -- Check b = 0 first (zero convolutions!)
  pairAgree sA.l1 (l0A.shift wg) &&
  pairAgree sA.l2 (sA.l1.shift wg) &&
  pairAgree sA.l3 (sA.l2.shift wg) &&
  pairAgree l4A (sA.l3.shift wg) &&
  -- Check b = 4 second (zero convolutions!)
  let wgB := wg.add sB.tot
  pairAgree (sA.l1.shift sB.tot) (l0A.shift wgB) &&
  pairAgree (sA.l2.shift sB.tot) (sA.l1.shift wgB) &&
  pairAgree (sA.l3.shift sB.tot) (sA.l2.shift wgB) &&
  pairAgree (l4A.shift sB.tot) (sA.l3.shift wgB) &&
  -- Check b = 1
  pairAgree (sA.l1.conv sB.l1) ((l0A.conv sB.l1).shift wg) &&
  pairAgree (sA.l2.conv sB.l1) ((sA.l1.conv sB.l1).shift wg) &&
  pairAgree (sA.l3.conv sB.l1) ((sA.l2.conv sB.l1).shift wg) &&
  pairAgree (l4A.conv sB.l1) ((sA.l3.conv sB.l1).shift wg)

def checkNoPair35 : Bool :=
  S3All.all fun sA => S5All.all fun sB => !pairOk35 sA sB

def checkNoPair44 : Bool :=
  S4All.all fun sA => S4All.all fun sB => !pairOk44 sA sB

private theorem checkStep2_ok : checkStep2 = true := by decide
private theorem checkStep3_ok : checkStep3 = true := by decide
private theorem checkStep4_ok : checkStep4 = true := by decide
private theorem checkStep5_ok : checkStep5 = true := by decide
private theorem checkNoPair35_ok : checkNoPair35 = true := by decide
private theorem checkNoPair44_ok : checkNoPair44 = true := by decide

private theorem z4_beq_eq {a b : Z4} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem g16_beq_eq {a b : G16} (h : (a == b) = true) : a = b := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  have ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp h
  rw [z4_beq_eq h1, z4_beq_eq h2]

private theorem row4_beq_eq {a b : Row4} (h : (a == b) = true) : a = b := by
  rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
  have h' : (a0 == b0 && (a1 == b1 && (a2 == b2 && (a3 == b3)))) = true := h
  simp only [Bool.and_eq_true, beq_iff_eq] at h'
  rcases h' with ⟨rfl, rfl, rfl, rfl⟩; rfl

private theorem mask16_beq_eq {a b : Mask16} (h : (a == b) = true) : a = b := by
  rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
  have h' : ((a0 == b0) && ((a1 == b1) && ((a2 == b2) && (a3 == b3)))) = true := h
  simp only [Bool.and_eq_true] at h'
  rw [row4_beq_eq h'.1, row4_beq_eq h'.2.1, row4_beq_eq h'.2.2.1, row4_beq_eq h'.2.2.2]

private theorem list_elem_mem_of_beq {α : Type*} [BEq α] (hbeq : ∀ a b : α, (a == b) = true → a = b)
    {x : α} {l : List α} (h : l.elem x = true) : x ∈ l := by
  induction l with
  | nil => simp [List.elem] at h
  | cons a l ih =>
    cases heq : (x == a) <;> simp only [List.elem, heq] at h
    · exact List.mem_cons_of_mem a (ih h)
    · rw [hbeq x a heq]; exact List.mem_cons_self

private theorem step2_mem {tot v : G16}
    (h1 : isMono ((Mask16.singleton tot).or (Mask16.singleton v)) = true) :
    (⟨(Mask16.singleton tot).or (Mask16.singleton v), tot.add v⟩ : St2) ∈ S2All := by
  have hall := List.all_eq_true.mp checkStep2_ok tot (mem_allG16 tot)
  have hv := List.all_eq_true.mp hall v (mem_allG16 v)
  simp only [h1, ite_true] at hv
  have hmem : (⟨(Mask16.singleton tot).or (Mask16.singleton v), tot.add v⟩ : St2) ∈ S2Bucket (tot.add v) :=
    list_elem_mem_of_beq (fun a b h => by
      rcases a with ⟨l1, t1⟩; rcases b with ⟨l2, t2⟩
      have h' : ((l1 == l2) && (t1 == t2)) = true := h
      simp only [Bool.and_eq_true] at h'
      rw [mask16_beq_eq h'.1, g16_beq_eq h'.2]) hv
  exact List.mem_flatMap.mpr ⟨tot.add v, mem_allG16 _, hmem⟩

private theorem step3_mem {s : St2} (hs : s ∈ S2All) {v : G16}
    (h1 : isMono (s.l1.or (Mask16.singleton v)) = true)
    (h2 : isMono ((Mask16.singleton s.tot).or (s.l1.shift v)) = true) :
    (⟨s.l1.or (Mask16.singleton v), (Mask16.singleton s.tot).or (s.l1.shift v), s.tot.add v⟩ : St3) ∈ S3All := by
  have hall := List.all_eq_true.mp checkStep3_ok s hs
  have hv := List.all_eq_true.mp hall v (mem_allG16 v)
  simp only [h1, h2, Bool.and_self, ite_true] at hv
  have hmem : (⟨s.l1.or (Mask16.singleton v), (Mask16.singleton s.tot).or (s.l1.shift v), s.tot.add v⟩ : St3) ∈
      S3Bucket (s.tot.add v) :=
    list_elem_mem_of_beq (fun a b h => by
      rcases a with ⟨a1, a2, atot⟩; rcases b with ⟨b1, b2, btot⟩
      have h' : ((a1 == b1) && ((a2 == b2) && (atot == btot))) = true := h
      simp only [Bool.and_eq_true] at h'
      rw [mask16_beq_eq h'.1, mask16_beq_eq h'.2.1, g16_beq_eq h'.2.2]) hv
  exact List.mem_flatMap.mpr ⟨s.tot.add v, mem_allG16 _, hmem⟩

private theorem step4_mem {s : St3} (hs : s ∈ S3All) {v : G16}
    (h1 : isMono (s.l1.or (Mask16.singleton v)) = true)
    (h2 : isMono (s.l2.or (s.l1.shift v)) = true)
    (h3 : isMono ((Mask16.singleton s.tot).or (s.l2.shift v)) = true) :
    (⟨s.l1.or (Mask16.singleton v), s.l2.or (s.l1.shift v),
      (Mask16.singleton s.tot).or (s.l2.shift v), s.tot.add v⟩ : St4) ∈ S4All := by
  have hall := List.all_eq_true.mp checkStep4_ok s hs
  have hv := List.all_eq_true.mp hall v (mem_allG16 v)
  simp only [h1, h2, h3, Bool.and_self, ite_true] at hv
  have hmem : (⟨s.l1.or (Mask16.singleton v), s.l2.or (s.l1.shift v),
      (Mask16.singleton s.tot).or (s.l2.shift v), s.tot.add v⟩ : St4) ∈ S4Bucket (s.tot.add v) :=
    list_elem_mem_of_beq (fun a b h => by
      rcases a with ⟨a1, a2, a3, atot⟩; rcases b with ⟨b1, b2, b3, btot⟩
      have h' : ((a1 == b1) && ((a2 == b2) && ((a3 == b3) && (atot == btot)))) = true := h
      simp only [Bool.and_eq_true] at h'
      rw [mask16_beq_eq h'.1, mask16_beq_eq h'.2.1, mask16_beq_eq h'.2.2.1, g16_beq_eq h'.2.2.2]) hv
  exact List.mem_flatMap.mpr ⟨s.tot.add v, mem_allG16 _, hmem⟩

private theorem step5_mem {s : St4} (hs : s ∈ S4All) {v : G16}
    (h1 : isMono (s.l1.or (Mask16.singleton v)) = true)
    (h2 : isMono (s.l2.or (s.l1.shift v)) = true)
    (h3 : isMono (s.l3.or (s.l2.shift v)) = true)
    (h4 : isMono ((Mask16.singleton s.tot).or (s.l3.shift v)) = true) :
    (⟨s.l1.or (Mask16.singleton v), s.l2.or (s.l1.shift v), s.l3.or (s.l2.shift v),
      (Mask16.singleton s.tot).or (s.l3.shift v), s.tot.add v⟩ : St5) ∈ S5All := by
  have hall := List.all_eq_true.mp checkStep5_ok s hs
  have hv := List.all_eq_true.mp hall v (mem_allG16 v)
  simp only [h1, h2, h3, h4, Bool.and_self, ite_true] at hv
  have hmem : (⟨s.l1.or (Mask16.singleton v), s.l2.or (s.l1.shift v), s.l3.or (s.l2.shift v),
      (Mask16.singleton s.tot).or (s.l3.shift v), s.tot.add v⟩ : St5) ∈ S5Bucket (s.tot.add v) :=
    list_elem_mem_of_beq (fun a b h => by
      rcases a with ⟨a1, a2, a3, a4, atot⟩; rcases b with ⟨b1, b2, b3, b4, btot⟩
      have h' : ((a1 == b1) && ((a2 == b2) && ((a3 == b3) && ((a4 == b4) && (atot == btot))))) = true := h
      simp only [Bool.and_eq_true] at h'
      rw [mask16_beq_eq h'.1, mask16_beq_eq h'.2.1, mask16_beq_eq h'.2.2.1,
          mask16_beq_eq h'.2.2.2.1, g16_beq_eq h'.2.2.2.2]) hv
  exact List.mem_flatMap.mpr ⟨s.tot.add v, mem_allG16 _, hmem⟩

private theorem noPair35_of_mem {sA : St3} (hA : sA ∈ S3All) {sB : St5} (hB : sB ∈ S5All) :
    pairOk35 sA sB = false := by
  have h1 := List.all_eq_true.mp checkNoPair35_ok sA hA
  have h2 := List.all_eq_true.mp h1 sB hB
  simpa using h2

private theorem noPair44_of_mem {sA : St4} (hA : sA ∈ S4All) {sB : St4} (hB : sB ∈ S4All) :
    pairOk44 sA sB = false := by
  have h1 := List.all_eq_true.mp checkNoPair44_ok sA hA
  have h2 := List.all_eq_true.mp h1 sB hB
  simpa using h2

/-! ## 3. Subset-Sum Layer Masks and Soundness of the DP -/

def sumG16 {α : Type*} (l : List α) (w : α → G16) : G16 :=
  l.foldl (fun acc x => acc.add (w x)) G16.zero

private theorem sumG16_foldl_shift {α : Type*} (l : List α) (w : α → G16) (init : G16) :
    l.foldl (fun acc x => acc.add (w x)) init = init.add (sumG16 l w) := by
  induction l generalizing init with
  | nil => simp [sumG16, G16.add_zero]
  | cons a l ih =>
    simp only [sumG16, List.foldl_cons, G16.zero_add]
    rw [ih (init.add (w a)), ih (w a), G16.add_assoc]

private theorem sumG16_cons {α : Type*} (a : α) (l : List α) (w : α → G16) :
    sumG16 (a :: l) w = (w a).add (sumG16 l w) := by
  simp only [sumG16, List.foldl_cons, G16.zero_add]
  exact sumG16_foldl_shift l w (w a)

def sumG16Finset {k : ℕ} (S : Finset (Fin k)) (w : Fin k → G16) : G16 :=
  sumG16 (List.finRange k) (fun i => if i ∈ S then w i else G16.zero)

private theorem sumG16_congr {α : Type*} {l : List α} {u v : α → G16}
    (h : ∀ x ∈ l, u x = v x) : sumG16 l u = sumG16 l v := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [sumG16_cons, sumG16_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

private theorem sumG16_zero {α : Type*} (l : List α) : sumG16 l (fun _ => G16.zero) = G16.zero := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [sumG16_cons, ih, G16.zero_add]

private theorem sumG16_add {α : Type*} (l : List α) (u v : α → G16) :
    sumG16 l (fun x => (u x).add (v x)) = (sumG16 l u).add (sumG16 l v) := by
  induction l with
  | nil => simp [sumG16, G16.zero_add]
  | cons a l ih =>
    rw [sumG16_cons, sumG16_cons, sumG16_cons, ih]
    rw [G16.add_assoc, G16.add_assoc]
    congr 1
    rw [← G16.add_assoc (v a), G16.add_comm (v a) (sumG16 l u), G16.add_assoc]

private theorem sumG16_perm {α : Type*} {l1 l2 : List α} (h : l1.Perm l2) (w : α → G16) :
    sumG16 l1 w = sumG16 l2 w := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [sumG16_cons, sumG16_cons, ih]
  | swap x y l =>
    rw [sumG16_cons, sumG16_cons, sumG16_cons, sumG16_cons, ← G16.add_assoc, ← G16.add_assoc, G16.add_comm (w x) (w y)]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem sumG16_map {α β : Type*} (l : List α) (f : α → β) (w : β → G16) :
    sumG16 (l.map f) w = sumG16 l (fun a => w (f a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, sumG16_cons, sumG16_cons, ih]

private theorem sumG16Finset_empty {k : ℕ} (w : Fin k → G16) :
    sumG16Finset (∅ : Finset (Fin k)) w = G16.zero := by
  unfold sumG16Finset
  simpa using sumG16_zero (List.finRange k)

private theorem sumG16Finset_succ {k : ℕ} (S : Finset (Fin (k + 1))) (w : Fin (k + 1) → G16) :
    sumG16Finset S w =
      (if (0 : Fin (k + 1)) ∈ S then w 0 else G16.zero).add
        (sumG16Finset (tailSet S) (fun i => w i.succ)) := by
  unfold sumG16Finset
  rw [List.finRange_succ, sumG16_cons, sumG16_map]
  congr 1
  refine sumG16_congr (fun i _ => ?_)
  by_cases hi : i.succ ∈ S
  · have ht : i ∈ tailSet S := (mem_tailSet S i).mpr hi
    simp [hi, ht]
  · have ht : i ∉ tailSet S := fun h => hi ((mem_tailSet S i).mp h)
    simp [hi, ht]

private theorem sumG16Finset_compl {k : ℕ} (S : Finset (Fin k)) (w : Fin k → G16) :
    (sumG16Finset S w).add (sumG16Finset (Finset.univ \ S) w) = sumG16Finset Finset.univ w := by
  unfold sumG16Finset
  rw [← sumG16_add]
  refine sumG16_congr (fun i _ => ?_)
  by_cases hi : i ∈ S
  · simp [hi, G16.add_zero]
  · simp [hi, G16.zero_add]

def layerMaskFn : ∀ {k : ℕ}, (Fin k → G16) → ℕ → Mask16
  | 0, _, 0 => Mask16.singleton G16.zero
  | 0, _, _ + 1 => Mask16.empty
  | _ + 1, _, 0 => Mask16.singleton G16.zero
  | _ + 1, w, r + 1 =>
    (layerMaskFn (fun i => w i.succ) (r + 1)).or ((layerMaskFn (fun i => w i.succ) r).shift (w 0))

private theorem mem_layerMaskFn_iff :
    ∀ {k : ℕ} (w : Fin k → G16) (r : ℕ) (g : G16),
      (layerMaskFn w r).mem g = true ↔
        ∃ S : Finset (Fin k), S.card = r ∧ sumG16Finset S w = g
  | 0, w, 0, g => by
    simp only [layerMaskFn, Mask16.mem_singleton, decide_eq_true_eq]
    constructor
    · rintro rfl; exact ⟨∅, rfl, sumG16Finset_empty w⟩
    · rintro ⟨S, _, rfl⟩
      have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
      subst hS; exact (sumG16Finset_empty w).symm
  | 0, w, r + 1, g => by
    simp only [layerMaskFn, Mask16.mem_empty, Bool.false_eq_true, false_iff]
    rintro ⟨S, hcard, _⟩
    have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
    subst hS; simp at hcard
  | k + 1, w, 0, g => by
    simp only [layerMaskFn, Mask16.mem_singleton, decide_eq_true_eq]
    constructor
    · rintro rfl; exact ⟨∅, rfl, sumG16Finset_empty w⟩
    · rintro ⟨S, hcard, rfl⟩
      have hS : S = ∅ := Finset.card_eq_zero.mp hcard
      subst hS; exact sumG16Finset_empty w
  | k + 1, w, r + 1, g => by
    simp only [layerMaskFn, Mask16.mem_or, Bool.or_eq_true, Mask16.mem_shift_iff,
      mem_layerMaskFn_iff (fun i => w i.succ)]
    constructor
    · rintro (⟨T, hTcard, hTsum⟩ | ⟨g', ⟨T, hTcard, hTsum⟩, hadd⟩)
      · let S := T.map ⟨Fin.succ, Fin.succ_injective k⟩
        have h0 : (0 : Fin (k + 1)) ∉ S := by simp [S]
        have htail : tailSet S = T := by ext i; simp [S, tailSet]
        refine ⟨S, by simp [S, hTcard], ?_⟩
        rw [sumG16Finset_succ, ite_eq_right h0, G16.zero_add, htail, hTsum]
      · let S := insert (0 : Fin (k + 1)) (T.map ⟨Fin.succ, Fin.succ_injective k⟩)
        have h0 : (0 : Fin (k + 1)) ∈ S := Finset.mem_insert_self 0 _
        have htail : tailSet S = T := by ext i; simp [S, tailSet]
        have hcard : S.card = r + 1 := by
          rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, hTcard]
        refine ⟨S, hcard, ?_⟩
        rw [sumG16Finset_succ, ite_eq_left h0, htail, hTsum, G16.add_comm, hadd]
    · rintro ⟨S, hScard, hSsum⟩
      by_cases h0 : (0 : Fin (k + 1)) ∈ S
      · right
        refine ⟨sumG16Finset (tailSet S) (fun i => w i.succ),
          ⟨tailSet S, by have := card_tailSet_of_mem h0; omega, rfl⟩, ?_⟩
        rw [sumG16Finset_succ, ite_eq_left h0] at hSsum
        rw [G16.add_comm, hSsum]
      · left
        refine ⟨tailSet S, by have := card_tailSet_of_notMem h0; omega, ?_⟩
        rw [sumG16Finset_succ, ite_eq_right h0, G16.zero_add] at hSsum
        exact hSsum

private theorem mask16_ext {m1 m2 : Mask16} (h : ∀ g : G16, m1.mem g = m2.mem g) : m1 = m2 := by
  rcases m1 with ⟨⟨a00, a01, a02, a03⟩, ⟨a10, a11, a12, a13⟩, ⟨a20, a21, a22, a23⟩, ⟨a30, a31, a32, a33⟩⟩
  rcases m2 with ⟨⟨b00, b01, b02, b03⟩, ⟨b10, b11, b12, b13⟩, ⟨b20, b21, b22, b23⟩, ⟨b30, b31, b32, b33⟩⟩
  have h00 := h g0; have h01 := h g1; have h02 := h g2; have h03 := h g3
  have h10 := h g4; have h11 := h g5; have h12 := h g6; have h13 := h g7
  have h20 := h g8; have h21 := h g9; have h22 := h g10; have h23 := h g11
  have h30 := h g12; have h31 := h g13; have h32 := h g14; have h33 := h g15
  simp only [Mask16.mem, Row4.mem, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15] at *
  subst_vars; rfl

private theorem layerMaskFn_top {k : ℕ} (w : Fin k → G16) :
    layerMaskFn w k = Mask16.singleton (sumG16Finset Finset.univ w) := by
  apply mask16_ext; intro g
  rw [Bool.eq_iff_iff, mem_layerMaskFn_iff, Mask16.mem_singleton, decide_eq_true_eq]
  constructor
  · rintro ⟨S, hcard, rfl⟩
    have hS : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hcard)
    rw [hS]
  · rintro rfl; exact ⟨Finset.univ, by simp, rfl⟩

private theorem layerMaskFn_gt {k r : ℕ} (w : Fin k → G16) (h : k < r) :
    layerMaskFn w r = Mask16.empty := by
  apply mask16_ext; intro g
  rw [Bool.eq_iff_iff, mem_layerMaskFn_iff, Mask16.mem_empty]
  simp only [Bool.false_eq_true, iff_false]
  rintro ⟨S, hcard, _⟩
  have hle : S.card ≤ k := by simpa using Finset.card_le_univ S
  omega

private theorem layerMaskFn_mono_sub {k : ℕ} {w : Fin (k + 1) → G16} {r : ℕ}
    (hmono : isMono (layerMaskFn w r) = true) :
    isMono (layerMaskFn (fun i => w i.succ) r) = true := by
  have hsub : ∀ g : G16, (layerMaskFn (fun i => w i.succ) r).mem g = true →
      (layerMaskFn w r).mem g = true := by
    intro g hg
    cases r with
    | zero => cases k <;> exact hg
    | succ r =>
      simp only [layerMaskFn, Mask16.mem_or, Bool.or_eq_true]
      exact Or.inl hg
  have hle : ∀ cm : Mask16, (layerMaskFn w r).subset cm = true →
      (layerMaskFn (fun i => w i.succ) r).subset cm = true := fun cm hcm =>
    (Mask16.subset_iff _ _).mpr (fun g hg => (Mask16.subset_iff _ _).mp hcm g (hsub g hg))
  unfold isMono at hmono ⊢
  simp only [Bool.or_eq_true] at hmono ⊢
  rcases hmono with ((h0 | h1) | h2) | h3
  · exact Or.inl (Or.inl (Or.inl (hle _ h0)))
  · exact Or.inl (Or.inl (Or.inr (hle _ h1)))
  · exact Or.inl (Or.inr (hle _ h2))
  · exact Or.inr (hle _ h3)

private theorem mask16_empty_or (m : Mask16) : Mask16.empty.or m = m := by
  apply mask16_ext; intro g; simp [Mask16.mem_or, Mask16.mem_empty]

private theorem mask16_or_comm (m1 m2 : Mask16) : m1.or m2 = m2.or m1 := by
  apply mask16_ext; intro g; simp [Mask16.mem_or, Bool.or_comm]

private theorem mask16_shift_singleton (a b : G16) :
    (Mask16.singleton a).shift b = Mask16.singleton (a.add b) := by
  apply mask16_ext; intro g
  rw [Bool.eq_iff_iff, Mask16.mem_shift_iff, Mask16.mem_singleton, decide_eq_true_eq]
  constructor
  · rintro ⟨g', hg', rfl⟩
    rw [Mask16.mem_singleton, decide_eq_true_eq] at hg'; rw [hg']
  · rintro rfl; exact ⟨a, by rw [Mask16.mem_singleton, decide_eq_true_eq], rfl⟩

private theorem tailSet_univ (k : ℕ) : tailSet (Finset.univ : Finset (Fin (k + 1))) = Finset.univ := by
  ext i; simp [tailSet]

private theorem layerMaskFn_mem_S2 (w : Fin 2 → G16)
    (h1 : isMono (layerMaskFn w 1) = true) :
    (⟨layerMaskFn w 1, sumG16Finset Finset.univ w⟩ : St2) ∈ S2All := by
  let w1 : Fin 1 → G16 := fun i => w i.succ
  have htot : sumG16Finset Finset.univ w = (sumG16Finset Finset.univ w1).add (w 0) := by
    rw [sumG16Finset_succ, ite_eq_left (Finset.mem_univ 0), tailSet_univ, G16.add_comm]
  have hl1 : layerMaskFn w 1 = (Mask16.singleton (sumG16Finset Finset.univ w1)).or (Mask16.singleton (w 0)) := by
    change (layerMaskFn w1 1).or ((layerMaskFn w1 0).shift (w 0)) = _
    rw [layerMaskFn_top w1]
    change (Mask16.singleton (sumG16Finset Finset.univ w1)).or ((Mask16.singleton G16.zero).shift (w 0)) = _
    rw [mask16_shift_singleton, G16.zero_add]
  rw [hl1, htot]
  exact step2_mem (hl1 ▸ h1)

private theorem layerMaskFn_mem_S3 (w : Fin 3 → G16)
    (h1 : isMono (layerMaskFn w 1) = true)
    (h2 : isMono (layerMaskFn w 2) = true) :
    (⟨layerMaskFn w 1, layerMaskFn w 2, sumG16Finset Finset.univ w⟩ : St3) ∈ S3All := by
  let w2 : Fin 2 → G16 := fun i => w i.succ
  have hs2 : (⟨layerMaskFn w2 1, sumG16Finset Finset.univ w2⟩ : St2) ∈ S2All :=
    layerMaskFn_mem_S2 w2 (layerMaskFn_mono_sub h1)
  have htot : sumG16Finset Finset.univ w = (sumG16Finset Finset.univ w2).add (w 0) := by
    rw [sumG16Finset_succ, ite_eq_left (Finset.mem_univ 0), tailSet_univ, G16.add_comm]
  have hl1 : layerMaskFn w 1 = (layerMaskFn w2 1).or (Mask16.singleton (w 0)) := by
    change (layerMaskFn w2 1).or ((Mask16.singleton G16.zero).shift (w 0)) = _
    rw [mask16_shift_singleton, G16.zero_add]
  have hl2 : layerMaskFn w 2 = (Mask16.singleton (sumG16Finset Finset.univ w2)).or ((layerMaskFn w2 1).shift (w 0)) := by
    change (layerMaskFn w2 2).or ((layerMaskFn w2 1).shift (w 0)) = _
    rw [layerMaskFn_top w2]
  rw [hl1, hl2, htot]
  exact step3_mem hs2 (hl1 ▸ h1) (hl2 ▸ h2)

private theorem layerMaskFn_mem_S4 (w : Fin 4 → G16)
    (h1 : isMono (layerMaskFn w 1) = true)
    (h2 : isMono (layerMaskFn w 2) = true)
    (h3 : isMono (layerMaskFn w 3) = true) :
    (⟨layerMaskFn w 1, layerMaskFn w 2, layerMaskFn w 3, sumG16Finset Finset.univ w⟩ : St4) ∈ S4All := by
  let w3 : Fin 3 → G16 := fun i => w i.succ
  have hs3 : (⟨layerMaskFn w3 1, layerMaskFn w3 2, sumG16Finset Finset.univ w3⟩ : St3) ∈ S3All :=
    layerMaskFn_mem_S3 w3 (layerMaskFn_mono_sub h1) (layerMaskFn_mono_sub h2)
  have htot : sumG16Finset Finset.univ w = (sumG16Finset Finset.univ w3).add (w 0) := by
    rw [sumG16Finset_succ, ite_eq_left (Finset.mem_univ 0), tailSet_univ, G16.add_comm]
  have hl1 : layerMaskFn w 1 = (layerMaskFn w3 1).or (Mask16.singleton (w 0)) := by
    change (layerMaskFn w3 1).or ((Mask16.singleton G16.zero).shift (w 0)) = _
    rw [mask16_shift_singleton, G16.zero_add]
  have hl2 : layerMaskFn w 2 = (layerMaskFn w3 2).or ((layerMaskFn w3 1).shift (w 0)) := rfl
  have hl3 : layerMaskFn w 3 = (Mask16.singleton (sumG16Finset Finset.univ w3)).or ((layerMaskFn w3 2).shift (w 0)) := by
    change (layerMaskFn w3 3).or ((layerMaskFn w3 2).shift (w 0)) = _
    rw [layerMaskFn_top w3]
  rw [hl1, hl2, hl3, htot]
  exact step4_mem hs3 (hl1 ▸ h1) (hl2 ▸ h2) (hl3 ▸ h3)

private theorem layerMaskFn_mem_S5 (w : Fin 5 → G16)
    (h1 : isMono (layerMaskFn w 1) = true)
    (h2 : isMono (layerMaskFn w 2) = true)
    (h3 : isMono (layerMaskFn w 3) = true)
    (h4 : isMono (layerMaskFn w 4) = true) :
    (⟨layerMaskFn w 1, layerMaskFn w 2, layerMaskFn w 3, layerMaskFn w 4,
      sumG16Finset Finset.univ w⟩ : St5) ∈ S5All := by
  let w4 : Fin 4 → G16 := fun i => w i.succ
  have hs4 : (⟨layerMaskFn w4 1, layerMaskFn w4 2, layerMaskFn w4 3, sumG16Finset Finset.univ w4⟩ : St4) ∈ S4All :=
    layerMaskFn_mem_S4 w4 (layerMaskFn_mono_sub h1) (layerMaskFn_mono_sub h2) (layerMaskFn_mono_sub h3)
  have htot : sumG16Finset Finset.univ w = (sumG16Finset Finset.univ w4).add (w 0) := by
    rw [sumG16Finset_succ, ite_eq_left (Finset.mem_univ 0), tailSet_univ, G16.add_comm]
  have hl1 : layerMaskFn w 1 = (layerMaskFn w4 1).or (Mask16.singleton (w 0)) := by
    change (layerMaskFn w4 1).or ((Mask16.singleton G16.zero).shift (w 0)) = _
    rw [mask16_shift_singleton, G16.zero_add]
  have hl2 : layerMaskFn w 2 = (layerMaskFn w4 2).or ((layerMaskFn w4 1).shift (w 0)) := rfl
  have hl3 : layerMaskFn w 3 = (layerMaskFn w4 3).or ((layerMaskFn w4 2).shift (w 0)) := rfl
  have hl4 : layerMaskFn w 4 = (Mask16.singleton (sumG16Finset Finset.univ w4)).or ((layerMaskFn w4 3).shift (w 0)) := by
    change (layerMaskFn w4 4).or ((layerMaskFn w4 3).shift (w 0)) = _
    rw [layerMaskFn_top w4]
  rw [hl1, hl2, hl3, hl4, htot]
  exact step5_mem hs4 (hl1 ▸ h1) (hl2 ▸ h2) (hl3 ▸ h3) (hl4 ▸ h4)

/-! ## 4. The Quartic Operation `quarticPN N`, Minor Formula, and Width-4 Exclusion -/

/-- The quartic operation `P_N = x + xy + qh + z(1 + q + xq)` on `1` gate + two `N`-bit populations. -/
def quarticPN (N : ℕ) : BoolOp (2 * N + 1) :=
  fun input =>
    let z := input ⟨0, by omega⟩
    let u : ZMod 4 := ((Finset.univ.filter (fun i : Fin N => input ⟨1 + i.val, by omega⟩ = true)).card : ℕ)
    let v : ZMod 4 := ((Finset.univ.filter (fun i : Fin N => input ⟨1 + N + i.val, by omega⟩ = true)).card : ℕ)
    evalQ ⟨Z4.ofZMod4 u, Z4.ofZMod4 v⟩ z

def bucketG16 {N p : ℕ} (π : Fin (2 * N + 1) → Fin p) (j : Fin p) : G16 :=
  let u : ZMod 4 := ((Finset.univ.filter (fun i : Fin N => π ⟨1 + i.val, by omega⟩ = j)).card : ℕ)
  let v : ZMod 4 := ((Finset.univ.filter (fun i : Fin N => π ⟨1 + N + i.val, by omega⟩ = j)).card : ℕ)
  ⟨Z4.ofZMod4 u, Z4.ofZMod4 v⟩

private theorem sumG16_ofZMod4 {α : Type*} (l : List α) (u v : α → ZMod 4) :
    sumG16 l (fun x => (⟨Z4.ofZMod4 (u x), Z4.ofZMod4 (v x)⟩ : G16)) =
      ⟨Z4.ofZMod4 ((l.map u).sum), Z4.ofZMod4 ((l.map v).sum)⟩ := by
  induction l with
  | nil => simp [sumG16, G16.zero, Z4.ofZMod4_zero]
  | cons a l ih =>
    rw [sumG16_cons, ih, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    simp only [G16.add, Z4.ofZMod4_add]

private theorem list_sum_finRange_eq {p : ℕ} (f : Fin p → ZMod 4) :
    ((List.finRange p).map f).sum = ∑ j : Fin p, f j := by
  have hgen : ∀ (l : List (Fin p)), l.Nodup → (l.map f).sum = ∑ j ∈ l.toFinset, f j := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro nd
      have ⟨ha, nd'⟩ := List.nodup_cons.mp nd
      rw [List.map_cons, List.sum_cons, ih nd', List.toFinset_cons,
          Finset.sum_insert (by simpa using ha)]
  rw [hgen (List.finRange p) (List.nodup_finRange p)]
  have hfin : (List.finRange p).toFinset = Finset.univ := by ext j; simp
  rw [hfin]

private theorem sum_bucket_coords {N p : ℕ} (π : Fin (2 * N + 1) → Fin p) (y : Cube p) :
    sumG16 (List.finRange p) (fun j => if y j then bucketG16 π j else G16.zero) =
      ⟨Z4.ofZMod4 ((Finset.univ.filter (fun i : Fin N => y (π ⟨1 + i.val, by omega⟩) = true)).card : ℕ),
       Z4.ofZMod4 ((Finset.univ.filter (fun i : Fin N => y (π ⟨1 + N + i.val, by omega⟩) = true)).card : ℕ)⟩ := by
  let u (j : Fin p) : ZMod 4 :=
    if y j then ((Finset.univ.filter (fun i : Fin N => π ⟨1 + i.val, by omega⟩ = j)).card : ℕ) else 0
  let v (j : Fin p) : ZMod 4 :=
    if y j then ((Finset.univ.filter (fun i : Fin N => π ⟨1 + N + i.val, by omega⟩ = j)).card : ℕ) else 0
  have hcongr : sumG16 (List.finRange p) (fun j => if y j then bucketG16 π j else G16.zero) =
      sumG16 (List.finRange p) (fun j => ⟨Z4.ofZMod4 (u j), Z4.ofZMod4 (v j)⟩) := by
    refine sumG16_congr (fun j _ => ?_)
    cases hy : y j <;> simp [u, v, bucketG16, G16.zero, Z4.ofZMod4_zero, hy]
  rw [hcongr, sumG16_ofZMod4, list_sum_finRange_eq, list_sum_finRange_eq]
  have hsum_count : ∀ (f : Fin N → Fin p),
      (∑ j : Fin p, if y j = true then ((Finset.univ.filter (fun i : Fin N => f i = j)).card : ZMod 4) else 0) =
        ((Finset.univ.filter (fun i : Fin N => y (f i) = true)).card : ZMod 4) := by
    intro f
    have h1 : ∀ j : Fin p,
        (if y j = true then ((Finset.univ.filter (fun i : Fin N => f i = j)).card : ZMod 4) else 0) =
        ∑ i : Fin N, if f i = j ∧ y j = true then (1 : ZMod 4) else 0 := fun j => by
      cases hy : y j
      · simp
      · simp [Finset.sum_boole]
    rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_comm]
    have h2 : ∀ i : Fin N, (∑ j : Fin p, if f i = j ∧ y j = true then (1 : ZMod 4) else 0) =
        if y (f i) = true then (1 : ZMod 4) else 0 := fun i => by
      rw [Finset.sum_eq_single (f i)]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    rw [Finset.sum_congr rfl (fun i _ => h2 i), Finset.sum_boole]
  congr 1
  · exact congrArg Z4.ofZMod4 (hsum_count (fun i => π ⟨1 + i.val, by omega⟩))
  · exact congrArg Z4.ofZMod4 (hsum_count (fun i => π ⟨1 + N + i.val, by omega⟩))

theorem minor_quarticPN_eval {N p : ℕ} (π : Fin (2 * N + 1) → Fin p) (y : Cube p) :
    minor (quarticPN N) π y =
      evalQ (sumG16 (List.finRange p) (fun j => if y j then bucketG16 π j else G16.zero)) (y (π ⟨0, by omega⟩)) := by
  change quarticPN N (fun i => y (π i)) = _
  unfold quarticPN
  rw [sum_bucket_coords]

theorem sum_bucketG16_zero {N p : ℕ} (hN : 8 ∣ N) (π : Fin (2 * N + 1) → Fin p) :
    sumG16 (List.finRange p) (bucketG16 π) = G16.zero := by
  have h := sum_bucket_coords π vOne
  simp only [vOne, ite_true, Finset.filter_true, Finset.card_univ, Fintype.card_fin] at h
  rw [h]
  have hN4 : (N : ZMod 4) = 0 := by
    rw [← ZMod.natCast_mod]
    obtain ⟨k, rfl⟩ := hN
    have : (8 * k) % 4 = 0 := by omega
    rw [this]; rfl
  rw [hN4, Z4.ofZMod4_zero]; rfl

/-- Given a block-symmetric `minor (quarticPN N) π` on `Fin 9`, split `Fin 9` into gate `g = π 0`,
`kA` non-gate slots in `g`'s block, and `kB` slots in the other block, where `(kA, kB) ∈ {(3, 5), (4, 4)}`. -/
private theorem quarticPN_noWidth4_aux {kA kB : ℕ}
    (wG : G16) (wA : Fin kA → G16) (wB : Fin kB → G16)
    (htot : wG.add ((sumG16Finset Finset.univ wA).add (sumG16Finset Finset.univ wB)) = G16.zero)
    (hblock : ∀ (z1 z2 : Bool) (SA1 SA2 : Finset (Fin kA)) (SB1 SB2 : Finset (Fin kB)),
      z1.toNat + SA1.card = z2.toNat + SA2.card →
      SB1.card = SB2.card →
      evalQ ((if z1 then wG else G16.zero).add ((sumG16Finset SA1 wA).add (sumG16Finset SB1 wB))) z1 =
      evalQ ((if z2 then wG else G16.zero).add ((sumG16Finset SA2 wA).add (sumG16Finset SB2 wB))) z2)
    (hk : (kA = 3 ∧ kB = 5) ∨ (kA = 4 ∧ kB = 4)) : False := by
  have hwg_eq : wG = ((sumG16Finset Finset.univ wA).add (sumG16Finset Finset.univ wB)).neg :=
    G16.eq_neg_of_add_eq_zero htot
  -- Every layer of `wA` is `C`-monochrome.
  have hmonoA : ∀ a : ℕ, a ≤ kA → isMono (layerMaskFn wA a) = true := by
    intro a ha
    obtain ⟨SA0, _, hSA0card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin kA))) (by simpa using ha)
    let cA := evalA (sumG16Finset SA0 wA)
    let cB := evalB (sumG16Finset SA0 wA).neg
    refine isMono_of_const cA cB (fun g hg => ?_)
    obtain ⟨SA, hSAcard, rfl⟩ := (mem_layerMaskFn_iff wA a g).mp hg
    constructor
    · have h := hblock false false SA SA0 ∅ ∅ (by simp [hSAcard, hSA0card]) rfl
      simpa [evalQ, sumG16Finset_empty, G16.zero_add, G16.add_zero, cA] using h
    · have hcompl : ∀ S : Finset (Fin kA),
          wG.add ((sumG16Finset (Finset.univ \ S) wA).add (sumG16Finset Finset.univ wB)) =
          (sumG16Finset S wA).neg := fun S => by
        apply G16.eq_neg_of_add_eq_zero
        calc (wG.add ((sumG16Finset (Finset.univ \ S) wA).add (sumG16Finset Finset.univ wB))).add (sumG16Finset S wA)
            = wG.add (((sumG16Finset S wA).add (sumG16Finset (Finset.univ \ S) wA)).add (sumG16Finset Finset.univ wB)) := by
              rw [G16.add_assoc, G16.add_assoc, G16.add_comm (sumG16Finset Finset.univ wB),
                  ← G16.add_assoc (sumG16Finset (Finset.univ \ S) wA), G16.add_comm (sumG16Finset (Finset.univ \ S) wA),
                  G16.add_assoc]
          _ = wG.add ((sumG16Finset Finset.univ wA).add (sumG16Finset Finset.univ wB)) := by
              rw [sumG16Finset_compl]
          _ = G16.zero := htot
      have hcard1 : (Finset.univ \ SA).card = kA - a := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hSAcard]
      have hcard0 : (Finset.univ \ SA0).card = kA - a := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hSA0card]
      have h := hblock true true (Finset.univ \ SA) (Finset.univ \ SA0) Finset.univ Finset.univ
        (by simp [hcard1, hcard0]) rfl
      simpa [evalQ, hcompl SA, hcompl SA0, cB] using h
  -- Every layer of `wB` is `C`-monochrome.
  have hmonoB : ∀ b : ℕ, b ≤ kB → isMono (layerMaskFn wB b) = true := by
    intro b hb
    obtain ⟨SB0, _, hSB0card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin kB))) (by simpa using hb)
    let cA := evalA (sumG16Finset SB0 wB)
    let cB := evalB (sumG16Finset SB0 wB).neg
    refine isMono_of_const cA cB (fun g hg => ?_)
    obtain ⟨SB, hSBcard, rfl⟩ := (mem_layerMaskFn_iff wB b g).mp hg
    constructor
    · have h := hblock false false ∅ ∅ SB SB0 rfl (by omega)
      simpa [evalQ, sumG16Finset_empty, G16.zero_add, cA] using h
    · have hcompl : ∀ S : Finset (Fin kB),
          wG.add ((sumG16Finset Finset.univ wA).add (sumG16Finset (Finset.univ \ S) wB)) =
          (sumG16Finset S wB).neg := fun S => by
        apply G16.eq_neg_of_add_eq_zero
        calc (wG.add ((sumG16Finset Finset.univ wA).add (sumG16Finset (Finset.univ \ S) wB))).add (sumG16Finset S wB)
            = wG.add ((sumG16Finset Finset.univ wA).add ((sumG16Finset S wB).add (sumG16Finset (Finset.univ \ S) wB))) := by
              rw [G16.add_assoc, G16.add_assoc, G16.add_comm (sumG16Finset (Finset.univ \ S) wB)]
          _ = wG.add ((sumG16Finset Finset.univ wA).add (sumG16Finset Finset.univ wB)) := by
              rw [sumG16Finset_compl]
          _ = G16.zero := htot
      have hcard1 : (Finset.univ \ SB).card = kB - b := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hSBcard]
      have hcard0 : (Finset.univ \ SB0).card = kB - b := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hSB0card]
      have h := hblock true true Finset.univ Finset.univ (Finset.univ \ SB) (Finset.univ \ SB0)
        rfl (by omega)
      simpa [evalQ, hcompl SB, hcompl SB0, cB] using h
  -- General gate-off vs gate-on agreement at any `(a, b)` with `1 ≤ a ≤ kA`, `b ≤ kB`.
  have hagree : ∀ (a b : ℕ), 1 ≤ a → a ≤ kA → b ≤ kB →
      pairAgree ((layerMaskFn wA a).conv (layerMaskFn wB b))
                (((layerMaskFn wA (a - 1)).conv (layerMaskFn wB b)).shift wG) = true := by
    intro a b ha1 ha hb
    obtain ⟨SA0, _, hSA0card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin kA))) (by simpa using ha)
    obtain ⟨SB0, _, hSB0card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin kB))) (by simpa using hb)
    let c := evalA ((sumG16Finset SA0 wA).add (sumG16Finset SB0 wB))
    refine pairAgree_of_const c ?_ ?_
    · intro g hg
      obtain ⟨g1, g2, hg1, hg2, rfl⟩ := (Mask16.mem_conv_iff _ _ g).mp hg
      obtain ⟨SA, hSAcard, rfl⟩ := (mem_layerMaskFn_iff wA a g1).mp hg1
      obtain ⟨SB, hSBcard, rfl⟩ := (mem_layerMaskFn_iff wB b g2).mp hg2
      have h := hblock false false SA SA0 SB SB0 (by simp [hSAcard, hSA0card]) (by omega)
      simpa [evalQ, G16.zero_add, c] using h
    · intro g hg
      obtain ⟨g', hg', rfl⟩ := (Mask16.mem_shift_iff _ wG g).mp hg
      obtain ⟨g1, g2, hg1, hg2, rfl⟩ := (Mask16.mem_conv_iff _ _ g').mp hg'
      obtain ⟨SA', hSA'card, rfl⟩ := (mem_layerMaskFn_iff wA (a - 1) g1).mp hg1
      obtain ⟨SB, hSBcard, rfl⟩ := (mem_layerMaskFn_iff wB b g2).mp hg2
      have h := hblock true false SA' SA0 SB SB0 (by simp [hSA'card, hSA0card]; omega) (by omega)
      rw [G16.add_comm _ wG]
      simpa [evalQ, G16.zero_add, c] using h
  -- Simplification lemmas for `conv _ (singleton v) = shift _ v`.
  have hconv_sing : ∀ (m : Mask16) (v : G16), m.conv (Mask16.singleton v) = m.shift v := by
    intro m v
    apply mask16_ext; intro g
    rw [Bool.eq_iff_iff, Mask16.mem_conv_iff, Mask16.mem_shift_iff]
    constructor
    · rintro ⟨g1, g2, h1, h2, rfl⟩
      rw [Mask16.mem_singleton, decide_eq_true_eq] at h2; subst h2; exact ⟨g1, h1, rfl⟩
    · rintro ⟨g1, h1, rfl⟩
      exact ⟨g1, v, h1, by rw [Mask16.mem_singleton, decide_eq_true_eq], rfl⟩
  have hshift_zero : ∀ m : Mask16, m.shift G16.zero = m := by
    intro m; apply mask16_ext; intro g
    have hz : G16.zero.neg = G16.zero := rfl
    rw [Mask16.mem_shift, hz, G16.add_zero]
  have hshift_shift : ∀ (m : Mask16) (u v : G16), (m.shift u).shift v = m.shift (v.add u) := by
    intro m u v; apply mask16_ext; intro g
    rw [Mask16.mem_shift, Mask16.mem_shift, Mask16.mem_shift, G16.neg_add, G16.add_assoc]
  -- Dispatch on `(3, 5)` vs `(4, 4)`.
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let sA : St3 := ⟨layerMaskFn wA 1, layerMaskFn wA 2, sumG16Finset Finset.univ wA⟩
    let sB : St5 := ⟨layerMaskFn wB 1, layerMaskFn wB 2, layerMaskFn wB 3, layerMaskFn wB 4, sumG16Finset Finset.univ wB⟩
    have hsA : sA ∈ S3All := layerMaskFn_mem_S3 wA (hmonoA 1 (by omega)) (hmonoA 2 (by omega))
    have hsB : sB ∈ S5All := layerMaskFn_mem_S5 wB (hmonoB 1 (by omega)) (hmonoB 2 (by omega))
      (hmonoB 3 (by omega)) (hmonoB 4 (by omega))
    have hfalse := noPair35_of_mem hsA hsB
    have htrue : pairOk35 sA sB = true := by
      unfold pairOk35
      have h0B : layerMaskFn wB 0 = Mask16.singleton G16.zero := rfl
      have h5B : layerMaskFn wB 5 = Mask16.singleton sB.tot := layerMaskFn_top wB
      have h0A : layerMaskFn wA 0 = Mask16.singleton G16.zero := rfl
      have h3A : layerMaskFn wA 3 = Mask16.singleton sA.tot := layerMaskFn_top wA
      have h10 := hagree 1 0 (by omega) (by omega) (by omega)
      have h20 := hagree 2 0 (by omega) (by omega) (by omega)
      have h30 := hagree 3 0 (by omega) (by omega) (by omega)
      have h15 := hagree 1 5 (by omega) (by omega) (by omega)
      have h25 := hagree 2 5 (by omega) (by omega) (by omega)
      have h35 := hagree 3 5 (by omega) (by omega) (by omega)
      have h12 := hagree 1 2 (by omega) (by omega) (by omega)
      have h22 := hagree 2 2 (by omega) (by omega) (by omega)
      have h32 := hagree 3 2 (by omega) (by omega) (by omega)
      have h13 := hagree 1 3 (by omega) (by omega) (by omega)
      have h23 := hagree 2 3 (by omega) (by omega) (by omega)
      have h33 := hagree 3 3 (by omega) (by omega) (by omega)
      rw [h0B, h0A, hconv_sing, hconv_sing, hshift_zero, hshift_zero] at h10
      rw [h0B, hconv_sing, hconv_sing, hshift_zero, hshift_zero] at h20
      rw [h0B, h3A, hconv_sing, hconv_sing, hshift_zero, hshift_zero] at h30
      rw [h5B, h0A, hconv_sing, hconv_sing, hshift_shift] at h15
      rw [h5B, hconv_sing, hconv_sing, hshift_shift] at h25
      rw [h5B, h3A, hconv_sing, hconv_sing, hshift_shift] at h35
      rw [h0A] at h12 h13
      rw [h3A] at h32 h33
      simp only [sA, sB] at hwg_eq h10 h20 h30 h15 h25 h35 h12 h22 h32 h13 h23 h33 ⊢
      rw [← hwg_eq]
      simp [h10, h20, h30, h15, h25, h35, h12, h22, h32, h13, h23, h33]
    rw [htrue] at hfalse; cases hfalse
  · let sA : St4 := ⟨layerMaskFn wA 1, layerMaskFn wA 2, layerMaskFn wA 3, sumG16Finset Finset.univ wA⟩
    let sB : St4 := ⟨layerMaskFn wB 1, layerMaskFn wB 2, layerMaskFn wB 3, sumG16Finset Finset.univ wB⟩
    have hsA : sA ∈ S4All := layerMaskFn_mem_S4 wA (hmonoA 1 (by omega)) (hmonoA 2 (by omega)) (hmonoA 3 (by omega))
    have hsB : sB ∈ S4All := layerMaskFn_mem_S4 wB (hmonoB 1 (by omega)) (hmonoB 2 (by omega)) (hmonoB 3 (by omega))
    have hfalse := noPair44_of_mem hsA hsB
    have htrue : pairOk44 sA sB = true := by
      unfold pairOk44
      have h0B : layerMaskFn wB 0 = Mask16.singleton G16.zero := rfl
      have h4B : layerMaskFn wB 4 = Mask16.singleton sB.tot := layerMaskFn_top wB
      have h0A : layerMaskFn wA 0 = Mask16.singleton G16.zero := rfl
      have h4A : layerMaskFn wA 4 = Mask16.singleton sA.tot := layerMaskFn_top wA
      have h10 := hagree 1 0 (by omega) (by omega) (by omega)
      have h20 := hagree 2 0 (by omega) (by omega) (by omega)
      have h30 := hagree 3 0 (by omega) (by omega) (by omega)
      have h40 := hagree 4 0 (by omega) (by omega) (by omega)
      have h14 := hagree 1 4 (by omega) (by omega) (by omega)
      have h24 := hagree 2 4 (by omega) (by omega) (by omega)
      have h34 := hagree 3 4 (by omega) (by omega) (by omega)
      have h44 := hagree 4 4 (by omega) (by omega) (by omega)
      have h11 := hagree 1 1 (by omega) (by omega) (by omega)
      have h21 := hagree 2 1 (by omega) (by omega) (by omega)
      have h31 := hagree 3 1 (by omega) (by omega) (by omega)
      have h41 := hagree 4 1 (by omega) (by omega) (by omega)
      rw [h0B, h0A, hconv_sing, hconv_sing, hshift_zero, hshift_zero] at h10
      rw [h0B, hconv_sing, hconv_sing, hshift_zero, hshift_zero] at h20
      rw [h0B, hconv_sing, hconv_sing, hshift_zero, hshift_zero] at h30
      rw [h0B, h4A, hconv_sing, hconv_sing, hshift_zero, hshift_zero] at h40
      rw [h4B, h0A, hconv_sing, hconv_sing, hshift_shift] at h14
      rw [h4B, hconv_sing, hconv_sing, hshift_shift] at h24
      rw [h4B, hconv_sing, hconv_sing, hshift_shift] at h34
      rw [h4B, h4A, hconv_sing, hconv_sing, hshift_shift] at h44
      rw [h0A] at h11
      rw [h4A] at h41
      simp only [sA, sB] at hwg_eq h10 h20 h30 h40 h14 h24 h34 h44 h11 h21 h31 h41 ⊢
      rw [← hwg_eq]
      simp [h10, h20, h30, h40, h14, h24, h34, h44, h11, h21, h31, h41]
    rw [htrue] at hfalse; cases hfalse

/-- Build a `Fin 9` partition `(g, embA, embB)` depending on whether `g.val < 4` or `4 ≤ g.val`. -/
theorem quarticPN_noWidth4 {N : ℕ} (hN : 8 ∣ N) (π : Fin (2 * N + 1) → Fin 9) :
    ¬ IsBlockSym 4 (minor (quarticPN N) π) := by
  intro hsym
  let g : Fin 9 := π ⟨0, by omega⟩
  have hsumAll : sumG16 (List.finRange 9) (bucketG16 π) = G16.zero := sum_bucketG16_zero hN π
  by_cases hg : g.val < 4
  · -- Case A: gate `g` lies in block 0 (`{0, 1, 2, 3}`). `kA = 3`, `kB = 5`.
    let g4 : Fin 4 := ⟨g.val, hg⟩
    let embA : Fin 3 → Fin 9 := fun i => ⟨(g4.succAbove i).val, by have := (g4.succAbove i).isLt; omega⟩
    let embB : Fin 5 → Fin 9 := fun j => ⟨4 + j.val, by have := j.isLt; omega⟩
    let wG := bucketG16 π g
    let wA : Fin 3 → G16 := fun i => bucketG16 π (embA i)
    let wB : Fin 5 → G16 := fun j => bucketG16 π (embB j)
    have hperm : (List.finRange 9).Perm (g :: ((List.finRange 3).map embA ++ (List.finRange 5).map embB)) := by
      have hnd1 : (List.finRange 9).Nodup := List.nodup_finRange 9
      have hndA : ((List.finRange 3).map embA).Nodup := (List.nodup_finRange 3).map (fun a b h => by
        have hv := congrArg Fin.val h; dsimp [embA] at hv
        exact Fin.succAbove_right_injective (Fin.ext hv))
      have hndB : ((List.finRange 5).map embB).Nodup := (List.nodup_finRange 5).map (fun a b h => by
        have hv := congrArg Fin.val h; dsimp [embB] at hv; exact Fin.ext (by omega))
      have hnd2 : (g :: ((List.finRange 3).map embA ++ (List.finRange 5).map embB)).Nodup := by
        rw [List.nodup_cons, List.nodup_append]
        refine ⟨?_, hndA, hndB, ?_⟩
        · simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and, not_or, not_exists]
          refine ⟨fun i hi => ?_, fun j hj => ?_⟩
          · have hv := congrArg Fin.val hi; dsimp [embA] at hv
            exact Fin.succAbove_ne g4 i (Fin.ext (by dsimp [g4]; exact hv))
          · have hv := congrArg Fin.val hj; dsimp [embB] at hv; omega
        · intro x hx y hy hxy; subst hxy
          rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
          rcases List.mem_map.mp hy with ⟨j, _, hEq⟩
          have hv := congrArg Fin.val hEq; dsimp [embA, embB] at hv
          have := (g4.succAbove i).isLt; omega
      rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
      intro x; simp only [List.mem_finRange, List.mem_cons, List.mem_append, List.mem_map, true_and, true_iff]
      by_cases hxg : x = g
      · exact Or.inl hxg
      · right
        by_cases hx4 : x.val < 4
        · left
          have hne : (⟨x.val, hx4⟩ : Fin 4) ≠ g4 := fun h => by
            have hv := congrArg Fin.val h; dsimp [g4] at hv; exact hxg (Fin.ext hv)
          obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hne
          exact ⟨i, Fin.ext (by have hv := congrArg Fin.val hi; dsimp [embA] at hv ⊢; exact hv)⟩
        · right
          exact ⟨⟨x.val - 4, by have := x.isLt; omega⟩, Fin.ext (by dsimp [embB]; omega)⟩
    have hsplit_sum : ∀ f : Fin 9 → G16,
        sumG16 (List.finRange 9) f =
          (f g).add ((sumG16 (List.finRange 3) (fun i => f (embA i))).add
                     (sumG16 (List.finRange 5) (fun j => f (embB j)))) := by
      intro f
      rw [sumG16_perm hperm f, sumG16_cons]
      congr 1
      have happ : ∀ (l1 l2 : List (Fin 9)), sumG16 (l1 ++ l2) f = (sumG16 l1 f).add (sumG16 l2 f) := by
        intro l1 l2
        induction l1 with
        | nil => simp [sumG16, G16.zero_add]
        | cons a l1 ih => rw [List.cons_append, sumG16_cons, sumG16_cons, ih, G16.add_assoc]
      rw [happ, sumG16_map, sumG16_map]
    have htot : wG.add ((sumG16Finset Finset.univ wA).add (sumG16Finset Finset.univ wB)) = G16.zero := by
      have h := hsplit_sum (bucketG16 π)
      rw [hsumAll] at h
      simpa [wG, wA, wB, sumG16Finset] using h.symm
    refine quarticPN_noWidth4_aux wG wA wB htot (fun z1 z2 SA1 SA2 SB1 SB2 hL hR => ?_) (Or.inl ⟨rfl, rfl⟩)
    let mkY (z : Bool) (SA : Finset (Fin 3)) (SB : Finset (Fin 5)) : Cube 9 := fun x =>
      if x = g then z
      else if hx : x.val < 4 then
        decide (∃ i ∈ SA, embA i = x)
      else
        decide (∃ j ∈ SB, embB j = x)
    have heval_mkY : ∀ (z : Bool) (SA : Finset (Fin 3)) (SB : Finset (Fin 5)),
        minor (quarticPN N) π (mkY z SA SB) =
          evalQ ((if z then wG else G16.zero).add ((sumG16Finset SA wA).add (sumG16Finset SB wB))) z := by
      intro z SA SB
      rw [minor_quarticPN_eval, hsplit_sum]
      have hgz : mkY z SA SB g = z := by simp [mkY]
      have hA : ∀ i : Fin 3, mkY z SA SB (embA i) = decide (i ∈ SA) := fun i => by
        have hne : embA i ≠ g := fun h => by
          have hv := congrArg Fin.val h; dsimp [embA] at hv
          exact Fin.succAbove_ne g4 i (Fin.ext (by dsimp [g4]; exact hv))
        have hlt : (embA i).val < 4 := (g4.succAbove i).isLt
        simp only [mkY, ite_eq_right hne, dite_eq_left hlt, decide_eq_decide]
        constructor
        · rintro ⟨i', hi', hEq⟩
          have hv := congrArg Fin.val hEq; dsimp [embA] at hv
          have : i' = i := Fin.succAbove_right_injective (Fin.ext hv)
          rwa [← this]
        · intro hi; exact ⟨i, hi, rfl⟩
      have hB : ∀ j : Fin 5, mkY z SA SB (embB j) = decide (j ∈ SB) := fun j => by
        have hne : embB j ≠ g := fun h => by have hv := congrArg Fin.val h; dsimp [embB] at hv; omega
        have hnot : ¬ (embB j).val < 4 := by dsimp [embB]; omega
        simp only [mkY, ite_eq_right hne, dite_eq_right hnot, decide_eq_decide]
        constructor
        · rintro ⟨j', hj', hEq⟩
          have hv := congrArg Fin.val hEq; dsimp [embB] at hv
          have : j' = j := Fin.ext (by omega)
          rwa [← this]
        · intro hj; exact ⟨j, hj, rfl⟩
      have hsumA : sumG16 (List.finRange 3) (fun i => if mkY z SA SB (embA i) then bucketG16 π (embA i) else G16.zero) =
          sumG16Finset SA wA :=
        sumG16_congr (fun i _ => by rw [hA i]; simp [wA])
      have hsumB : sumG16 (List.finRange 5) (fun j => if mkY z SA SB (embB j) then bucketG16 π (embB j) else G16.zero) =
          sumG16Finset SB wB :=
        sumG16_congr (fun j _ => by rw [hB j]; simp [wB])
      change evalQ ((if mkY z SA SB g = true then wG else G16.zero).add _) (mkY z SA SB g) = _
      rw [hgz, hsumA, hsumB]
    have hwtL : ∀ (z : Bool) (SA : Finset (Fin 3)) (SB : Finset (Fin 5)),
        widthLeftWt 4 (mkY z SA SB) = z.toNat + SA.card := by
      intro z SA SB
      unfold widthLeftWt
      let S1 : Finset (Fin 9) := if z then {g} else ∅
      let S2 : Finset (Fin 9) := SA.image embA
      have hEq : Finset.univ.filter (fun x : Fin 9 => x.val < 4 ∧ mkY z SA SB x = true) = S1 ∪ S2 := by
        ext x
        simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
        by_cases hxg : x = g
        · subst hxg
          cases z
          · simp [mkY]
            intro i _ h
            have hv := congrArg Fin.val h; dsimp [embA] at hv
            exact Fin.succAbove_ne g4 i (Fin.ext (by dsimp [g4]; exact hv))
          · simp [mkY, hg]
        · by_cases hx4 : x.val < 4
          · cases z <;> simp [mkY, hxg, hx4]
          · cases z <;> simp [mkY, hxg, hx4]
            · intro i _ h; have := (g4.succAbove i).isLt; have hv := congrArg Fin.val h; dsimp [embA] at hv; omega
            · intro i _ h; have := (g4.succAbove i).isLt; have hv := congrArg Fin.val h; dsimp [embA] at hv; omega
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rcases Finset.mem_image.mp hx2 with ⟨i, _, rfl⟩
        cases z
        · simp [S1] at hx1
        · simp only [S1, ite_true, Finset.mem_singleton] at hx1
          have hv := congrArg Fin.val hx1; dsimp [embA] at hv
          exact Fin.succAbove_ne g4 i (Fin.ext (by dsimp [g4]; exact hv))
      have hinj : Set.InjOn embA (SA : Set (Fin 3)) := fun a _ b _ h => by
        have hv := congrArg Fin.val h; dsimp [embA] at hv
        exact Fin.succAbove_right_injective (Fin.ext hv)
      rw [hEq, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj]
      cases z <;> simp [S1]
    have hwtR : ∀ (z : Bool) (SA : Finset (Fin 3)) (SB : Finset (Fin 5)),
        widthRightWt 4 (mkY z SA SB) = SB.card := by
      intro z SA SB
      unfold widthRightWt
      have hEq : Finset.univ.filter (fun x : Fin 9 => 4 ≤ x.val ∧ mkY z SA SB x = true) = SB.image embB := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        by_cases hx4 : 4 ≤ x.val
        · have hne : x ≠ g := fun h => by subst h; omega
          have hnot : ¬ x.val < 4 := by omega
          simp [mkY, hne, hnot, hx4]
        · simp only [hx4, false_and, false_iff, not_exists, not_and]
          intro j _ h; have hv := congrArg Fin.val h; dsimp [embB] at hv; omega
      have hinj : Set.InjOn embB (SB : Set (Fin 5)) := fun a _ b _ h => by
        have hv := congrArg Fin.val h; dsimp [embB] at hv; exact Fin.ext (by omega)
      rw [hEq, Finset.card_image_of_injOn hinj]
    rw [← heval_mkY z1 SA1 SB1, ← heval_mkY z2 SA2 SB2]
    exact hsym (mkY z1 SA1 SB1) (mkY z2 SA2 SB2)
      (by rw [hwtL, hwtL, hL]) (by rw [hwtR, hwtR, hR])
  · -- Case B: gate `g` lies in block 1 (`{4, 5, 6, 7, 8}`). `kA = 4`, `kB = 4`.
    let g5 : Fin 5 := ⟨g.val - 4, by have := g.isLt; omega⟩
    let embA : Fin 4 → Fin 9 := fun i => ⟨4 + (g5.succAbove i).val, by have := (g5.succAbove i).isLt; omega⟩
    let embB : Fin 4 → Fin 9 := fun j => ⟨j.val, by have := j.isLt; omega⟩
    let wG := bucketG16 π g
    let wA : Fin 4 → G16 := fun i => bucketG16 π (embA i)
    let wB : Fin 4 → G16 := fun j => bucketG16 π (embB j)
    have hperm : (List.finRange 9).Perm (g :: ((List.finRange 4).map embA ++ (List.finRange 4).map embB)) := by
      have hnd1 : (List.finRange 9).Nodup := List.nodup_finRange 9
      have hndA : ((List.finRange 4).map embA).Nodup := (List.nodup_finRange 4).map (fun a b h => by
        have hv := congrArg Fin.val h; dsimp [embA] at hv
        have heq : g5.succAbove a = g5.succAbove b := Fin.ext (by omega)
        exact Fin.succAbove_right_injective heq)
      have hndB : ((List.finRange 4).map embB).Nodup := (List.nodup_finRange 4).map (fun a b h => by
        have hv := congrArg Fin.val h; dsimp [embB] at hv; exact Fin.ext hv)
      have hnd2 : (g :: ((List.finRange 4).map embA ++ (List.finRange 4).map embB)).Nodup := by
        rw [List.nodup_cons, List.nodup_append]
        refine ⟨?_, hndA, hndB, ?_⟩
        · simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and, not_or, not_exists]
          refine ⟨fun i hi => ?_, fun j hj => ?_⟩
          · have hv := congrArg Fin.val hi; dsimp [embA] at hv
            have hgv : g5.val = g.val - 4 := rfl
            have heq : g5.succAbove i = g5 := Fin.ext (by omega)
            exact Fin.succAbove_ne g5 i heq
          · have hv := congrArg Fin.val hj; dsimp [embB] at hv; have := j.isLt; omega
        · intro x hx y hy hxy; subst hxy
          rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
          rcases List.mem_map.mp hy with ⟨j, _, hEq⟩
          have hv := congrArg Fin.val hEq; dsimp [embA, embB] at hv
          have := j.isLt; omega
      rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
      intro x; simp only [List.mem_finRange, List.mem_cons, List.mem_append, List.mem_map, true_and, true_iff]
      by_cases hxg : x = g
      · exact Or.inl hxg
      · right
        by_cases hx4 : x.val < 4
        · right; exact ⟨⟨x.val, hx4⟩, Fin.ext rfl⟩
        · left
          have hne : (⟨x.val - 4, by have := x.isLt; omega⟩ : Fin 5) ≠ g5 := fun h =>
            hxg (Fin.ext (by have hv := congrArg Fin.val h; dsimp [g5] at hv; omega))
          obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hne
          exact ⟨i, Fin.ext (by have hv := congrArg Fin.val hi; dsimp [embA] at hv ⊢; omega)⟩
    have hsplit_sum : ∀ f : Fin 9 → G16,
        sumG16 (List.finRange 9) f =
          (f g).add ((sumG16 (List.finRange 4) (fun i => f (embA i))).add
                     (sumG16 (List.finRange 4) (fun j => f (embB j)))) := by
      intro f
      rw [sumG16_perm hperm f, sumG16_cons]
      congr 1
      have happ : ∀ (l1 l2 : List (Fin 9)), sumG16 (l1 ++ l2) f = (sumG16 l1 f).add (sumG16 l2 f) := by
        intro l1 l2
        induction l1 with
        | nil => simp [sumG16, G16.zero_add]
        | cons a l1 ih => rw [List.cons_append, sumG16_cons, sumG16_cons, ih, G16.add_assoc]
      rw [happ, sumG16_map, sumG16_map]
    have htot : wG.add ((sumG16Finset Finset.univ wA).add (sumG16Finset Finset.univ wB)) = G16.zero := by
      have h := hsplit_sum (bucketG16 π)
      rw [hsumAll] at h
      simpa [wG, wA, wB, sumG16Finset] using h.symm
    refine quarticPN_noWidth4_aux wG wA wB htot (fun z1 z2 SA1 SA2 SB1 SB2 hR hL => ?_) (Or.inr ⟨rfl, rfl⟩)
    let mkY (z : Bool) (SA : Finset (Fin 4)) (SB : Finset (Fin 4)) : Cube 9 := fun x =>
      if x = g then z
      else if hx : x.val < 4 then
        decide (∃ j ∈ SB, embB j = x)
      else
        decide (∃ i ∈ SA, embA i = x)
    have heval_mkY : ∀ (z : Bool) (SA : Finset (Fin 4)) (SB : Finset (Fin 4)),
        minor (quarticPN N) π (mkY z SA SB) =
          evalQ ((if z then wG else G16.zero).add ((sumG16Finset SA wA).add (sumG16Finset SB wB))) z := by
      intro z SA SB
      rw [minor_quarticPN_eval, hsplit_sum]
      have hgz : mkY z SA SB g = z := by simp [mkY]
      have hA : ∀ i : Fin 4, mkY z SA SB (embA i) = decide (i ∈ SA) := fun i => by
        have hne : embA i ≠ g := fun h => by
          have hv := congrArg Fin.val h; dsimp [embA] at hv
          have hgv : g5.val = g.val - 4 := rfl
          have heq : g5.succAbove i = g5 := Fin.ext (by omega)
          exact Fin.succAbove_ne g5 i heq
        have hnot : ¬ (embA i).val < 4 := by dsimp [embA]; omega
        simp only [mkY, ite_eq_right hne, dite_eq_right hnot, decide_eq_decide]
        constructor
        · rintro ⟨i', hi', hEq⟩
          have hv := congrArg Fin.val hEq; dsimp [embA] at hv
          have heq : g5.succAbove i' = g5.succAbove i := Fin.ext (by omega)
          have : i' = i := Fin.succAbove_right_injective heq
          rwa [← this]
        · intro hi; exact ⟨i, hi, rfl⟩
      have hB : ∀ j : Fin 4, mkY z SA SB (embB j) = decide (j ∈ SB) := fun j => by
        have hne : embB j ≠ g := fun h => by have hv := congrArg Fin.val h; dsimp [embB] at hv; have := j.isLt; omega
        have hlt : (embB j).val < 4 := j.isLt
        simp only [mkY, ite_eq_right hne, dite_eq_left hlt, decide_eq_decide]
        constructor
        · rintro ⟨j', hj', hEq⟩
          have hv := congrArg Fin.val hEq; dsimp [embB] at hv
          have : j' = j := Fin.ext hv
          rwa [← this]
        · intro hj; exact ⟨j, hj, rfl⟩
      have hsumA : sumG16 (List.finRange 4) (fun i => if mkY z SA SB (embA i) then bucketG16 π (embA i) else G16.zero) =
          sumG16Finset SA wA :=
        sumG16_congr (fun i _ => by rw [hA i]; simp [wA])
      have hsumB : sumG16 (List.finRange 4) (fun j => if mkY z SA SB (embB j) then bucketG16 π (embB j) else G16.zero) =
          sumG16Finset SB wB :=
        sumG16_congr (fun j _ => by rw [hB j]; simp [wB])
      change evalQ ((if mkY z SA SB g = true then wG else G16.zero).add _) (mkY z SA SB g) = _
      rw [hgz, hsumA, hsumB]
    have hwtL : ∀ (z : Bool) (SA : Finset (Fin 4)) (SB : Finset (Fin 4)),
        widthLeftWt 4 (mkY z SA SB) = SB.card := by
      intro z SA SB
      unfold widthLeftWt
      have hEq : Finset.univ.filter (fun x : Fin 9 => x.val < 4 ∧ mkY z SA SB x = true) = SB.image embB := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        by_cases hx4 : x.val < 4
        · have hne : x ≠ g := fun h => by subst h; omega
          simp [mkY, hne, hx4]
        · simp only [hx4, false_and, false_iff, not_exists, not_and]
          intro j _ h; have hv := congrArg Fin.val h; dsimp [embB] at hv; have := j.isLt; omega
      have hinj : Set.InjOn embB (SB : Set (Fin 4)) := fun a _ b _ h => by
        have hv := congrArg Fin.val h; dsimp [embB] at hv; exact Fin.ext hv
      rw [hEq, Finset.card_image_of_injOn hinj]
    have hwtR : ∀ (z : Bool) (SA : Finset (Fin 4)) (SB : Finset (Fin 4)),
        widthRightWt 4 (mkY z SA SB) = z.toNat + SA.card := by
      intro z SA SB
      unfold widthRightWt
      let S1 : Finset (Fin 9) := if z then {g} else ∅
      let S2 : Finset (Fin 9) := SA.image embA
      have hEq : Finset.univ.filter (fun x : Fin 9 => 4 ≤ x.val ∧ mkY z SA SB x = true) = S1 ∪ S2 := by
        ext x
        simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
        by_cases hxg : x = g
        · subst hxg
          cases z
          · simp [mkY]
            intro i _ h
            have hv := congrArg Fin.val h; dsimp [embA] at hv
            have hgv : g5.val = g.val - 4 := rfl
            have heq : g5.succAbove i = g5 := Fin.ext (by omega)
            exact Fin.succAbove_ne g5 i heq
          · simp only [mkY, ite_true, Finset.mem_singleton, true_or, iff_true, and_true]; omega
        · by_cases hx4 : 4 ≤ x.val
          · have hnot : ¬ x.val < 4 := by omega
            cases z <;> simp [mkY, hxg, hnot, hx4]
          · have hlt : x.val < 4 := by omega
            cases z <;> simp [mkY, hxg, hlt, hx4]
            · intro i _ h; have hv := congrArg Fin.val h; dsimp [embA] at hv; omega
            · intro i _ h; have hv := congrArg Fin.val h; dsimp [embA] at hv; omega
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rcases Finset.mem_image.mp hx2 with ⟨i, _, rfl⟩
        cases z
        · simp [S1] at hx1
        · simp only [S1, ite_true, Finset.mem_singleton] at hx1
          have hv := congrArg Fin.val hx1; dsimp [embA] at hv
          have hgv : g5.val = g.val - 4 := rfl
          have heq : g5.succAbove i = g5 := Fin.ext (by omega)
          exact Fin.succAbove_ne g5 i heq
      have hinj : Set.InjOn embA (SA : Set (Fin 4)) := fun a _ b _ h => by
        have hv := congrArg Fin.val h; dsimp [embA] at hv
        have heq : g5.succAbove a = g5.succAbove b := Fin.ext (by omega)
        exact Fin.succAbove_right_injective heq
      rw [hEq, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj]
      cases z <;> simp [S1]
    rw [← heval_mkY z1 SA1 SB1, ← heval_mkY z2 SA2 SB2]
    exact hsym (mkY z1 SA1 SB1) (mkY z2 SA2 SB2)
      (by rw [hwtL, hwtL, hL]) (by rw [hwtR, hwtR, hR])

/-! ## 5. Degree ≤ 4, Pins, and Singleton/Complement Evaluation of `quarticPN N` -/

private theorem z4_b0_fromNat (w : ℕ) : (Z4.fromNat w).b0 = decide (Nat.choose w 1 % 2 = 1) := by
  have hmod : Nat.choose w 1 % 2 = Nat.choose (w % 4) 1 % 2 := choose_mod2_mod_two_pow 2 1 w (by decide)
  rw [hmod]
  unfold Z4.fromNat
  have h4 : w % 4 = 0 ∨ w % 4 = 1 ∨ w % 4 = 2 ∨ w % 4 = 3 := by omega
  rcases h4 with h | h | h | h <;> rw [h] <;> decide

private theorem z4_b1_fromNat (w : ℕ) : (Z4.fromNat w).b1 = decide (Nat.choose w 2 % 2 = 1) := by
  have hmod : Nat.choose w 2 % 2 = Nat.choose (w % 4) 2 % 2 := choose_mod2_mod_two_pow 2 2 w (by decide)
  rw [hmod]
  unfold Z4.fromNat
  have h4 : w % 4 = 0 ∨ w % 4 = 1 ∨ w % 4 = 2 ∨ w % 4 = 3 := by omega
  rcases h4 with h | h | h | h <;> rw [h] <;> decide

theorem quarticPN_hasDegLe4 (N : ℕ) : HasDegLe 4 (quarticPN N) := by
  let popA : Fin N → Fin (2 * N + 1) := fun i => ⟨1 + i.val, by omega⟩
  let popB : Fin N → Fin (2 * N + 1) := fun i => ⟨1 + N + i.val, by omega⟩
  have hEq : quarticPN N = fun input : Cube (2 * N + 1) =>
      let z := input ⟨0, by omega⟩
      let x := minor (elemSym 1) popA input
      let q := minor (elemSym 2) popA input
      let y := minor (elemSym 1) popB input
      let h := minor (elemSym 2) popB input
      xor (xor (xor x (x && y)) (q && h)) (z && xor (xor true q) (x && q)) := by
    funext input
    unfold quarticPN evalQ evalB evalA minor elemSym wt
    have hvalA : (Z4.ofZMod4 ((Finset.univ.filter (fun i : Fin N => input (popA i) = true)).card : ℕ)) =
        Z4.fromNat (Finset.univ.filter (fun i : Fin N => input (popA i) = true)).card := by
      unfold Z4.ofZMod4 Z4.fromNat
      rw [ZMod.val_natCast 4, Nat.mod_mod]
    have hvalB : (Z4.ofZMod4 ((Finset.univ.filter (fun i : Fin N => input (popB i) = true)).card : ℕ)) =
        Z4.fromNat (Finset.univ.filter (fun i : Fin N => input (popB i) = true)).card := by
      unfold Z4.ofZMod4 Z4.fromNat
      rw [ZMod.val_natCast 4, Nat.mod_mod]
    dsimp only
    change (if input ⟨0, by omega⟩ = true then _ else _) = _
    rw [hvalA, hvalB, z4_b0_fromNat, z4_b1_fromNat, z4_b0_fromNat, z4_b1_fromNat]
    cases input ⟨0, by omega⟩ <;> simp
  rw [hEq]
  have hx : HasDegLe 1 (minor (elemSym 1) popA) := hasDegLe_minor (hasDegLe_elemSym 1) popA
  have hq : HasDegLe 2 (minor (elemSym 2) popA) := hasDegLe_minor (hasDegLe_elemSym 2) popA
  have hy : HasDegLe 1 (minor (elemSym 1) popB) := hasDegLe_minor (hasDegLe_elemSym 1) popB
  have hh : HasDegLe 2 (minor (elemSym 2) popB) := hasDegLe_minor (hasDegLe_elemSym 2) popB
  have hz : HasDegLe 1 (fun input : Cube (2 * N + 1) => input ⟨0, by omega⟩) := hasDegLe_coord ⟨0, by omega⟩
  have h1 : HasDegLe 4 (fun input => minor (elemSym 1) popA input) := hasDegLe_mono hx (by omega)
  have h2 : HasDegLe 4 (fun input => minor (elemSym 1) popA input && minor (elemSym 1) popB input) :=
    hasDegLe_mono (hasDegLe_mul hx hy) (by omega)
  have h3 : HasDegLe 4 (fun input => minor (elemSym 2) popA input && minor (elemSym 2) popB input) :=
    hasDegLe_mul hq hh
  have hxq : HasDegLe 3 (fun input => minor (elemSym 1) popA input && minor (elemSym 2) popA input) :=
    hasDegLe_mul hx hq
  have h4 : HasDegLe 4 (fun input => input ⟨0, by omega⟩ &&
      xor (xor true (minor (elemSym 2) popA input))
          (minor (elemSym 1) popA input && minor (elemSym 2) popA input)) :=
    hasDegLe_mul hz (hasDegLe_xor (hasDegLe_xor (hasDegLe_const true) (hasDegLe_mono hq (by omega))) hxq)
  exact hasDegLe_xor (hasDegLe_xor (hasDegLe_xor h1 h2) h3) h4

theorem quarticPN_vZero (N : ℕ) : quarticPN N vZero = false := by
  unfold quarticPN vZero
  have hemp : (Finset.univ.filter (fun _ : Fin N => false = true)).card = 0 := by simp
  simp only [hemp, Nat.cast_zero, Z4.ofZMod4_zero]
  decide

theorem quarticPN_vOne {N : ℕ} (hN : 8 ∣ N) : quarticPN N vOne = true := by
  unfold quarticPN vOne
  have hN4 : (N : ZMod 4) = 0 := by
    rw [← ZMod.natCast_mod]
    obtain ⟨k, rfl⟩ := hN
    have : (8 * k) % 4 = 0 := by omega
    rw [this]; rfl
  simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin, hN4, Z4.ofZMod4_zero]
  decide

theorem quarticPN_stdBasis_popA {N : ℕ} (i : Fin N) :
    quarticPN N (stdBasis ⟨1 + i.val, by omega⟩) = true := by
  unfold quarticPN stdBasis
  have h0 : decide ((⟨0, by omega⟩ : Fin (2 * N + 1)) = ⟨1 + i.val, by omega⟩) = false := by
    rw [decide_eq_false_iff_not]; intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
  have hA : (Finset.univ.filter (fun j : Fin N =>
      decide ((⟨1 + j.val, by omega⟩ : Fin (2 * N + 1)) = ⟨1 + i.val, by omega⟩) = true)).card = 1 := by
    have hEq : Finset.univ.filter (fun j : Fin N =>
        decide ((⟨1 + j.val, by omega⟩ : Fin (2 * N + 1)) = ⟨1 + i.val, by omega⟩) = true) = {i} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
        Finset.mem_singleton, Fin.ext_iff]; omega
    rw [hEq, Finset.card_singleton]
  have hB : (Finset.univ.filter (fun j : Fin N =>
      decide ((⟨1 + N + j.val, by omega⟩ : Fin (2 * N + 1)) = ⟨1 + i.val, by omega⟩) = true)).card = 0 := by
    have hEq : Finset.univ.filter (fun j : Fin N =>
        decide ((⟨1 + N + j.val, by omega⟩ : Fin (2 * N + 1)) = ⟨1 + i.val, by omega⟩) = true) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
        Finset.notMem_empty, iff_false, Fin.ext_iff]; have := i.isLt; omega
    rw [hEq, Finset.card_empty]
  dsimp only
  rw [h0, hA, hB]
  decide

theorem quarticPN_comp_stdBasis_popA {N : ℕ} (hN : 8 ∣ N) (i : Fin N) :
    quarticPN N (vAdd vOne (stdBasis ⟨1 + i.val, by omega⟩)) = false := by
  unfold quarticPN vAdd vOne stdBasis
  have h0 : xor true (decide ((⟨0, by omega⟩ : Fin (2 * N + 1)) = ⟨1 + i.val, by omega⟩)) = true := by
    simp
  have hA : (Finset.univ.filter (fun j : Fin N =>
      xor true (decide ((⟨1 + j.val, by omega⟩ : Fin (2 * N + 1)) = ⟨1 + i.val, by omega⟩)) = true)).card = N - 1 := by
    have hEq : Finset.univ.filter (fun j : Fin N =>
        xor true (decide ((⟨1 + j.val, by omega⟩ : Fin (2 * N + 1)) = ⟨1 + i.val, by omega⟩)) = true) =
        Finset.univ.erase i := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
        Bool.true_xor, Bool.not_eq_true', decide_eq_false_iff_not, ne_eq, Fin.ext_iff]; omega
    rw [hEq, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hB : (Finset.univ.filter (fun j : Fin N =>
      xor true (decide ((⟨1 + N + j.val, by omega⟩ : Fin (2 * N + 1)) = ⟨1 + i.val, by omega⟩)) = true)).card = N := by
    have hEq : Finset.univ.filter (fun j : Fin N =>
        xor true (decide ((⟨1 + N + j.val, by omega⟩ : Fin (2 * N + 1)) = ⟨1 + i.val, by omega⟩)) = true) =
        Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        Bool.true_xor, Bool.not_eq_true', decide_eq_false_iff_not, Fin.ext_iff]; have := i.isLt; omega
    rw [hEq, Finset.card_univ, Fintype.card_fin]
  have hN4 : (N : ZMod 4) = 0 := by
    rw [← ZMod.natCast_mod]
    obtain ⟨k, rfl⟩ := hN
    have : (8 * k) % 4 = 0 := by omega
    rw [this]; rfl
  have hNm1 : ((N - 1 : ℕ) : ZMod 4) = 3 := by
    rw [← ZMod.natCast_mod]
    obtain ⟨k, rfl⟩ := hN
    have hpos : 0 < 8 * k := by have := i.isLt; omega
    have : (8 * k - 1) % 4 = 3 := by omega
    rw [this]; rfl
  dsimp only
  rw [h0, hA, hB, hNm1, hN4]
  decide

/-! ## 6. The Finite 4-Relation Promise Template `quarticTemplate` -/

def quarticArity : Fin 4 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2 ^ 9
  | ⟨3, _⟩ => 2 ^ 5

/-- Explicit finite Boolean promise template encoding pins, width-4 exclusion, and degree `≤ 4`. -/
def quarticTemplate : BoolTemplate where
  numRels := 4
  arity := quarticArity
  strong
    | ⟨0, _⟩ => {t | t = fun _ => false}
    | ⟨1, _⟩ => {t | t = fun _ => true}
    | ⟨2, _⟩ => {t | ∃ i : Fin 9, ∀ y : Cube 9, t (encodeCube y) = y i}
    | ⟨3, _⟩ => {t | HasDegLe 1 (fun y : Cube 5 => t (encodeCube y))}
  weak
    | ⟨0, _⟩ => {t | t = fun _ => false}
    | ⟨1, _⟩ => {t | t = fun _ => true}
    | ⟨2, _⟩ => {t | ¬ IsBlockSym 4 (fun y : Cube 9 => t (encodeCube y))}
    | ⟨3, _⟩ => {t | finsetXor Finset.univ (fun y : Cube 5 => t (encodeCube y)) = false}
  hom := by
    refine ⟨id, fun r x hx => ?_⟩
    fin_cases r
    · exact hx
    · exact hx
    · rcases hx with ⟨i, hi⟩
      change ¬ IsBlockSym 4 (fun y : Cube 9 => x (encodeCube y))
      intro hsym
      -- Pick another index `j ≠ i` in the same block of `Fin 9 = {0..3} ∪ {4..8}`.
      let j : Fin 9 :=
        if i.val < 4 then (if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩)
        else (if i.val = 4 then ⟨5, by omega⟩ else ⟨4, by omega⟩)
      have hne : j ≠ i := by
        dsimp [j]; split_ifs <;> intro h <;> (have hv := congrArg Fin.val h; dsimp at hv; omega)
      have hblk : (j.val < 4) ↔ (i.val < 4) := by
        dsimp [j]; split_ifs <;> simp_all
      have hL : widthLeftWt 4 (stdBasis i) = widthLeftWt 4 (stdBasis j) := by
        have hwt : ∀ a : Fin 9, widthLeftWt 4 (stdBasis a) = if a.val < 4 then 1 else 0 := fun a => by
          unfold widthLeftWt stdBasis
          by_cases ha : a.val < 4
          · have hEq : Finset.univ.filter (fun k : Fin 9 => k.val < 4 ∧ decide (k = a) = true) = {a} := by
              ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, Finset.mem_singleton]
              exact ⟨fun h => h.2, fun h => ⟨h ▸ ha, h⟩⟩
            rw [hEq, ite_eq_left ha, Finset.card_singleton]
          · have hEq : Finset.univ.filter (fun k : Fin 9 => k.val < 4 ∧ decide (k = a) = true) = ∅ := by
              ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
                Finset.notMem_empty, iff_false]; rintro ⟨hk, rfl⟩; exact ha hk
            rw [hEq, ite_eq_right ha, Finset.card_empty]
        rw [hwt i, hwt j]; by_cases ha : i.val < 4 <;> simp [ha, hblk]
      have hR : widthRightWt 4 (stdBasis i) = widthRightWt 4 (stdBasis j) := by
        have hwt : ∀ a : Fin 9, widthRightWt 4 (stdBasis a) = if 4 ≤ a.val then 1 else 0 := fun a => by
          unfold widthRightWt stdBasis
          by_cases ha : 4 ≤ a.val
          · have hEq : Finset.univ.filter (fun k : Fin 9 => 4 ≤ k.val ∧ decide (k = a) = true) = {a} := by
              ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, Finset.mem_singleton]
              exact ⟨fun h => h.2, fun h => ⟨h ▸ ha, h⟩⟩
            rw [hEq, ite_eq_left ha, Finset.card_singleton]
          · have hEq : Finset.univ.filter (fun k : Fin 9 => 4 ≤ k.val ∧ decide (k = a) = true) = ∅ := by
              ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
                Finset.notMem_empty, iff_false]; rintro ⟨hk, rfl⟩; exact ha hk
            rw [hEq, ite_eq_right ha, Finset.card_empty]
        rw [hwt i, hwt j]
        by_cases ha : 4 ≤ i.val
        · have hj4 : 4 ≤ j.val := by have := hblk.not; omega
          simp [ha, hj4]
        · have hj4 : ¬ 4 ≤ j.val := by have := hblk.mpr (by omega); omega
          simp [ha, hj4]
      have heq := hsym (stdBasis i) (stdBasis j) hL hR
      dsimp only at heq
      rw [hi (stdBasis i), hi (stdBasis j)] at heq
      simp [stdBasis, Ne.symm hne] at heq
    · exact parity_sum_zero_of_deg_lt hx (by omega : 1 < 5)

theorem quarticTemplate_missesWidth4 : MissesWidth 4 (Pol quarticTemplate) := by
  rintro ⟨n, f, hf, π, hsym⟩
  let M : Fin n → Fin (2 ^ 9) → Bool := fun i j => decodeCube 9 j (π i)
  have hM : ∀ i : Fin n, M i ∈ quarticTemplate.strong ⟨2, by decide⟩ := fun i =>
    ⟨π i, fun y => by simp [M, decodeCube_encodeCube]⟩
  have hweak := hf.2 ⟨2, by decide⟩ M hM
  apply hweak
  have heq : (fun y : Cube 9 => f (fun i => M i (encodeCube y))) = minor f π := by
    funext y; simp [M, minor, decodeCube_encodeCube]
  rw [heq]; exact hsym

theorem quarticTemplate_hasDegLe4 : ∀ n f, Pol quarticTemplate n f → HasDegLe 4 f := by
  classical
  intro n f hf S hS
  by_contra hgt
  have h5 : 5 ≤ S.card := by omega
  obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq h5
  let eA : Fin 5 ≃ A := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hAcard])).symm
  let B : Finset (Fin n) := S \ A
  -- For each `V ⊆ B`, build a matrix `M_V` whose rows are projections/constants on `Cube 5`.
  have hslice_zero : ∀ V ∈ B.powerset,
      finsetXor Finset.univ (fun y : Cube 5 =>
        f (fun i => if hi : i ∈ A then y (eA.symm ⟨i, hi⟩) else decide (i ∈ V))) = false := by
    intro V _
    let M : Fin n → Fin (2 ^ 5) → Bool := fun i j =>
      if hi : i ∈ A then decodeCube 5 j (eA.symm ⟨i, hi⟩) else decide (i ∈ V)
    have hM : ∀ i : Fin n, M i ∈ quarticTemplate.strong ⟨3, by decide⟩ := fun i => by
      change HasDegLe 1 (fun y : Cube 5 => M i (encodeCube y))
      by_cases hi : i ∈ A
      · have hEq : (fun y : Cube 5 => M i (encodeCube y)) = fun y => y (eA.symm ⟨i, hi⟩) := by
          funext y; simp [M, hi, decodeCube_encodeCube]
        rw [hEq]; exact hasDegLe_coord _
      · have hEq : (fun y : Cube 5 => M i (encodeCube y)) = fun _ => decide (i ∈ V) := by
          funext y; simp [M, hi]
        rw [hEq]; exact hasDegLe_const _
    have hweak := hf.2 ⟨3, by decide⟩ M hM
    have hEq : (fun y : Cube 5 => f (fun i => M i (encodeCube y))) =
        (fun y : Cube 5 => f (fun i => if hi : i ∈ A then y (eA.symm ⟨i, hi⟩) else decide (i ∈ V))) := by
      funext y; congr 1; funext i; by_cases hi : i ∈ A <;> simp [M, hi, decodeCube_encodeCube]
    rw [← hEq]; exact hweak
  -- Biject `S.powerset` with `B.powerset ×ˢ (univ : Finset (Cube 5))`.
  have hzero : anfCoeff f S = false := by
    unfold anfCoeff
    have hbij : finsetXor S.powerset (fun T => f (indSet T)) =
        finsetXor (B.powerset ×ˢ (Finset.univ : Finset (Cube 5)))
          (fun p => f (fun i => if hi : i ∈ A then p.2 (eA.symm ⟨i, hi⟩) else decide (i ∈ p.1))) := by
      refine finsetXor_bij
        (fun T _ => (T \ A, fun k : Fin 5 => decide ((eA k).1 ∈ T)))
        ?_ ?_ ?_ ?_
      · intro T hT
        refine Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.mem_univ _⟩
        exact Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hT) (Finset.Subset.refl A)
      · intro T1 _ T2 _ hEq
        have h1 : T1 \ A = T2 \ A := congrArg Prod.fst hEq
        have h2 : (fun k : Fin 5 => decide ((eA k).1 ∈ T1)) =
            (fun k : Fin 5 => decide ((eA k).1 ∈ T2)) := congrArg Prod.snd hEq
        ext i
        by_cases hi : i ∈ A
        · have hk := congrFun h2 (eA.symm ⟨i, hi⟩)
          have heqA : (eA (eA.symm ⟨i, hi⟩)).1 = i := congrArg Subtype.val (eA.apply_symm_apply ⟨i, hi⟩)
          rw [heqA] at hk
          exact decide_eq_decide.mp hk
        · have : i ∈ T1 \ A ↔ i ∈ T2 \ A := by rw [h1]
          simpa [hi] using this
      · intro p hp
        have hVB : p.1 ⊆ B := Finset.mem_powerset.mp (Finset.mem_product.mp hp).1
        let TA : Finset (Fin n) := (Finset.univ.filter (fun k : Fin 5 => p.2 k = true)).image (fun k => (eA k).1)
        refine ⟨p.1 ∪ TA, Finset.mem_powerset.mpr ?_, ?_⟩
        · intro i hi
          rcases Finset.mem_union.mp hi with h1 | h2
          · exact (Finset.mem_sdiff.mp (hVB h1)).1
          · rcases Finset.mem_image.mp h2 with ⟨k, _, rfl⟩
            exact hAsub (eA k).2
        · refine Prod.ext ?_ ?_
          · ext i
            simp only [Finset.mem_sdiff, Finset.mem_union, TA, Finset.mem_image, Finset.mem_filter,
              Finset.mem_univ, true_and]
            constructor
            · rintro ⟨h1 | ⟨k, _, rfl⟩, hiA⟩
              · exact h1
              · exact absurd (eA k).2 hiA
            · intro h1
              exact ⟨Or.inl h1, (Finset.mem_sdiff.mp (hVB h1)).2⟩
          · funext k
            simp only [Finset.mem_union, TA, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            have hnot1 : (eA k).1 ∉ p.1 := fun h => (Finset.mem_sdiff.mp (hVB h)).2 (eA k).2
            by_cases hk : p.2 k = true
            · rw [hk, decide_eq_true_eq]; exact Or.inr ⟨k, hk, rfl⟩
            · have hkf : p.2 k = false := by cases h : p.2 k <;> simp_all
              rw [hkf, decide_eq_false_iff_not]
              rintro (h1 | ⟨k', hk', hEq⟩)
              · exact hnot1 h1
              · have : k' = k := eA.injective (Subtype.ext hEq)
                rw [this, hkf] at hk'; cases hk'
      · intro T _
        congr 1; funext i
        by_cases hi : i ∈ A
        · simp [indSet, hi]
        · simp [indSet, hi]
    rw [hbij]
    rw [finsetXor_prod B.powerset (Finset.univ : Finset (Cube 5))
      (fun V y => f (fun i => if hi : i ∈ A then y (eA.symm ⟨i, hi⟩) else decide (i ∈ V)))]
    rw [finsetXor_congr rfl (fun V hV => hslice_zero V hV)]
    exact finsetXor_const_false _
  rw [hzero] at hS; cases hS

theorem proj0_mem_pol {p : ℕ} (hp : 1 ≤ p) :
    Pol quarticTemplate p (fun y : Cube p => y ⟨0, hp⟩) := by
  obtain ⟨h, hh⟩ := quarticTemplate.hom
  refine ⟨hp, fun r M hM => ?_⟩
  -- Use `id` directly (the same homomorphism as in `quarticTemplate.hom`).
  fin_cases r
  · exact hM ⟨0, hp⟩
  · exact hM ⟨0, hp⟩
  · exact (quarticTemplate.hom.choose_spec ⟨2, by decide⟩ (M ⟨0, hp⟩) (hM ⟨0, hp⟩)) |> fun _ => by
      -- Since `quarticTemplate.hom` chose `id`, just prove directly that `strong 2 ⊆ weak 2`.
      rcases hM ⟨0, hp⟩ with ⟨i, hi⟩
      change ¬ IsBlockSym 4 (fun y : Cube 9 => M ⟨0, hp⟩ (encodeCube y))
      intro hsym
      let j : Fin 9 :=
        if i.val < 4 then (if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩)
        else (if i.val = 4 then ⟨5, by omega⟩ else ⟨4, by omega⟩)
      have hne : j ≠ i := by
        dsimp [j]; split_ifs <;> intro h' <;> (have hv := congrArg Fin.val h'; dsimp at hv; omega)
      have hblk : (j.val < 4) ↔ (i.val < 4) := by
        dsimp [j]; split_ifs <;> simp_all
      have hL : widthLeftWt 4 (stdBasis i) = widthLeftWt 4 (stdBasis j) := by
        have hwt : ∀ a : Fin 9, widthLeftWt 4 (stdBasis a) = if a.val < 4 then 1 else 0 := fun a => by
          unfold widthLeftWt stdBasis
          by_cases ha : a.val < 4
          · have hEq : Finset.univ.filter (fun k : Fin 9 => k.val < 4 ∧ decide (k = a) = true) = {a} := by
              ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, Finset.mem_singleton]
              exact ⟨fun h' => h'.2, fun h' => ⟨h' ▸ ha, h'⟩⟩
            rw [hEq, ite_eq_left ha, Finset.card_singleton]
          · have hEq : Finset.univ.filter (fun k : Fin 9 => k.val < 4 ∧ decide (k = a) = true) = ∅ := by
              ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
                Finset.notMem_empty, iff_false]; rintro ⟨hk, rfl⟩; exact ha hk
            rw [hEq, ite_eq_right ha, Finset.card_empty]
        rw [hwt i, hwt j]; by_cases ha : i.val < 4 <;> simp [ha, hblk]
      have hR : widthRightWt 4 (stdBasis i) = widthRightWt 4 (stdBasis j) := by
        have hwt : ∀ a : Fin 9, widthRightWt 4 (stdBasis a) = if 4 ≤ a.val then 1 else 0 := fun a => by
          unfold widthRightWt stdBasis
          by_cases ha : 4 ≤ a.val
          · have hEq : Finset.univ.filter (fun k : Fin 9 => 4 ≤ k.val ∧ decide (k = a) = true) = {a} := by
              ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, Finset.mem_singleton]
              exact ⟨fun h' => h'.2, fun h' => ⟨h' ▸ ha, h'⟩⟩
            rw [hEq, ite_eq_left ha, Finset.card_singleton]
          · have hEq : Finset.univ.filter (fun k : Fin 9 => 4 ≤ k.val ∧ decide (k = a) = true) = ∅ := by
              ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
                Finset.notMem_empty, iff_false]; rintro ⟨hk, rfl⟩; exact ha hk
            rw [hEq, ite_eq_right ha, Finset.card_empty]
        rw [hwt i, hwt j]
        by_cases ha : 4 ≤ i.val
        · have hj4 : 4 ≤ j.val := by have := hblk.not; omega
          simp [ha, hj4]
        · have hj4 : ¬ 4 ≤ j.val := by have := hblk.mpr (by omega); omega
          simp [ha, hj4]
      have heq := hsym (stdBasis i) (stdBasis j) hL hR
      dsimp only at heq
      rw [hi (stdBasis i), hi (stdBasis j)] at heq
      simp [stdBasis, Ne.symm hne] at heq
  · exact parity_sum_zero_of_deg_lt (hM ⟨0, hp⟩) (by omega : 1 < 5)

theorem quarticPN_mem_pol {N : ℕ} (hN : 8 ∣ N) :
    Pol quarticTemplate (2 * N + 1) (quarticPN N) := by
  refine ⟨by omega, fun r M hM => ?_⟩
  fin_cases r
  · change (fun j : Fin 1 => quarticPN N (fun i => M i j)) = fun _ => false
    funext j
    have hrow : (fun i : Fin (2 * N + 1) => M i j) = vZero := by
      funext i; exact congrFun (hM i) j
    rw [hrow]; exact quarticPN_vZero N
  · change (fun j : Fin 1 => quarticPN N (fun i => M i j)) = fun _ => true
    funext j
    have hrow : (fun i : Fin (2 * N + 1) => M i j) = vOne := by
      funext i; exact congrFun (hM i) j
    rw [hrow]; exact quarticPN_vOne hN
  · change ¬ IsBlockSym 4 (fun y : Cube 9 => quarticPN N (fun i => M i (encodeCube y)))
    choose π hπ using fun i => hM i
    have hEq : (fun y : Cube 9 => quarticPN N (fun i => M i (encodeCube y))) = minor (quarticPN N) π := by
      funext y; change quarticPN N (fun i => M i (encodeCube y)) = quarticPN N (fun i => y (π i))
      congr 1; funext i; exact hπ i y
    rw [hEq]
    exact quarticPN_noWidth4 hN π
  · change finsetXor Finset.univ (fun y : Cube 5 => quarticPN N (fun i => M i (encodeCube y))) = false
    have hdeg : HasDegLe 4 (fun y : Cube 5 => quarticPN N (fun i => M i (encodeCube y))) :=
      hasDegLe_affine_comp (quarticPN_hasDegLe4 N) (fun i y => M i (encodeCube y)) (fun i => hM i)
    exact parity_sum_zero_of_deg_lt hdeg (by omega : 4 < 5)

/-! ## 7. Failure of Ordinary One-Arrow Choice and Main Export -/

theorem quarticTemplate_no_ordinaryOneArrow (B : ℕ) :
    ¬ HasOrdinaryOneArrowChoice (Pol quarticTemplate) B := by
  classical
  rintro ⟨I, hcard, hov⟩
  let N := 8 * (B + 1)
  have hN : 8 ∣ N := ⟨B + 1, rfl⟩
  let p := B + 2
  let f : BoolOp (2 * N + 1) := quarticPN N
  let g : BoolOp p := fun y => y ⟨0, by omega⟩
  have hf : Pol quarticTemplate (2 * N + 1) f := quarticPN_mem_pol hN
  have hg : Pol quarticTemplate p g := proj0_mem_pol (by omega)
  let S := I (2 * N + 1) f
  let T := I p g
  have hScard : S.card ≤ B := hcard _ f hf
  have hTcard : T.card ≤ B := hcard _ g hg
  -- Pick `i : Fin N` in population A outside `S`.
  have hi_exists : ∃ i : Fin N, (⟨1 + i.val, by omega⟩ : Fin (2 * N + 1)) ∉ S := by
    by_contra hall
    push Not at hall
    have hle : N ≤ S.card := by
      calc N = (Finset.univ : Finset (Fin N)).card := by simp
        _ ≤ S.card := Finset.card_le_card_of_injOn
            (fun i : Fin N => (⟨1 + i.val, by omega⟩ : Fin (2 * N + 1)))
            (fun i _ => hall i)
            (fun a _ b _ h => Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
    omega
  obtain ⟨i, hiS⟩ := hi_exists
  -- Pick a dummy slot `u : Fin p` outside `T ∪ {0}`.
  let s0 : Fin p := ⟨0, by omega⟩
  have hu_exists : ∃ u : Fin p, u ∉ T ∧ u ≠ s0 := by
    let U : Finset (Fin p) := Finset.univ \ (T ∪ {s0})
    have hUpos : 0 < U.card := by
      have h1 : (T ∪ {s0}).card ≤ B + 1 := by
        calc (T ∪ {s0}).card ≤ T.card + ({s0} : Finset (Fin p)).card := Finset.card_union_le _ _
          _ ≤ B + 1 := by simp; omega
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hUpos
    have hnot := (Finset.mem_sdiff.mp hu).2
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hnot
    exact ⟨u, hnot.1, hnot.2⟩
  obtain ⟨u, huT, _⟩ := hu_exists
  let targetIdx : Fin (2 * N + 1) := ⟨1 + i.val, by omega⟩
  let π : Fin (2 * N + 1) → Fin p := fun k => if k = targetIdx then s0 else u
  have hminor : minor f π = g := by
    funext y
    change quarticPN N (fun k => y (π k)) = y s0
    cases h0 : y s0 <;> cases hu : y u
    · have harg : (fun k => y (π k)) = vZero := by
        funext k; dsimp [π]; split_ifs <;> simp [h0, hu, vZero]
      rw [harg]; exact quarticPN_vZero N
    · have harg : (fun k => y (π k)) = vAdd vOne (stdBasis targetIdx) := by
        funext k; dsimp [π, vAdd, vOne, stdBasis]
        by_cases hk : k = targetIdx
        · subst hk; simp [h0]
        · simp [hk, hu]
      rw [harg]; exact quarticPN_comp_stdBasis_popA hN i
    · have harg : (fun k => y (π k)) = stdBasis targetIdx := by
        funext k; dsimp [π, stdBasis]
        by_cases hk : k = targetIdx
        · subst hk; simp [h0]
        · simp [hk, hu]
      rw [harg]; exact quarticPN_stdBasis_popA i
    · have harg : (fun k => y (π k)) = vOne := by
        funext k; dsimp [π]; split_ifs <;> simp [h0, hu, vOne]
      rw [harg]; exact quarticPN_vOne hN
  obtain ⟨a, haS, hπaT⟩ := hov _ p f g π hf hg hminor
  have hne : a ≠ targetIdx := fun h => hiS (show targetIdx ∈ S from h ▸ haS)
  simp only [π, ite_eq_right hne] at hπaT
  exact huT hπaT

/-- **Proposition 2.1 (`prop:quartic-arrow`)**: Complete unconditional proof of `PropQuarticArrowStmt`. -/
theorem prop_quartic_arrow : PropQuarticArrowStmt :=
  ⟨quarticTemplate,
   quarticTemplate_missesWidth4,
   quarticTemplate_hasDegLe4,
   quarticTemplate_no_ordinaryOneArrow⟩

end PCSP45.Examples.QuarticArrow
