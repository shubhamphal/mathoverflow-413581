module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.RingQuot
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin

@[expose] public section

set_option maxSynthPendingDepth 3

namespace Mathoverflow413581

/-- Total `R`-linear lift from `RingQuot r` extending `f` when `f` respects `r` (`0` else). -/
noncomputable def liftLinear {R G B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (r : FreeAlgebra R G → FreeAlgebra R G → Prop) (f : FreeAlgebra R G →ₐ[R] B) :
    RingQuot r →ₗ[R] B :=
  @dite _ (∀ ⦃x y⦄, r x y → f x = f y) (Classical.propDecidable _)
    (fun h => (RingQuot.liftAlgHom R ⟨f, h⟩).toLinearMap) (fun _ => 0)
/-- Generators of the `n`-strand quartic braid-tangle algebra. -/
inductive TangleGen (n : ℕ) : Type
 | σ : Fin (n - 1) → TangleGen n
 | σInv : Fin (n - 1) → TangleGen n
 | τ : Fin (n - 1) → TangleGen n
/-- Two generator indices `i, j` are adjacent (`|i - j| = 1`). -/
def AdjIdx {n : ℕ} (i j : Fin (n - 1)) : Prop := j.1 = i.1 + 1 ∨ i.1 = j.1 + 1
/-- Two generator indices `i, j` are far apart (`|i - j| ≥ 2`). -/
def FarIdx {n : ℕ} (i j : Fin (n - 1)) : Prop := i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1
/-- Generating relation predicate for an `n`-strand quartic tangle presentation in `A`. -/
def IsQuarticTangleRelPair {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {n : ℕ}
    (a b c w : Rˣ) (mu delta : R) (s si t : Fin (n - 1) → A) (x y : A) : Prop :=
  let sc : R → A := algebraMap R A
  (∃ i, (x = s i * si i ∧ y = 1) ∨ (x = si i * s i ∧ y = 1) ∨
    (x = t i * t i ∧ y = sc delta * t i) ∨ (x = s i * t i ∧ y = sc (w : R) * t i) ∨
    (x = t i * s i ∧ y = sc (w : R) * t i) ∨
    (x = (s i - sc (a : R)) * (s i - sc (b : R)) * (s i - sc (c : R)) ∧ y = sc mu * t i)) ∨
  (∃ i j : Fin (n - 1),
    (i.1 + 2 ≤ j.1 ∧ ((x = s i * s j ∧ y = s j * s i) ∨ (x = t i * t j ∧ y = t j * t i))) ∨
    (j.1 = i.1 + 1 ∧ x = s i * s j * s i ∧ y = s j * s i * s j) ∨
    (FarIdx i j ∧ x = s i * t j ∧ y = t j * s i) ∨
    (AdjIdx i j ∧ ((x = t i * t j * t i ∧ y = t i) ∨
      (x = t i * s j * t i ∧ y = sc ((w⁻¹ : Rˣ) : R) * t i) ∨
      (x = t i * si j * t i ∧ y = sc (w : R) * t i) ∨
      (x = t i * t j * s i ∧ y = t i * si j) ∨ (x = t i * t j * si i ∧ y = t i * s j) ∨
      (x = s i * t j * t i ∧ y = si j * t i) ∨ (x = si i * t j * t i ∧ y = s j * t i) ∨
      (x = s i * s j * t i ∧ y = t j * s i * s j) ∨
      (x = si i * si j * t i ∧ y = t j * si i * si j))))
/-- Defining relations of the `n`-strand quartic braid-tangle algebra `T_n(R; a, b, c, w, μ, δ)`. -/
inductive QuarticTangleRel (R : Type*) [CommRing R] (n : ℕ) (a b c w : Rˣ) (mu delta : R)
    (x y : FreeAlgebra R (TangleGen n)) : Prop
 | mk : IsQuarticTangleRelPair a b c w mu delta (fun i => FreeAlgebra.ι R (.σ i))
      (fun i => FreeAlgebra.ι R (.σInv i)) (fun i => FreeAlgebra.ι R (.τ i)) x y →
      QuarticTangleRel R n a b c w mu delta x y
/-- The `n`-strand quartic regular-isotopy braid-tangle algebra `T_n(R; a, b, c, w, μ, δ)`. -/
abbrev QuarticTangleAlgebra (R : Type*) [CommRing R] (n : ℕ) (a b c w : Rˣ) (mu delta : R) :
  Type _ := RingQuot (QuarticTangleRel R n a b c w mu delta)
/-- First elementary symmetric polynomial `a + b + c`. -/
def sym1 {R : Type*} [CommRing R] (a b c : R) : R := a + b + c
/-- Second elementary symmetric polynomial `ab + bc + ca`. -/
def sym2 {R : Type*} [CommRing R] (a b c : R) : R := a * b + b * c + c * a
/-- Monic cubic polynomial `P_0(x) = (x - a)(x - b)(x - c)`. -/
def cubicPoly {R : Type*} [CommRing R] (a b c x : R) : R := (x - a) * (x - b) * (x - c)
/-- Canonical framing-cup coefficient `μ(a, b, c) = (abc)^4 ((abc) s_2 - s_1)`. -/
def canonicalMu {R : Type*} [CommRing R] (a b c : R) : R :=
 (a * b * c) ^ 4 * (a * b * c * sym2 a b c - sym1 a b c)
/-- Local Reidemeister self-consistency of a quartic tangle parameter tuple `(a, b, c, w, μ, δ)`. -/
def IsSelfConsistent {R : Type*} [CommRing R] (a b c w : Rˣ) (mu delta : R) : Prop :=
 w = (a * b * c) ^ 3 ∧ mu = canonicalMu (a : R) (b : R) (c : R) ∧
  mu * delta = cubicPoly (a : R) (b : R) (c : R) (w : R)
/-- Equivalence of `IsSelfConsistent` with the unoriented cubic skein laws of Bakshi et al. -/
theorem bakshi_cubicSkein_equivalence {R : Type*} [CommRing R] (a b c : Rˣ) (delta : R) :
   let A : Rˣ := (a * b * c)⁻¹; let w : Rˣ := (a * b * c) ^ 3
   let Y : R := (A : R) * sym1 (a : R) (b : R) (c : R)
   let Z : R := ((A⁻¹ : Rˣ) : R) ^ 4 * (sym2 (a : R) (b : R) (c : R) - Y)
   let mu : R := canonicalMu (a : R) (b : R) (c : R)
   (w : R) = ((A⁻¹ : Rˣ) : R) ^ 3 ∧ mu = ((A⁻¹ : Rˣ) : R) * Z ∧
     (IsSelfConsistent a b c w mu delta ↔
       Z * delta = (((A⁻¹ : Rˣ) : R) ^ 8 - 1) -
         ((A⁻¹ : Rˣ) : R) ^ 2 * (((A⁻¹ : Rˣ) : R) ^ 4 - 1) * Y + (A : R) ^ 2 * Z) := by sorry
/-- The spin-`3/2` quantum `U_q(sl_2)` quartic `R`-matrix parameters satisfy `IsSelfConsistent`. -/
theorem spinThreeHalf_selfConsistent {R : Type*} [CommRing R] (v : Rˣ) :
   let a : Rˣ := v ^ 9; let b : Rˣ := -(v⁻¹ ^ 3); let c : Rˣ := v⁻¹ ^ 11; let w : Rˣ := -(v⁻¹ ^ 15)
   let mu : R := canonicalMu (a : R) (b : R) (c : R)
   let delta : R := -((v : R) ^ 6 + (v : R) ^ 2 + ((v⁻¹ : Rˣ) : R) ^ 2 + ((v⁻¹ : Rˣ) : R) ^ 6)
   IsSelfConsistent a b c w mu delta := by sorry

namespace QuarticTangleAlgebra
section
variable {R : Type*} [CommRing R] {n : ℕ} {a b c w : Rˣ} {mu delta : R}
/-- Positive braid crossing generator `σ_i` in `T_n`. -/
def σ (R : Type*) [CommRing R] (n : ℕ) (a b c w : Rˣ) (mu delta : R) (i : Fin (n - 1)) :
  QuarticTangleAlgebra R n a b c w mu delta := RingQuot.mkAlgHom R _ (FreeAlgebra.ι R (.σ i))
/-- Inverse braid crossing generator `σ_i⁻¹` in `T_n`. -/
def σInv (R : Type*) [CommRing R] (n : ℕ) (a b c w : Rˣ) (mu delta : R) (i : Fin (n - 1)) :
  QuarticTangleAlgebra R n a b c w mu delta := RingQuot.mkAlgHom R _ (FreeAlgebra.ι R (.σInv i))
/-- Temperley-Lieb cup-cap generator `τ_i` in `T_n`. -/
def τ (R : Type*) [CommRing R] (n : ℕ) (a b c w : Rˣ) (mu delta : R) (i : Fin (n - 1)) :
  QuarticTangleAlgebra R n a b c w mu delta := RingQuot.mkAlgHom R _ (FreeAlgebra.ι R (.τ i))
/-- Word-reversal linear involution of `T_n(R)` fixing every generator `σ_i, σ_i⁻¹, τ_i`. -/
noncomputable def revElem (x : QuarticTangleAlgebra R n a b c w mu delta) :
    QuarticTangleAlgebra R n a b c w mu delta :=
  MulOpposite.unop (liftLinear (QuarticTangleRel R n a b c w mu delta)
    (FreeAlgebra.lift R fun
     | .σ i => MulOpposite.op (σ R n a b c w mu delta i)
     | .σInv i => MulOpposite.op (σInv R n a b c w mu delta i)
     | .τ i => MulOpposite.op (τ R n a b c w mu delta i)) x)
end
end QuarticTangleAlgebra
/-- Generators of the `n`-strand cubic Hecke algebra `H_{n,3}(R; a, b, c)`. -/
inductive BraidGen (n : ℕ) : Type
 | s : Fin (n - 1) → BraidGen n
 | sInv : Fin (n - 1) → BraidGen n
/-- Generating relation predicate for an `n`-strand cubic Hecke presentation in `A`. -/
def IsCubicHeckeRelPair {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {n : ℕ}
    (a b c : Rˣ) (s si : Fin (n - 1) → A) (x y : A) : Prop :=
  let sc : R → A := algebraMap R A
  (∃ i, x = s i * si i ∧ y = 1) ∨ (∃ i, x = si i * s i ∧ y = 1) ∨
  (∃ i j : Fin (n - 1), i.1 + 2 ≤ j.1 ∧ x = s i * s j ∧ y = s j * s i) ∨
  (∃ i j : Fin (n - 1), j.1 = i.1 + 1 ∧ x = s i * s j * s i ∧ y = s j * s i * s j) ∨
  (∃ i, x = (s i - sc (a : R)) * (s i - sc (b : R)) * (s i - sc (c : R)) ∧ y = 0)
/-- Defining relations of `H_{n,3}(R; a, b, c) = R[B_n] / ((s_i - a)(s_i - b)(s_i - c))`. -/
inductive CubicHeckeRel (R : Type*) [CommRing R] (n : ℕ) (a b c : Rˣ)
    (x y : FreeAlgebra R (BraidGen n)) : Prop
 | mk : IsCubicHeckeRelPair a b c (fun i => FreeAlgebra.ι R (.s i))
      (fun i => FreeAlgebra.ι R (.sInv i)) x y → CubicHeckeRel R n a b c x y
/-- The `n`-strand cubic Hecke algebra `H_{n,3}(R; a, b, c)`. -/
abbrev CubicHeckeAlgebra (R : Type*) [CommRing R] (n : ℕ) (a b c : Rˣ) : Type _ :=
 RingQuot (CubicHeckeRel R n a b c)

namespace CubicHeckeAlgebra
section
variable {R : Type*} [CommRing R] {n : ℕ} {a b c : Rˣ}
/-- Positive braid generator `s_i` of `H_{n,3}`. -/
def s (R : Type*) [CommRing R] (n : ℕ) (a b c : Rˣ) (i : Fin (n - 1)) :
  CubicHeckeAlgebra R n a b c := RingQuot.mkAlgHom R _ (FreeAlgebra.ι R (.s i))
/-- Inverse braid generator `s_i⁻¹` of `H_{n,3}`. -/
def sInv (R : Type*) [CommRing R] (n : ℕ) (a b c : Rˣ) (i : Fin (n - 1)) :
  CubicHeckeAlgebra R n a b c := RingQuot.mkAlgHom R _ (FreeAlgebra.ι R (.sInv i))
/-- Inverse formula for a root `x` of `(X - a)(X - b)(X - c) = 0` with `a, b, c ∈ Rˣ`. -/
def cubicInvElem {A : Type*} [Ring A] [Algebra R A] (x : A) : A :=
 (((a * b * c)⁻¹ : Rˣ) : R) •
  (x * x - sym1 (a : R) (b : R) (c : R) • x + algebraMap R A (sym2 (a : R) (b : R) (c : R)))
end
end CubicHeckeAlgebra
/-- Canonical quotient map `T_n(R; a, b, c, w, μ, δ) →ₗ[R] H_{n,3}(R; a, b, c)` killing `τ_i`. -/
noncomputable def toCubicHecke {R : Type*} [CommRing R] {n : ℕ} {a b c w : Rˣ} {mu delta : R} :
    QuarticTangleAlgebra R n a b c w mu delta →ₗ[R] CubicHeckeAlgebra R n a b c :=
  liftLinear (QuarticTangleRel R n a b c w mu delta)
    (FreeAlgebra.lift R fun
     | .σ i => CubicHeckeAlgebra.s R n a b c i
     | .σInv i => CubicHeckeAlgebra.sInv R n a b c i
     | .τ _ => 0)
section
variable {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A]
/-- Element `1, g, g⁻¹` indexed by `Fin 3` (`0 ↦ 1`, `1 ↦ g`, `2 ↦ g⁻¹`). -/
def pow3 (g gi : A) : Fin 3 → A
 | ⟨0, _⟩ => 1 | ⟨1, _⟩ => g | ⟨2, _⟩ => gi
 | ⟨_ + 3, h⟩ => False.elim (Nat.not_lt_of_ge (Nat.le_add_left 3 _) h)
/-- The `8` right coset words in `{g_1, g_2}` giving the `24 = 3 · 8` spanning set for `n = 3`. -/
def braidCoset8 (s1 s1i s2 s2i : A) : Fin 8 → A
 | 0 => 1 | 1 => s2 | 2 => s2i | 3 => s2 * s1
 | 4 => s2 * s1i | 5 => s2i * s1 | 6 => s2i * s1i | 7 => s2i * s1 * s2i
/-- The `24 = 3 · 8` braid basis words for `n = 3` (indexed by `Fin 24`). -/
def braidBasis24 (s1 s1i s2 s2i : A) (k : Fin 24) : A :=
 pow3 s1 s1i ⟨k.1 / 8, Nat.div_lt_of_lt_mul k.2⟩ *
  braidCoset8 s1 s1i s2 s2i ⟨k.1 % 8, Nat.mod_lt k.1 (Nat.succ_pos 7)⟩
/-- Marin's `27` right coset representatives of `H_{3,3}` in `H_{4,3}` (`|G_{25}| / |G_4| = 27`). -/
def braidCoset27 (s1 s1i s2 s2i s3 s3i : A) : Fin 27 → A
 | ⟨0, _⟩ => 1 | ⟨1, _⟩ => s3i * s2 * s1i * s2 * s3i | ⟨2, _⟩ => s3 * s2i * s1 * s2i * s3
 | ⟨3, _⟩ => s3 | ⟨4, _⟩ => s3 * s2 | ⟨5, _⟩ => s3 * s2 * s1 | ⟨6, _⟩ => s3 * s2 * s1i
 | ⟨7, _⟩ => s3 * s2i | ⟨8, _⟩ => s3 * s2i * s1 | ⟨9, _⟩ => s3 * s2i * s1i
 | ⟨10, _⟩ => s3 * s2i * s1 * s2i
 | ⟨11, _⟩ => s3i | ⟨12, _⟩ => s3i * s2 | ⟨13, _⟩ => s3i * s2 * s1 | ⟨14, _⟩ => s3i * s2 * s1i
 | ⟨15, _⟩ => s3i * s2i | ⟨16, _⟩ => s3i * s2i * s1 | ⟨17, _⟩ => s3i * s2i * s1i
 | ⟨18, _⟩ => s3i * s2i * s1 * s2i
 | ⟨19, _⟩ => s3 * s2i * s3 | ⟨20, _⟩ => s3 * s2i * s3 * s1 | ⟨21, _⟩ => s3 * s2i * s3 * s1i
 | ⟨22, _⟩ => s3 * s2i * s3 * s1 * s2 | ⟨23, _⟩ => s3 * s2i * s3 * s1 * s2i
 | ⟨24, _⟩ => s3 * s2i * s3 * s1i * s2 | ⟨25, _⟩ => s3 * s2i * s3 * s1i * s2i
 | ⟨26, _⟩ => s3 * s2i * s3 * s1 * s2i * s1
 | ⟨_ + 27, h⟩ => False.elim (Nat.not_lt_of_ge (Nat.le_add_left 27 _) h)
/-- The `648 = 24 · 27` braid basis words for `n = 4` (indexed by `Fin 648`). -/
def braidBasis648 (s1 s1i s2 s2i s3 s3i : A) (k : Fin 648) : A :=
 braidBasis24 s1 s1i s2 s2i ⟨k.1 / 27, Nat.div_lt_of_lt_mul k.2⟩ *
  braidCoset27 s1 s1i s2 s2i s3 s3i ⟨k.1 % 27, Nat.mod_lt k.1 (Nat.succ_pos 26)⟩
end
section
open CubicHeckeAlgebra (s sInv)
open QuarticTangleAlgebra (σ σInv τ revElem)
variable (R : Type*) [CommRing R] (a b c w : Rˣ) (mu delta : R)
/-- Explicit `1`-element spanning family of `H_{1,3}(R; a, b, c)`. -/
def cubicBasis1 : Fin 1 → CubicHeckeAlgebra R 1 a b c := fun _ => 1
/-- Explicit `3`-element basis of `H_{2,3}`. -/
def cubicBasis3 : Fin 3 → CubicHeckeAlgebra R 2 a b c := pow3 (s R 2 a b c 0) (sInv R 2 a b c 0)
/-- Explicit `24`-element basis of `H_{3,3}`. -/
def cubicBasis24 : Fin 24 → CubicHeckeAlgebra R 3 a b c :=
 braidBasis24 (s R 3 a b c 0) (sInv R 3 a b c 0) (s R 3 a b c 1) (sInv R 3 a b c 1)
/-- Explicit `648`-element basis of `H_{4,3}`. -/
def cubicBasis648 : Fin 648 → CubicHeckeAlgebra R 4 a b c :=
 braidBasis648 (s R 4 a b c 0) (sInv R 4 a b c 0) (s R 4 a b c 1) (sInv R 4 a b c 1)
  (s R 4 a b c 2) (sInv R 4 a b c 2)
/-- Universal spanning of `H_{1,3}, H_{2,3}, H_{3,3}, H_{4,3}` by `1, 3, 24, 648` elements. -/
theorem cubicHecke_span_le_four :
   Submodule.span R (Set.range (cubicBasis1 R a b c)) = ⊤ ∧
     Submodule.span R (Set.range (cubicBasis3 R a b c)) = ⊤ ∧
     Submodule.span R (Set.range (cubicBasis24 R a b c)) = ⊤ ∧
     Submodule.span R (Set.range (cubicBasis648 R a b c)) = ⊤ := by sorry
/-- The `4` generator words `{1, g, g⁻¹, t}` of a single strand-pair tangle algebra. -/
def cupWord4 {A : Type*} [Ring A] (g gi t : A) : Fin 4 → A
 | 0 => 1 | 1 => g | 2 => gi | 3 => t
/-- The `12` right cell-module basis words `B_{12}` in `{σ_1, σ_2, τ_1, τ_2}` of `T_4`. -/
def cellWord12 (R : Type*) [CommRing R] (a b c w : Rˣ) (mu delta : R) :
   Fin 12 → QuarticTangleAlgebra R 4 a b c w mu delta
 | 0 => 1 | 1 => σ R 4 a b c w mu delta 1 | 2 => σInv R 4 a b c w mu delta 1
 | 3 => σ R 4 a b c w mu delta 1 * σ R 4 a b c w mu delta 2
 | 4 => σ R 4 a b c w mu delta 1 * σInv R 4 a b c w mu delta 2
 | 5 => σInv R 4 a b c w mu delta 1 * σ R 4 a b c w mu delta 2
 | 6 => σInv R 4 a b c w mu delta 1 * σInv R 4 a b c w mu delta 2
 | 7 => σ R 4 a b c w mu delta 1 * σInv R 4 a b c w mu delta 2 * σ R 4 a b c w mu delta 1
 | 8 => τ R 4 a b c w mu delta 1
 | 9 => τ R 4 a b c w mu delta 1 * σ R 4 a b c w mu delta 2
 | 10 => τ R 4 a b c w mu delta 1 * σInv R 4 a b c w mu delta 2
 | 11 => τ R 4 a b c w mu delta 1 * τ R 4 a b c w mu delta 2
/-- Explicit `1`-element basis of `T_1`. -/
def tangleBasis1 : Fin 1 → QuarticTangleAlgebra R 1 a b c w mu delta := fun _ => 1
/-- Explicit `4`-element basis `{1, σ_0, σ_0⁻¹, τ_0}` of `T_2`. -/
def tangleBasis4 : Fin 4 → QuarticTangleAlgebra R 2 a b c w mu delta :=
 cupWord4 (σ R 2 a b c w mu delta 0) (σInv R 2 a b c w mu delta 0) (τ R 2 a b c w mu delta 0)
/-- Explicit `4`-element basis `{τ_0, τ_0 σ_1, τ_0 σ_1⁻¹, τ_0 τ_1}` of `τ_0 T_3`. -/
def cupRight3Basis : Fin 4 → QuarticTangleAlgebra R 3 a b c w mu delta := fun i =>
 τ R 3 a b c w mu delta 0 * cupWord4 (σ R 3 a b c w mu delta 1) (σInv R 3 a b c w mu delta 1)
  (τ R 3 a b c w mu delta 1) i
/-- Explicit `16 = 4 · 4`-element basis `{u_i τ_0 u_j}` of the cup ideal `I_1(T_3)`. -/
def cupIdeal3Basis : Fin 16 → QuarticTangleAlgebra R 3 a b c w mu delta := fun k =>
 let u := cupWord4 (σ R 3 a b c w mu delta 1) (σInv R 3 a b c w mu delta 1)
  (τ R 3 a b c w mu delta 1)
 u ⟨k.1 / 4, Nat.div_lt_of_lt_mul k.2⟩ * τ R 3 a b c w mu delta 0 *
  u ⟨k.1 % 4, Nat.mod_lt k.1 (Nat.succ_pos 3)⟩
/-- Explicit `40 = 24 + 16`-element basis of `T_3`. -/
def tangleBasis40 : Fin 40 → QuarticTangleAlgebra R 3 a b c w mu delta := fun k =>
 if h : k.1 < 24 then braidBasis24 (σ R 3 a b c w mu delta 0) (σInv R 3 a b c w mu delta 0)
  (σ R 3 a b c w mu delta 1) (σInv R 3 a b c w mu delta 1) ⟨k.1, h⟩
 else cupIdeal3Basis R a b c w mu delta
  ⟨k.1 - 24, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) k.2⟩
/-- Explicit `16 = 4 · 4`-element basis `{u_i τ_0 τ_2 u_j}` of the double-cup ideal `I_0 ⊂ T_4`. -/
def doubleCup4Basis : Fin 16 → QuarticTangleAlgebra R 4 a b c w mu delta := fun k =>
 let u := cupWord4 (σ R 4 a b c w mu delta 1) (σInv R 4 a b c w mu delta 1)
  (τ R 4 a b c w mu delta 1)
 u ⟨k.1 / 4, Nat.div_lt_of_lt_mul k.2⟩ * (τ R 4 a b c w mu delta 0 * τ R 4 a b c w mu delta 2) *
  u ⟨k.1 % 4, Nat.mod_lt k.1 (Nat.succ_pos 3)⟩
/-- Explicit `432 = 12 · 3 · 12`-element single-cup cellular family spanning `I_1 / I_0 ⊂ T_4`. -/
noncomputable def singleCup4Basis : Fin 432 → QuarticTangleAlgebra R 4 a b c w mu delta :=
  fun k => revElem (cellWord12 R a b c w mu delta ⟨k.1 / 36, Nat.div_lt_of_lt_mul k.2⟩) *
  τ R 4 a b c w mu delta 0 * pow3 (σ R 4 a b c w mu delta 2) (σInv R 4 a b c w mu delta 2)
   ⟨(k.1 % 36) / 12, Nat.div_lt_of_lt_mul (Nat.mod_lt k.1 (Nat.succ_pos 35))⟩ *
  cellWord12 R a b c w mu delta ⟨k.1 % 12, Nat.mod_lt k.1 (Nat.succ_pos 11)⟩
/-- Explicit `448 = 432 + 16`-element basis of the full cup ideal `I_1(T_4)`. -/
noncomputable def cupIdeal4Basis : Fin 448 → QuarticTangleAlgebra R 4 a b c w mu delta := fun k =>
 if h : k.1 < 432 then singleCup4Basis R a b c w mu delta ⟨k.1, h⟩
 else doubleCup4Basis R a b c w mu delta
  ⟨k.1 - 432, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) k.2⟩
/-- Explicit `1096 = 648 + 432 + 16`-element cellular basis of `T_4(R; a, b, c, w, μ, δ)`. -/
noncomputable def tangleBasis1096 : Fin 1096 → QuarticTangleAlgebra R 4 a b c w mu delta := fun k =>
 if h : k.1 < 648 then braidBasis648 (σ R 4 a b c w mu delta 0) (σInv R 4 a b c w mu delta 0)
  (σ R 4 a b c w mu delta 1) (σInv R 4 a b c w mu delta 1)
  (σ R 4 a b c w mu delta 2) (σInv R 4 a b c w mu delta 2) ⟨k.1, h⟩
 else cupIdeal4Basis R a b c w mu delta
  ⟨k.1 - 648, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) k.2⟩
/-- Universal spanning of `T_1, T_2, T_3, T_4` by `1, 4, 40, 1096` explicit tangle words. -/
theorem quarticTangle_span_le_four :
   Submodule.span R (Set.range (tangleBasis1 R a b c w mu delta)) = ⊤ ∧
     Submodule.span R (Set.range (tangleBasis4 R a b c w mu delta)) = ⊤ ∧
     Submodule.span R (Set.range (tangleBasis40 R a b c w mu delta)) = ⊤ ∧
     Submodule.span R (Set.range (tangleBasis1096 R a b c w mu delta)) = ⊤ := by sorry
/-- Universal module-finiteness of the four-strand quartic tangle algebra `T_4`. -/
theorem quarticTangle4_module_finite :
    Module.Finite R (QuarticTangleAlgebra R 4 a b c w mu delta) := by sorry
end

namespace QuarticTangleAlgebra

/-- Cubic-skein crossing inverse. -/
def skeinInv {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (a b c w : Rˣ) (mu : R) (s t : A) :
  A :=
 (((a*b*c)⁻¹:Rˣ):R)•(s*s-sym1 (a:R) b c•s +
  algebraMap R A (sym2 (a:R) b c)-(mu*((w⁻¹:Rˣ):R))•t)
end QuarticTangleAlgebra
/-- Total `R`-linear lift from `T_n(R)` extending generator assignments `(s, t)`. -/
noncomputable def tangleLiftLinear {R B : Type*} [CommRing R] [Ring B] [Algebra R B] {n : ℕ}
    (a b c w : Rˣ) (mu delta : R) (s t : Fin (n - 1) → B) :
    QuarticTangleAlgebra R n a b c w mu delta →ₗ[R] B :=
  liftLinear (QuarticTangleRel R n a b c w mu delta)
    (FreeAlgebra.lift R fun
     | .σ i => s i
     | .σInv i => QuarticTangleAlgebra.skeinInv a b c w mu (s i) (t i)
     | .τ i => t i)
/-- Flip of `Fin 4`. -/
def m0Flip : Fin 4 → Fin 4 := ![3,2,1,0]
/-- `σ_0` on `M_0`. -/
def matM0_s0 {R : Type*} [CommRing R] (a b c w : Rˣ) (mu : R) : Matrix (Fin 4) (Fin 4) R :=
 ![![(w:R),0,0,0],![0,0,0,1],![mu*((w⁻¹:Rˣ):R),((a*b*c:Rˣ):R),sym1 (a:R) b c,-sym2 (a:R) b c],![0,
 0,1,0]]
/-- `τ_0` on `M_0`. -/
def matM0_t0 {R : Type*} [CommRing R] (w : Rˣ) (delta : R) : Matrix (Fin 4) (Fin 4) R :=
 ![![delta,0,0,0],![((w⁻¹:Rˣ):R),0,0,0],![(w:R),0,0,0],![1,0,0,0]]
/-- `σ_1` on `M_0`. -/
def matM0_s1 {R : Type*} [CommRing R] (a b c w : Rˣ) (mu : R) : Matrix (Fin 4) (Fin 4) R :=
 (matM0_s0 a b c w mu).submatrix m0Flip m0Flip
/-- `τ_1` on `M_0`. -/
def matM0_t1 {R : Type*} [CommRing R] (w : Rˣ) (delta : R) : Matrix (Fin 4) (Fin 4) R :=
 (matM0_t0 w delta).submatrix m0Flip m0Flip
/-- `M_0` crossings. -/
def matM0_s {R : Type*} [CommRing R] (a b c w : Rˣ) (mu : R) : Fin 3 → Matrix (Fin 4) (Fin 4) R
 | 0 | 2=>matM0_s0 a b c w mu | 1=>matM0_s1 a b c w mu
/-- `M_0` cup-caps. -/
def matM0_t {R : Type*} [CommRing R] (w : Rˣ) (delta : R) : Fin 3 → Matrix (Fin 4) (Fin 4) R
 | 0 | 2=>matM0_t0 w delta | 1=>matM0_t1 w delta
/-- Double-cup `4`-dimensional cell representation `M_0` of `T_4(R)`. -/
noncomputable def repM0 {R : Type*} [CommRing R] (a b c w : Rˣ) (mu delta : R) :
    QuarticTangleAlgebra R 4 a b c w mu delta →ₗ[R] Matrix (Fin 4) (Fin 4) R :=
  tangleLiftLinear a b c w mu delta (matM0_s a b c w mu) (matM0_t w delta)
/-- Invariant bilinear Gram matrix of the `4`-dimensional cell module `M_0`. -/
noncomputable def gramM0 {R : Type*} [CommRing R] (a b c w : Rˣ) (mu delta : R) :
    Matrix (Fin 4) (Fin 4) R :=
  let u := cupWord4 (QuarticTangleAlgebra.σ R 4 a b c w mu delta 1)
    (QuarticTangleAlgebra.σInv R 4 a b c w mu delta 1)
    (QuarticTangleAlgebra.τ R 4 a b c w mu delta 1)
  Matrix.of fun k j => repM0 a b c w mu delta
    (u j * QuarticTangleAlgebra.τ R 4 a b c w mu delta 0) k 0
/-- Flip of `Fin 12`. -/
def w12Flip : Fin 12 → Fin 12 := ![11,10,9,6,4,5,3,7,8,2,1,0]
/-- Basis vector on `Fin 12`. -/
def e12 {R : Type*} [CommRing R] (k : Fin 12) (r : R) : Fin 12 → R :=
 fun j=>if j=k then r else 0
/-- `σ_0` on `W_λ`. -/
def matW12_s0 {R : Type*} [CommRing R] (a b c w : Rˣ) (mu : R) (lam : Rˣ) : Matrix (Fin 12) (Fin 12)
    R :=
  let s1:=sym1 (a:R) b c; let s2:=sym2 (a:R) b c; let p:=((a*b*c:Rˣ):R)
  let pi:=(((a*b*c)⁻¹:Rˣ):R); let mw:=mu*((w⁻¹:Rˣ):R)
  let l:=(lam:R); let li:=((lam⁻¹:Rˣ):R)
  fun
 | 0=>e12 0 (w:R) | 1=>e12 8 1 | 2=>e12 0 mw+e12 1 p+e12 2 s1+e12 8 (-s2)
 | 3=>e12 9 1 | 4=>e12 10 1 | 5=>e12 0 (mw*l)+e12 3 p+e12 5 s1+e12 9 (-s2)
 | 6=>e12 0 (mw*li)+e12 4 p+e12 6 s1+e12 10 (-s2)
 | 7=>e12 0 (-mw*s1*pi)+e12 1 (mw*pi)+e12 2 (mw*s2*pi)+e12 4 (-s1*l)+e12 5 s2+e12 6 (s1*li)+
      e12 7 l+e12 8 (-mw*pi*(li+s2*l))+e12 9 (-s2*l)
 | 8=>e12 2 1 | 9=>e12 5 1 | 10=>e12 6 1 | 11=>e12 11 l
/-- `τ_0` column on `W_λ`. -/
def vecW12_t0 {R : Type*} [CommRing R] (a b c w : Rˣ) (mu delta : R) (lam : Rˣ) : Fin 12 → R :=
 let s1:=sym1 (a:R) b c; let s2:=sym2 (a:R) b c; let p:=((a*b*c:Rˣ):R)
 let pi:=(((a*b*c)⁻¹:Rˣ):R); let wi:=((w⁻¹:Rˣ):R)
 let l:=(lam:R); let li:=((lam⁻¹:Rˣ):R)
 ![delta,wi,(w:R),wi*l,wi*li,(w:R)*l,(w:R)*li,
  -pi*s1*(w:R)+pi*s2*(s1*li+p*l+mu*wi)+ -mu*wi^2*pi*li,1,l,li,0]
/-- `τ_0` on `W_λ`. -/
def matW12_t0 {R : Type*} [CommRing R] (a b c w : Rˣ) (mu delta : R) (lam : Rˣ) : Matrix (Fin 12)
  (Fin 12) R := fun i => e12 0 (vecW12_t0 a b c w mu delta lam i)
/-- `σ_1` on `W_λ`. -/
def matW12_s1 {R : Type*} [CommRing R] (a b c w : Rˣ) (mu : R) (lam : Rˣ) : Matrix (Fin 12) (Fin 12)
  R :=
 let s1:=sym1 (a:R) b c; let s2:=sym2 (a:R) b c; let p:=((a*b*c:Rˣ):R)
 let mw:=mu*((w⁻¹:Rˣ):R); let l:=(lam:R); let li:=((lam⁻¹:Rˣ):R)
 fun
 | 0=>e12 1 1 | 1=>e12 0 (-s2)+e12 1 s1+e12 2 p+e12 8 mw | 2=>e12 0 1
 | 3=>e12 3 l | 4=>e12 7 1 | 5=>e12 4 l | 6=>e12 6 l
 | 7=>e12 4 (-s2)+e12 5 (p*li)+e12 7 s1+e12 8 (mw*(s1*li+p*l+mw))
 | 8=>e12 8 (w:R) | 9=>e12 11 1 | 10=>e12 8 mw+e12 9 p+e12 10 s1+e12 11 (-s2)
 | 11=>e12 10 1
/-- `τ_1` column on `W_λ`. -/
def vecW12_t1 {R : Type*} [CommRing R] (a b c w : Rˣ) (mu delta : R) (lam : Rˣ) : Fin 12 → R :=
 let s1:=sym1 (a:R) b c; let s2:=sym2 (a:R) b c; let p:=((a*b*c:Rˣ):R)
 let pi:=(((a*b*c)⁻¹:Rˣ):R); let wi:=((w⁻¹:Rˣ):R)
 let l:=(lam:R); let li:=((lam⁻¹:Rˣ):R); let k4:=s1*li+p*l+mu*wi
 ![1,(w:R),wi,0,k4,pi*li+pi*s2*l+ -mu*wi^2*pi,0,(w:R)*k4,delta,wi,(w:R),1]
/-- `τ_1` on `W_λ`. -/
def matW12_t1 {R : Type*} [CommRing R] (a b c w : Rˣ) (mu delta : R) (lam : Rˣ) : Matrix (Fin 12)
  (Fin 12) R := fun i => e12 8 (vecW12_t1 a b c w mu delta lam i)
/-- `σ_2` on `W_λ`. -/
def matW12_s2 {R : Type*} [CommRing R] (a b c w : Rˣ) (mu : R) (lam : Rˣ) : Matrix (Fin 12) (Fin 12)
  R := (matW12_s0 a b c w mu lam).submatrix w12Flip w12Flip
/-- `τ_2` on `W_λ`. -/
def matW12_t2 {R : Type*} [CommRing R] (a b c w : Rˣ) (mu delta : R) (lam : Rˣ) : Matrix (Fin 12)
  (Fin 12) R := (matW12_t0 a b c w mu delta lam).submatrix w12Flip w12Flip
/-- Crossings on `W_λ`. -/
def matW12_s {R : Type*} [CommRing R] (a b c w : Rˣ) (mu : R) (lam : Rˣ) : Fin 3 → Matrix (Fin 12)
  (Fin 12) R
 | 0=>matW12_s0 a b c w mu lam | 1=>matW12_s1 a b c w mu lam | 2=>matW12_s2 a b c w mu lam
/-- Cup-caps on `W_λ`. -/
def matW12_t {R : Type*} [CommRing R] (a b c w : Rˣ) (mu delta : R) (lam : Rˣ) : Fin 3 → Matrix
  (Fin 12) (Fin 12) R
 | 0=>matW12_t0 a b c w mu delta lam | 1=>matW12_t1 a b c w mu delta lam
 | 2=>matW12_t2 a b c w mu delta lam
/-- Single-cup `12`-dimensional cell representation `W_λ` of `T_4(R)`. -/
noncomputable def repW12 {R : Type*} [CommRing R] (a b c w : Rˣ) (mu delta : R) (lam : Rˣ) :
    QuarticTangleAlgebra R 4 a b c w mu delta →ₗ[R] Matrix (Fin 12) (Fin 12) R :=
  tangleLiftLinear a b c w mu delta (matW12_s a b c w mu lam) (matW12_t a b c w mu delta lam)
/-- Invariant bilinear Gram matrix of the `12`-dimensional cell module `W_λ`. -/
noncomputable def gramW12 {R : Type*} [CommRing R] (a b c w : Rˣ) (mu delta : R) (lam : Rˣ) :
    Matrix (Fin 12) (Fin 12) R :=
  Matrix.of fun k j => repW12 a b c w mu delta lam
    (QuarticTangleAlgebra.revElem (cellWord12 R a b c w mu delta j) *
      QuarticTangleAlgebra.τ R 4 a b c w mu delta 0) k 0
/-- Kauffman spin-singlet. -/
def tlSinglet {R : Type*} [CommRing R] (a : Rˣ) : Bool → Bool → R
 | false,true=>((a⁻¹:Rˣ):R) | true,false=> -(a:R) | _,_=>0
/-- TL cup-cap matrix. -/
def tlMat {R : Type*} [CommRing R] {n : ℕ} (a : Rˣ) (i : Fin (n - 1)) : Matrix (Fin n → Bool)
  (Fin n → Bool) R :=
 let i0:Fin n:=⟨i.1,Nat.lt_of_lt_pred i.2⟩
 let i1:Fin n:=⟨i.1+1,Nat.add_lt_of_lt_sub i.2⟩
 Matrix.of fun f g=>if ∀ k,k≠i0→k≠i1→f k=g k then
  -(tlSinglet a (f i0) (f i1)*tlSinglet a (g i0) (g i1)) else 0
/-- TL crossing matrix. -/
def tlCross {R : Type*} [CommRing R] {n : ℕ} (a : Rˣ) (i : Fin (n - 1)) : Matrix (Fin n → Bool)
  (Fin n → Bool) R := (a : R) • 1 + ((a⁻¹ : Rˣ) : R) • tlMat a i
/-- Kauffman-bracket Temperley-Lieb representation `T_n(R) →ₗ[R] Mat_{2^n}(R)`. -/
noncomputable def repTL {R : Type*} [CommRing R] {n : ℕ} (a b c w : Rˣ) (mu delta : R) :
    QuarticTangleAlgebra R n a b c w mu delta →ₗ[R] Matrix (Fin n → Bool) (Fin n → Bool) R :=
  tangleLiftLinear a b c w mu delta (tlCross a) (tlMat a)
/-- One-dimensional scalar augmentation `T_n(R) →ₗ[R] R` sending `σ_i, τ_i ↦ 1`. -/
noncomputable def repAug {R : Type*} [CommRing R] (n : ℕ) (a b c w : Rˣ) (mu delta : R) :
    QuarticTangleAlgebra R n a b c w mu delta →ₗ[R] R :=
  tangleLiftLinear a b c w mu delta (fun _ => (1 : R)) (fun _ => (1 : R))
/-- Universal braid-defect relation in `τ_0 T_3`. -/
theorem cupRight3_braid_defect (R : Type*) [CommRing R] (a b c w : Rˣ) (mu delta : R) :
  let e := cupRight3Basis R a b c w mu delta
  let s1:=sym1 (a:R) (b:R) (c:R); let s2:=sym2 (a:R) (b:R) (c:R)
  let p:=((a*b*c:Rˣ):R); let mw:=mu*((w⁻¹:Rˣ):R)
  (s2*p^2-p*s1-mw)•e 0+(s2*(w:R)-p*mw-s1*p^2)•e 1 +
   ((w:R)-p^3)•e 2+(-(p^2*mw+(s1-p*s2)*(w:R))) • e 3 = 0 := by sorry
/-- Linear independence of `cupRight3Basis` implies `IsSelfConsistent`. -/
theorem reidemeister_selfConsistency_of_linearIndependent {R : Type*} [CommRing R] [Nontrivial R]
  {a b c w : Rˣ} {mu delta : R}
  (hli : LinearIndependent R (cupRight3Basis R a b c w mu delta)) :
  IsSelfConsistent a b c w mu delta := by sorry
/-- Submodule `τ_0 T_3`. -/
abbrev cupRight3Submodule (R : Type*) [CommRing R] (a b c w : Rˣ) (mu delta : R) :
    Submodule R (QuarticTangleAlgebra R 3 a b c w mu delta) :=
  Submodule.span R (Set.range fun x => QuarticTangleAlgebra.τ R 3 a b c w mu delta 0 * x)
/-- Five-stratum classification of `τ_0 T_3`. -/
theorem cupRight3_five_strata :
    (∀ (K : Type) [Field K] (a b c w : Kˣ) (mu delta : K),
      Module.finrank K (cupRight3Submodule K a b c w mu delta) ≤ 4) ∧
    (∃ (a b c w : ℚˣ) (mu delta : ℚ),
      IsSelfConsistent a b c w mu delta ∧
        Module.finrank ℚ (cupRight3Submodule ℚ a b c w mu delta) = 4) ∧
    (∃ (a b c w : ℚˣ) (mu delta : ℚ),
      Module.finrank ℚ (cupRight3Submodule ℚ a b c w mu delta) = 3) ∧
    (∃ (a b c w : ℚˣ) (mu delta : ℚ),
      Module.finrank ℚ (cupRight3Submodule ℚ a b c w mu delta) = 2) ∧
    (∃ (a b c w : ℚˣ) (mu delta : ℚ),
      Module.finrank ℚ (cupRight3Submodule ℚ a b c w mu delta) = 1) ∧
    (∃ (a b c w : ℚˣ) (mu delta : ℚ),
      mu ≠ 0 ∧ mu * delta = cubicPoly (a : ℚ) (b : ℚ) (c : ℚ) (w : ℚ) ∧
        (∀ i : Fin 2, QuarticTangleAlgebra.τ ℚ 3 a b c w mu delta i = 0) ∧
        Module.finrank ℚ (cupRight3Submodule ℚ a b c w mu delta) = 0 ∧
        Nonempty (QuarticTangleAlgebra ℚ 3 a b c w mu delta ≃ₐ[ℚ]
          CubicHeckeAlgebra ℚ 3 a b c)) := by sorry
/-- BMM block dimensions. -/
def bmmDim24 : Fin 24 → ℕ := ![1,1,1,2,2,2,3,3,3,3,3,3,3,6,6,6,6,6,6,8,8,8,9,9]
/-- Dimensions of all `28` blocks of `T_4` (`∑ d² = 1096`). -/
def wedDim28 (t : Fin 28) : ℕ :=
 if h:t.1 < 24 then bmmDim24 ⟨t.1,h⟩ else if t.1 < 27 then 12 else 4
/-- `1 × 1` BMM family `S(x)`. -/
def bmmMatS1 {R : Type*} [CommRing R] (x : R) : Fin 3 → Matrix (Fin 1) (Fin 1) R := fun _ => ![![x]]
/-- `2 × 2` BMM family `T(y, z)`. -/
def bmmMatT2 {R : Type*} [CommRing R] (y z : R) : Fin 3 → Matrix (Fin 2) (Fin 2) R
 | 0 | 2=>![![y,0],![y*z,z]] | 1=>![![z,-1],![0,y]]
/-- `3 × 3` BMM family `V(a, b, c)`. -/
def bmmMatV3 {R : Type*} [CommRing R] (a b c : R) : Fin 3 → Matrix (Fin 3) (Fin 3) R
 | 0 | 2=>![![c,0,0],![a*c+b^2,b,0],![b,1,a]] | 1=>![![a,-1,b],![0,b,-(a*c+b^2)],![0,0,c]]
/-- `3 × 3` BMM family `U(x, y)`. -/
def bmmMatU3 {R : Type*} [CommRing R] (x y : R) : Fin 3 → Matrix (Fin 3) (Fin 3) R
 | 0=>![![y,0,0],![0,x,0],![x,0,x]] | 1=>![![x,-x+y,-y],![0,y,-y],![0,0,x]]
 | 2=>![![x,0,0],![0,x,0],![-x,2*x,y]]
/-- `6 × 6` BMM family `V_6(x, y, z)`. -/
def bmmMatV6 {R : Type*} [CommRing R] (x y z : R) : Fin 3 → Matrix (Fin 6) (Fin 6) R
 | 0=>let q:=x*z+y^2;![![x,0,0,0,0,0],![q,y,0,0,0,0],![y,1,z,0,0,0],![0,0,0,x,0,0],![0,
    0,0,0,x,0],![0,0,0,1,0,y]]
 | 1=>let q:=x*z+y^2;![![z,-1,y,-1,-y,x],![0,y,-q,0,0,-(x*y)],![0,0,x,0,0,0],![0,0,0,
    y,q,-(x*y)],![0,0,0,0,x,0],![0,0,0,0,0,x]]
 | 2=>let q:=x*z+y^2;![![x,0,0,0,0,0],![0,x,0,0,0,0],![0,0,x,0,0,0],![q,0,0,y,0,0],
    ![-y,0,0,-1,z,0],![0,1,0,0,0,y]]
/-- `8 × 8` BMM family `W_8(x, y, z)`. -/
def bmmMatW8 {R : Type*} [CommRing R] (x y z : R) : Fin 3 → Matrix (Fin 8) (Fin 8) R
 | 0=>let q:=x*y+z^2;![![y,0,0,0,0,0,0,0],![1,z,0,0,0,0,0,0],![z,q,x,0,0,0,0,0],![0,0,0,
    y,0,0,0,0],![-1,-z,0,y,x,0,0,0],![0,0,0,0,0,z,0,0],![0,0,0,y,0,-1,x,0],![0,0,0,0,0,y-z,0,x]]
 | 1=>let q:=x*y+z^2;![![x,-q,z,0,0,0,0,0],![0,z,-1,0,0,0,0,0],![0,0,y,0,0,0,0,0],![0,
    -x,0,x,-x,0,0,0],![0,0,0,0,y,0,0,0],![0,0,-x,0,-(x*z),x,x*z,0],![0,0,-1,0,y-z,0,z,0],![0,0,-z,0,
    y*z-z^2,0,q,x]]
 | 2=>![![x,0,0,y*z-z^2,0,0,0,0],![0,x,0,z,0,-1,0,0],![0,0,x,0,0,y-z,x*z+z^2,-z],![0,0,0,z,0,0,0,
  0],![0,0,0,0,x,1,-x,0],![0,0,0,0,0,y,0,0],![0,0,0,0,0,0,z,-1],![0,0,0,0,0,0,0,y]]
/-- `9 × 9` BMM family `X_9(a, b, c, j)`. -/
def bmmMatX9 {R : Type*} [CommRing R] (a b c j : R) : Fin 3 → Matrix (Fin 9) (Fin 9) R
 | 0=>let q:=a*c+b^2; let j2:= -j-1;![![c,0,0,0,0,0,0,0,0],![q,b,0,0,0,0,-(j2*b*c),0,
    0],![b,1,a,0,0,0,c,0,0],![0,0,0,a,0,0,-c,j*c,a+j2*b],![j2*a-b,0,0,0,b,0,0,0,0],![j2*a,0,0,0,
    b,a,0,0,0],![0,0,0,0,0,0,c,0,0],![0,0,0,0,0,0,0,c,0],![0,0,0,0,0,0,0,j2*c,b]]
 | 1=>let q:=a*c+b^2;![![a,-1,b,-(j*b),0,0,0,0,b],![0,b,-q,-(a*c)+j*b^2,0,0,0,0,-q],![0,
    0,c,0,0,0,0,0,0],![0,0,0,c,0,0,0,0,0],![0,0,a,a,a,-a,0,0,0],![0,0,j*b,0,0,b,0,0,0],![0,0,0,a,0,
    0,a,a,a],![0,0,0,0,0,0,0,b,-(j*b)],![0,0,0,0,0,0,0,0,c]]
 | 2=>let q:=a*c+b^2; let j2:= -j-1;![![c,0,0,0,0,0,0,0,0],![q,b,0,0,-(j2*b*c),0,0,0,
    0],![0,0,b,0,0,-(j2*c),0,0,0],![0,0,a+j2*b,a,-c,-(j*c),0,0,0],![0,0,0,0,c,0,0,0,0],![0,0,0,0,0,
    c,0,0,0],![j2*a-b,0,0,0,0,0,b,0,0],![-(j2*a),0,0,0,0,0,-b,a,0],![b,1,0,0,c,0,0,0,a]]
/-- Generator matrices for the `24` BMM blocks. -/
def bmmGen24 {R : Type*} [CommRing R] (a b c j : R) : (t : Fin 24) → Fin 3 → Matrix
  (Fin (bmmDim24 t)) (Fin (bmmDim24 t)) R
 | ⟨0,_⟩=>bmmMatS1 a | ⟨1,_⟩=>bmmMatS1 b | ⟨2,_⟩=>bmmMatS1 c
 | ⟨3,_⟩=>bmmMatT2 b c | ⟨4,_⟩=>bmmMatT2 c a | ⟨5,_⟩=>bmmMatT2 a b | ⟨6,_⟩=>bmmMatV3 a b c
 | ⟨7,_⟩=>bmmMatU3 a b | ⟨8,_⟩=>bmmMatU3 a c | ⟨9,_⟩=>bmmMatU3 b a | ⟨10,_⟩=>bmmMatU3 b c
 | ⟨11,_⟩=>bmmMatU3 c a | ⟨12,_⟩=>bmmMatU3 c b | ⟨13,_⟩=>bmmMatV6 a b c
 | ⟨14,_⟩=>bmmMatV6 a c b | ⟨15,_⟩=>bmmMatV6 b a c | ⟨16,_⟩=>bmmMatV6 b c a
 | ⟨17,_⟩=>bmmMatV6 c a b | ⟨18,_⟩=>bmmMatV6 c b a | ⟨19,_⟩=>bmmMatW8 a b c
 | ⟨20,_⟩=>bmmMatW8 b c a | ⟨21,_⟩=>bmmMatW8 c a b | ⟨22,_⟩=>bmmMatX9 a b c j
 | ⟨23,_⟩=>bmmMatX9 a b c (-j-1)
 | ⟨_+24,h⟩=>False.elim (Nat.not_lt_of_ge (Nat.le_add_left 24 _) h)
/-- Block `t` (`0 ≤ t < 24`) of the Broue-Malle-Michel matrix representation of `H_{4,3}(R)`. -/
noncomputable def bmmRep24 {R : Type*} [CommRing R] (a b c : Rˣ) (j : R) (t : Fin 24) :
    CubicHeckeAlgebra R 4 a b c →ₗ[R] Matrix (Fin (bmmDim24 t)) (Fin (bmmDim24 t)) R :=
  liftLinear (CubicHeckeRel R 4 a b c)
    (FreeAlgebra.lift R fun
     | .s i => bmmGen24 (a : R) (b : R) (c : R) j t i
     | .sInv i => CubicHeckeAlgebra.cubicInvElem (a := a) (b := b) (c := c)
          (bmmGen24 (a : R) (b : R) (c : R) j t i))
/-- Total `24`-block Broue-Malle-Michel Wedderburn map for `H_{4,3}(R)`. -/
noncomputable def bmmMap24 {R : Type*} [CommRing R] (a b c : Rˣ) (j : R) :
    CubicHeckeAlgebra R 4 a b c →ₗ[R]
      ∀ t : Fin 24, Matrix (Fin (bmmDim24 t)) (Fin (bmmDim24 t)) R :=
  LinearMap.pi fun t => bmmRep24 a b c j t
/-- Block `t` (`0 ≤ t < 28`) of the `28`-block Wedderburn map for `T_4(R)`. -/
noncomputable def wedRep28 {R : Type*} [CommRing R] (a b c w : Rˣ) (mu delta j : R)
    (t : Fin 28) :
    QuarticTangleAlgebra R 4 a b c w mu delta →ₗ[R]
      Matrix (Fin (wedDim28 t)) (Fin (wedDim28 t)) R :=
  let castL {d1 d2 : ℕ} (h : d2 = d1)
      (f : QuarticTangleAlgebra R 4 a b c w mu delta →ₗ[R] Matrix (Fin d1) (Fin d1) R) :
      QuarticTangleAlgebra R 4 a b c w mu delta →ₗ[R] Matrix (Fin d2) (Fin d2) R :=
    Eq.ndrec (motive := fun d => QuarticTangleAlgebra R 4 a b c w mu delta →ₗ[R]
      Matrix (Fin d) (Fin d) R) f h.symm
  if h1 : t.1 < 24 then
    castL (dif_pos h1) ((bmmRep24 a b c j ⟨t.1, h1⟩).comp toCubicHecke)
  else if h2 : t.1 < 27 then
    castL ((dif_neg h1).trans (if_pos h2))
      (repW12 a b c w mu delta (if t.1 = 24 then a else if t.1 = 25 then b else c))
  else
    castL ((dif_neg h1).trans (if_neg h2)) (repM0 a b c w mu delta)
/-- Total `28`-block Wedderburn map for `T_4(R)` (`24` BMM blocks + `W_a, W_b, W_c` + `M_0`). -/
noncomputable def wedderburnMap28 {R : Type*} [CommRing R] (a b c w : Rˣ) (mu delta j : R) :
    QuarticTangleAlgebra R 4 a b c w mu delta →ₗ[R]
      ∀ t : Fin 28, Matrix (Fin (wedDim28 t)) (Fin (wedDim28 t)) R :=
  LinearMap.pi fun t => wedRep28 a b c w mu delta j t
/-- The invertible units `1, 2, 3, 33` in `ZMod 61` (`33 = 6³ mod 61`). -/
def u61_1 : (ZMod 61)ˣ := 1
/-- Invertible parameter `a = 2` in `(ZMod 61)ˣ` for the modular anchor. -/
def u61_2 : (ZMod 61)ˣ := ⟨2, 31, rfl, rfl⟩
/-- Invertible parameter `b = 3` in `(ZMod 61)ˣ` for the modular anchor. -/
def u61_3 : (ZMod 61)ˣ := ⟨3, 41, rfl, rfl⟩
/-- Invertible framing `w = (2 · 3 · 1)³ = 33` in `(ZMod 61)ˣ`. -/
def u61_w : (ZMod 61)ˣ := ⟨33, 37, rfl, rfl⟩
section
open Function (Injective Bijective)
open Submodule (span)
open QuarticTangleAlgebra (τ)
open RingQuot (mkAlgHom)
open FreeAlgebra (ι)
/-- Modular-to-field `24`-block and `28`-block split Wedderburn lifting criterion modulo `61`. -/
theorem wedderburn_of_mod61 {D K : Type*} [CommRing D] [Field K]
    (f : D →+* ZMod 61) (ι : D →+* K) (hι : Injective ι)
    {aD bD cD wD : Dˣ} {mD dD jD : D}
    (sD : IsSelfConsistent aD bD cD wD mD dD) (hjD : jD ^ 2 + jD + 1 = 0)
    (ha : Units.map f aD = u61_1) (hb : Units.map f bD = u61_2) (hc : Units.map f cD = u61_3)
    (hw : Units.map f wD = u61_w) (hmu : f mD = 46) (hd : f dD = 29) (hj : f jD = 13) :
    let aK := Units.map ι aD; let bK := Units.map ι bD
    let cK := Units.map ι cD; let wK := Units.map ι wD
    Bijective (bmmMap24 aK bK cK (ι jD)) ∧
      Bijective (wedderburnMap28 aK bK cK wK (ι mD) (ι dD) (ι jD)) ∧
      Nonempty (CubicHeckeAlgebra K 4 aK bK cK ≃ₐ[K]
        ∀ t : Fin 24, Matrix (Fin (bmmDim24 t)) (Fin (bmmDim24 t)) K) ∧
      Nonempty (QuarticTangleAlgebra K 4 aK bK cK wK (ι mD) (ι dD) ≃ₐ[K]
        ∀ t : Fin 28, Matrix (Fin (wedDim28 t)) (Fin (wedDim28 t)) K) ∧
      Module.finrank K (CubicHeckeAlgebra K 4 aK bK cK) = 648 ∧
      Module.finrank K (QuarticTangleAlgebra K 4 aK bK cK wK (ι mD) (ι dD)) = 1096 := by sorry
/-- Split `28`-block Wedderburn-Artin decomposition of `T_4(𝔽_61)` at `(1, 2, 3), j = 13`. -/
theorem quarticTangle4_wedderburn28_F61 :
   Nonempty (QuarticTangleAlgebra (ZMod 61) 4 u61_1 u61_2 u61_3 u61_w 46 29 ≃ₐ[ZMod 61]
     ∀ t : Fin 28, Matrix (Fin (wedDim28 t)) (Fin (wedDim28 t)) (ZMod 61)) ∧
   Module.finrank (ZMod 61) (QuarticTangleAlgebra (ZMod 61) 4 u61_1 u61_2 u61_3 u61_w 46 29) =
     1096 := by sorry
/-- The Eisenstein integer ring `ℤ[ω] = ℤ[exp(2πi/3)]` as a subring of `ℂ`. -/
noncomputable abbrev EisensteinSubring : Subring ℂ :=
  (Algebra.adjoin ℤ ({Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)} : Set ℂ)).toSubring
/-- Cyclotomic field `ℚ(ω) = FractionRing ℤ[ω]` of characteristic zero. -/
abbrev CyclotomicQ3 := FractionRing EisensteinSubring
/-- Generic three-parameter polynomial ring `ℤ[ω][a, b, c]`. -/
abbrev GenericParamRing := MvPolynomial (Fin 3) EisensteinSubring
/-- Generic function field `ℚ(ω)(a, b, c)` over which `H_{4,3}` and `T_4` split completely. -/
abbrev GenericFuncField := FractionRing GenericParamRing
/-- Generic parameter `a = X 0` in `ℚ(ω)(a, b, c)ˣ`. -/
noncomputable def genUnit (i : Fin 3) : GenericFuncFieldˣ :=
 Units.mk0 (algebraMap GenericParamRing GenericFuncField (MvPolynomial.X i))
  (fun h => MvPolynomial.X_ne_zero i
   ((IsFractionRing.to_map_eq_zero_iff (K := GenericFuncField)).mp h))
/-- Generic canonical loop parameter `δ_gen = P_0((abc)³) / μ_can(a, b, c) ∈ ℚ(ω)(a, b, c)`. -/
noncomputable def genDelta : GenericFuncField :=
 let a := (genUnit 0 : GenericFuncField); let b := (genUnit 1 : GenericFuncField)
 let c := (genUnit 2 : GenericFuncField)
 cubicPoly a b c ((a * b * c) ^ 3) * (canonicalMu a b c)⁻¹
/-- Over `GenericFuncField = ℚ(ω)(a, b, c)`, `H₄(a, b, c)` and
`T₄(a, b, c, (a b c)³, μ, δ)` split as 24-block and 28-block matrix products
of dimensions `648` and `1096`. -/
theorem quarticTangle4_wedderburn28_generic :
   let a := genUnit 0; let b := genUnit 1; let c := genUnit 2
   let w := (a * b * c) ^ 3; let mu := canonicalMu (a : GenericFuncField) b c
   Nonempty (CubicHeckeAlgebra GenericFuncField 4 a b c ≃ₐ[GenericFuncField]
       ∀ t : Fin 24, Matrix (Fin (bmmDim24 t)) (Fin (bmmDim24 t)) GenericFuncField) ∧
     Nonempty (QuarticTangleAlgebra GenericFuncField 4 a b c w mu genDelta ≃ₐ[GenericFuncField]
       ∀ t : Fin 28, Matrix (Fin (wedDim28 t)) (Fin (wedDim28 t)) GenericFuncField) ∧
     IsSemisimpleRing (QuarticTangleAlgebra GenericFuncField 4 a b c w mu genDelta) ∧
     Module.finrank GenericFuncField (CubicHeckeAlgebra GenericFuncField 4 a b c) = 648 ∧
     Module.finrank GenericFuncField
       (QuarticTangleAlgebra GenericFuncField 4 a b c w mu genDelta) = 1096 := by sorry
/-- Characteristic-zero 28-block split Wedderburn-Artin decomposition over `ℚ(ω)`. -/
theorem quarticTangle4_wedderburn28_Q_omega :
   let a : CyclotomicQ3ˣ := 1; let b : CyclotomicQ3ˣ := Units.mk0 2 two_ne_zero
   let c : CyclotomicQ3ˣ := Units.mk0 3 three_ne_zero; let w : CyclotomicQ3ˣ := (a * b * c) ^ 3
   let mu : CyclotomicQ3 := 77760; let delta : CyclotomicQ3 := 326671 * (2592 : CyclotomicQ3)⁻¹
   Nonempty (QuarticTangleAlgebra CyclotomicQ3 4 a b c w mu delta ≃ₐ[CyclotomicQ3]
       ∀ t : Fin 28, Matrix (Fin (wedDim28 t)) (Fin (wedDim28 t)) CyclotomicQ3) ∧
     IsSemisimpleRing (QuarticTangleAlgebra CyclotomicQ3 4 a b c w mu delta) ∧
     Module.finrank CyclotomicQ3 (QuarticTangleAlgebra CyclotomicQ3 4 a b c w mu delta) =
      1096 := by sorry
/-- Three-variable integer polynomial ring `ℤ[a, b, c]` and its canonical polynomials `p = abc`,
`q = p s_2 - s_1`, and `P_1 = p^8 - s_1 p^5 + s_2 p^2 - 1` (`P_0(p³) = p P_1`, `μ_can = p⁴ q`). -/
abbrev IntParamPoly := MvPolynomial (Fin 3) ℤ
/-- Product `p = X 0 * X 1 * X 2 ∈ ℤ[a, b, c]`. -/
noncomputable def univProdP : IntParamPoly := MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2
/-- Primitive irreducible factor `q = p s_2 - s_1` of `canonicalMu = p⁴ q` in `ℤ[a, b, c]`. -/
noncomputable def univFactorQ : IntParamPoly :=
 let a : IntParamPoly := MvPolynomial.X 0; let b : IntParamPoly := MvPolynomial.X 1
 let c : IntParamPoly := MvPolynomial.X 2
 univProdP * sym2 a b c - sym1 a b c
/-- Reduced loop numerator `P_1 = p^8 - s_1 p^5 + s_2 p^2 - 1` satisfying `P_0(p³) = p P_1`. -/
noncomputable def univLoopNum : IntParamPoly :=
 let a : IntParamPoly := MvPolynomial.X 0; let b : IntParamPoly := MvPolynomial.X 1
 let c : IntParamPoly := MvPolynomial.X 2
 univProdP ^ 8 - sym1 a b c * univProdP ^ 5 + sym2 a b c * univProdP ^ 2 - 1
/-- Laurent polynomial base `ℤ[a^{±1}, b^{±1}, c^{±1}] = Localization.Away (X 0 * X 1 * X 2)`. -/
abbrev UnivBase := Localization.Away univProdP
/-- Defining linear polynomial `(p³ q) · δ - P_1` in `UnivBase[δ]`. -/
noncomputable def univRelPoly : Polynomial UnivBase :=
 Polynomial.C (algebraMap IntParamPoly UnivBase (univProdP ^ 3 * univFactorQ)) * Polynomial.X -
  Polynomial.C (algebraMap IntParamPoly UnivBase univLoopNum)
/-- The universal Reidemeister self-consistent base ring `UnivRing = ℤ[a^{±1}, b^{±1}, c^{±1}, δ]
/ ((abc)³ ((abc) s_2 - s_1) δ - P_1)`. -/
abbrev UnivRing := Polynomial UnivBase ⧸ Ideal.span ({univRelPoly} : Set (Polynomial UnivBase))
/-- Universal root units `a_U, b_U, c_U ∈ UnivRingˣ`. -/
noncomputable def univUnit (i : Fin 3) : UnivRingˣ :=
  let f : IntParamPoly →+* UnivRing :=
    (Ideal.Quotient.mk (Ideal.span {univRelPoly})).comp
      (Polynomial.C.comp (algebraMap IntParamPoly UnivBase))
  let uP : UnivRingˣ := Units.map
    ((Ideal.Quotient.mk (Ideal.span {univRelPoly})).comp
      (Polynomial.C : UnivBase →+* Polynomial UnivBase)).toMonoidHom
    (IsLocalization.map_units UnivBase
      (⟨univProdP, 1, pow_one univProdP⟩ : Submonoid.powers univProdP)).unit
  let mkU (x y : IntParamPoly) (h : x * y = univProdP) : UnivRingˣ :=
    let v : UnivRing := f y * ((uP⁻¹ : UnivRingˣ) : UnivRing)
    let hv : f x * v = 1 := (mul_assoc (f x) (f y) _).symm.trans
      ((congrArg (· * ((uP⁻¹ : UnivRingˣ) : UnivRing))
        ((map_mul f x y).symm.trans (congrArg f h))).trans uP.mul_inv)
    ⟨f x, v, hv, (mul_comm v (f x)).trans hv⟩
  match i with
 | 0 => mkU (MvPolynomial.X 0) (MvPolynomial.X 1 * MvPolynomial.X 2) (mul_assoc _ _ _).symm
 | 1 => mkU (MvPolynomial.X 1) (MvPolynomial.X 0 * MvPolynomial.X 2)
      ((mul_assoc _ _ _).symm.trans (congrArg (· * MvPolynomial.X 2) (mul_comm _ _)))
 | 2 => mkU (MvPolynomial.X 2) (MvPolynomial.X 0 * MvPolynomial.X 1) (mul_comm _ _)
/-- Universal loop parameter `δ_U ∈ UnivRing`. -/
noncomputable def univDelta : UnivRing := Ideal.Quotient.mk _ Polynomial.X
/-- Universal specialization map `UnivRing → R` attached to parameters `(a, b, c, δ)`. -/
noncomputable def univLift {R : Type*} [CommRing R] (a b c : Rˣ) (delta : R) : UnivRing → R :=
  let g0 : IntParamPoly →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) ![(a : R), b, c]
  @dite _ (IsUnit (g0 univProdP)) (Classical.propDecidable _)
    (fun hu =>
      let gX := Polynomial.eval₂RingHom (IsLocalization.Away.lift univProdP hu) delta
      @dite _ (∀ p ∈ Ideal.span ({univRelPoly} : Set (Polynomial UnivBase)), gX p = 0)
        (Classical.propDecidable _)
        (fun hr => Ideal.Quotient.lift (Ideal.span {univRelPoly}) gX hr) (fun _ => 0))
    (fun _ => 0)
/-- Injectivity of the generic universal specialization `univLift : UnivRing → ℚ(ω)(a, b, c)`. -/
theorem univLift_gen_injective :
    Injective (univLift (genUnit 0) (genUnit 1) (genUnit 2) genDelta) ∧
      ∃ φ : UnivRing →+* GenericFuncField,
        (∀ x, φ x = univLift (genUnit 0) (genUnit 1) (genUnit 2) genDelta x) ∧ Injective φ := by
  sorry
/-- Universal free basis theorem for `T_4(R)` (`rank = 1096`). -/
theorem quarticTangle4_free_basis (R : Type*) [CommRing R] {a b c w : Rˣ} {mu delta : R}
   (hSC : IsSelfConsistent a b c w mu delta) :
   LinearIndependent R (tangleBasis1096 R a b c w mu delta) ∧
     span R (Set.range (tangleBasis1096 R a b c w mu delta)) = ⊤ ∧
     Module.Free R (QuarticTangleAlgebra R 4 a b c w mu delta) ∧
     (Nontrivial R → Module.finrank R (QuarticTangleAlgebra R 4 a b c w mu delta) = 1096) := by
  sorry
/-- Universal free bases of ranks `1, 4, 40, 1096` for `T_1, T_2, T_3,
 T_4` over any self-consistent ring. -/
theorem quarticTangle_free_bases_le_four (R : Type*) [CommRing R] {a b c w : Rˣ} {mu delta : R}
   (hSC : IsSelfConsistent a b c w mu delta) :
   Nonempty (Module.Basis (Fin 1) R (QuarticTangleAlgebra R 1 a b c w mu delta)) ∧
     Nonempty (Module.Basis (Fin 4) R (QuarticTangleAlgebra R 2 a b c w mu delta)) ∧
     Nonempty (Module.Basis (Fin 40) R (QuarticTangleAlgebra R 3 a b c w mu delta)) ∧
     Nonempty (Module.Basis (Fin 1096) R (QuarticTangleAlgebra R 4 a b c w mu delta)) ∧
     LinearIndependent R (cupRight3Basis R a b c w mu delta) := by sorry
/-- Universal free bases of Marin's ranks `1, 3, 24, 648` for `H_{1,3}, H_{2,3}, H_{3,3},
 H_{4,3}`. -/
theorem cubicHecke_free_bases_le_four (R : Type*) [CommRing R] (a b c : Rˣ) :
   Nonempty (Module.Basis (Fin 1) R (CubicHeckeAlgebra R 1 a b c)) ∧
     Nonempty (Module.Basis (Fin 3) R (CubicHeckeAlgebra R 2 a b c)) ∧
     Nonempty (Module.Basis (Fin 24) R (CubicHeckeAlgebra R 3 a b c)) ∧
     Nonempty (Module.Basis (Fin 648) R (CubicHeckeAlgebra R 4 a b c)) := by sorry
/-- Theorem 1 (Reidemeister self-consistency iff). -/
theorem reidemeister_selfConsistency_iff {R : Type*} [CommRing R] [Nontrivial R]
  {a b c w : Rˣ} {mu delta : R} :
  LinearIndependent R (cupRight3Basis R a b c w mu delta) ↔
   IsSelfConsistent a b c w mu delta := by sorry
/-- Universal dimension bounds and exact top-dimension dichotomy over EVERY field `K`. -/
theorem quarticTangle4_finrank_bounds_and_iff (K : Type*) [Field K]
   (a b c w : Kˣ) (mu delta : K) :
   (24 ≤ Module.finrank K (QuarticTangleAlgebra K 3 a b c w mu delta) ∧
     Module.finrank K (QuarticTangleAlgebra K 3 a b c w mu delta) ≤ 40) ∧
   (648 ≤ Module.finrank K (QuarticTangleAlgebra K 4 a b c w mu delta) ∧
     Module.finrank K (QuarticTangleAlgebra K 4 a b c w mu delta) ≤ 1096) ∧
   (Module.finrank K (QuarticTangleAlgebra K 4 a b c w mu delta) = 1096 ↔
     IsSelfConsistent a b c w mu delta) ∧
   (Module.finrank K (QuarticTangleAlgebra K 3 a b c w mu delta) = 40 ↔
     IsSelfConsistent a b c w mu delta) ∧
   (Module.finrank K (cupRight3Submodule K a b c w mu delta) = 4 ↔
     IsSelfConsistent a b c w mu delta) := by sorry
/-- Cellular filtration free ranks and unique `4`-strand link-closure invariant `cl_4`. -/
theorem quarticTangle4_filtration_and_closure (R : Type*) [CommRing R] [Nontrivial R]
   {a b c w : Rˣ} {mu delta : R} (hSC : IsSelfConsistent a b c w mu delta) :
   let I0 := span R (Set.range (doubleCup4Basis R a b c w mu delta))
   let I1 := span R (Set.range (cupIdeal4Basis R a b c w mu delta))
   let e02 := τ R 4 a b c w mu delta 0 * τ R 4 a b c w mu delta 2
   Nonempty (Module.Basis (Fin 16) R I0) ∧
     Nonempty (Module.Basis (Fin 448) R I1) ∧
     I1 = LinearMap.ker (toCubicHecke (R := R) (n := 4) (a := a) (b := b) (c := c)
       (w := w) (mu := mu) (delta := delta)) ∧
     ∃! cl : QuarticTangleAlgebra R 4 a b c w mu delta →ₗ[R] R,
       (∀ x, e02 * x * e02 = cl x • e02) := by sorry
/-- Theorem 3a (Universal `E_7` radical drop and non-semisimplicity of `T_4(K)`). -/
theorem e7_hypersurface_radical_and_nonsemisimple (K : Type*) [Field K]
   {a b c w : Kˣ} {mu delta : K} (hSC : IsSelfConsistent a b c w mu delta)
   (he7 : (a : K) * (b : K) ^ 3 = -1) (hb4 : (b : K) ^ 4 ≠ 1) (hbc : (b : K) + c ≠ 0)
   (hmu : mu ≠ 0) :
   Module.finrank K (QuarticTangleAlgebra K 4 a b c w mu delta) = 1096 ∧
     (gramW12 a b c w mu delta a).rank ≤ 10 ∧
     ((c : K) ≠ a → (gramW12 a b c w mu delta c).rank ≤ 9) ∧
     ¬ IsSemisimpleRing (QuarticTangleAlgebra K 4 a b c w mu delta) := by sorry
/-- Invertible parameter `a = 23` in `(ZMod 37)ˣ` with `a b³ = -1`. -/
def u37_a : (ZMod 37)ˣ := ⟨23, 29, rfl, rfl⟩
/-- Invertible parameter `b = 2` in `(ZMod 37)ˣ` on the `E₇` hypersurface. -/
def u37_b : (ZMod 37)ˣ := ⟨2, 19, rfl, rfl⟩
/-- Invertible parameter `c = 3` in `(ZMod 37)ˣ` on the `E₇` hypersurface. -/
def u37_c : (ZMod 37)ˣ := ⟨3, 25, rfl, rfl⟩
/-- Invertible framing `w = (a b c)³ = 10` in `(ZMod 37)ˣ` at `(23, 2, 3)`. -/
def u37_w : (ZMod 37)ˣ := ⟨36, 36, rfl, rfl⟩
/-- Generic `E_7` function field `ℚ(b, c) = FractionRing (MvPolynomial (Fin 2) ℤ)`. -/
abbrev E7FuncField := FractionRing (MvPolynomial (Fin 2) ℤ)
/-- Generic `E_7` coordinate units `b = X 0`, `c = X 1` in `ℚ(b, c)ˣ`. -/
noncomputable def e7GenUnit (i : Fin 2) : E7FuncFieldˣ :=
 Units.mk0 (algebraMap (MvPolynomial (Fin 2) ℤ) E7FuncField (MvPolynomial.X i))
  (fun h => MvPolynomial.X_ne_zero i
   ((IsFractionRing.to_map_eq_zero_iff (K := E7FuncField)).mp h))
/-- Theorem 3b (Exact Gram-rank pattern `(10, 12, 9, 4)` on the `E_7` hypersurface). -/
theorem e7_hypersurface_exact_gram_ranks :
   (IsSelfConsistent u37_a u37_b u37_c u37_w (15 : ZMod 37) (3 : ZMod 37) ∧
     (gramW12 u37_a u37_b u37_c u37_w (15 : ZMod 37) 3 u37_a).rank = 10 ∧
     (gramW12 u37_a u37_b u37_c u37_w (15 : ZMod 37) 3 u37_b).rank = 12 ∧
     (gramW12 u37_a u37_b u37_c u37_w (15 : ZMod 37) 3 u37_c).rank = 9 ∧
     (gramM0 u37_a u37_b u37_c u37_w (15 : ZMod 37) 3).rank = 4 ∧
     ¬ IsSemisimpleRing (QuarticTangleAlgebra (ZMod 37) 4 u37_a u37_b u37_c u37_w 15 3)) ∧
   (∃ (a b c w : ℚˣ) (mu delta : ℚ), IsSelfConsistent a b c w mu delta ∧
     (a : ℚ) * (b : ℚ) ^ 3 = -1 ∧
     Module.finrank ℚ (QuarticTangleAlgebra ℚ 4 a b c w mu delta) = 1096 ∧
     (gramW12 a b c w mu delta a).rank = 10 ∧
     (gramW12 a b c w mu delta b).rank = 12 ∧
     (gramW12 a b c w mu delta c).rank = 9 ∧
     (gramM0 a b c w mu delta).rank = 4 ∧ 10 ^ 2 + 12 ^ 2 + 9 ^ 2 + 4 ^ 2 = 341 ∧
     ¬ IsSemisimpleRing (QuarticTangleAlgebra ℚ 4 a b c w mu delta)) ∧
   (let b := e7GenUnit 0; let c := e7GenUnit 1; let a := -(b⁻¹ ^ 3)
    let w := (a * b * c) ^ 3; let mu := canonicalMu (a : E7FuncField) b c
    ∃ delta : E7FuncField, IsSelfConsistent a b c w mu delta ∧
      (a : E7FuncField) * (b : E7FuncField) ^ 3 = -1 ∧
      Module.finrank E7FuncField (QuarticTangleAlgebra E7FuncField 4 a b c w mu delta) = 1096 ∧
      (gramW12 a b c w mu delta a).rank = 10 ∧
      (gramW12 a b c w mu delta b).rank = 12 ∧
      (gramW12 a b c w mu delta c).rank = 9 ∧
      (gramM0 a b c w mu delta).rank = 4 ∧
      ¬ IsSemisimpleRing (QuarticTangleAlgebra E7FuncField 4 a b c w mu delta)) := by sorry
/-- Canonical loop function `δ_E7(m, u)` along `(a, b, c) = (u³, -u⁻¹, u⁻ᵐ)` (`a b³ = -1`). -/
noncomputable def e7SubexceptionalDelta (m : ℤ) (u : ℝ) : ℝ :=
 let a : ℝ := u ^ (3 : ℤ); let b : ℝ := -(u ^ (-1 : ℤ)); let c : ℝ := u ^ (-m)
 cubicPoly a b c ((a * b * c) ^ 3) / canonicalMu a b c
/-- Canonical loop function `δ_{3/2}(v)` along spin-`3/2` `(a, b, c) = (v⁹, -v⁻³, v⁻¹¹)`. -/
noncomputable def spinThreeHalfDelta (v : ℝ) : ℝ :=
 let a : ℝ := v ^ (9 : ℤ); let b : ℝ := -(v ^ (-3 : ℤ)); let c : ℝ := v ^ (-11 : ℤ)
 cubicPoly a b c ((a * b * c) ^ 3) / canonicalMu a b c
/-- Theorem 3c (Exact `E_7` subexceptional limit `7 - 3m` and spin-`3/2` limit `-4`). -/
theorem e7_subexceptional_classical_limit :
   (∀ m : ℤ, Filter.Tendsto (e7SubexceptionalDelta m)
     (nhdsWithin (1 : ℝ) ({1}ᶜ)) (nhds (7 - 3 * (m : ℝ)))) ∧
   ([3, 5, 7, 9, 13, 21].map (fun m : ℤ => 7 - 3 * m) = [-2, -8, -14, -20, -32, -56]) ∧
   Filter.Tendsto spinThreeHalfDelta (nhdsWithin (1 : ℝ) ({1}ᶜ)) (nhds (-4 : ℝ)) := by sorry
/-- Normal subgroup relations presenting Coxeter's truncated braid group `B_n / ⟨σ_i^d = 1⟩` as a
quotient of `FreeGroup (Fin (n - 1))`. -/
inductive CoxeterBraidRel (n d : ℕ) : FreeGroup (Fin (n - 1)) → Prop
 | far {i j : Fin (n - 1)} (h : i.1 + 2 ≤ j.1) :
     CoxeterBraidRel n d
       (FreeGroup.of i * FreeGroup.of j * (FreeGroup.of i)⁻¹ * (FreeGroup.of j)⁻¹)
 | braid {i j : Fin (n - 1)} (h : j.1 = i.1 + 1) :
     CoxeterBraidRel n d (FreeGroup.of i * FreeGroup.of j * FreeGroup.of i *
       (FreeGroup.of j)⁻¹ * (FreeGroup.of i)⁻¹ * (FreeGroup.of j)⁻¹)
 | pow (i : Fin (n - 1)) : CoxeterBraidRel n d ((FreeGroup.of i) ^ d)
/-- Coxeter's factor group `B_n / ⟨σ_i^d = 1⟩` (Coxeter 1957). -/
abbrev CoxeterBraidGroup (n d : ℕ) :=
 FreeGroup (Fin (n - 1)) ⧸ Subgroup.normalClosure (Set.ofPred (CoxeterBraidRel n d))
/-- Defining relations of the general degree-`k` tangle algebra `T_{n, k}` (`k = m + 1`, with `m`
invertible root parameters `roots`). -/
def IsDegreeKTangleRelPair {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {n m : ℕ}
    (roots : Fin m → Rˣ) (w : Rˣ) (mu delta : R) (s si t : Fin (n - 1) → A) (x y : A) : Prop :=
  (∃ i, (x = s i * si i ∧ y = 1) ∨ (x = si i * s i ∧ y = 1) ∨
    (x = t i * t i ∧ y = delta • t i) ∨ (x = s i * t i ∧ y = (w : R) • t i) ∨
    (x = t i * s i ∧ y = (w : R) • t i) ∨
    (x = ((List.finRange m).map fun r => s i - algebraMap R A (roots r : R)).prod ∧
      y = mu • t i)) ∨
  (∃ i j : Fin (n - 1),
    (i.1 + 2 ≤ j.1 ∧ ((x = s i * s j ∧ y = s j * s i) ∨ (x = t i * t j ∧ y = t j * t i))) ∨
    (j.1 = i.1 + 1 ∧ x = s i * s j * s i ∧ y = s j * s i * s j) ∨
    (FarIdx i j ∧ x = s i * t j ∧ y = t j * s i) ∨
    (AdjIdx i j ∧ ((x = t i * t j * t i ∧ y = t i) ∨
      (x = t i * s j * t i ∧ y = ((w⁻¹ : Rˣ) : R) • t i) ∨
      (x = t i * si j * t i ∧ y = (w : R) • t i) ∨
      (x = t i * t j * s i ∧ y = t i * si j) ∨ (x = t i * t j * si i ∧ y = t i * s j) ∨
      (x = s i * t j * t i ∧ y = si j * t i) ∨ (x = si i * t j * t i ∧ y = s j * t i) ∨
      (x = s i * s j * t i ∧ y = t j * s i * s j) ∨
      (x = si i * si j * t i ∧ y = t j * si i * si j))))
/-- Defining relations of the degree-`k` (`k = m + 1`) `n`-strand braid-tangle algebra. -/
inductive DegreeKTangleRel (R : Type*) [CommRing R] (n m : ℕ) (roots : Fin m → Rˣ) (w : Rˣ)
    (mu delta : R) (x y : FreeAlgebra R (TangleGen n)) : Prop
 | mk : IsDegreeKTangleRelPair roots w mu delta (fun i => FreeAlgebra.ι R (.σ i))
      (fun i => FreeAlgebra.ι R (.σInv i)) (fun i => FreeAlgebra.ι R (.τ i)) x y →
      DegreeKTangleRel R n m roots w mu delta x y
/-- General degree-`k` (`k = m + 1`) tangle algebra on `n` strands over `R`. -/
abbrev DegreeKTangleAlgebra (R : Type*) [CommRing R] (n m : ℕ) (roots : Fin m → Rˣ) (w : Rˣ)
  (mu delta : R) :=
 RingQuot (DegreeKTangleRel R n m roots w mu delta)
/-- The `i`-th cup-cap generator `τ_i` in `DegreeKTangleAlgebra`. -/
def degreeK_τ (R : Type*) [CommRing R] (n m : ℕ) (roots : Fin m → Rˣ) (w : Rˣ) (mu delta : R)
  (i : Fin (n - 1)) : DegreeKTangleAlgebra R n m roots w mu delta :=
 mkAlgHom R _ (ι R (.τ i))
/-- Theorem 4a (Coxeter's braid quotient infiniteness theorem, 1957). -/
theorem coxeter_braid_infinite_above_threshold (n d : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d)
   (hth : (n : ℚ)⁻¹ + (d : ℚ)⁻¹ ≤ 2⁻¹) :
   ∃ g : CoxeterBraidGroup n d, Injective (fun r : ℕ => g ^ r) := by sorry
/-- Above `1/n + 1/(k - 1) ≤ 1/2`,
 the degree-`k` tangle algebra admits infinite-dimensional specializations with `τ_i ≠ 0`. -/
theorem degreeKTangle_infinite_above_shifted_threshold (n k : ℕ) (hn : 2 ≤ n) (hk : 4 ≤ k)
   (hth : (n : ℚ)⁻¹ + ((k - 1 : ℕ) : ℚ)⁻¹ ≤ 2⁻¹) :
   ∃ (roots : Fin (k - 1) → ℂˣ) (w : ℂˣ) (mu delta : ℂ),
     Injective roots ∧
       (∀ i : Fin (n - 1), degreeK_τ ℂ n (k - 1) roots w mu delta i ≠ 0) ∧
       ¬ Module.Finite ℂ (DegreeKTangleAlgebra ℂ n (k - 1) roots w mu delta) := by sorry
/-- For every `n ≥ 6`,
 both a complex self-consistent `E_7` specialization with `τ_i ≠ 0` and the universal `T_n` are not
 finitely generated modules. -/
theorem quarticTangle_infinite_ge_six (n : ℕ) (hn : 6 ≤ n) :
   (∃ (a b c w : ℂˣ) (mu delta : ℂ), IsSelfConsistent a b c w mu delta ∧
       (a : ℂ) * (b : ℂ) ^ 3 = -1 ∧
       (a : ℂ) ≠ b ∧ (b : ℂ) ≠ c ∧ (a : ℂ) ≠ c ∧
       (∀ i : Fin (n - 1), τ ℂ n a b c w mu delta i ≠ 0) ∧
       ¬ Module.Finite ℂ (QuarticTangleAlgebra ℂ n a b c w mu delta)) ∧
   (let _ : CommRing UnivRing := Ideal.Quotient.commRing _
    let aU := univUnit 0; let bU := univUnit 1; let cU := univUnit 2
    ¬ Module.Finite UnivRing (QuarticTangleAlgebra UnivRing n aU bU cU ((aU * bU * cU) ^ 3)
        (canonicalMu (aU : UnivRing) bU cU) univDelta)) := by sorry
end

end Mathoverflow413581

end
