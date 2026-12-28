import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Bounds.Defs

def sipForward {n m : ℕ} (parent : Fin n → Fin m) (i j : Fin n) : Prop :=
  i.val < m ∧ ((j.val < m ∧ i.val + 1 = j.val) ∨
    (m ≤ j.val ∧ (parent j).val = i.val))

def sipConductance {n m : ℕ} (parent : Fin n → Fin m)
    (c : Fin n → Fin n → ℝ) : Prop :=
  ∀ i j, c i j = c j i ∧ 0 ≤ c i j ∧
    (0 < c i j ↔ sipForward parent i j ∨ sipForward parent j i)

noncomputable def sipOne {n : ℕ} (c : Fin n → Fin n → ℝ)
    (a f : Fin n → ℝ) (x : Fin n) : ℝ :=
  ∑ z, c x z * a z * (f x - f z)

noncomputable def sipTwo {n : ℕ} (c : Fin n → Fin n → ℝ)
    (a : Fin n → ℝ) (g : Fin n → Fin n → ℝ) (x y : Fin n) : ℝ :=
  (∑ z, c x z * (a z + if z = y then 1 else 0) * (g x y - g z y)) +
  (∑ z, c y z * (a z + if z = x then 1 else 0) * (g x y - g x z))

def sipOneSpectrum {n : ℕ} (c : Fin n → Fin n → ℝ) (a : Fin n → ℝ) : Set ℝ :=
  {r | 0 < r ∧ ∃ f : Fin n → ℝ, (∃ x, f x ≠ 0) ∧
    ∀ x, sipOne c a f x = r * f x}

def sipTwoSpectrum {n : ℕ} (c : Fin n → Fin n → ℝ) (a : Fin n → ℝ) : Set ℝ :=
  {r | 0 < r ∧ ∃ g : Fin n → Fin n → ℝ, (∀ x y, g x y = g y x) ∧
    (∃ x y, g x y ≠ 0) ∧ ∀ x y, sipTwo c a g x y = r * g x y}

def wishpool_target_prop : Prop :=
  ∀ n m : ℕ, 2 ≤ n → 1 ≤ m → m ≤ n →
    ∀ parent : Fin n → Fin m, ∀ c : Fin n → Fin n → ℝ,
    sipConductance parent c → ∀ a : Fin n → ℝ, (∀ x, 0 < a x) →
    ∃ r : ℝ, IsLeast (sipTwoSpectrum c a) r ∧ IsLeast (sipOneSpectrum c a) r
