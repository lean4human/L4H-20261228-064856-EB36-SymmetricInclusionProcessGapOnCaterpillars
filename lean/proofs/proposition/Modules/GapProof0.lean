import Mathlib
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic
import Target

def Caterpillar.GapClaim : Prop :=
  ∀ n m : ℕ, 2 ≤ n → 1 ≤ m → m ≤ n →
    ∀ parent : Fin n → Fin m, ∀ c : Fin n → Fin n → ℝ,
    sipConductance parent c → ∀ a : Fin n → ℝ, (∀ x, 0 < a x) →
    ∃ r : ℝ, IsLeast (sipTwoSpectrum c a) r ∧ IsLeast (sipOneSpectrum c a) r


namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m}
  {c : Fin n → Fin n → ℝ} {a : Fin n → ℝ}

lemma move (x y : Fin n) (f : Fin n → ℝ) :
    (∑ z, c x z * (a z + if z = y then 1 else 0) * (f x - f z)) =
      sipOne c a f x + c x y * (f x - f y) := by
  simp only [mul_add,add_mul,sum_add_distrib,sipOne,mul_ite,mul_one,mul_zero,
    ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]

lemma lift_eq (hc : sipConductance parent c) (f : Fin n → ℝ) (x y : Fin n) :
    sipTwo c a (fun i j => f i + f j) x y = sipOne c a f x + sipOne c a f y := by
  unfold sipTwo
  simp only [add_sub_add_right_eq_sub,add_sub_add_left_eq_sub]
  rw [move,move,(hc y x).1]
  ring

theorem inclusion (hc : sipConductance parent c) : sipOneSpectrum c a ⊆ sipTwoSpectrum c a := by
  rintro r ⟨hr,f,⟨x,hx⟩,hf⟩
  refine ⟨hr,fun i j => f i + f j,fun i j => add_comm _ _,⟨x,x,?_⟩,?_⟩
  · dsimp
    exact fun h => hx (by linarith)
  · intro i j
    rw [lift_eq hc,hf,hf,mul_add]
end Caterpillar

namespace Caterpillar
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}

lemma connected (h : m ≤ n) (hc : sipConductance parent c)
    (f : Fin n → ℝ) (he : ∀ i j, 0 < c i j → f i = f j) (x y : Fin n) : f x = f y := by
  obtain _ | N := n
  · exact Fin.elim0 x
  let o : Fin (N+1) := ⟨0, by omega⟩
  have path (i : Fin (N+1)) (hi : i.val < m) : f i = f o := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      refine Eq.trans (he _ i.castSucc ?_) (ih (by simp at *; omega))
      rw [(hc _ _).2.2]
      right
      unfold sipForward
      simp at *
      omega
  have all (i : Fin (N+1)) : f i = f o := by
    by_cases hi : i.val < m
    · exact path i hi
    let j : Fin (N+1) := ⟨(parent i).val,lt_of_lt_of_le (parent i).isLt h⟩
    refine Eq.trans (he _ j ?_) (path j (parent i).isLt)
    rw [(hc _ _).2.2]
    exact Or.inr ⟨(parent i).isLt,Or.inr ⟨le_of_not_gt hi,rfl⟩⟩
  exact (all x).trans (all y).symm
end Caterpillar

namespace Caterpillar
open Finset Matrix
variable {n m : ℕ} {parent : Fin n → Fin m}
  {c : Fin n → Fin n → ℝ} {a : Fin n → ℝ}

noncomputable def sym (c : Fin n → Fin n → ℝ) (a : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (if i=j then ∑ k, c i k * a k else 0) -
    c i j * Real.sqrt (a i) * Real.sqrt (a j)

lemma hermitian (hc : sipConductance parent c) (a : Fin n → ℝ) :
    (sym c a).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply,sym,of_apply,star_trivial]
  by_cases e : i=j
  · subst j; rfl
  rw [ite_eq_right e,ite_eq_right (Ne.symm e),(hc j i).1]
  ring

lemma symAction (ha : ∀ i, 0 < a i) (c : Fin n → Fin n → ℝ)
    (f : Fin n → ℝ) (i : Fin n) :
    ((sym c a).mulVec (fun j => Real.sqrt (a j) * f j)) i =
      Real.sqrt (a i) * sipOne c a f i := by
  simp only [mulVec_apply,dotProduct,Matrix.row,sym,of_apply,sub_mul,ite_mul,zero_mul,
    sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,sipOne,sum_mul,mul_sum]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  linear_combination -c i j * Real.sqrt (a i) * f j * Real.sq_sqrt (ha j).le
end Caterpillar

namespace Caterpillar
open Finset Matrix
variable {n m : ℕ} {parent : Fin n → Fin m}
  {c : Fin n → Fin n → ℝ} {a : Fin n → ℝ}

lemma finite_one (ha : ∀ i, 0 < a i) (c : Fin n → Fin n → ℝ) :
    (sipOneSpectrum c a).Finite := by
  apply (Module.End.finite_hasEigenvalue (Matrix.toLin' (sym c a))).subset
  rintro r ⟨_,f,⟨x,hx⟩,he⟩
  apply Module.End.hasEigenvalue_of_hasEigenvector (x:=fun i => Real.sqrt (a i) * f i)
  rw [Module.End.hasEigenvector_iff,Module.End.mem_eigenspace_iff]
  constructor
  · funext i
    rw [Matrix.toLin'_apply,symAction ha,he,Pi.smul_apply,smul_eq_mul]
    ring
  · intro h
    exact mul_ne_zero (Real.sqrt_pos.mpr (ha x)).ne' hx (congrFun h x)

lemma positive_trace (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hc : sipConductance parent c) (ha : ∀ i, 0 < a i) :
    0 < (sym c a).trace := by
  have diag (i : Fin n) : sym c a i i = ∑ j, c i j * a j := by
    have e : c i i = 0 := by
      have h := hc i i
      have p := (parent i).isLt
      have t : ¬ 0 < c i i := by
        rw [h.2.2]
        unfold sipForward
        omega
      exact le_antisymm (le_of_not_gt t) h.2.1
    simp [sym,e]
  have e : 0 < c ⟨0,by omega⟩ ⟨1,by omega⟩ := by
    rw [(hc _ _).2.2]
    left
    unfold sipForward
    dsimp
    have := (parent ⟨1,by omega⟩).isLt
    omega
  simp only [Matrix.trace,Matrix.diag_apply,diag]
  have pos (i j : Fin n) : 0 ≤ c i j * a j := mul_nonneg (hc i j).2.1 (ha j).le
  exact sum_pos' (fun i _ => sum_nonneg (fun j _ => pos i j))
    ⟨⟨0,by omega⟩,mem_univ _,sum_pos' (fun j _ => pos _ j)
      ⟨⟨1,by omega⟩,mem_univ _,mul_pos e (ha _)⟩⟩
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m}
  {c : Fin n → Fin n → ℝ} {a : Fin n → ℝ}
  {g : Fin n → Fin n → ℝ}

noncomputable def marginal (a : Fin n → ℝ) (g : Fin n → Fin n → ℝ) (x : Fin n) :=
  (∑ y, a y * g x y) + g x x

lemma separate (x y : Fin n) :
    sipTwo c a g x y =
      sipOne c a (fun z => g z y) x + c x y * (g x y - g y y) +
      (sipOne c a (g x) y + c y x * (g x y - g x x)) := by
  unfold sipTwo sipOne
  simp only [mul_add,add_mul,sum_add_distrib,mul_ite,mul_one,mul_zero,
    ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]

lemma invariant (hc : sipConductance parent c) (a f : Fin n → ℝ) :
    (∑ y, a y * sipOne c a f y) = 0 := by
  unfold sipOne
  simp only [mul_sum]
  have neg : (∑ y, ∑ z, a y * (c y z * a z * (f y - f z))) =
      -∑ y, ∑ z, a y * (c y z * a z * (f y - f z)) := by
    conv => lhs; rw [sum_comm]
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro y _
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro z _
    rw [(hc z y).1]
    ring
  linarith

lemma diagonal_eq (hg : ∀ i j, g i j = g j i) (x : Fin n) :
    sipTwo c a g x x = 2 * sipOne c a (g x) x := by
  rw [separate,show (fun z => g z x) = g x by funext z; exact hg z x]
  ring

lemma projection (hc : sipConductance parent c) (hg : ∀ i j, g i j = g j i)
    (x : Fin n) :
    marginal a (sipTwo c a g) x = sipOne c a (marginal a g) x := by
  unfold marginal
  rw [diagonal_eq hg]
  simp only [separate,mul_add,sum_add_distrib,invariant hc]
  unfold sipOne
  simp only [mul_sum,add_sub_add_comm,← sum_sub_distrib]
  rw [sum_comm (f:=fun y z => a y * (c x z * a z * (g x y - g z y)))]
  simp only [mul_add,mul_sum,sum_add_distrib,zero_add]
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  rw [(hc y x).1]
  have e : (∑ z, a z * (c x y * a y * (g x z - g y z))) =
      ∑ z, c x y * a y * (a z * g x z - a z * g y z) := by
    apply sum_congr rfl
    intro z _
    ring
  rw [e]
  ring
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m}
  {c : Fin n → Fin n → ℝ} {a : Fin n → ℝ}
  {g : Fin n → Fin n → ℝ}

lemma marginal_eigen (hc : sipConductance parent c) (hg : ∀ i j, g i j = g j i)
    {r : ℝ} (he : ∀ x y, sipTwo c a g x y = r * g x y) (x : Fin n) :
    sipOne c a (marginal a g) x = r * marginal a g x := by
  rw [← projection hc hg]
  unfold marginal
  simp only [he,mul_add,mul_sum]
  congr 1
  apply sum_congr rfl
  intro y _
  ring

def ResidualBound (c : Fin n → Fin n → ℝ) (a : Fin n → ℝ) (l : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ g : Fin n → Fin n → ℝ, (∀ x y, g x y = g y x) →
    (∃ x y, g x y ≠ 0) → (∀ x y, sipTwo c a g x y = r * g x y) →
    (∀ x, marginal a g x = 0) → l ≤ r

lemma gap_reduction (hc : sipConductance parent c)
    {l : ℝ} (hl : IsLeast (sipOneSpectrum c a) l) (hr : ResidualBound c a l) :
    IsLeast (sipTwoSpectrum c a) l := by
  refine ⟨inclusion hc hl.1,?_⟩
  rintro r ⟨h,g,hg,hn,he⟩
  by_cases hz : ∀ x, marginal a g x = 0
  · exact hr r h g hg hn he hz
  push Not at hz
  exact hl.2 ⟨h,marginal a g,hz,marginal_eigen hc hg he⟩
end Caterpillar

namespace Caterpillar
open Finset Matrix
variable {n m : ℕ} {parent : Fin n → Fin m}
  {c : Fin n → Fin n → ℝ} {a : Fin n → ℝ}

lemma exists_one (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hc : sipConductance parent c) (ha : ∀ i, 0 < a i) :
    (sipOneSpectrum c a).Nonempty := by
  have h := hermitian hc a
  have pos := positive_trace hn hm hc ha
  rw [h.trace_eq_sum_eigenvalues] at pos
  have e : ∃ i, 0 < h.eigenvalues i := by
    by_contra! he
    exact (not_le_of_gt pos) (sum_nonpos (fun i _ => by simpa using he i))
  obtain ⟨i,hi⟩ := e
  let u := (h.eigenvectorBasis i).ofLp
  let f := fun j => u j / Real.sqrt (a j)
  have nz (j) := (Real.sqrt_pos.mpr (ha j)).ne'
  have eq : (fun j => Real.sqrt (a j)*f j) = u := by
    funext j
    exact mul_div_cancel₀ _ (nz j)
  refine ⟨_,hi,f,?_,?_⟩
  · by_contra! z
    apply h.eigenvectorBasis.orthonormal.ne_zero i
    ext j
    change u j = 0
    rw [← eq]
    simp [z]
  · intro x
    have q := congrFun (h.mulVec_eigenvectorBasis i) x
    change (sym c a).mulVec u x = h.eigenvalues i * u x at q
    rw [← eq,symAction ha] at q
    apply mul_left_cancel₀ (nz x)
    rw [q]
    ring

theorem least_one (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hc : sipConductance parent c) (ha : ∀ i, 0 < a i) :
    ∃ l, IsLeast (sipOneSpectrum c a) l := by
  let f := finite_one ha c
  have ne : f.toFinset.Nonempty := by simpa using exists_one hn hm hc ha
  refine ⟨_,f.mem_toFinset.mp (min'_mem _ ne),?_⟩
  intro x hx
  exact min'_le _ _ (f.mem_toFinset.mpr hx)
end Caterpillar

namespace Caterpillar
variable {n m : ℕ} {parent : Fin n → Fin m}
  {c : Fin n → Fin n → ℝ} {a : Fin n → ℝ}
  {g : Fin n → Fin n → ℝ}

noncomputable def hollow (g : Fin n → Fin n → ℝ) (x y : Fin n) :=
  g x y - (g x x + g y y)/2

lemma hollow_ne (ha : ∀ i, 0 < a i) (hn : ∃ x y, g x y ≠ 0)
    (hz : ∀ x, marginal a g x = 0) : ∃ x y, hollow g x y ≠ 0 := by
  by_contra! h
  have e (x y) : g x y = (g x x + g y y)/2 := sub_eq_zero.mp (h x y)
  have nn : 0 ≤ ∑ i, a i := Finset.sum_nonneg (fun i _ => (ha i).le)
  have same (x y) : g x x = g y y := by
    have t := sub_eq_zero.mpr ((hz x).trans (hz y).symm)
    unfold marginal at t
    rw [add_sub_add_comm,← Finset.sum_sub_distrib] at t
    have r (i) : a i * g x i - a i * g y i = a i * ((g x x-g y y)/2) := by
      linear_combination a i * e x i - a i * e y i
    simp only [r,← Finset.sum_mul] at t
    have pos : 0 < (∑ i, a i) + 2 := by linarith only [nn]
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show ((∑ i, a i)+2)*(g x x-g y y)=0 by
      linear_combination 2*t)).resolve_left pos.ne'
  obtain ⟨x,y,hxy⟩ := hn
  have u (i) : g x i = g x x := by linarith only [e x i,same x i]
  have t := hz x
  unfold marginal at t
  simp only [u,← Finset.sum_mul] at t
  have pos : 0 < (∑ i, a i) + 1 := by linarith only [nn]
  rw [u] at hxy
  exact mul_ne_zero pos.ne' hxy (by linear_combination t)
end Caterpillar

namespace Caterpillar
open Finset
variable {n : ℕ} {l : ℝ}

def OneIneq (c : Fin n → Fin n → ℝ) (a : Fin n → ℝ) (l : ℝ) : Prop :=
  ∀ f : Fin n → ℝ, l*((∑ x, a x)*∑ x, a x*f x^2 - (∑ x, a x*f x)^2) ≤
    (∑ x, a x)*∑ x, a x*f x*sipOne c a f x

lemma edge_energy {m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
    (hc : sipConductance parent c) (a f : Fin n → ℝ) :
    2 * ∑ x, a x*f x*sipOne c a f x =
      ∑ x, ∑ y, c x y*a x*a y*(f x-f y)^2 := by
  unfold sipOne
  rw [two_mul]
  simp only [mul_sum]
  conv => lhs; rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  rw [(hc y x).1]
  ring
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
  {a f : Fin n → ℝ}

lemma zeroMode (hm : m ≤ n) (hc : sipConductance parent c) (ha : ∀ i, 0 < a i)
    (he : ∀ i, sipOne c a f i = 0) (x y : Fin n) : f x = f y := by
  have h := edge_energy hc a f
  simp only [he,mul_zero,sum_const_zero] at h
  have nn (i j) : 0 ≤ c i j * a i * a j * (f i-f j)^2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (hc i j).2.1 (ha i).le) (ha j).le) (sq_nonneg _)
  apply connected hm hc f _ x y
  intro i j hij
  by_contra ne
  have pos : 0 < c i j * a i * a j * (f i-f j)^2 :=
    mul_pos (mul_pos (mul_pos hij (ha i)) (ha j)) (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))
  exact (ne_of_lt
    (show 0 < ∑ k, ∑ t, c k t*a k*a t*(f k-f t)^2 from
      sum_pos' (fun k _ => sum_nonneg fun t _ => nn k t)
        ⟨i,mem_univ _,sum_pos' (fun t _ => nn i t) ⟨j,mem_univ _,pos⟩⟩)) h

noncomputable def shifted (c : Fin n → Fin n → ℝ) (a : Fin n → ℝ) (l : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  sym c a - l • (1 : Matrix (Fin n) (Fin n) ℝ) +
    Matrix.of fun i j => l/(∑ x, a x)*Real.sqrt (a i)*Real.sqrt (a j)

lemma shiftedHermitian (hc : sipConductance parent c) (a : Fin n → ℝ) (l : ℝ) :
    (shifted c a l).IsHermitian := by
  apply Matrix.IsHermitian.add
  · exact (hermitian hc a).sub (Matrix.isHermitian_one.smul (show IsSelfAdjoint l from rfl))
  · ext i j
    simp only [Matrix.conjTranspose_apply,Matrix.of_apply,star_trivial]
    ring

lemma shiftedAction (ha : ∀ i, 0 < a i) (c : Fin n → Fin n → ℝ)
    (f : Fin n → ℝ) (l : ℝ) (i : Fin n) :
    ((shifted c a l).mulVec (fun j => Real.sqrt (a j)*f j)) i =
      Real.sqrt (a i) * (sipOne c a f i - l*f i + l/(∑ x, a x)*∑ x, a x*f x) := by
  rw [shifted,Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,symAction ha]
  rw [mul_add,mul_sub,mul_left_comm l,sub_add_eq_add_sub]
  simp only [Matrix.mulVec_apply,Matrix.row,dotProduct,Matrix.of_apply,mul_sum]
  have e (j) : l/(∑ x,a x)*Real.sqrt (a i)*Real.sqrt (a j)*(Real.sqrt (a j)*f j) =
      Real.sqrt (a i)*(l/(∑ x,a x)*(a j*f j)) := by
    linear_combination l/(∑ x,a x)*Real.sqrt (a i)*f j*Real.sq_sqrt (ha j).le
  simp only [e]
  ring
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
  {a f : Fin n → ℝ} {l r : ℝ}

lemma centered (hc : sipConductance parent c) (ha : ∀ i, 0 < a i)
    (hr : r < 0) (x : Fin n)
    (he : ∀ i, sipOne c a f i - l*f i + l/(∑ j, a j)*∑ j, a j*f j = r*f i) :
    (∑ i, a i * f i) = 0 := by
  have hp : 0 < ∑ i,a i := sum_pos' (fun i _ => (ha i).le) ⟨x,mem_univ _,ha x⟩
  have h := sum_congr (s₁:=univ) rfl (fun i _ => congrArg (a i * ·) (he i))
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,invariant hc,
    mul_left_comm (a _) l,mul_left_comm (a _) r,← mul_sum,← sum_mul] at h
  apply (mul_eq_zero.mp (show r * (∑ i, a i*f i) = 0 from ?_)).resolve_left hr.ne
  rw [← h]
  field_simp
  ring

lemma noNegative (hm : m ≤ n) (hc : sipConductance parent c) (ha : ∀ i, 0 < a i)
    (hl : IsLeast (sipOneSpectrum c a) l) (hr : r < 0) (x : Fin n) (hx : f x ≠ 0)
    (he : ∀ i, sipOne c a f i - l*f i + l/(∑ j,a j)*∑ j,a j*f j = r*f i) : False := by
  have hz := centered hc ha hr x he
  have u (i) : sipOne c a f i = (r+l)*f i := by
    have h := he i
    rw [hz,mul_zero] at h
    linarith
  have h := edge_energy hc a f
  have p : 0 < ∑ i,a i*f i^2 := sum_pos' (fun i _ =>
    mul_nonneg (ha i).le (sq_nonneg _)) ⟨x,mem_univ _,mul_pos (ha x) (sq_pos_of_ne_zero hx)⟩
  have nn : 0 ≤ (r+l)*∑ i,a i*f i^2 := by
    apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ)<2)
    rw [show (r+l)*(∑ i,a i*f i^2) = ∑ i,a i*f i*sipOne c a f i by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [u]
      ring,h]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (hc i j).2.1 (ha i).le) (ha j).le) (sq_nonneg _)
  rcases (nonneg_of_mul_nonneg_left nn p).eq_or_lt with e|e
  · have z (i) : sipOne c a f i = 0 := by rw [u,← e,zero_mul]
    have s := zeroMode hm hc ha z
    have q : 0 < ∑ i,a i := sum_pos' (fun i _ => (ha i).le) ⟨x,mem_univ _,ha x⟩
    simp only [fun i => s i x,← sum_mul] at hz
    exact mul_ne_zero q.ne' hx hz
  · have := hl.2 ⟨e,f,⟨x,hx⟩,u⟩
    linarith
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
  {a : Fin n → ℝ} {g : Fin n → Fin n → ℝ}

noncomputable def weight (a : Fin n → ℝ) (x y : Fin n) :=
  a y + if y=x then 1 else 0

lemma weighted_zero (hz : ∀ x, marginal a g x = 0) (x : Fin n) :
    ∑ y, weight a x y * g x y = 0 := by
  simpa [weight,add_mul,ite_mul,sum_add_distrib,marginal] using hz x

lemma decompose (hg : ∀ i j, g i j = g j i) (x y : Fin n) :
    sipTwo c a g x y =
      sipOne c (weight a y) (g y) x + sipOne c (weight a x) (g x) y := by
  unfold sipTwo sipOne weight
  congr 1
  apply sum_congr rfl
  intro i _
  rw [hg x y,hg i y]

lemma weight_swap (x y : Fin n) : a x * weight a x y = a y * weight a y x := by
  by_cases e : x=y
  · rw [e]
  · simp [weight,e,Ne.symm e,mul_comm]
end Caterpillar

namespace Caterpillar
open Finset Matrix
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
  {a : Fin n → ℝ} {l : ℝ}

theorem shiftedPSD (hm : m ≤ n) (hc : sipConductance parent c) (ha : ∀ i, 0 < a i)
    (hl : IsLeast (sipOneSpectrum c a) l) : (shifted c a l).PosSemidef := by
  have h := shiftedHermitian hc a l
  rw [h.posSemidef_iff_eigenvalues_nonneg]
  intro i
  change 0 ≤ h.eigenvalues i
  by_contra! neg
  let u := (h.eigenvectorBasis i).ofLp
  let f := fun j => u j / Real.sqrt (a j)
  have nz (j) := (Real.sqrt_pos.mpr (ha j)).ne'
  have eq : (fun j => Real.sqrt (a j)*f j) = u := by
    funext j
    exact mul_div_cancel₀ _ (nz j)
  have ne : ∃ x,f x ≠ 0 := by
    by_contra! z
    apply h.eigenvectorBasis.orthonormal.ne_zero i
    ext j
    change u j = 0
    rw [← eq]
    simp [z]
  obtain ⟨x,hx⟩ := ne
  apply noNegative hm hc ha hl neg x hx
  intro j
  have e := congrFun (h.mulVec_eigenvectorBasis i) j
  change (shifted c a l).mulVec u j = h.eigenvalues i * u j at e
  rw [← eq,shiftedAction ha] at e
  apply mul_left_cancel₀ (nz j)
  rw [e]
  ring

lemma point (a f : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (c : Fin n → Fin n → ℝ) (l : ℝ) (i : Fin n) :
    Real.sqrt (a i)*f i*((shifted c a l).mulVec (fun j => Real.sqrt (a j)*f j) i) =
      a i*f i*sipOne c a f i - l*(a i*f i^2) +
        a i*f i * (l/(∑ x,a x)*∑ x,a x*f x) := by
  rw [shiftedAction ha]
  linear_combination f i * (sipOne c a f i-l*f i+l/(∑ x,a x)*∑ x,a x*f x) * Real.sq_sqrt (ha i).le

theorem poincare (hm : m ≤ n) (hc : sipConductance parent c) (ha : ∀ i, 0 < a i)
    (hl : IsLeast (sipOneSpectrum c a) l) (x : Fin n) : OneIneq c a l := by
  intro f
  have e := (shiftedPSD hm hc ha hl).dotProduct_mulVec_nonneg (fun j => Real.sqrt (a j)*f j)
  simp only [Pi.star_apply,star_trivial,dotProduct,point a f ha,sum_add_distrib,
    sum_sub_distrib,← mul_sum,← sum_mul] at e
  have hp : 0 < ∑ i,a i := sum_pos' (fun i _ => (ha i).le) ⟨x,mem_univ _,ha x⟩
  have u := mul_nonneg hp.le e
  field_simp at u
  linarith only [u]
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
  {a : Fin n → ℝ} {o : Fin n} {l : ℝ}

lemma noLoop (hc : sipConductance parent c) (i : Fin n) : c i i = 0 := by
  have h := hc i i
  have p := (parent i).isLt
  have t : ¬ 0 < c i i := by
    rw [h.2.2]
    unfold sipForward
    omega
  exact le_antisymm (le_of_not_gt t) h.2.1
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
  {a : Fin n → ℝ}

lemma pin_energy (hc : sipConductance parent c) (a f : Fin n → ℝ) (i : Fin n) :
    (∑ j, weight a i j*f j*sipOne c (weight a i) f j) =
      (∑ j,a j*f j*sipOne c a f j) + ∑ j,c i j*a j*(f i-f j)^2 := by
  have e (j) : sipOne c (weight a i) f j = sipOne c a f j + c j i*(f j-f i) := by
    simp [sipOne,weight,mul_add,add_mul,sum_add_distrib,mul_ite,ite_mul]
  have v : (∑ j, weight a i j*f j*sipOne c (weight a i) f j) =
      (∑ j, a j*f j*sipOne c (weight a i) f j) + f i*sipOne c (weight a i) f i := by
    simp [weight,add_mul,ite_mul,sum_add_distrib]
  rw [v,e i,sub_self,mul_zero,add_zero]
  conv => lhs; rhs; rw [sipOne,mul_sum]
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [e,(hc j i).1]
  ring
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
  {a : Fin n → ℝ} {g : Fin n → Fin n → ℝ}

noncomputable def diagF (g : Fin n → Fin n → ℝ) (i : Fin n) := g i i
lemma shared_energy (hc : sipConductance parent c) (a : Fin n → ℝ)
    (hg : ∀ i j, g i j = g j i) :
    2*(∑ i,a i*∑ j,c i j*a j*(g i i-g i j)^2) =
      (∑ i,a i*diagF g i*sipOne c a (diagF g) i) +
      2*∑ i,∑ j,c i j*a i*a j*hollow g i j^2 := by
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [mul_add,edge_energy hc]
  have eq (i j) : 2*(a i*(c i j*a j*(g i i-g i j)^2))+
      2*(a j*(c j i*a i*(g j j-g j i)^2)) =
      c i j*a i*a j*(diagF g i-diagF g j)^2+
      2*(2*(c i j*a i*a j*hollow g i j^2)) := by
    rw [(hc j i).1,hg j i]
    unfold diagF hollow
    ring
  conv => lhs; rw [two_mul]
  simp only [mul_sum]
  conv => lhs; rhs; rw [sum_comm]
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun j _ => eq i j
end Caterpillar

namespace Caterpillar
open Finset
variable {n : ℕ} {a : Fin n → ℝ} {g : Fin n → Fin n → ℝ}

noncomputable def massF (a : Fin n → ℝ) (g : Fin n → Fin n → ℝ) :=
  ∑ i,a i*∑ j,a j*g i j^2

noncomputable def diagMass (a : Fin n → ℝ) (g : Fin n → Fin n → ℝ) :=
  ∑ i,a i*g i i^2
end Caterpillar

namespace Caterpillar
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}

lemma pendant_support (hc : sipConductance parent c) {u : Fin n} (hu : m ≤ u.val)
    (j : Fin n) : 0 < c u j ↔ j.val = (parent u).val := by
  rw [(hc u j).2.2]
  unfold sipForward
  have := (parent u).isLt
  omega
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
  {a : Fin n → ℝ} {l : ℝ}

noncomputable def exitRate (c : Fin n → Fin n → ℝ) (a : Fin n → ℝ) (i : Fin n) :=
  ∑ j,c i j*a j
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
  {a : Fin n → ℝ} {g : Fin n → Fin n → ℝ} {r : ℝ}

def rootOf (hmn : m ≤ n) (parent : Fin n → Fin m) (i : Fin n) : Fin n :=
  ⟨(parent i).val,lt_of_lt_of_le (parent i).isLt hmn⟩

lemma leaf_sum (hmn : m ≤ n) (hc : sipConductance parent c)
    {i : Fin n} (hi : m ≤ i.val) (f : Fin n → ℝ) :
    ∑ j,c i j*f j = c i (rootOf hmn parent i)*f (rootOf hmn parent i) := by
  rw [sum_eq_single (rootOf hmn parent i)]
  · intro j _ hj
    have b : c i j = 0 := le_antisymm (le_of_not_gt fun p =>
      hj (Fin.ext ((pendant_support hc hi j).mp p))) (hc i j).2.1
    rw [b,zero_mul]
  simp

lemma leaf_action (hmn : m ≤ n) (hc : sipConductance parent c)
    {i : Fin n} (hi : m ≤ i.val) (a f : Fin n → ℝ) :
    sipOne c a f i = (∑ j,c i j*a j)*(f i-f (rootOf hmn parent i)) := by
  unfold sipOne
  simp only [mul_assoc]
  rw [leaf_sum hmn hc hi,leaf_sum hmn hc hi]
  ring
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
  {a : Fin n → ℝ} {g f : Fin n → Fin n → ℝ}

lemma one_reversible (hc : sipConductance parent c) (a u v : Fin n → ℝ) :
    (∑ i,a i*u i*sipOne c a v i) = ∑ i,a i*v i*sipOne c a u i := by
  unfold sipOne
  simp only [mul_sum]
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  have t (i) : (∑ j,a i*u i*(c i j*a j*(v i-v j))) -
      (∑ j,a i*v i*(c i j*a j*(u i-u j))) =
      (∑ j,c i j*a i*a j*v i*u j)-(∑ j,c j i*a j*a i*v j*u i) := by
    rw [← sum_sub_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [(hc j i).1]
    ring
  simp only [t,sum_sub_distrib]
  conv => lhs; rhs; rw [sum_comm]
  exact sub_self _

noncomputable def bracket (a : Fin n → ℝ) (f g : Fin n → Fin n → ℝ) :=
  ∑ i,a i*∑ j,weight a i j*f i j*g i j

lemma bracket_sym (a : Fin n → ℝ) (f g : Fin n → Fin n → ℝ) :
    bracket a f g = bracket a g f := by
  unfold bracket
  apply sum_congr rfl
  intro i _
  congr 1
  apply sum_congr rfl
  intro j _
  ring

lemma bracket_action (c : Fin n → Fin n → ℝ) (a : Fin n → ℝ)
    (hf : ∀ i j,f i j = f j i) (hg : ∀ i j,g i j = g j i) :
    bracket a f (sipTwo c a g) =
      2*∑ i,a i*∑ j,weight a i j*f i j*sipOne c (weight a i) (g i) j := by
  let B := fun i j => a i*(weight a i j*f i j*sipOne c (weight a i) (g i) j)
  have e (i j) : a i*(weight a i j*f i j*sipTwo c a g i j) = B j i+B i j := by
    unfold B
    rw [decompose hg,hf j i]
    linear_combination f i j*sipOne c (weight a j) (g j) i*weight_swap (a:=a) i j
  unfold bracket
  conv => lhs; simp only [mul_sum,e,sum_add_distrib]
  conv => rhs; rhs; simp only [mul_sum]
  rw [sum_comm (f:=fun i j => B j i),two_mul]
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
  {a : Fin n → ℝ} {g : Fin n → Fin n → ℝ} {l r : ℝ}

lemma bracket_self (a : Fin n → ℝ) (g : Fin n → Fin n → ℝ) :
    bracket a g g = massF a g+diagMass a g := by
  unfold bracket massF diagMass
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp [weight,add_mul,ite_mul,sum_add_distrib,mul_add,sq,mul_assoc]
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
  {a : Fin n → ℝ} {g f : Fin n → Fin n → ℝ} {r s : ℝ}

lemma two_reversible (hc : sipConductance parent c) (a : Fin n → ℝ)
    (hf : ∀ i j,f i j = f j i) (hg : ∀ i j,g i j = g j i) :
    bracket a f (sipTwo c a g) = bracket a g (sipTwo c a f) := by
  rw [bracket_action c a hf hg,bracket_action c a hg hf]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [one_reversible hc (weight a i) (f i) (g i)]

lemma bracket_eigen (f : Fin n → Fin n → ℝ)
    (he : ∀ i j,sipTwo c a g i j = r*g i j) :
    bracket a f (sipTwo c a g) = r*bracket a f g := by
  unfold bracket
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_left_comm r]
  conv => rhs; rhs; rw [mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [he]
  ring

lemma bracket_sub (a : Fin n → ℝ) (u f g : Fin n → Fin n → ℝ) (x y : ℝ) :
    bracket a u (fun i j => x*f i j-y*g i j) =
      x*bracket a u f-y*bracket a u g := by
  unfold bracket
  simp only [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
  {a : Fin n → ℝ} {g f : Fin n → Fin n → ℝ} {l : ℝ}

noncomputable def form (c : Fin n → Fin n → ℝ) (a : Fin n → ℝ)
    (l : ℝ) (f g : Fin n → Fin n → ℝ) :=
  bracket a f (sipTwo c a g) - l*bracket a f g

lemma form_sym (hc : sipConductance parent c) (a : Fin n → ℝ) (l : ℝ)
    (hf : ∀ i j,f i j = f j i) (hg : ∀ i j,g i j = g j i) :
    form c a l f g = form c a l g f := by
  unfold form
  rw [two_reversible hc a hf hg,bracket_sym a f g]

lemma form_sub (c : Fin n → Fin n → ℝ) (a : Fin n → ℝ) (l : ℝ)
    (u f g : Fin n → Fin n → ℝ) (x y : ℝ) :
    form c a l (fun i j => x*f i j-y*g i j) u =
      x*form c a l f u-y*form c a l g u := by
  unfold form
  simp only [bracket_sym a (fun i j => x*f i j-y*g i j),bracket_sub]
  rw [bracket_sym a (sipTwo c a u) f,bracket_sym a (sipTwo c a u) g,
    bracket_sym a u f,bracket_sym a u g]
  ring
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
  {a : Fin n → ℝ}

def residualSpace (a : Fin n → ℝ) : Submodule ℝ (Fin n → Fin n → ℝ) where
  carrier := {f | (∀ i j,f i j=f j i) ∧ ∀ i,marginal a f i = 0}
  zero_mem' := by simp [marginal]
  add_mem' := by
    rintro f g ⟨s,z⟩ ⟨t,w⟩
    refine ⟨fun i j => by simp only [Pi.add_apply,s i j,t i j],?_⟩
    intro i
    have b := z i
    have d := w i
    simp only [marginal,Pi.add_apply,mul_add,sum_add_distrib] at b d ⊢
    linear_combination b+d
  smul_mem' := by
    rintro x f ⟨s,z⟩
    refine ⟨fun i j => by simp only [Pi.smul_apply,s i j],?_⟩
    intro i
    have b := z i
    simp only [marginal,Pi.smul_apply,smul_eq_mul,mul_left_comm (a _) x,← mul_sum] at b ⊢
    linear_combination x*b

lemma bracket_pos (ha : ∀ i,0 < a i) (v : Fin n → Fin n → ℝ)
    (nv : ∃ i j,v i j ≠ 0) : 0 < bracket a v v := by
  obtain ⟨i,j,nz⟩ := nv
  rw [bracket_self]
  have d : 0 ≤ diagMass a v := sum_nonneg fun k _ => mul_nonneg (ha k).le (sq_nonneg _)
  apply add_pos_of_pos_of_nonneg _ d
  exact sum_pos' (fun k _ => mul_nonneg (ha k).le (sum_nonneg fun t _ =>
    mul_nonneg (ha t).le (sq_nonneg _))) ⟨i,mem_univ _,mul_pos (ha i)
      (sum_pos' (fun k _ => mul_nonneg (ha k).le (sq_nonneg _))
      ⟨j,mem_univ _,mul_pos (ha j) (sq_pos_of_ne_zero nz)⟩)⟩

@[instance_reducible] noncomputable def residualCore (ha : ∀ i,0 < a i) :
    InnerProductSpace.Core ℝ (residualSpace a) where
  inner f g := bracket a f g
  conj_inner_symm x y := bracket_sym a y x
  re_inner_nonneg x := by
    change 0 ≤ bracket a x x
    unfold bracket
    refine sum_nonneg fun i _ => mul_nonneg (ha i).le (sum_nonneg fun j _ => ?_)
    rw [mul_assoc,← sq]
    exact mul_nonneg (by unfold weight; split <;> linarith [ha j]) (sq_nonneg _)
  add_left x y z := by
    change bracket a (x.val+y.val) z = _
    rw [bracket_sym,bracket_sym a x.val,bracket_sym a y.val]
    simpa only [one_mul,neg_mul,sub_neg_eq_add,Pi.add_def] using
      bracket_sub a z x y 1 (-1)
  smul_left x y r := by
    change bracket a (r • x.val) y = r*bracket a x y
    rw [bracket_sym,bracket_sym a x.val]
    simpa only [one_mul,zero_mul,sub_zero,Pi.smul_def,smul_eq_mul] using
      bracket_sub a y x x r 0
  definite x hx := by
    apply Subtype.ext
    funext i j
    change x.val i j = 0
    by_contra ne
    exact (bracket_pos ha x ⟨i,j,ne⟩).ne' hx
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
  {a : Fin n → ℝ}

lemma sip_combo (a : Fin n → ℝ) (c : Fin n → Fin n → ℝ)
    (x : ℝ) (f g : Fin n → Fin n → ℝ) (i j : Fin n) :
    sipTwo c a (fun k t => x*f k t + g k t) i j =
      x*sipTwo c a f i j + sipTwo c a g i j := by
  unfold sipTwo
  rw [mul_add,mul_sum,mul_sum]
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  ring

noncomputable def residualOp (hc : sipConductance parent c) (a : Fin n → ℝ) :
    Module.End ℝ (residualSpace a) where
  toFun f := ⟨sipTwo c a f,by
    constructor
    · intro i j
      rw [decompose f.property.1,decompose f.property.1,add_comm]
    intro i
    rw [projection hc f.property.1]
    simp [sipOne,f.property.2]⟩
  map_add' f g := by
    apply Subtype.ext
    funext i j
    change sipTwo c a (fun k t => f.val k t+g.val k t) i j =
      sipTwo c a f i j + sipTwo c a g i j
    simpa only [one_mul] using sip_combo a c 1 f g i j
  map_smul' x f := by
    apply Subtype.ext
    funext i j
    change sipTwo c a (fun k t => x*f.val k t) i j = x*sipTwo c a f i j
    have z : sipTwo c a 0 i j = 0 := by simp [sipTwo]
    simpa only [Pi.zero_apply,add_zero,z] using sip_combo a c x f 0 i j

lemma row_pos (hmn : m ≤ n) (hc : sipConductance parent c) (ha : ∀ i,0 < a i)
    (f : Fin n → ℝ) (hz : ∑ j,a j*f j = 0) (x : Fin n) (ne : f x ≠ 0) :
    0 < ∑ j,a j*f j*sipOne c a f j := by
  have ex : ∃ i j,0 < c i j ∧ f i ≠ f j := by
    by_contra! e
    have z (i) := connected hmn hc f e i x
    have u : (∑ j,a j)*f x = 0 := by
      rw [sum_mul]
      exact (sum_congr rfl (fun j _ => by rw [← z j])).trans hz
    have p : 0 < ∑ j,a j := sum_pos' (fun j _ => (ha j).le) ⟨x,mem_univ _,ha x⟩
    exact ne ((mul_eq_zero.mp u).resolve_left p.ne')
  obtain ⟨i,j,p,b⟩ := ex
  apply pos_of_mul_pos_right _ (by norm_num : (0:ℝ) ≤ 2)
  rw [edge_energy hc]
  have nn (u v) := mul_nonneg (mul_nonneg (mul_nonneg (hc u v).2.1 (ha u).le) (ha v).le)
    (sq_nonneg (f u-f v))
  exact sum_pos' (fun u _ => sum_nonneg fun v _ => nn u v)
    ⟨i,mem_univ _,sum_pos' (fun v _ => nn i v) ⟨j,mem_univ _,
      mul_pos (mul_pos (mul_pos p (ha i)) (ha j)) (sq_pos_of_ne_zero (sub_ne_zero.mpr b))⟩⟩
end Caterpillar

namespace Caterpillar
open Module
theorem abstract_ray {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (B : InnerProductSpace.Core ℝ V) (T : V →ₗ[ℝ] V)
    (s : ∀ x y,B.inner (T x) y = B.inner x (T y))
    (p : ∀ x,0 ≤ B.inner (T x) x) (l : ℝ)
    (h : ∀ r : ℝ,∀ x : V,x ≠ 0 → T x = r • x → l ≤ r) (x : V) :
    l*B.inner x x ≤ B.inner (T x) x := by
  let := B.toNormedAddCommGroup
  let := InnerProductSpace.ofCore B.toCore
  by_cases e : x=0
  · subst x
    change l*inner ℝ (0 : V) 0 ≤ inner ℝ (T 0) 0
    simp
  let : Nontrivial V := ⟨x,0,e⟩
  have sym : T.IsSymmetric := s
  let q := fun y : {y : V // y ≠ 0} => B.inner (T y) y / ‖(y : V)‖^2
  have ev : End.HasEigenvalue T (⨅ y,q y) := sym.hasEigenvalue_iInf_of_finiteDimensional
  obtain ⟨y,hy,ny⟩ := ev.exists_hasEigenvector
  have b := h _ y ny (End.mem_eigenspace_iff.mp hy)
  have low : BddBelow (Set.range q) := by
    refine ⟨0,?_⟩
    rintro _ ⟨w,rfl⟩
    exact div_nonneg (p _) (sq_nonneg _)
  have v := b.trans (ciInf_le low (⟨x,e⟩ : {y : V // y ≠ 0}))
  have z := (le_div_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr e))).mp v
  rw [← real_inner_self_eq_norm_sq] at z
  exact z
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
  {a : Fin n → ℝ}

lemma res_positive (hmn : m ≤ n) (hc : sipConductance parent c) (ha : ∀ i,0 < a i)
    (f : residualSpace a) (ne : f ≠ 0) : 0 < bracket a f (sipTwo c a f) := by
  have ex : ∃ i j,f.val i j ≠ 0 := by
    by_contra! b
    exact ne (Subtype.ext (funext fun i => funext fun j => b i j))
  obtain ⟨i,j,nz⟩ := ex
  rw [bracket_action c a f.property.1 f.property.1]
  have p (x y) : 0 < weight a x y := by unfold weight; split <;> linarith [ha y]
  have b (x) : 0 ≤ ∑ y,weight a x y*f.val x y*sipOne c (weight a x) (f.val x) y := by
    apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 2)
    rw [edge_energy hc]
    exact sum_nonneg fun u _ => sum_nonneg fun v _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (hc u v).2.1 (p x u).le) (p x v).le) (sq_nonneg _)
  apply mul_pos (by norm_num)
  exact sum_pos' (fun x _ => mul_nonneg (ha x).le (b x))
    ⟨i,mem_univ _,mul_pos (ha i) (row_pos hmn hc (p i) (f.val i) (weighted_zero f.property.2 i) j nz)⟩

lemma res_nonneg (hmn : m ≤ n) (hc : sipConductance parent c) (ha : ∀ i,0 < a i)
    (f : residualSpace a) : 0 ≤ bracket a (sipTwo c a f) f := by
  rw [bracket_sym]
  by_cases ne : f = 0
  · subst f
    simp [bracket]
  exact (res_positive hmn hc ha f ne).le
end Caterpillar
