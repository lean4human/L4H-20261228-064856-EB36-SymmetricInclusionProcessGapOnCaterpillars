import GapProof0

namespace Caterpillar
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
  {a : Fin n → ℝ} {l : ℝ}

theorem residual_ray (hmn : m ≤ n) (hc : sipConductance parent c) (ha : ∀ i,0 < a i)
    (h : ResidualBound c a l) (f : residualSpace a) : 0 ≤ form c a l f f := by
  have s (u v : residualSpace a) :
      bracket a (sipTwo c a u) v = bracket a u (sipTwo c a v) := by
    rw [bracket_sym,two_reversible hc a v.property.1 u.property.1]
  have b (r : ℝ) (u : residualSpace a) (ne : u ≠ 0) (e : residualOp hc a u = r • u) :
      l ≤ r := by
    have ex : ∃ i j,u.val i j ≠ 0 := by
      by_contra! z
      exact ne (Subtype.ext (funext fun i => funext fun j => z i j))
    have eq (i j) : sipTwo c a u i j = r*u.val i j :=
      congrFun (congrFun (congrArg Subtype.val e) i) j
    have p := res_positive hmn hc ha u ne
    rw [bracket_eigen u.val eq] at p
    have hr := pos_of_mul_pos_left p (bracket_pos ha u ex).le
    exact h r hr u u.property.1 ex eq u.property.2
  have q := abstract_ray (residualCore ha) (residualOp hc a) s (res_nonneg hmn hc ha) l b f
  rw [form,bracket_sym a f.val (sipTwo c a f)]
  exact sub_nonneg.mpr q
end Caterpillar

namespace Caterpillar
open Finset
variable {n : ℕ} {a : Fin n → ℝ} {u : Fin n → Fin n → ℝ}

noncomputable def rowAvg (a : Fin n → ℝ) (u : Fin n → Fin n → ℝ) (i : Fin n) :=
  ∑ j,a j*u i j
noncomputable def totalAvg (a : Fin n → ℝ) (u : Fin n → Fin n → ℝ) :=
  ∑ i,a i*rowAvg a u i

noncomputable def restore (a : Fin n → ℝ) (u : Fin n → Fin n → ℝ) (i j : Fin n) :=
  let A := ∑ k,a k
  u i j - (rowAvg a u i + rowAvg a u j - totalAvg a u/(A+1))/(A+2)

lemma restore_sym (a : Fin n → ℝ) (s : ∀ i j,u i j = u j i) (i j) :
    restore a u i j = restore a u j i := by
  unfold restore
  rw [s i j,add_comm (rowAvg a u i)]

lemma restore_zero (ha : ∀ i,0 < a i) (d : ∀ i,u i i = 0) (i : Fin n) :
    marginal a (restore a u) i = 0 := by
  let A := ∑ j,a j
  let T := totalAvg a u
  have hs : 0 < A := sum_pos' (fun j _ => (ha j).le) ⟨i,mem_univ _,ha i⟩
  have h1 : A+1 ≠ 0 := by positivity
  have h2 : A+2 ≠ 0 := by positivity
  have b : ∑ j,a j*restore a u i j = rowAvg a u i -
      (A*rowAvg a u i+T-A*(T/(A+1)))/(A+2) := by
    conv => rhs; lhs; unfold rowAvg
    conv => rhs; rhs; lhs; lhs; rhs; unfold T totalAvg
    conv => rhs; rhs; lhs; lhs; lhs; lhs; unfold A
    conv => rhs; rhs; lhs; rhs; lhs; unfold A
    rw [sum_mul,sum_mul,← sum_add_distrib,← sum_sub_distrib,sum_div,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    unfold restore A T
    ring
  rw [marginal,b]
  change _ + (u i i - (rowAvg a u i + rowAvg a u i - T/(A+1))/(A+2)) = _
  rw [d]
  field_simp
  ring

lemma restore_hollow (a : Fin n → ℝ) (d : ∀ i,u i i = 0) :
    hollow (restore a u) = u := by
  funext i j
  unfold hollow restore
  rw [d,d]
  ring
end Caterpillar

namespace Caterpillar
open Finset
variable {n : ℕ} {a : Fin n → ℝ} {g : Fin n → Fin n → ℝ}

lemma hollow_restore (ha : ∀ i,0 < a i) (z : ∀ i,marginal a g i = 0) :
    restore a (hollow g) = g := by
  have d (i) : hollow g i i = 0 := by unfold hollow; ring
  let f := restore a (hollow g)
  let w := fun i j => f i j-g i j
  have bz (i) : marginal a w i = 0 := by
    have b : marginal a f i = 0 := restore_zero ha d i
    have e := z i
    unfold marginal at *
    simp only [w,mul_sub,sum_sub_distrib]
    linear_combination b-e
  funext i j
  by_contra ne
  obtain ⟨x,y,t⟩ := hollow_ne ha ⟨i,j,sub_ne_zero.mpr ne⟩ bz
  have e : hollow f x y = hollow g x y := congrFun (congrFun (restore_hollow a d) x) y
  apply t
  unfold hollow w
  unfold hollow at e
  linear_combination e

noncomputable def additive (v : Fin n → ℝ) (i j : Fin n) := v i+v j

lemma orth_add (s : ∀ i j,g i j=g j i) (v : Fin n → ℝ) (a : Fin n → ℝ) :
    bracket a g (additive v) = 2*∑ i,a i*v i*marginal a g i := by
  have e (i j) : a i*(weight a i j*g i j*(v i+v j)) =
      a i*v i*(weight a i j*g i j)+a j*v j*(weight a j i*g j i) := by
    rw [s j i]
    linear_combination g i j*v j*weight_swap (a:=a) i j
  have m (i) : marginal a g i = ∑ j,weight a i j*g i j := by
    simp [marginal,weight,add_mul,ite_mul,sum_add_distrib]
  unfold bracket additive
  conv => lhs; simp only [mul_sum,e,sum_add_distrib]
  rw [sum_comm (f:=fun i j => a j*v j*(weight a j i*g j i)),two_mul]
  simp only [m,mul_sum]
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
    {a : Fin n → ℝ} {u : Fin n → Fin n → ℝ}

noncomputable def offset (a : Fin n → ℝ) (u : Fin n → Fin n → ℝ) (i : Fin n) :=
  (rowAvg a u i - totalAvg a u/(2*((∑ j,a j)+1)))/((∑ j,a j)+2)

lemma project_split (a : Fin n → ℝ) (u : Fin n → Fin n → ℝ) (i j) :
    restore a u i j = u i j - additive (offset a u) i j := by
  unfold restore offset additive
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

lemma project_form (hc : sipConductance parent c) (ha : ∀ i,0 < a i)
    (s : ∀ i j,u i j=u j i) (d : ∀ i,u i i=0) (l : ℝ) :
    form c a l (restore a u) (restore a u) =
      form c a l u u - form c a l u (additive (offset a u)) := by
  let v := offset a u
  let w := additive v
  let g := restore a u
  have sg : ∀ i j,g i j=g j i := restore_sym a s
  have sw (i j) : w i j=w j i := add_comm _ _
  have z (i) : marginal a g i = 0 := restore_zero ha d i
  have b : form c a l g w = 0 := by
    have t : sipTwo c a w = additive (sipOne c a v) := by funext i j; exact lift_eq hc v i j
    rw [form,t,orth_add sg,orth_add sg v]
    simp [z]
  have e (f) : form c a l g f = form c a l u f - form c a l w f := by
    have t : g = fun i j => u i j-w i j := funext fun i => funext (project_split a u i)
    rw [t]
    simpa only [one_mul] using form_sub c a l f u w 1 1
  change form c a l g g = form c a l u u - form c a l u w
  rw [e g,form_sym hc a l s sg,form_sym hc a l sw sg,b,e u,form_sym hc a l sw s,sub_zero]
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
  {a : Fin n → ℝ} {u : Fin n → Fin n → ℝ}

noncomputable def edgeCost (a : Fin n → ℝ) (u : Fin n → Fin n → ℝ) (i j : Fin n) :=
  (∑ k,a k*(u i k-u j k)^2)+2*u i j^2

lemma hollow_base (hc : sipConductance parent c) (a : Fin n → ℝ)
    (s : ∀ i j,u i j=u j i) (d : ∀ i,u i i=0) (l : ℝ) :
    form c a l u u =
      (∑ i,∑ j,c i j*a i*a j*edgeCost a u i j)-l*massF a u := by
  have b : 2*(∑ k,a k*∑ i,a i*u k i*sipOne c a (u k) i) =
      ∑ i,∑ j,c i j*a i*a j*∑ k,a k*(u i k-u j k)^2 := by
    rw [mul_sum]
    have e (k) : 2*(a k*∑ i,a i*u k i*sipOne c a (u k) i) =
        ∑ i,∑ j,c i j*a i*a j*(a k*(u i k-u j k)^2) := by
      rw [mul_left_comm,edge_energy hc,mul_sum]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [s k i,s k j]
      ring
    simp only [e]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    exact sum_congr rfl fun j _ => (mul_sum _ _ _).symm
  have e := bracket_action c a s s
  simp only [pin_energy hc,mul_add,sum_add_distrib] at e
  have t := shared_energy hc a s
  have z : diagF u = 0 := funext d
  have w : hollow u = u := by funext i j; simp [hollow,d]
  rw [z,w] at t
  simp only [Pi.zero_apply,mul_zero,zero_mul,sum_const_zero,zero_add] at t
  have v : diagMass a u = 0 := by simp [diagMass,d]
  rw [form,bracket_self,v,add_zero]
  simp only [edgeCost,mul_add,sum_add_distrib,mul_left_comm (_ * a _) (2:ℝ),← mul_sum]
  linear_combination e + b + t
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
  {a : Fin n → ℝ} {u : Fin n → Fin n → ℝ}

noncomputable def rowMass (a : Fin n → ℝ) (u : Fin n → Fin n → ℝ) :=
  ∑ i,a i*rowAvg a u i^2

noncomputable def rowEnergy (c : Fin n → Fin n → ℝ) (a : Fin n → ℝ)
    (u : Fin n → Fin n → ℝ) :=
  ∑ i,∑ j,c i j*a i*a j*(rowAvg a u i-rowAvg a u j)^2

lemma offset_energy (hc : sipConductance parent c) (ha : ∀ i,0 < a i)
    (s : ∀ i j,u i j=u j i) (d : ∀ i,u i i=0) (l : ℝ) :
    let A := ∑ i,a i
    (A+2)*form c a l u (additive (offset a u)) =
      rowEnergy c a u-l*(2*rowMass a u-(totalAvg a u)^2/(A+1)) := by
  let A := ∑ i,a i
  have nn : 0 ≤ A := sum_nonneg fun i _ => (ha i).le
  have hp : 0 < A+2 := by positivity
  have e : sipTwo c a (additive (offset a u)) = additive (sipOne c a (offset a u)) := by
    funext i j
    exact lift_eq hc (offset a u) i j
  have z (i) : marginal a u i = rowAvg a u i := by simp [marginal,d,rowAvg]
  have b (i) : (A+2)*sipOne c a (offset a u) i = sipOne c a (rowAvg a u) i := by
    unfold sipOne
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    unfold offset
    change (A+2)*(c i j*a j*((rowAvg a u i-_)/(A+2)-(rowAvg a u j-_)/(A+2))) = _
    rw [mul_left_comm,mul_sub,mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp.ne']
    ring
  have r : (A+2)*(2*∑ i,a i*sipOne c a (offset a u) i*rowAvg a u i) = rowEnergy c a u := by
    rw [mul_left_comm, mul_sum,rowEnergy,← edge_energy hc]
    congr 1
    apply sum_congr rfl
    intro i _
    linear_combination a i*rowAvg a u i*b i
  have q : (A+2)*(2*∑ i,a i*offset a u i*rowAvg a u i) =
      2*rowMass a u-totalAvg a u^2/(A+1) := by
    let T := totalAvg a u
    have v : (A+2)*(2*∑ i,a i*offset a u i*rowAvg a u i) =
        2*rowMass a u - T/(A+1)*(∑ i,a i*rowAvg a u i) := by
      unfold rowMass
      rw [mul_sum,mul_sum,mul_sum,mul_sum,← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      have k : (A+2)*offset a u i = rowAvg a u i - T/(2*(A+1)) := mul_div_cancel₀ _ hp.ne'
      rw [div_mul_eq_div_div] at k
      linear_combination 2*a i*rowAvg a u i*k
    rw [v]
    change 2*rowMass a u - T/(A+1)*T = 2*rowMass a u-T^2/(A+1)
    ring
  dsimp only
  rw [form,e,orth_add s,orth_add s]
  simp only [z]
  change (A+2)*_ = _
  rw [mul_sub,r,mul_left_comm (A+2) l,q]
end Caterpillar

namespace Caterpillar
open Finset
variable {n : ℕ} {a : Fin n → ℝ} {u : Fin n → Fin n → ℝ}

noncomputable def spread (a : Fin n → ℝ) (u : Fin n → Fin n → ℝ) :=
  massF a u - 2*rowMass a u + totalAvg a u^2
noncomputable def doubleCenter (a : Fin n → ℝ) (u : Fin n → Fin n → ℝ) (i j : Fin n) :=
  u i j - rowAvg a u i - rowAvg a u j + totalAvg a u

lemma doubleCenter_zero (norm : ∑ i,a i = 1) (u : Fin n → Fin n → ℝ) (i) :
    ∑ j,a j*doubleCenter a u i j = 0 := by
  simp only [doubleCenter,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,← sum_mul,norm]
  change rowAvg a u i - 1*rowAvg a u i - totalAvg a u + 1*totalAvg a u = 0
  ring

lemma doubleCenter_mass (norm : ∑ i,a i = 1) (s : ∀ i j,u i j=u j i) :
    massF a (doubleCenter a u) = spread a u := by
  have cross (f : Fin n → Fin n → ℝ) (sym : ∀ i j,f i j=f j i) :
      (∑ i,a i*∑ j,a j*f i j*doubleCenter a u i j) =
      (∑ i,a i*∑ j,a j*f i j*u i j) -
      2*(∑ i,a i*rowAvg a f i*rowAvg a u i)+totalAvg a f*totalAvg a u := by
    have t : (∑ i,a i*∑ j,a j*f i j*rowAvg a u j) =
        ∑ i,a i*rowAvg a f i*rowAvg a u i := by
      conv => lhs; simp only [mul_sum]
      have ex (i) : a i*rowAvg a f i*rowAvg a u i = ∑ j,a i*(a j*f i j)*rowAvg a u i := by
        rw [rowAvg,mul_sum,sum_mul]
      simp only [ex]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      rw [sym j i]
      ring
    simp only [doubleCenter,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
    rw [t]
    have w : (∑ i,a i*∑ j,a j*f i j*rowAvg a u i) =
        ∑ i,a i*rowAvg a f i*rowAvg a u i := by
      simp only [rowAvg,sum_mul,mul_assoc]
    have v : (∑ i,a i*∑ j,a j*f i j*totalAvg a u) = totalAvg a f*totalAvg a u := by
      simp only [totalAvg,rowAvg,sum_mul,mul_assoc]
    rw [w,v]
    ring
  have b := cross u s
  have z (i) : rowAvg a (doubleCenter a u) i = 0 := doubleCenter_zero norm u i
  have t := cross (doubleCenter a u) (by intro i j; unfold doubleCenter; rw [s i j]; ring)
  have v : totalAvg a (doubleCenter a u) = 0 := by simp [totalAvg,z]
  rw [v] at t
  simp only [z,mul_zero,zero_mul,sum_const_zero,sub_zero,add_zero] at t
  unfold spread massF rowMass
  simp only [sq,← mul_assoc] at t b ⊢
  rw [t]
  simp only [mul_right_comm (a _) (doubleCenter a u _ _) (u _ _)]
  exact b
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
  {a : Fin n → ℝ} {u : Fin n → Fin n → ℝ} {l : ℝ}

noncomputable def rowDir (c : Fin n → Fin n → ℝ) (a : Fin n → ℝ)
    (u : Fin n → Fin n → ℝ) :=
  ∑ i,∑ j,c i j*a i*a j*∑ k,a k*(u i k-u j k)^2

lemma center_dir (norm : ∑ i,a i = 1) (u c : Fin n → Fin n → ℝ) :
    rowDir c a (doubleCenter a u) = rowDir c a u - rowEnergy c a u := by
  unfold rowDir rowEnergy
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [← mul_sub]
  congr 1
  let d := rowAvg a u i-rowAvg a u j
  calc
    _ = (∑ k,a k*(u i k-u j k)^2)-2*d*((∑ k,a k*u i k)-(∑ k,a k*u j k))+
        d^2*(∑ k,a k) := by
      rw [← sum_sub_distrib,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
      apply sum_congr rfl
      intro k _
      unfold doubleCenter d
      ring
    _ = _ := by
      rw [norm]
      change _ - 2*d*d+d^2*1 = _-d^2
      ring

lemma dir_bound (hc : sipConductance parent c) (ha : ∀ i,0 < a i)
    (norm : ∑ i,a i = 1) (h : OneIneq c a l)
    (s : ∀ i j,u i j=u j i) (z : ∀ i,∑ j,a j*u i j=0) :
    2*l*massF a u ≤ rowDir c a u := by
  have w : rowDir c a u = ∑ k,a k*(2*∑ i,a i*u k i*sipOne c a (u k) i) := by
    unfold rowDir
    simp only [edge_energy hc,mul_sum]
    rw [sum_comm (f:=fun k i => ∑ j,a k*(c i j*a i*a j*(u k i-u k j)^2))]
    apply sum_congr rfl
    intro i _
    conv => rhs; rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    rw [s i k,s j k]
    ring
  rw [w,massF,mul_sum]
  apply sum_le_sum
  intro i _
  have t := h (u i)
  rw [norm,z] at t
  have p := ha i
  linear_combination 2*a i*t

lemma leading_bound (hc : sipConductance parent c) (ha : ∀ i,0 < a i)
    (norm : ∑ i,a i = 1) (h : OneIneq c a l) (s : ∀ i j,u i j=u j i) :
    2*l*spread a u ≤ rowDir c a u - rowEnergy c a u := by
  rw [← doubleCenter_mass norm s,← center_dir norm]
  exact dir_bound hc ha norm h (by intro i j; unfold doubleCenter; rw [s i j]; ring)
    (doubleCenter_zero norm u)
end Caterpillar

namespace Caterpillar
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
  {a : Fin n → ℝ} {l : ℝ}

def EdgeBound (c : Fin n → Fin n → ℝ) (a : Fin n → ℝ) (l : ℝ) :=
  ∀ u : Fin n → Fin n → ℝ, (∀ i j,u i j=u j i) → (∀ i,u i i=0) →
    let A := ∑ i,a i
    l*((A+2)*massF a u - 2*rowMass a u + totalAvg a u^2/(A+1)) ≤
      (A+2)*(∑ i,∑ j,c i j*a i*a j*edgeCost a u i j)-rowEnergy c a u

theorem edge_iff (hmn : m ≤ n) (hc : sipConductance parent c) (ha : ∀ i,0 < a i) :
    ResidualBound c a l ↔ EdgeBound c a l := by
  have nn : 0 ≤ ∑ i,a i := Finset.sum_nonneg fun i _ => (ha i).le
  have hp : 0 < (∑ i,a i)+2 := by positivity
  constructor
  · intro h u s d
    have q : 0 ≤ form c a l (restore a u) (restore a u) :=
      residual_ray hmn hc ha h ⟨_,restore_sym a s,restore_zero ha d⟩
    rw [project_form hc ha s d,hollow_base hc a s d] at q
    have t := offset_energy hc ha s d l
    dsimp only at t ⊢
    linear_combination ((∑ i,a i)+2)*q - t
  intro h r _ g s ne e z
  have b : ∀ i j,hollow g i j = hollow g j i := by
    intro i j
    rw [hollow,hollow,s i j,add_comm]
  have d : ∀ i,hollow g i i = 0 := by intro i; unfold hollow; ring
  have q := h (hollow g) b d
  have t := offset_energy hc ha b d l
  have w := project_form hc ha b d l
  rw [hollow_restore ha z,hollow_base hc a b d] at w
  have p := bracket_pos ha g ne
  apply le_of_mul_le_mul_right _ p
  apply le_of_mul_le_mul_left _ hp
  rw [form,bracket_eigen g e] at w
  dsimp only at q t
  linear_combination q + t - ((∑ i,a i)+2)*w
end Caterpillar

namespace Caterpillar
open Finset
variable {n : ℕ} {a : Fin n → ℝ}

noncomputable def touch (c : Fin n → Fin n → ℝ) (a : Fin n → ℝ)
    (u : Fin n → Fin n → ℝ) := ∑ i,∑ j,c i j*a i*a j*u i j^2

lemma scale_mass (a : Fin n → ℝ) (u : Fin n → Fin n → ℝ) (t : ℝ) :
    massF (fun i => t*a i) u = t^2*massF a u := by
  unfold massF
  simp only [mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

lemma scale_rows (a : Fin n → ℝ) (u : Fin n → Fin n → ℝ) (t : ℝ) (i) :
    rowAvg (fun j => t*a j) u i = t*rowAvg a u i := by
  simp only [rowAvg,mul_assoc,mul_sum]

lemma scale_total (a : Fin n → ℝ) (u : Fin n → Fin n → ℝ) (t : ℝ) :
    totalAvg (fun j => t*a j) u = t^2*totalAvg a u := by
  unfold totalAvg
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [scale_rows]
  ring

lemma scale_row_mass (a : Fin n → ℝ) (u : Fin n → Fin n → ℝ) (t : ℝ) :
    rowMass (fun j => t*a j) u = t^3*rowMass a u := by
  unfold rowMass
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [scale_rows]
  ring

lemma scale_energy (a : Fin n → ℝ) (u c : Fin n → Fin n → ℝ) (t : ℝ) :
    rowEnergy c (fun j => t*a j) u = t^4*rowEnergy c a u := by
  unfold rowEnergy
  simp only [scale_rows,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

lemma scale_cost (a : Fin n → ℝ) (u c : Fin n → Fin n → ℝ) (t : ℝ) :
    (∑ i,∑ j,c i j*(t*a i)*(t*a j)*edgeCost (fun k => t*a k) u i j) =
      t^3*rowDir c a u + 2*t^2*touch c a u := by
  unfold rowDir touch
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  unfold edgeCost
  simp only [mul_assoc t (a _),← mul_sum]
  ring
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
    {a : Fin n → ℝ} {l t : ℝ} {u : Fin n → Fin n → ℝ}

noncomputable def leading (c : Fin n → Fin n → ℝ) (a : Fin n → ℝ) (l : ℝ)
    (u : Fin n → Fin n → ℝ) := rowDir c a u - rowEnergy c a u - l*spread a u

noncomputable def middle (c : Fin n → Fin n → ℝ) (a : Fin n → ℝ) (l : ℝ)
    (u : Fin n → Fin n → ℝ) := rowDir c a u + touch c a u - l*massF a u

lemma leading_nonneg (hc : sipConductance parent c) (ha : ∀ i,0 < a i)
    (norm : ∑ i,a i = 1) (h : OneIneq c a l) (hl : 0 < l)
    (s : ∀ i j,u i j=u j i) : 0 ≤ leading c a l u := by
  have z : 0 ≤ spread a u := by
    rw [← doubleCenter_mass norm s]
    exact sum_nonneg fun i _ => mul_nonneg (ha i).le (sum_nonneg fun j _ =>
      mul_nonneg (ha j).le (sq_nonneg _))
  unfold leading
  linear_combination leading_bound hc ha norm h s + l*z

lemma scale_poly (norm : ∑ i,a i = 1) (ht : 0 < t) :
    EdgeBound c (fun i => t*a i) (t*l) ↔
    ∀ u : Fin n → Fin n → ℝ, (∀ i j,u i j=u j i) → (∀ i,u i i=0) →
      0 ≤ t^2*leading c a l u + 2*t*middle c a l u + 4*touch c a u +
        l*t^2/(t+1)*totalAvg a u^2 := by
  unfold EdgeBound
  apply forall_congr'
  intro v
  apply forall_congr'
  intro _
  apply forall_congr'
  intro _
  dsimp only
  rw [← mul_sum,norm,mul_one,scale_mass,scale_row_mass,scale_total,scale_cost,scale_energy]
  unfold leading middle spread
  have hp : 0 < t+1 := by positivity
  rw [← sub_nonneg]
  conv => rhs; rw [← mul_nonneg_iff_of_pos_left (sq_pos_of_pos ht)]
  apply iff_of_eq
  apply congrArg (fun b : ℝ => 0 ≤ b)
  field_simp
  ring
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
    {a : Fin n → ℝ} {l t : ℝ}

lemma scale_least (c : Fin n → Fin n → ℝ) (ht : 0 < t)
    (hl : IsLeast (sipOneSpectrum c a) l) :
    IsLeast (sipOneSpectrum c (fun i => t*a i)) (t*l) := by
  have e (f : Fin n → ℝ) (i) :
      sipOne c (fun j => t*a j) f i = t*sipOne c a f i := by
    unfold sipOne
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  constructor
  · obtain ⟨p,f,ne,h⟩ := hl.1
    exact ⟨mul_pos ht p,f,ne,fun i => by rw [e,h,mul_assoc]⟩
  rintro r ⟨hr,f,ne,h⟩
  rw [mul_comm t l]
  apply (le_div_iff₀ ht).mp
  apply hl.2
  refine ⟨div_pos hr ht,f,ne,?_⟩
  intro i
  have b := h i
  rw [e] at b
  rw [div_mul_eq_mul_div]
  exact (eq_div_iff ht.ne').mpr (by rw [mul_comm]; exact b)
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
    {a : Fin n → ℝ} {l : ℝ} {u : Fin n → Fin n → ℝ}

lemma skew_mass (ha : ∀ i,0 < a i) (norm : ∑ i,a i = 1)
    (s : ∀ i j,u i j = -u j i) : 2*rowMass a u ≤ massF a u := by
  let r := rowAvg a u
  let F := fun i j => a i*(a j*(u i j^2-4*u i j*r i+2*r i^2-2*r i*r j))
  have p : 0 ≤ ∑ i,∑ j,F i j := by
    have b : 0 ≤ ∑ i,∑ j,(F i j+F j i) := by
      apply sum_nonneg
      intro i _
      apply sum_nonneg
      intro j _
      unfold F
      rw [s j i]
      convert mul_nonneg (mul_nonneg (mul_pos (ha i) (ha j)).le (by norm_num : (0:ℝ) ≤ 2))
        (sq_nonneg (u i j-r i+r j)) using 1
      ring
    simp only [sum_add_distrib] at b
    rw [sum_comm (f:=fun i j => F j i)] at b
    linarith
  have eq (i) : ∑ j,F i j = a i*(∑ j,a j*u i j^2) - 2*(a i*r i^2) -
      2*totalAvg a u*(a i*r i) := by
    unfold F
    rw [← mul_sum]
    simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
    have e : ∑ j,a j*(4*u i j*r i) = 4*r i*r i := by
      simp only [r,rowAvg,mul_sum,mul_assoc,mul_left_comm,mul_comm]
    have t : ∑ j,a j*(2*r i*r j) = 2*r i*totalAvg a u := by
      unfold totalAvg
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      change a j*(2*r i*r j)=2*r i*(a j*r j)
      ring
    rw [e,t,← sum_mul,norm]
    ring
  simp only [eq,sum_sub_distrib,← mul_sum] at p
  change 0 ≤ massF a u - 2*rowMass a u - 2*totalAvg a u*totalAvg a u at p
  nlinarith [sq_nonneg (totalAvg a u)]

lemma skew_gap (hc : sipConductance parent c) (ha : ∀ i,0 < a i)
    (norm : ∑ i,a i = 1) (h : OneIneq c a l) (hl : 0 < l)
    (s : ∀ i j,u i j = -u j i) : l*massF a u ≤ rowDir c a u := by
  have w : rowDir c a u = ∑ k,a k*(2*∑ i,a i*u k i*sipOne c a (u k) i) := by
    unfold rowDir
    simp only [edge_energy hc,mul_sum]
    rw [sum_comm (f:=fun k i => ∑ j,a k*(c i j*a i*a j*(u k i-u k j)^2))]
    apply sum_congr rfl
    intro i _
    conv => rhs; rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    rw [s i k,s j k]
    ring
  have b : 2*l*(massF a u-rowMass a u) ≤ rowDir c a u := by
    rw [w,massF,rowMass,← sum_sub_distrib,mul_sum]
    apply sum_le_sum
    intro i _
    have t := h (u i)
    rw [norm,one_mul,one_mul] at t
    have p := ha i
    unfold rowAvg
    linear_combination 2*a i*t
  linear_combination b + l * skew_mass ha norm s
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
    {a : Fin n → ℝ} {u : Fin n → Fin n → ℝ}

def spinePos (p : Fin n → Fin m) (i : Fin n) := if i.val < m then i.val else (p i).val

noncomputable def orient (p : Fin n → Fin m) (u : Fin n → Fin n → ℝ) (i j : Fin n) :=
  if spinePos p i < spinePos p j ∨ (spinePos p i = spinePos p j ∧ i.val < j.val)
  then u i j else -u i j

lemma orient_skew (p : Fin n → Fin m) (s : ∀ i j,u i j=u j i) (d : ∀ i,u i i=0)
    (i j) : orient p u i j = -orient p u j i := by
  by_cases e : i = j
  · subst j
    simp [orient,d]
  unfold orient
  rw [s i j]
  split_ifs <;> first | omega | ring

lemma orient_mass (p : Fin n → Fin m) (a : Fin n → ℝ) (u : Fin n → Fin n → ℝ) :
    massF a (orient p u) = massF a u := by
  have e (i j) : orient p u i j ^ 2 = u i j ^ 2 := by unfold orient; split <;> ring
  simp only [massF,e]

lemma edge_vanish (hc : sipConductance parent c) (ha : ∀ i,0 < a i)
    (z : touch c a u = 0) {i j} (f : sipForward parent i j) : u i j = 0 := by
  have p (x y) : 0 ≤ c x y*a x*a y*u x y^2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (hc x y).2.1 (ha x).le) (ha y).le) (sq_nonneg _)
  have b := (single_le_sum (f:=fun y => c i y*a i*a y*u i y^2)
    (fun y _ => p i y) (mem_univ j)).trans
    (single_le_sum (f:=fun x => ∑ y,c x y*a x*a y*u x y^2)
      (fun x _ => sum_nonneg fun y _ => p x y) (mem_univ i))
  change _ ≤ touch c a u at b
  rw [z] at b
  by_contra ne
  exact (mul_pos (mul_pos (mul_pos ((hc i j).2.2.mpr (Or.inl f)) (ha i)) (ha j))
    (sq_pos_of_ne_zero ne)).not_ge b
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
    {a : Fin n → ℝ} {l : ℝ} {u : Fin n → Fin n → ℝ}

lemma leaf_step (d : ∀ i,u i i=0) (z : ∀ {i j},sipForward parent i j → m ≤ j.val → u i j = 0)
    {i j} (f : sipForward parent i j) (k) :
    (orient parent u i k-orient parent u j k)^2 = (u i k-u j k)^2 := by
  by_cases b : u i k = 0
  · unfold orient
    rw [b]
    split_ifs <;> ring
  by_cases e : u j k = 0
  · unfold orient
    rw [e]
    split_ifs <;> ring
  have diff (x : Fin n) (hx : x.val < m) (ne : u x k ≠ 0) : spinePos parent k ≠ x.val := by
    unfold spinePos
    split
    · intro he
      exact ne ((Fin.ext he : k = x).symm ▸ d x)
    · intro he
      exact ne (z ⟨hx,Or.inr ⟨by omega,he⟩⟩ (by omega))
  have t := diff i f.1 b
  have pi : spinePos parent i = i.val := ite_eq_left f.1
  rcases f.2 with h | h
  · have v := diff j h.1 e
    have pj : spinePos parent j = j.val := ite_eq_left h.1
    unfold orient
    split_ifs <;> first | omega | ring
  · have pj : spinePos parent j = i.val := (ite_eq_right (not_lt.mpr h.1)).trans h.2
    unfold orient
    split_ifs <;> first | omega | ring
lemma leaf_dir (hc : sipConductance parent c)
    (d : ∀ i,u i i=0) (z : ∀ {i j},sipForward parent i j → m ≤ j.val → u i j = 0) :
    rowDir c a (orient parent u) = rowDir c a u := by
  unfold rowDir
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rcases (hc i j).2.1.eq_or_lt with h | h
  · simp [← h]
  congr 1
  apply sum_congr rfl
  intro k _
  rcases (hc i j).2.2.mp h with f | f
  · rw [leaf_step d z f k]
  · rw [sub_sq_comm,leaf_step d z f k,sub_sq_comm]
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
    {a : Fin n → ℝ} {l : ℝ} {u : Fin n → Fin n → ℝ}

lemma point_cost (hc : sipConductance parent c) (norm : ∑ i,a i = 1)
    (h : OneIneq c a l) (i : Fin n) :
    l*(a i*(1-a i)) ≤ a i*(∑ j,c i j*a j) := by
  let f : Fin n → ℝ := fun j => if j=i then 1 else 0
  have q : sipOne c a f i = ∑ j,c i j*a j := by
    apply sum_congr rfl
    intro j _
    by_cases e : j=i
    · subst j
      simp [noLoop hc]
    simp [f,e]
  have t := h f
  rw [norm,one_mul,one_mul] at t
  have w : (∑ j,a j*f j*sipOne c a f j) = a i*sipOne c a f i := by
    simp [f,mul_ite,ite_mul]
  rw [w,q] at t
  have e : (∑ j,a j*f j) = a i := by simp [f,mul_ite]
  have b : (∑ j,a j*f j^2) = a i := by simp [f,ite_pow,mul_ite]
  rw [e,b] at t
  linear_combination t
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
    {a : Fin n → ℝ} {l : ℝ}

noncomputable def oneForm (c : Fin n → Fin n → ℝ) (a f : Fin n → ℝ) :=
  ∑ j,a j*f j*sipOne c a f j

noncomputable def replaceAt (i : Fin n) (f : Fin n → ℝ) (x : ℝ) (j : Fin n) :=
  if j=i then x else f j

lemma replace_form (hc : sipConductance parent c) (a f : Fin n → ℝ) (i : Fin n)
    (zero : ∀ j,0 < c i j → f j=0) (x : ℝ) :
    oneForm c a (replaceAt i f x) = oneForm c a f +
      a i*(∑ j,c i j*a j)*(x^2-f i^2) := by
  let g := replaceAt i f x
  have gi : g i = x := by simp [g,replaceAt]
  have shift (j) : sipOne c a g j = sipOne c a f j +
      (∑ k,c j k*a k)*(g j-f j)-c j i*a i*(x-f i) := by
    have e (k) : g k-f k = if k=i then x-f i else 0 := by
      by_cases eq : k=i <;> simp [g,replaceAt,eq]
    have s : (∑ k,c j k*a k*(g k-f k)) = c j i*a i*(x-f i) := by
      simp [e,mul_ite]
    unfold sipOne
    rw [← s,sum_mul,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    ring
  have p : sipOne c a f i = (∑ j,c i j*a j)*f i := by
    rw [sum_mul]
    apply sum_congr rfl
    intro j _
    rcases (hc i j).2.1.eq_or_lt with z|z
    · simp [← z]
    simp [zero j z]
  have e (j : Fin n) : a j*g j*sipOne c a g j = a j*f j*sipOne c a f j +
      if j=i then a i*(∑ k,c i k*a k)*(x^2-f i^2) else 0 := by
    rw [shift]
    by_cases eq : j=i
    · subst j
      rw [gi,p,noLoop hc,ite_eq_left rfl]
      ring
    have gj : g j = f j := ite_eq_right eq
    rw [gj,ite_eq_right eq,(hc j i).1]
    rcases (hc i j).2.1.eq_or_lt with z|z
    · rw [← z]
      ring
    rw [zero j z]
    ring
  change (∑ j,a j*g j*sipOne c a g j) = _
  simp only [e,sum_add_distrib,oneForm,sum_ite_eq',mem_univ,ite_true]
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
    {a : Fin n → ℝ} {l : ℝ}

lemma pin_slack (hc : sipConductance parent c) (norm : ∑ i,a i = 1)
    (h : OneIneq c a l) (f : Fin n → ℝ) (i : Fin n)
    (zero : ∀ j,0 < c i j → f j=0) (x : ℝ) :
    l*((∑ j,a j*f j^2)+a i*(x^2-f i^2)-
      ((∑ j,a j*f j)+a i*(x-f i))^2)-
      a i*(∑ j,c i j*a j)*(x^2-f i^2) ≤ oneForm c a f := by
  have p := h (replaceAt i f x)
  rw [norm,one_mul,one_mul] at p
  have e (F : ℝ → ℝ) : (∑ j,a j*F (replaceAt i f x j)) =
      (∑ j,a j*F (f j))+a i*(F x-F (f i)) := by
    have b (j) : a j*F (replaceAt i f x j) = a j*F (f j) +
        if j=i then a i*(F x-F (f i)) else 0 := by
      by_cases eq : j=i
      · subst j
        simp [replaceAt]
        ring
      simp [replaceAt,eq]
    simp only [b,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  have q := e (fun y => y^2)
  have r := e (fun y => y)
  rw [q,r] at p
  apply sub_le_iff_le_add.mpr
  rw [← replace_form hc a f i zero x]
  exact p
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
    {a : Fin n → ℝ} {l : ℝ}

lemma perturb_form (hc : sipConductance parent c) (a f z : Fin n → ℝ) :
    oneForm c a (fun i => f i+z i) =
    oneForm c a f + ∑ i,a i*z i*(2*sipOne c a f i+sipOne c a z i) := by
  have e (i) : sipOne c a (fun j => f j+z j) i = sipOne c a f i+sipOne c a z i := by
    unfold sipOne
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    ring
  unfold oneForm
  calc
    _ = (∑ i,a i*f i*sipOne c a z i) +
        ∑ i,(a i*f i*sipOne c a f i+a i*z i*(sipOne c a f i+sipOne c a z i)) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [e]
      ring
    _ = _ := by
      rw [one_reversible hc a f z,← sum_add_distrib,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      ring
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
    {a : Fin n → ℝ} {l : ℝ}

noncomputable def deficit (c : Fin n → Fin n → ℝ) (a : Fin n → ℝ) (l : ℝ)
    (f : Fin n → ℝ) := oneForm c a f -
  l*((∑ j,a j*f j^2)-(∑ j,a j*f j)^2)

lemma deficit_nonneg (norm : ∑ i,a i = 1) (h : OneIneq c a l) (f : Fin n → ℝ) :
    0 ≤ deficit c a l f := by
  have b := h f
  rw [norm,one_mul,one_mul] at b
  exact sub_nonneg.mpr b

lemma deficit_shift (hc : sipConductance parent c) (a f z : Fin n → ℝ) (l : ℝ) :
    deficit c a l (fun i => f i+z i) = deficit c a l f + deficit c a l z +
      2*∑ i,a i*z i*(sipOne c a f i-l*(f i-∑ j,a j*f j)) := by
  have avg : (∑ j,a j*(f j+z j)) = (∑ j,a j*f j)+(∑ j,a j*z j) := by
    simp only [mul_add,sum_add_distrib]
  have e : (∑ j,a j*(f j+z j)^2) =
      (∑ j,a j*f j^2)+(∑ j,a j*z j^2)+2*(∑ j,a j*z j*f j) := by
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    ring
  have t : (∑ i,a i*z i*(sipOne c a f i-l*(f i-∑ j,a j*f j))) =
      (∑ i,a i*z i*sipOne c a f i)-l*(∑ j,a j*z j*f j)+
      l*(∑ j,a j*f j)*(∑ i,a i*z i) := by
    rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    ring
  have b : (∑ i,a i*z i*(2*sipOne c a f i+sipOne c a z i)) =
      2*(∑ i,a i*z i*sipOne c a f i)+oneForm c a z := by
    unfold oneForm
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    ring
  unfold deficit
  rw [perturb_form hc,b,e,avg,t]
  ring
end Caterpillar

namespace Caterpillar
open Finset
variable {n : ℕ} {a : Fin n → ℝ} {S : Fin n → Fin n → ℝ}

noncomputable def skewCenter (a : Fin n → ℝ) (S : Fin n → Fin n → ℝ) (i j : Fin n) :=
  S i j-rowAvg a S i+rowAvg a S j

lemma skew_average (sk : ∀ i j,S i j= -S j i) (a : Fin n → ℝ) :
    totalAvg a S=0 := by
  have t : totalAvg a S = -totalAvg a S := by
    unfold totalAvg rowAvg
    simp only [mul_sum,← sum_neg_distrib]
    conv => rhs; rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [sk i j]
    ring
  linarith

lemma skew_square (norm : ∑ i,a i=1) (sk : ∀ i j,S i j= -S j i) :
    massF a (skewCenter a S) = massF a S-2*rowMass a S := by
  let r := rowAvg a S
  have col (j) : ∑ i,a i*S i j = -r j := by
    simp only [sk _ j,mul_neg,sum_neg_distrib,r,rowAvg]
  have eq (i j) : skewCenter a S i j^2 =
      S i j^2+r i^2+r j^2-2*S i j*r i+2*S i j*r j-2*r i*r j := by
    unfold skewCenter r
    ring
  have c : (∑ i,a i*(∑ j,a j*(2*S i j*r j))) = -2*rowMass a S := by
    simp only [mul_sum,rowMass]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    calc
      _ = a j*2*r j*(∑ i,a i*S i j) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [col];unfold r;ring
  have avg : ∑ j,a j*r j = 0 := skew_average sk a
  have row (i) : ∑ j,a j*skewCenter a S i j^2 =
      (∑ j,a j*S i j^2)-r i^2+rowMass a S+(∑ j,a j*(2*S i j*r j)) := by
    have q : ∑ j,a j*(2*S i j*r i) = 2*r i*r i := by
      calc
        _ = 2*r i*(∑ j,a j*S i j) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro j _
          ring
        _ = _ := rfl
    have t : ∑ j,a j*(2*r i*r j) = 0 := by
      rw [show (0:ℝ)=2*r i*(∑ j,a j*r j) by rw [avg,mul_zero],mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    simp only [eq,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,q,t,← sum_mul,norm]
    change _ = _ - r i^2+(∑ j,a j*r j^2)+_
    ring
  unfold massF
  simp only [row,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,c,← sum_mul,norm]
  unfold rowMass r
  ring
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
    {a : Fin n → ℝ} {l : ℝ} {u : Fin n → Fin n → ℝ}

lemma skew_strengthened (hc : sipConductance parent c) (ha : ∀ i,0 < a i)
    (norm : ∑ i,a i = 1) (h : OneIneq c a l)
    (s : ∀ i j,u i j = -u j i) : l*massF a u + l*massF a (skewCenter a u) ≤ rowDir c a u := by
  have w : rowDir c a u = ∑ k,a k*(2*∑ i,a i*u k i*sipOne c a (u k) i) := by
    unfold rowDir
    simp only [edge_energy hc,mul_sum]
    rw [sum_comm (f:=fun k i => ∑ j,a k*(c i j*a i*a j*(u k i-u k j)^2))]
    apply sum_congr rfl
    intro i _
    conv => rhs; rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    rw [s i k,s j k]
    ring
  have b : 2*l*(massF a u-rowMass a u) ≤ rowDir c a u := by
    rw [w,massF,rowMass,← sum_sub_distrib,mul_sum]
    apply sum_le_sum
    intro i _
    have t := h (u i)
    rw [norm,one_mul,one_mul] at t
    have p := ha i
    unfold rowAvg
    linear_combination 2*a i*t
  rw [skew_square norm s]
  linear_combination b

theorem free_strict (hmn : m ≤ n) (hc : sipConductance parent c) (ha : ∀ i,0 < a i)
    (norm : ∑ i,a i=1) (h : OneIneq c a l) (hl : 0 < l)
    (s : ∀ i j,u i j=u j i) (d : ∀ i,u i i=0)
    (z : ∀ {i j},sipForward parent i j → m ≤ j.val → u i j=0)
    (nz : ∃ i j,u i j ≠ 0) : 0 < middle c a l u := by
  let S := orient parent u
  have b := skew_strengthened hc ha norm h (orient_skew parent s d)
  rw [leaf_dir hc d z,orient_mass] at b
  have nn (i) : 0 ≤ a i*∑ j,a j*skewCenter a S i j^2 :=
    mul_nonneg (ha i).le (sum_nonneg fun j _ => mul_nonneg (ha j).le (sq_nonneg _))
  have nm : 0 ≤ massF a (skewCenter a S) := sum_nonneg fun i _ => nn i
  have nt : 0 ≤ touch c a u := sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (hc i j).2.1 (ha i).le) (ha j).le) (sq_nonneg _)
  by_contra! bad
  unfold middle at bad
  change l * massF a u + l * massF a (skewCenter a S) ≤ rowDir c a u at b
  have t : touch c a u=0 := by linarith only [nt,b,bad,mul_nonneg hl.le nm]
  have m0 : massF a (skewCenter a S) ≤ 0 := by
    apply le_of_mul_le_mul_left _ hl
    linarith only [t,b,bad]
  have center (i j) : skewCenter a S i j=0 := by
    by_contra ne
    apply m0.not_gt
    exact sum_pos' (fun k _ => nn k) ⟨i,mem_univ _,mul_pos (ha i)
      (sum_pos' (fun k _ => mul_nonneg (ha k).le (sq_nonneg _))
        ⟨j,mem_univ _,mul_pos (ha j) (sq_pos_of_ne_zero ne)⟩)⟩
  have edge (i j) (e : 0 < c i j) : rowAvg a S i=rowAvg a S j := by
    have zero : u i j=0 := by
      rcases (hc i j).2.2.mp e with f|f
      · exact edge_vanish hc ha t f
      rw [s]; exact edge_vanish hc ha t f
    have eq := center i j
    have si : S i j=0 := by simp [S,orient,zero]
    rw [skewCenter,si] at eq
    linarith
  obtain ⟨i,j,ne⟩ := nz
  have eq := center i j
  rw [skewCenter,connected hmn hc _ edge i j,sub_add_cancel] at eq
  unfold S orient at eq
  split at eq
  · exact ne eq
  exact ne (neg_eq_zero.mp eq)
end Caterpillar
