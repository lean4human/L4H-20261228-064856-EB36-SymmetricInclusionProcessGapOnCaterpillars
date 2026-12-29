import GapProof1

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
    {a : Fin n → ℝ} {l : ℝ} {u g : Fin n → Fin n → ℝ}

lemma sym_dir (hc : sipConductance parent c) (s : ∀ i j,u i j=u j i) (a : Fin n → ℝ) :
    rowDir c a u = 2*∑ i,a i*oneForm c a (u i) := by
  unfold rowDir oneForm
  have t (i) : 2*(a i*∑ x,a x*u i x*sipOne c a (u i) x) =
      a i*∑ x,∑ y,c x y*a x*a y*(u i x-u i y)^2 := by
    rw [mul_left_comm,edge_energy hc]
  conv => rhs; rw [mul_sum]; simp only [t]
  simp only [mul_sum]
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
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
    {a : Fin n → ℝ} {l : ℝ} {u : Fin n → Fin n → ℝ}

noncomputable def pairResidual (c : Fin n → Fin n → ℝ) (a : Fin n → ℝ) (l : ℝ)
    (u : Fin n → Fin n → ℝ) (i j : Fin n) :=
  sipOne c a (u i) j + sipOne c a (u j) i + (c i j-l)*u i j

lemma residual_form (hc : sipConductance parent c) (s : ∀ i j,u i j=u j i)
    (a : Fin n → ℝ) (l : ℝ) :
    middle c a l u = ∑ i,∑ j,a i*a j*u i j*pairResidual c a l u i j := by
  let F := fun i j => a i*(a j*u i j*sipOne c a (u i) j)
  have eq (i j) : a i*a j*u i j*pairResidual c a l u i j =
      F i j + F j i + c i j*a i*a j*u i j^2 - l*(a i*(a j*u i j^2)) := by
    unfold F pairResidual
    rw [s j i]
    ring
  simp only [eq,sum_sub_distrib,sum_add_distrib]
  rw [sum_comm (f:=fun i j => F j i),middle,sym_dir hc s]
  simp only [F,oneForm,touch,massF,← mul_sum]
  ring
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
    {a : Fin n → ℝ} {l : ℝ} {u : Fin n → Fin n → ℝ}

theorem nonedge_positive (hmn : m ≤ n) (hc : sipConductance parent c)
    (ha : ∀ i,0 < a i) (norm : ∑ i,a i=1) (h : OneIneq c a l) (hl : 0 < l)
    (s : ∀ i j,u i j=u j i) (d : ∀ i,u i i=0)
    (pin : ∀ i j,0 < c i j → 0 ≤ u i j)
    (res : ∀ i j,i ≠ j → c i j=0 →
      0 ≤ pairResidual c a l u i j) : ∀ i j,0 ≤ u i j := by
  let v := fun i j => min (u i j) 0
  have sv (i j) : v i j=v j i := by simp only [v,s i j]
  have dv (i) : v i i=0 := by simp [v,d]
  have z : ∀ {i j},sipForward parent i j → m ≤ j.val → v i j=0 := by
    intro i j f _
    exact min_eq_right (pin i j ((hc i j).2.2.mpr (.inl f)))
  have cmp (i j) (eq : v i j=u i j) : sipOne c a (u i) j ≤ sipOne c a (v i) j := by
    apply sum_le_sum
    intro k _
    rw [eq]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (min_le_left _ _) _)
      (mul_nonneg (hc j k).2.1 (ha k).le)
  intro x y
  by_contra! bad
  have pos := free_strict hmn hc ha norm h hl sv dv z
    ⟨x,y,fun eq => bad.ne ((min_eq_left bad.le).symm.trans eq)⟩
  rw [residual_form hc sv] at pos
  apply pos.not_ge
  apply sum_nonpos
  intro i _
  apply sum_nonpos
  intro j _
  by_cases b : 0 ≤ u i j
  · rw [show v i j=0 from min_eq_right b,mul_zero,zero_mul]
  have eq : v i j=u i j := min_eq_left (le_of_not_ge b)
  have rev : v j i=u j i := (sv j i).trans (eq.trans (s i j))
  have ne : i ≠ j := by rintro rfl; exact b (d i).ge
  have low := res i j ne (le_antisymm (le_of_not_gt fun p => b (pin i j p)) (hc i j).2.1)
  apply mul_nonpos_of_nonpos_of_nonneg
  · exact mul_nonpos_of_nonneg_of_nonpos (mul_pos (ha i) (ha j)).le (min_le_right _ _)
  exact low.trans (add_le_add (add_le_add (cmp i j eq) (cmp j i rev))
    (le_of_eq (congrArg (fun t => (c i j-l)*t) eq.symm)))
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
    {a : Fin n → ℝ} {l : ℝ} {u : Fin n → Fin n → ℝ}

open scoped Classical in
noncomputable def killedMap (_parent : Fin n → Fin m) (c : Fin n → Fin n → ℝ)
    (a : Fin n → ℝ) (l : ℝ) :
    (Fin n → Fin n → ℝ) →ₗ[ℝ] (Fin n → Fin n → ℝ) where
  toFun u i j := if i=j ∨ 0 < c i j then u i j
    else if i < j then pairResidual c a l u i j else u i j-u j i
  map_add' u v := by
    funext i j
    simp only [Pi.add_apply]
    split
    · rfl
    split
    · simp only [pairResidual,sipOne,Pi.add_apply,add_sub_add_comm,mul_add,sum_add_distrib]
      ring
    ring
  map_smul' r u := by
    funext i j
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    split
    · rfl
    split
    · simp only [pairResidual,sipOne,Pi.smul_apply,smul_eq_mul,← mul_sub,
        mul_left_comm (c j _ * a _) r,mul_left_comm (c i _ * a _) r,← mul_sum]
      ring
    ring

theorem killed_bijective (hmn : m ≤ n) (hc : sipConductance parent c)
    (ha : ∀ i,0 < a i) (norm : ∑ i,a i=1) (h : OneIneq c a l) (hl : 0 < l) :
    Function.Bijective (killedMap parent c a l) := by
  have inj : Function.Injective (killedMap parent c a l) := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro u hu
    have eq : killedMap parent c a l u=0 := hu
    have atij (i j) := congrFun (congrFun eq i) j
    simp only [killedMap,LinearMap.coe_mk,AddHom.coe_mk,Pi.zero_apply] at atij
    have diag (i) : u i i=0 := by simpa using atij i i
    have pin (i j) (e : 0 < c i j) : u i j=0 := by
      simpa [e] using atij i j
    have ordered (i j : Fin n) (lt : i < j) : u i j=u j i ∧
        u i j*pairResidual c a l u i j=0 := by
      by_cases b : 0 < c i j
      · rw [pin i j b,pin j i ((hc i j).1 ▸ b),zero_mul]
        exact ⟨rfl,rfl⟩
      have rev : ¬ (0 < c j i) := by
        rw [← (hc i j).1]; exact b
      have sym : u j i-u i j=0 := by simpa [rev,lt.ne',lt.not_gt] using atij j i
      have res : pairResidual c a l u i j=0 := by simpa [lt.ne,b,lt] using atij i j
      exact ⟨(sub_eq_zero.mp sym).symm,by rw [res,mul_zero]⟩
    have s (i j) : u i j=u j i := by
      rcases lt_trichotomy i j with lt|rfl|gt
      · exact (ordered i j lt).1
      · rfl
      exact (ordered j i gt).1.symm
    apply (Submodule.mem_bot _).mpr
    funext i j
    change u i j=0
    by_contra ne
    have pos := free_strict hmn hc ha norm h hl s diag
      (fun {x y} f _ => pin x y ((hc x y).2.2.mpr (.inl f))) ⟨i,j,ne⟩
    rw [residual_form hc s] at pos
    apply pos.ne
    symm
    apply sum_eq_zero
    intro x _
    apply sum_eq_zero
    intro y _
    rw [mul_assoc]
    rcases lt_trichotomy x y with lt|rfl|gt
    · rw [(ordered x y lt).2,mul_zero]
    · rw [diag,zero_mul,mul_zero]
    have flip : pairResidual c a l u x y=pairResidual c a l u y x := by
      unfold pairResidual
      rw [(hc x y).1,s x y,add_comm (sipOne _ _ _ _)]
    rw [flip,s x y,(ordered y x gt).2,mul_zero]
  exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp inj⟩
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
    {a : Fin n → ℝ} {l : ℝ}

theorem slow_maximum (hc : sipConductance parent c) (ha : ∀ i,0 < a i)
    (norm : ∑ i,a i=1) (h : OneIneq c a l)
    (i : Fin n) (slow : exitRate c a i < l) (f : Fin n → ℝ)
    (bd : ∀ j,0 < c i j → 0 ≤ f j)
    (rhs : ∀ j,j ≠ i → c i j=0 → l*f j ≤ sipOne c a f j) :
    ∀ j,j ≠ i → 0 ≤ f j := by
  intro k ne
  by_contra! bad
  let g := fun j => if j=i then (0:ℝ) else max (-f j) 0
  have gi : g i=0 := by simp [g]
  have nn (j) : 0 ≤ g j := by unfold g; split; exact le_rfl; exact le_max_right _ _
  have zero (j) (e : 0 < c i j) : g j=0 := by
    simp [g,max_eq_right (neg_nonpos.mpr (bd j e))]
  have gk : 0 < g k := by
    simp only [g,ite_eq_right ne]
    exact lt_of_lt_of_le (neg_pos.mpr bad) (le_max_left _ _)
  let x := -(∑ j,a j*g j)/a i
  have xn : x < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos
    (sum_pos' (fun j _ => mul_nonneg (ha j).le (nn j))
      ⟨k,mem_univ _,mul_pos (ha k) gk⟩)) (ha i)
  have avg : (∑ j,a j*g j)+a i*(x-g i)=0 := by
    rw [gi,sub_zero,mul_div_cancel₀ _ (ha i).ne',add_neg_cancel]
  have p := pin_slack hc norm h g i zero x
  rw [avg,gi] at p
  have strict : 0 < a i*x^2*(l-exitRate c a i) :=
    mul_pos (mul_pos (ha i) (sq_pos_of_ne_zero xn.ne)) (sub_pos.mpr slow)
  have upper : oneForm c a g ≤ l*(∑ j,a j*g j^2) := by
    unfold oneForm
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    rcases (nn j).eq_or_lt with eq|lt
    · simp [← eq]
    have ji : j ≠ i := fun e => lt.ne (by rw [e,gi])
    have off : c i j=0 := le_antisymm (le_of_not_gt fun e => lt.ne (zero j e).symm) (hc i j).2.1
    have gj : g j= -f j := by
      simp only [g,ite_eq_right ji] at lt ⊢
      exact max_eq_left (le_of_not_gt fun p => lt.ne (max_eq_right p.le).symm)
    have cmp : sipOne c a g j ≤ -sipOne c a f j := by
      unfold sipOne
      rw [gj,← sum_neg_distrib]
      apply sum_le_sum
      intro t _
      by_cases et : t=i
      · simp [et,(hc j i).1,off]
      rw [← mul_neg]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hc j t).2.1 (ha t).le)
      have qt : -f t ≤ g t := by simp [g,et]
      linarith
    have d : sipOne c a g j ≤ l*g j := by rw [gj,mul_neg]; exact cmp.trans (neg_le_neg (rhs j ji off))
    exact (mul_le_mul_of_nonneg_left d (mul_pos (ha j) lt).le).trans_eq (by ring)
  unfold exitRate at strict
  linarith only [p,strict,upper]
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
    {a : Fin n → ℝ} {l : ℝ}

theorem slow_eigen (hmn : m ≤ n) (hc : sipConductance parent c) (ha : ∀ i,0 < a i)
    (norm : ∑ i,a i=1) (h : OneIneq c a l) (spec : l ∈ sipOneSpectrum c a)
    (i : Fin n) (hi : m ≤ i.val) (slow : exitRate c a i < l) :
    ∃ H : Fin n → ℝ, (∀ j,sipOne c a H j=l*H j) ∧ H (rootOf hmn parent i)=1 ∧
      H i= -exitRate c a i/(l-exitRate c a i) ∧ ∀ j,j ≠ i → 1 ≤ H j := by
  obtain ⟨hl,f,⟨k,nz⟩,eig⟩ := spec
  let v := rootOf hmn parent i
  have root (j) (p : 0 < c i j) : j=v := Fin.ext ((pendant_support hc hi j).mp p)
  have leaf (u : Fin n → ℝ) (e : ∀ j,sipOne c a u j=l*u j) :
      (l-exitRate c a i)*u i= -exitRate c a i*u v := by
    have q := e i
    rw [leaf_action hmn hc hi] at q
    unfold exitRate v
    linear_combination -q
  have nv : f v ≠ 0 := by
    intro z
    by_cases ik : k=i
    · subst k
      have w := leaf f eig
      rw [z,mul_zero] at w
      exact nz ((mul_eq_zero.mp w).resolve_left (sub_pos.mpr slow).ne')
    have lo := slow_maximum hc ha norm h i slow f
      (fun j p => by rw [root j p,z]) (fun j _ _ => (eig j).ge) k ik
    have up := slow_maximum hc ha norm h i slow (fun j => -f j)
      (fun j p => by simp [root j p,z]) (by
        intro j _ _
        rw [mul_neg,← eig]
        unfold sipOne
        simp only [← sum_neg_distrib,← mul_neg,neg_sub_neg,neg_sub]
        exact le_rfl
        ) k ik
    exact nz (by linarith)
  let H := fun j => f j / f v
  have ev (j) : sipOne c a H j=l*H j := by
    unfold H sipOne
    simp only [← sub_div,← mul_div_assoc,← sum_div]
    rw [← eig]
    rfl
  have hv : H v=1 := div_self nv
  refine ⟨H,ev,hv,?_,?_⟩
  · apply (eq_div_iff (sub_pos.mpr slow).ne').mpr
    rw [mul_comm,leaf H ev,hv,mul_one]
  intro j ne
  have b := slow_maximum hc ha norm h i slow (fun t => H t-1)
    (fun t p => by simp [root t p,hv]) (by
      intro t _ _
      simp only [sipOne,sub_sub_sub_cancel_right]
      change l*(H t-1) ≤ sipOne c a H t
      rw [ev]
      linarith) j ne
  exact sub_nonneg.mp b
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
    {a : Fin n → ℝ} {l : ℝ} {X : Fin n → Fin n → ℝ}

theorem lift_compare (hmn : m ≤ n) (hc : sipConductance parent c)
    (ha : ∀ i,0 < a i) (norm : ∑ i,a i=1) (h : OneIneq c a l) (hl : 0 < l)
    (sym : ∀ i j,X i j=X j i)
    (res : ∀ i j,i ≠ j → c i j=0 → pairResidual c a l X i j=0)
    (H : Fin n → ℝ) (eig : ∀ j,sipOne c a H j=l*H j) (b d : ℝ)
    (bound : ∀ i j,0 < c i j → d*X i j ≤ b*(H i+H j)) :
    ∀ i j,i ≠ j → d*X i j ≤ b*(H i+H j) := by
  let U := fun i j => if i=j then 0 else b*(H i+H j)-d*X i j
  have s (i j) : U i j=U j i := by
    by_cases e : i=j
    · subst j; rfl
    have ej : ¬ j=i := fun q => e q.symm
    simp only [U,e,ej,ite_false,sym i j,add_comm (H i)]
  have action (i j) (ne : i ≠ j) (off : c i j=0) :
      sipOne c a (U i) j=b*(l*H j)-d*sipOne c a (X i) j := by
    rw [← eig]
    unfold sipOne
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    by_cases eq : i=k
    · subst k; simp [(hc j i).1,off]
    simp only [U,ite_eq_right ne,ite_eq_right eq]
    ring
  have nn : ∀ i j,0 ≤ U i j := by
    apply nonedge_positive hmn hc ha norm h hl s (fun i => by simp [U])
    · intro i j e
      have ne : i ≠ j := by rintro rfl; rw [noLoop hc] at e; exact lt_irrefl _ e
      simpa only [U,ite_eq_right ne,sub_nonneg] using bound i j e
    intro i j ne off
    apply le_of_eq
    have t := res i j ne off
    unfold pairResidual at t ⊢
    rw [action i j ne off,action j i ne.symm ((hc j i).1.trans off)]
    simp only [U,ite_eq_right ne,off] at t ⊢
    linear_combination d*t
  intro i j ne
  simpa only [U,ite_eq_right ne,sub_nonneg] using nn i j
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
    {a : Fin n → ℝ} {l z : ℝ} {X : Fin n → Fin n → ℝ}

theorem slow_average (hmn : m ≤ n) (hc : sipConductance parent c)
    (ha : ∀ i,0 < a i) (norm : ∑ i,a i=1) (h : OneIneq c a l)
    (spec : l ∈ sipOneSpectrum c a) (hz : 0 ≤ z)
    (sym : ∀ i j,X i j=X j i) (diag : ∀ i,X i i=z)
    (edge : ∀ i j,0 < c i j → X i j=z)
    (res : ∀ i j,i ≠ j → c i j=0 → pairResidual c a l X i j=0)
    (i : Fin n) (hi : m ≤ i.val) (slow : 2*exitRate c a i < l) :
    (l-2*exitRate c a i)*((∑ j,a j*X i j)-z) ≤ z*(l*a i+exitRate c a i-l) := by
  let r := exitRate c a i
  have hl := spec.1
  have lt : r < l := by unfold r; linarith
  obtain ⟨H,eig,_,val,low⟩ := slow_eigen hmn hc ha norm h spec i hi lt
  have hiH : (l-r)*H i= -r := by rw [val,mul_div_cancel₀ _ (sub_pos.mpr lt).ne']
  have mean : ∑ j,a j*H j=0 := by
    have e := one_reversible hc a (fun _ => 1) H
    simp only [mul_one,eig,mul_left_comm (a _) l,← mul_sum] at e
    have zero (j) : sipOne c a (fun _ => 1) j=0 := by simp [sipOne]
    simp only [zero,mul_zero,sum_const_zero] at e
    exact (mul_eq_zero.mp e).resolve_left hl.ne'
  have bd (x y) (p : 0 < c x y) : (l-2*r)*X x y ≤ z*(l-r)*(H x+H y) := by
    have ne : x ≠ y := by rintro rfl; rw [noLoop hc] at p; exact lt_irrefl _ p
    have t : l-2*r ≤ (l-r)*(H x+H y) := by
      by_cases e : x=i
      · subst x
        linarith only [hiH,mul_le_mul_of_nonneg_left (low y ne.symm) (sub_pos.mpr lt).le]
      by_cases u : y=i
      · subst y
        linarith only [hiH,mul_le_mul_of_nonneg_left (low x e) (sub_pos.mpr lt).le]
      linarith only [hl,mul_le_mul_of_nonneg_left (add_le_add (low x e) (low y u)) (sub_pos.mpr lt).le]
    rw [edge x y p]
    linear_combination z*t
  have cmp := lift_compare hmn hc ha norm h hl sym res H eig _ _ bd
  have sum : (l-2*r)*(∑ j,a j*X i j) ≤ z*(l-r)*(H i*(∑ j,a j)+(∑ j,a j*H j))+
      ∑ j,if j=i then a i*z*l else 0 := by
    simp only [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    by_cases e : j=i
    · subst j
      rw [diag,ite_eq_left rfl]
      apply le_of_eq
      linear_combination -2*a i*z*hiH
    rw [ite_eq_right e,add_zero]
    have ei : i ≠ j := fun q => e q.symm
    have hj := ha j
    linear_combination a j*cmp i j ei
  rw [mean,norm,sum_ite_eq',ite_eq_left (mem_univ i)] at sum
  change (l-2*r)*((∑ j,a j*X i j)-z) ≤ z*(l*a i+r-l)
  linear_combination sum + z*hiH
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
    {a : Fin n → ℝ} {l z : ℝ} {X : Fin n → Fin n → ℝ}

theorem pendant_all_rates (hmn : m ≤ n) (hc : sipConductance parent c)
    (ha : ∀ i,0 < a i) (norm : ∑ i,a i=1) (h : OneIneq c a l)
    (spec : l ∈ sipOneSpectrum c a) (hz : 0 ≤ z)
    (sym : ∀ i j,X i j=X j i) (diag : ∀ i,X i i=z)
    (edge : ∀ i j,0 < c i j → X i j=z)
    (res : ∀ i j,i ≠ j → c i j=0 → pairResidual c a l X i j=0)
    (lo : ∀ i j,z ≤ X i j) (i : Fin n) (hi : m ≤ i.val) :
    let u := ∑ j,a j*X i j
    l*(u-a i*z) ≤ exitRate c a i*(2*u-z) := by
  let u := ∑ j,a j*X i j
  have gap : l*(1-a i) ≤ exitRate c a i := by
    apply le_of_mul_le_mul_left _ (ha i)
    rw [mul_left_comm]
    exact point_cost hc norm h i
  have lower : z ≤ u := by
    calc
      z = ∑ j,a j*z := by rw [← sum_mul,norm,one_mul]
      _ ≤ u := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (lo i j) (ha j).le
  by_cases slow : 2*exitRate c a i < l
  · linear_combination slow_average hmn hc ha norm h spec hz sym diag edge res i hi slow
  have t := mul_nonneg (sub_nonneg.mpr (le_of_not_gt slow)) (sub_nonneg.mpr lower)
  change l*(u-a i*z) ≤ exitRate c a i*(2*u-z)
  linear_combination z*gap + t
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
    {a : Fin n → ℝ} {l : ℝ}

theorem killed_extension (hmn : m ≤ n) (hc : sipConductance parent c)
    (ha : ∀ i,0 < a i) (norm : ∑ i,a i=1) (h : OneIneq c a l)
    (spec : l ∈ sipOneSpectrum c a) :
    ∃ X : Fin n → Fin n → ℝ, (∀ i j,X i j=X j i) ∧ (∀ i,X i i=1) ∧
      (∀ i j,0 < c i j → X i j=1) ∧
      (∀ i j,i ≠ j → c i j=0 → pairResidual c a l X i j=0) ∧
      (∀ i j,1 ≤ X i j) ∧
      ∀ i : Fin n,m ≤ i.val →
        l*((∑ j,a j*X i j)-a i*1) ≤ exitRate c a i*(2*(∑ j,a j*X i j)-1) := by
  let Y := fun i j => if i=j ∨ 0 < c i j then (1:ℝ) else 0
  obtain ⟨X,eq⟩ := (killed_bijective hmn hc ha norm h spec.1).2 Y
  have atij (i j) := congrFun (congrFun eq i) j
  simp only [killedMap,LinearMap.coe_mk,AddHom.coe_mk,Y] at atij
  have diag (i) : X i i=1 := by simpa using atij i i
  have edge (i j) (p : 0 < c i j) : X i j=1 := by simpa [p] using atij i j
  have ord (i j : Fin n) (lt : i < j) : X i j=X j i := by
    by_cases p : 0 < c i j
    · rw [edge i j p,edge j i ((hc i j).1 ▸ p)]
    have q : ¬ 0 < c j i := by rwa [← (hc i j).1]
    have t : X j i-X i j=0 := by simpa [lt.ne',q,lt.not_gt] using atij j i
    exact (sub_eq_zero.mp t).symm
  have s (i j) : X i j=X j i := by
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact ord i j lt
    · rfl
    exact (ord j i gt).symm
  have res (i j) (ne : i ≠ j) (off : c i j=0) : pairResidual c a l X i j=0 := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · simpa [off,ne,lt] using atij i j
    have flip : pairResidual c a l X i j=pairResidual c a l X j i := by
      unfold pairResidual
      rw [(hc i j).1,s i j,add_comm (sipOne _ _ _ _)]
    rw [flip]
    simpa [ne.symm,gt,(hc j i).1,off] using atij j i
  let U := fun i j => X i j-1
  have act (i j) : sipOne c a (U i) j=sipOne c a (X i) j := by
    simp only [sipOne,U,sub_sub_sub_cancel_right]
  have nn : ∀ i j,0 ≤ U i j := by
    apply nonedge_positive hmn hc ha norm h spec.1 (fun i j => by simp only [U,s i j])
      (fun i => by simp [U,diag]) (fun i j p => by simp [U,edge i j p])
    intro i j ne off
    have t := res i j ne off
    unfold pairResidual at t ⊢
    rw [act,act,off]
    rw [off] at t
    unfold U
    linarith only [t,spec.1]
  have lo (i j) : 1 ≤ X i j := sub_nonneg.mp (nn i j)
  exact ⟨X,s,diag,edge,res,lo,pendant_all_rates hmn hc ha norm h spec zero_le_one s diag edge res lo⟩
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
    {a : Fin n → ℝ} {l z : ℝ} {X : Fin n → Fin n → ℝ}

noncomputable def killedFlux (c : Fin n → Fin n → ℝ) (a : Fin n → ℝ)
    (l : ℝ) (X : Fin n → Fin n → ℝ) (i j : Fin n) :=
  l*X i j-sipOne c a (X i) j-sipOne c a (X j) i

lemma killed_row (hc : sipConductance parent c) (sym : ∀ i j,X i j=X j i) (i : Fin n) :
    (∑ j,a j*killedFlux c a l X i j) =
      l*rowAvg a X i-sipOne c a (rowAvg a X) i := by
  have zero : (∑ j,a j*sipOne c a (X i) j)=0 := by
    have t := one_reversible hc a (fun _ => 1) (X i)
    have z0 (j) : sipOne c a (fun _ => 1) j=0 := by simp [sipOne]
    simpa only [mul_one,z0,mul_zero,sum_const_zero] using t
  have move : (∑ j,a j*sipOne c a (X j) i)=sipOne c a (rowAvg a X) i := by
    simp only [sipOne,rowAvg,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [sym j i,sym j k]
    ring
  simp only [killedFlux,mul_sub,sum_sub_distrib,zero,sub_zero,move,
    mul_left_comm (a _) l,← mul_sum,rowAvg]

lemma killed_pendant_flux (hmn : m ≤ n) (hc : sipConductance parent c)
    (sym : ∀ i j,X i j=X j i) (diag : ∀ i,X i i=z)
    (edge : ∀ i j,0 < c i j → X i j=z)
    (res : ∀ i j,i ≠ j → c i j=0 → pairResidual c a l X i j=0)
    (i : Fin n) (hi : m ≤ i.val) :
    let v := rootOf hmn parent i
    a v*killedFlux c a l X i v =
      l*(rowAvg a X i-a i*z)-exitRate c a i*(rowAvg a X i-rowAvg a X v) := by
  let v := rootOf hmn parent i
  have vi : v ≠ i := by
    have t : v.val < m := (parent i).isLt
    omega
  have di : sipOne c a (X i) i=0 := by
    apply sum_eq_zero
    intro j _
    rcases (hc i j).2.1.eq_or_lt with e|p
    · simp [← e]
    simp [diag,edge i j p]
  have split (j) : a j*killedFlux c a l X i j =
      (if j=i then a i*(l*z) else 0)+(if j=v then a v*killedFlux c a l X i v else 0) := by
    by_cases e : j=i
    · subst j; simp [killedFlux,di,diag,vi.symm]
    by_cases q : j=v
    · subst j; simp [vi]
    have off : c i j=0 := le_antisymm (le_of_not_gt fun p =>
      q (Fin.ext ((pendant_support hc hi j).mp p))) (hc i j).2.1
    have t := res i j (Ne.symm e) off
    rw [pairResidual,off] at t
    rw [ite_eq_right e,ite_eq_right q,add_zero,killedFlux]
    linear_combination -a j*t
  have t := killed_row (l:=l) (a:=a) hc sym i
  rw [leaf_action hmn hc hi] at t
  rw [sum_congr rfl (fun j _ => split j),sum_add_distrib,sum_ite_eq',sum_ite_eq',ite_eq_left (mem_univ i),ite_eq_left (mem_univ v)] at t
  dsimp only
  unfold exitRate
  unfold v at t
  linear_combination t
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
    {a : Fin n → ℝ} {l : ℝ}

theorem killed_certificate (hmn : m ≤ n) (hc : sipConductance parent c)
    (ha : ∀ i,0 < a i) (norm : ∑ i,a i=1) (h : OneIneq c a l)
    (spec : l ∈ sipOneSpectrum c a) :
    ∃ X : Fin n → Fin n → ℝ, (∀ i j,X i j=X j i) ∧ (∀ i,X i i=1) ∧
      (∀ i j,0 < c i j → X i j=1) ∧
      (∀ i j,i ≠ j → c i j=0 → pairResidual c a l X i j=0) ∧
      (∀ i j,1 ≤ X i j) ∧ (∀ i j,0 ≤ killedFlux c a l X i j) ∧
      ∀ i : Fin n,m ≤ i.val → ∀ j,0 < c i j →
        killedFlux c a l X i j ≤ c i j*(rowAvg a X i+rowAvg a X j-1) := by
  obtain ⟨X,s,d,e,r,lo,all⟩ := killed_extension hmn hc ha norm h spec
  refine ⟨X,s,d,e,r,lo,?_,?_⟩
  · have neg (i j) (eq : X i j=1) : sipOne c a (X i) j ≤ 0 := by
      apply sum_nonpos
      intro k _
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hc j k).2.1 (ha k).le)
        (sub_nonpos.mpr (eq.trans_le (lo i k)))
    intro i j
    by_cases t : X i j=1
    · unfold killedFlux
      rw [t,mul_one]
      linarith only [spec.1,neg i j t,neg j i ((s j i).trans t)]
    have ne : i ≠ j := by rintro rfl; exact t (d i)
    have off : c i j=0 := le_antisymm (le_of_not_gt fun p => t (e i j p)) (hc i j).2.1
    have w := r i j ne off
    rw [pairResidual,off] at w
    unfold killedFlux
    linarith only [w]
  intro i hi j p
  have eq : j=rootOf hmn parent i := Fin.ext ((pendant_support hc hi j).mp p)
  subst j
  have flow := killed_pendant_flux (a:=a) hmn hc s d e r i hi
  have rate : exitRate c a i=c i (rootOf hmn parent i)*a (rootOf hmn parent i) :=
    leaf_sum hmn hc hi a
  have b := all i hi
  dsimp only at flow
  rw [rate] at flow b
  apply le_of_mul_le_mul_left _ (ha (rootOf hmn parent i))
  unfold rowAvg at flow ⊢
  linear_combination flow + b
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
    {a : Fin n → ℝ} {l : ℝ} {X W : Fin n → Fin n → ℝ}

noncomputable def fluxPair (c : Fin n → Fin n → ℝ) (a : Fin n → ℝ)
    (l : ℝ) (X W : Fin n → Fin n → ℝ) :=
  ∑ i,∑ j,a i*a j*W i j*killedFlux c a l X i j

noncomputable def rawEnergy (c : Fin n → Fin n → ℝ) (a : Fin n → ℝ)
    (l : ℝ) (X : Fin n → Fin n → ℝ) := rowDir c a X-l*massF a X

lemma flux_polar (hc : sipConductance parent c) (sx : ∀ i j,X i j=X j i)
    (sw : ∀ i j,W i j=W j i) (a : Fin n → ℝ) (l : ℝ) :
    rawEnergy c a l (fun i j => X i j+W i j) =
      rawEnergy c a l X + rawEnergy c a l W - 2*fluxPair c a l X W := by
  let F := fun i j => a i*a j*W i j*sipOne c a (X i) j
  have flip : (∑ i,∑ j,a i*a j*W i j*sipOne c a (X j) i) = ∑ i,∑ j,F i j := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    unfold F
    rw [sw j i,mul_comm (a j)]
  have fp : fluxPair c a l X W =
      (∑ i,∑ j,a i*a j*W i j*(l*X i j)) - (∑ i,∑ j,F i j) - (∑ i,∑ j,F i j) := by
    unfold fluxPair
    simp only [killedFlux,mul_sub,sum_sub_distrib,flip]
    rfl
  have s (i j) : X i j+W i j=X j i+W j i := by rw [sx i j,sw i j]
  unfold rawEnergy
  rw [sym_dir hc s,sym_dir hc sx,sym_dir hc sw,fp]
  simp only [perturb_form hc a (X _) (W _)]
  simp only [oneForm,massF,F,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
    {a : Fin n → ℝ} {l : ℝ} {X : Fin n → Fin n → ℝ}

lemma flux_self (hc : sipConductance parent c) (sx : ∀ i j,X i j=X j i)
    (a : Fin n → ℝ) (l : ℝ) :
    rawEnergy c a l X = -fluxPair c a l X X := by
  have t := residual_form hc sx a l
  unfold middle at t
  unfold rawEnergy
  rw [show rowDir c a X-l*massF a X =
    (rowDir c a X+touch c a X-l*massF a X)-touch c a X by ring,t]
  unfold touch fluxPair
  simp only [← sum_sub_distrib,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold pairResidual killedFlux
  ring

lemma flux_total (hc : sipConductance parent c) (sx : ∀ i j,X i j=X j i)
    (a : Fin n → ℝ) (l : ℝ) :
    fluxPair c a l X (fun _ _ => 1) = l*totalAvg a X := by
  have t := one_reversible hc a (fun _ => 1) (rowAvg a X)
  have zero (j) : sipOne c a (fun _ => 1) j=0 := by simp [sipOne]
  simp only [mul_one,zero,mul_zero,sum_const_zero] at t
  have step (i) : (∑ j,a i*a j*1*killedFlux c a l X i j) =
      l*(a i*rowAvg a X i)-a i*sipOne c a (rowAvg a X) i := by
    simp only [mul_one,mul_assoc,← mul_sum,killed_row hc sx,mul_sub]
    ring
  simp only [fluxPair,step,sum_sub_distrib,t,sub_zero,← mul_sum,totalAvg]

lemma flux_support (diag : ∀ i,X i i=1) (edge : ∀ i j,0 < c i j → X i j=1)
    (hc : sipConductance parent c)
    (res : ∀ i j,i ≠ j → c i j=0 → pairResidual c a l X i j=0) :
    fluxPair c a l X X = fluxPair c a l X (fun _ _ => 1) := by
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases e : X i j=1
  · rw [e]
  have ne : i ≠ j := by rintro rfl; exact e (diag i)
  have off : c i j=0 := le_antisymm (le_of_not_gt fun p => e (edge i j p)) (hc i j).2.1
  have r := res i j ne off
  rw [pairResidual,off] at r
  have z : killedFlux c a l X i j=0 := by unfold killedFlux; linarith only [r]
  rw [z,mul_zero,mul_zero]
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
    {a : Fin n → ℝ} {l : ℝ} {X W : Fin n → Fin n → ℝ}

theorem spine_dual (hc : sipConductance parent c) (ha : ∀ i,0 < a i)
    (norm : ∑ i,a i=1) (h : OneIneq c a l) (hl : 0 < l)
    (sx : ∀ i j,X i j=X j i) (diag : ∀ i,X i i=1)
    (edge : ∀ i j,0 < c i j → X i j=1)
    (res : ∀ i j,i ≠ j → c i j=0 → pairResidual c a l X i j=0)
    (sw : ∀ i j,W i j=W j i) (dw : ∀ i,W i i=0)
    (zw : ∀ {i j},sipForward parent i j → m ≤ j.val → W i j=0) :
    2*fluxPair c a l X W ≤ rowDir c a W+l*totalAvg a X := by
  let V := fun i j => X i j+W i j-1
  have sv (i j) : V i j=V j i := by simp only [V,sx i j,sw i j]
  have dv (i) : V i i=0 := by simp [V,diag,dw]
  have zv : ∀ {i j},sipForward parent i j → m ≤ j.val → V i j=0 := by
    intro i j e hj
    simp [V,edge i j ((hc i j).2.2.mpr (.inl e)),zw e hj]
  have low := skew_gap hc ha norm h hl (orient_skew parent sv dv)
  rw [leaf_dir hc dv zv,orient_mass] at low
  have dir : rowDir c a V=rowDir c a (fun i j => X i j+W i j) := by
    simp only [rowDir,V,sub_sub_sub_cancel_right]
  rw [dir] at low
  have mass : massF a (fun i j => X i j+W i j) - 2*totalAvg a X - massF a W ≤ massF a V := by
    simp only [massF,totalAvg,rowAvg,mul_sum,← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    unfold V
    have ai := ha i
    have aj := ha j
    linear_combination a i*a j*sq_nonneg (W i j-1)
  have pol := flux_polar hc sx sw a l
  rw [flux_self hc sx,flux_support diag edge hc res,flux_total hc sx] at pol
  unfold rawEnergy at pol
  linarith only [pol,low,mul_le_mul_of_nonneg_left mass hl.le]
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
    {a : Fin n → ℝ} {l : ℝ}

noncomputable def metricGap (v : Fin n → ℝ) (i j : Fin n) := |v i-v j|
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
    {a : Fin n → ℝ}

lemma distance_dir (hc : sipConductance parent c) (ha : ∀ i,0 < a i)
    (norm : ∑ i,a i=1) (f : Fin n → ℝ) :
    rowDir c a (metricGap f) ≤ touch c a (metricGap f) := by
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg (hc i j).2.1 (ha i).le) (ha j).le)
  calc
    _ ≤ ∑ k,a k*metricGap f i j^2 := by
      apply sum_le_sum
      intro k _
      apply mul_le_mul_of_nonneg_left _ (ha k).le
      rw [← sq_abs (metricGap f i k-metricGap f j k)]
      have q := abs_abs_sub_abs_le_abs_sub (f i-f k) (f j-f k)
      rw [sub_sub_sub_cancel_right] at q
      exact pow_le_pow_left₀ (abs_nonneg _) q 2
    _ = _ := by rw [← sum_mul,norm,one_mul]

theorem spine_distance (parent : Fin n → Fin m)
    (w : Fin n → Fin n → ℝ) (nn : ∀ i j,0 ≤ w i j) :
    ∃ f : Fin n → ℝ, ∀ i j,sipForward parent i j →
      metricGap f i j = if j.val < m then w i j else 0 := by
  let b := fun t : ℕ => if h : t+1<n then w ⟨t,by omega⟩ ⟨t+1,h⟩ else 0
  let f := fun i => ∑ t ∈ range (spinePos parent i),b t
  refine ⟨f,?_⟩
  intro i j e
  have pi : spinePos parent i=i.val := ite_eq_left e.1
  unfold metricGap f
  rw [pi]
  rcases e.2 with s|s
  · have pj : spinePos parent j=j.val := ite_eq_left s.1
    have hj : i.val+1<n := s.2.symm ▸ j.isLt
    have eq : b i.val=w i j := by
      unfold b
      rw [dite_eq_left hj,show (⟨i.val+1,hj⟩ : Fin n)=j from Fin.ext s.2]
    rw [ite_eq_left s.1,pj,← s.2,sum_range_succ,eq,sub_add_eq_sub_sub,sub_self,zero_sub,abs_neg,abs_of_nonneg (nn i j)]
  have pj : spinePos parent j=i.val := (ite_eq_right (not_lt.mpr s.1)).trans s.2
  rw [pj,sub_self,abs_zero,ite_eq_right (not_lt.mpr s.1)]
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
    {a : Fin n → ℝ} {l : ℝ} {X : Fin n → Fin n → ℝ}

noncomputable def spineCost (m : ℕ) (c : Fin n → Fin n → ℝ) (a : Fin n → ℝ)
    (l : ℝ) (X : Fin n → Fin n → ℝ) :=
  ∑ i : Fin n,∑ j : Fin n,if i.val < m ∧ j.val < m then a i*a j*killedFlux c a l X i j^2/c i j else 0

theorem spine_cost (hc : sipConductance parent c) (ha : ∀ i,0 < a i)
    (norm : ∑ i,a i=1) (h : OneIneq c a l) (hl : 0 < l)
    (sx : ∀ i j,X i j=X j i) (diag : ∀ i,X i i=1)
    (edge : ∀ i j,0 < c i j → X i j=1)
    (res : ∀ i j,i ≠ j → c i j=0 → pairResidual c a l X i j=0)
    (nn : ∀ i j,0 ≤ killedFlux c a l X i j) :
    spineCost m c a l X ≤ l*totalAvg a X := by
  let K := killedFlux c a l X
  let w := fun i j => K i j/c i j
  obtain ⟨f,step⟩ := spine_distance parent w (fun i j => div_nonneg (nn i j) (hc i j).2.1)
  let W := metricGap f
  have sw (i j) : W i j=W j i := abs_sub_comm _ _
  have dw (i) : W i i=0 := by simp [W,metricGap]
  have zw : ∀ {i j},sipForward parent i j → m ≤ j.val → W i j=0 := by
    intro i j e hj
    exact (step i j e).trans (ite_eq_right (not_lt.mpr hj))
  have ws (i j) : w j i=w i j := by
    unfold w K killedFlux
    rw [(hc j i).1,sx j i]
    ring
  have val (i j) (p : 0 < c i j) :
      W i j=if i.val < m ∧ j.val < m then w i j else 0 := by
    rcases (hc i j).2.2.mp p with e|e
    · simpa only [e.1,true_and] using step i j e
    rw [sw]
    unfold W
    rw [step j i e,ws i j]
    simp [e.1]
  have pair : fluxPair c a l X W=spineCost m c a l X := by
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rcases (hc i j).2.1.eq_or_lt with e|p
    · by_cases ne : i=j
      · subst j; simp [dw,← e]
      have r := res i j ne e.symm
      rw [pairResidual,← e] at r
      have z : killedFlux c a l X i j=0 := by unfold killedFlux; linarith
      simp [z]
    rw [val i j p]
    unfold w K
    split <;> ring
  have cost : touch c a W=spineCost m c a l X := by
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rcases (hc i j).2.1.eq_or_lt with e|p
    · simp [← e]
    rw [val i j p]
    unfold w K
    split
    · field_simp
    ring
  have bd := spine_dual hc ha norm h hl sx diag edge res sw dw zw
  have dir : rowDir c a W ≤ touch c a W := distance_dir hc ha norm f
  linarith only [bd,dir,pair,cost]
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
    {a : Fin n → ℝ} {l : ℝ} {X : Fin n → Fin n → ℝ}

noncomputable def fluxCost (c : Fin n → Fin n → ℝ) (a : Fin n → ℝ) (l : ℝ)
    (X : Fin n → Fin n → ℝ) :=
  ∑ i,∑ j,a i*a j*killedFlux c a l X i j^2/c i j

lemma flux_swap (sx : ∀ i j,X i j=X j i) (c : Fin n → Fin n → ℝ)
    (a : Fin n → ℝ) (l : ℝ) (i j) :
    killedFlux c a l X j i=killedFlux c a l X i j := by
  unfold killedFlux
  rw [sx j i]
  ring

lemma flux_budget (hc : sipConductance parent c) (ha : ∀ i,0 < a i)
    (norm : ∑ i,a i=1) (sx : ∀ i j,X i j=X j i) (lo : ∀ i j,1 ≤ X i j)
    (nn : ∀ i j,0 ≤ killedFlux c a l X i j)
    (p : ∀ i : Fin n,m ≤ i.val → ∀ j,0 < c i j →
        killedFlux c a l X i j ≤ c i j*(rowAvg a X i+rowAvg a X j-1)) :
    fluxCost c a l X - spineCost m c a l X ≤
      fluxPair c a l X (fun i j => rowAvg a X i+rowAvg a X j-1) := by
  have low (i) : 1 ≤ rowAvg a X i := by
    calc
      1 = ∑ j,a j*1 := by simp [norm]
      _ ≤ rowAvg a X i := sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (lo i j) (ha j).le
  unfold fluxCost spineCost fluxPair
  simp only [← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  have pos := mul_pos (ha i) (ha j)
  have nonneg := mul_nonneg (mul_nonneg pos.le
    (show 0 ≤ rowAvg a X i+rowAvg a X j-1 by linarith only [low i,low j])) (nn i j)
  split
  · rw [sub_self]; exact nonneg
  next bad =>
    rw [sub_zero]
    rcases (hc i j).2.1.eq_or_lt with z|e
    · rw [← z,div_zero];exact nonneg
    have b : killedFlux c a l X i j ≤ c i j*(rowAvg a X i+rowAvg a X j-1) := by
      by_cases hi : m ≤ i.val
      · exact p i hi j e
      have hj : m ≤ j.val := le_of_not_gt fun lt => bad ⟨lt_of_not_ge hi,lt⟩
      have t := p j hj i ((hc i j).1 ▸ e)
      rwa [flux_swap sx,(hc j i).1,add_comm (rowAvg a X j)] at t
    apply (div_le_iff₀ e).mpr
    have t := mul_le_mul_of_nonneg_left b (mul_nonneg pos.le (nn i j))
    linarith only [t]
end Caterpillar
