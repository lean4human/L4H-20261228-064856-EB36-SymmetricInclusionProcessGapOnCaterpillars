import GapProof2

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
    {a : Fin n → ℝ} {l : ℝ} {X : Fin n → Fin n → ℝ}

lemma flux_moment (hc : sipConductance parent c) (sx : ∀ i j,X i j=X j i)
    (a : Fin n → ℝ) (l : ℝ) :
    fluxPair c a l X (fun i j => rowAvg a X i+rowAvg a X j-1) =
      2*(l*totalAvg a X^2-deficit c a l (rowAvg a X))-l*totalAvg a X := by
  let F := fun i j => a i*a j*rowAvg a X i*killedFlux c a l X i j
  have row (i) : (∑ j,F i j) =
      a i*rowAvg a X i*(l*rowAvg a X i-sipOne c a (rowAvg a X) i) := by
    rw [← killed_row hc sx,mul_sum]
    apply sum_congr rfl
    intro j _
    unfold F
    ring
  have sum : (∑ i,∑ j,F i j)=l*totalAvg a X^2-deficit c a l (rowAvg a X) := by
    have t : (∑ i,∑ j,F i j)=l*(∑ i,a i*rowAvg a X i^2)-oneForm c a (rowAvg a X) := by
      unfold oneForm
      rw [mul_sum,← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      rw [row]
      ring
    rw [t,deficit,totalAvg]
    ring
  have step (i j) : a i*a j*(rowAvg a X i+rowAvg a X j-1)*killedFlux c a l X i j =
      F i j+F j i-a i*a j*1*killedFlux c a l X i j := by
    unfold F
    rw [flux_swap sx c a l i j]
    ring
  rw [← sum,← flux_total hc sx a l,two_mul]
  unfold fluxPair
  simp only [step,sum_sub_distrib,sum_add_distrib]
  rw [sum_comm (f:=fun i j => F j i)]

theorem flux_c2 (hmn : m ≤ n) (hc : sipConductance parent c)
    (ha : ∀ i,0 < a i) (norm : ∑ i,a i=1) (h : OneIneq c a l)
    (spec : l ∈ sipOneSpectrum c a) :
    ∃ X : Fin n → Fin n → ℝ, (∀ i j,X i j=X j i) ∧ (∀ i,X i i=1) ∧
      (∀ i j,0 < c i j → X i j=1) ∧
      (∀ i j,i ≠ j → c i j=0 → pairResidual c a l X i j=0) ∧
      (∀ i j,1 ≤ X i j) ∧
      fluxCost c a l X/2 + deficit c a l (rowAvg a X) ≤ l*totalAvg a X^2 := by
  obtain ⟨X,s,d,e,r,lo,nn,p⟩ := killed_certificate hmn hc ha norm h spec
  refine ⟨X,s,d,e,r,lo,?_⟩
  have b := flux_budget hc ha norm s lo nn p
  rw [flux_moment hc s] at b
  linarith only [b,spine_cost hc ha norm h spec.1 s d e r nn]
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
    {a : Fin n → ℝ} {l t : ℝ} {X u : Fin n → Fin n → ℝ}

lemma flux_young (hc : sipConductance parent c) (ha : ∀ i,0 < a i)
    (res : ∀ i j,i ≠ j → c i j=0 → pairResidual c a l X i j=0)
    (d : ∀ i,u i i=0) (ht : 0<t) (s : ℝ) :
    -(2*s*fluxPair c a l X u) ≤
      t*s^2*fluxCost c a l X/2 + 2*touch c a u/t := by
  unfold fluxPair fluxCost touch
  simp only [mul_sum,sum_div,← sum_neg_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  rcases (hc i j).2.1.eq_or_lt with z|p
  · by_cases ne : i=j
    · subst j; simp [d,← z]
    have b := res i j ne z.symm
    rw [pairResidual,← z] at b
    have k : killedFlux c a l X i j=0 := by unfold killedFlux; linarith only [b]
    simp [k,← z]
  have ai := ha i
  have aj := ha j
  apply le_of_mul_le_mul_left _ (show 0 < 2*t*c i j by positivity)
  have q := sq_nonneg (t*s*killedFlux c a l X i j+2*c i j*u i j)
  field_simp
  linarith only [q]

lemma deficit_scale (c : Fin n → Fin n → ℝ) (a f : Fin n → ℝ) (l b : ℝ) :
    deficit c a l (fun i => b*f i)=b^2*deficit c a l f := by
  have act (i) : sipOne c a (fun j => b*f j) i=b*sipOne c a f i := by
    unfold sipOne
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  have mean : ∑ i,a i*(b*f i)=b*∑ i,a i*f i := by
    simp only [mul_left_comm (a _) b,← mul_sum]
  unfold deficit oneForm
  rw [mean]
  have e (i) : a i*(b*f i)*sipOne c a (fun j => b*f j) i=b^2*(a i*f i*sipOne c a f i) := by rw [act];ring
  have q (i) : a i*(b*f i)^2=b^2*(a i*f i^2) := by ring
  simp only [e,q,← mul_sum]
  ring
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
    {a : Fin n → ℝ} {l t : ℝ}

lemma deficit_lower (hc : sipConductance parent c) (norm : ∑ i,a i=1)
    (h : OneIneq c a l) (ht : 0<t) (f g : Fin n → ℝ) :
    2*deficit c a l (fun i => f i+g i) ≥
      -t*deficit c a l f + 2*deficit c a l g - 4*deficit c a l g/(t+2) := by
  let B := ∑ i,a i*g i*(sipOne c a f i-l*(f i-∑ j,a j*f j))
  have b := deficit_nonneg norm h (fun i => f i+(2/(t+2))*g i)
  rw [deficit_shift hc a f (fun i => (2/(t+2))*g i),deficit_scale] at b
  have scale (x : ℝ) : (∑ i,a i*(x*g i)*(sipOne c a f i-l*(f i-∑ j,a j*f j))) = x*B := by
    unfold B
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [scale] at b
  rw [deficit_shift hc]
  change 2*(deficit c a l f+deficit c a l g+2*B) ≥ _
  have hp : 0<t+2 := by positivity
  have eq : (t+2)*(deficit c a l f+(2/(t+2))^2*deficit c a l g+2*(2/(t+2)*B)) =
      (t+2)*deficit c a l f+4*deficit c a l g/(t+2)+4*B := by field_simp;ring
  have p := mul_nonneg hp.le b
  rw [eq] at p
  linarith only [p]
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
    {a : Fin n → ℝ} {l t : ℝ}

lemma resolvent_middle (hc : sipConductance parent c) (a : Fin n → ℝ) (l : ℝ)
    (u : Fin n → Fin n → ℝ) :
    middle c a l u = leading c a l u + 2*deficit c a l (rowAvg a u) +
      touch c a u - l*totalAvg a u^2 := by
  unfold middle leading deficit spread rowMass totalAvg oneForm rowEnergy
  rw [← edge_energy hc]
  ring

def ResolventEstimate (c : Fin n → Fin n → ℝ) (a : Fin n → ℝ) (l t : ℝ) : Prop :=
  ∀ u : Fin n → Fin n → ℝ, (∀ i j,u i j=u j i) → (∀ i,u i i=0) →
    l*totalAvg a u^2/(1+t) ≤ leading c a l u +
      4*deficit c a l (rowAvg a u)/(t+2) + 2*touch c a u/t

theorem resolvent_iff (hc : sipConductance parent c) (norm : ∑ i,a i=1) (ht : 0<t) :
    EdgeBound c (fun i => t*a i) (t*l) ↔ ResolventEstimate c a l t := by
  rw [scale_poly norm ht]
  unfold ResolventEstimate
  apply forall_congr'
  intro u
  apply forall_congr'
  intro _
  apply forall_congr'
  intro _
  rw [resolvent_middle hc]
  conv => rhs; rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_left
    (show 0<t*(t+2) by positivity)]
  apply iff_of_eq
  apply congrArg (fun b : ℝ => 0 ≤ b)
  rw [add_comm (1:ℝ) t]
  field_simp
  ring

theorem resolvent_reduction
    (bound : ∀ (n m : ℕ),2 ≤ n → 1 ≤ m → m ≤ n → ∀ (parent : Fin n → Fin m)
      (c : Fin n → Fin n → ℝ) (a : Fin n → ℝ) (l t : ℝ), sipConductance parent c →
      (∀ i,0 < a i) → (∑ i,a i=1) → IsLeast (sipOneSpectrum c a) l →
      0<t → ResolventEstimate c a l t) : GapClaim := by
  intro n m hn hm hmn p c hc a ha
  let t := ∑ i,a i
  have ht : 0<t := sum_pos' (fun i _ => (ha i).le) ⟨⟨0,by omega⟩,mem_univ _,ha _⟩
  let w := fun i => a i/t
  have hw (i) : 0<w i := div_pos (ha i) ht
  have norm : ∑ i,w i=1 := by unfold w; rw [← sum_div]; exact div_self ht.ne'
  obtain ⟨l,hl⟩ := least_one hn hm hc hw
  have edge := (resolvent_iff hc norm ht).mpr (bound n m hn hm hmn p c w l t hc hw norm hl ht)
  have one := scale_least c ht hl
  have two := gap_reduction hc one ((edge_iff hmn hc (fun i => mul_pos ht (hw i))).mpr edge)
  have eq : (fun i => t*w i)=a := by funext i; exact mul_div_cancel₀ _ ht.ne'
  rw [eq] at two one
  exact ⟨_,two,one⟩
end Caterpillar

namespace Caterpillar
open Finset
variable {n m : ℕ} {parent : Fin n → Fin m} {c : Fin n → Fin n → ℝ}
    {a : Fin n → ℝ} {l : ℝ} {X u : Fin n → Fin n → ℝ}

lemma raw_identity (hc : sipConductance parent c) (a : Fin n → ℝ) (l : ℝ)
    (u : Fin n → Fin n → ℝ) :
    rawEnergy c a l u = leading c a l u+2*deficit c a l (rowAvg a u)-l*totalAvg a u^2 := by
  have b := resolvent_middle hc a l u
  unfold middle at b
  unfold rawEnergy
  linarith only [b]

lemma flux_scale (c : Fin n → Fin n → ℝ) (a : Fin n → ℝ) (l s : ℝ)
    (X u : Fin n → Fin n → ℝ) :
    fluxPair c a l (fun i j => s*X i j) u = s*fluxPair c a l X u := by
  have e (i j) : sipOne c a (fun k => s*X i k) j = s*sipOne c a (X i) j := by
    unfold sipOne
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    ring
  unfold fluxPair
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  unfold killedFlux
  rw [e,e]
  ring

lemma flux_quadratic (hc : sipConductance parent c) (sx : ∀ i j,X i j=X j i)
    (su : ∀ i j,u i j=u j i) (d : ∀ i,X i i=1)
    (edge : ∀ i j,0 < c i j → X i j=1)
    (res : ∀ i j,i ≠ j → c i j=0 → pairResidual c a l X i j=0) (s : ℝ) :
    rawEnergy c a l (fun i j => s*X i j+u i j) =
      -(s^2*l*totalAvg a X)+rawEnergy c a l u-2*s*fluxPair c a l X u := by
  have ss (i j) : s*X i j=s*X j i := by rw [sx i j]
  have eq : fluxPair c a l X (fun i j => s*X i j)=s*fluxPair c a l X X := by
    unfold fluxPair
    simp only [mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  rw [flux_polar hc ss su,flux_self hc ss,flux_scale,flux_scale,eq,
    flux_support d edge hc res,flux_total hc sx]
  ring
end Caterpillar

namespace Caterpillar
open Finset

theorem complete_gap : GapClaim := by
  apply resolvent_reduction
  intro n m hn _ hmn parent c a l t hc ha norm hl ht
  have h := poincare hmn hc ha hl ⟨0,by omega⟩
  obtain ⟨X,sx,d,e,r,lo,c2⟩ := flux_c2 hmn hc ha norm h hl.1
  have mp : 0 < totalAvg a X := by
    apply sum_pos' _ _
    · intro i _
      exact mul_nonneg (ha i).le (sum_nonneg fun j _ =>
        mul_nonneg (ha j).le (zero_le_one.trans (lo i j)))
    let i : Fin n := ⟨0,by omega⟩
    exact ⟨i,mem_univ _,mul_pos (ha i) (sum_pos' (fun j _ =>
      mul_nonneg (ha j).le (zero_le_one.trans (lo i j)))
      ⟨i,mem_univ _,mul_pos (ha i) (zero_lt_one.trans_le (lo i i))⟩)⟩
  intro u su du
  let s := -totalAvg a u/(totalAvg a X*(1+t))
  let V := fun i j => s*X i j+u i j
  have sv (i j) : V i j=V j i := by simp only [V,sx i j,su i j]
  have av : rowAvg a V=(fun i => s*rowAvg a X i+rowAvg a u i) := by
    funext i
    simp only [V,rowAvg,mul_add,sum_add_distrib,mul_left_comm (a _) s,← mul_sum]
  have tot : totalAvg a V=s*totalAvg a X+totalAvg a u := by
    simp only [totalAvg,av,mul_add,sum_add_distrib,mul_left_comm (a _) s,← mul_sum]
  have pol : rawEnergy c a l V =
      -(s^2*l*totalAvg a X)+rawEnergy c a l u-2*s*fluxPair c a l X u :=
    flux_quadratic hc sx su d e r s
  rw [raw_identity hc a l V,raw_identity hc a l u,av,tot] at pol
  have lower := deficit_lower hc norm h ht (fun i => s*rowAvg a X i) (rowAvg a u)
  rw [deficit_scale] at lower
  have young := flux_young hc ha r du ht s
  have cost := mul_le_mul_of_nonneg_left c2 (mul_nonneg ht.le (sq_nonneg s))
  have slack := mul_nonneg (mul_nonneg (sq_nonneg s) hl.1.1.le) mp.le
  have eq : l*(1+t)*(s*totalAvg a X)^2+2*l*s*totalAvg a X*totalAvg a u =
      -(l*totalAvg a u^2/(1+t)) := by
    unfold s
    have hp : 0<1+t := by positivity
    field_simp
    ring
  linarith only [pol,lower,young,cost,slack,eq,leading_nonneg hc ha norm h hl.1.1 sv]
end Caterpillar
