import SignedBinWitness
import Mathlib

open MeasureTheory Set LiLiuRank.SignedBinFacts
namespace SignedDensity
noncomputable def profile (x : ℝ) := rho x ^ 2
noncomputable def leftEdge (l i : Nat) : ℝ := 3/8 + (i:ℝ)*width l

theorem rho_glue (x : ℝ) : rho x=expNegInvGlue (x*(1-x)) := by
  by_cases h : 0<x ∧ x<1
  · have pos := mul_pos h.1 (sub_pos.mpr h.2)
    simp [rho,h,expNegInvGlue,not_le.mpr pos,one_div]
  · have np : x*(1-x)≤0 := by
      by_cases hp : 0<x
      · exact mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr (le_of_not_gt (fun h1=>h ⟨hp,h1⟩)))
      · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hp) (by linarith)
    simp [rho,h,expNegInvGlue,np]

theorem profile_smooth {n : ℕ∞} : ContDiff ℝ n profile := by
  have eq : profile=fun x:ℝ => (expNegInvGlue (x*(1-x)))^2 := by ext x;rw [profile,rho_glue]
  rw [eq]
  fun_prop

theorem profile_compact : HasCompactSupport profile := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (α:=ℝ) (a:=0) (b:=1))
  intro x hx
  by_contra h
  have h' : ¬(0<x ∧ x<1) := fun e=>h ⟨e.1.le,e.2.le⟩
  exact hx (by simp [profile,rho,h'])

theorem width_pos {l : Nat} (hl : 0<l) : 0<width l := by unfold width; positivity

theorem edge_bounds {l : Nat} (hl : 0<l) (i : Fin (2*l)) :
    3/8≤leftEdge l i ∧ leftEdge l i + width l≤1/2 := by
  have w:=width_pos hl
  have ii : (i.val:ℝ)+1≤2*(l:ℝ) := by exact_mod_cast i.isLt
  have eq : 2*(l:ℝ)*width l=1/8 := by unfold width; field_simp; ring
  unfold leftEdge
  constructor
  · linarith [mul_nonneg (Nat.cast_nonneg i.val) w.le]
  · linarith only [mul_le_mul_of_nonneg_right ii w.le,eq]

private theorem lobe_pos {x a w : ℝ} (hw : 0<w) (h : rho ((x-a)/w)≠0) : a<x ∧ x<a+w := by
  have inL : 0<(x-a)/w ∧ (x-a)/w<1 := by by_contra bad; exact h (by simp [rho,bad])
  exact ⟨sub_pos.mp ((div_pos_iff_of_pos_right hw).1 inL.1),
    by linarith [(div_lt_iff₀ hw).mp inL.2]⟩

theorem bump_sq_split {l : Nat} (hl : 0<l) (i : Fin (2*l)) (x : ℝ) :
    (bump l i x)^2 =
    (profile ((x-leftEdge l i)/width l) + profile ((1-x-leftEdge l i)/width l))/(2*width l*A) := by
  have w:=width_pos hl
  have Apos:=mass_bounds.1
  have off : rho ((x-leftEdge l i)/width l)=0 ∨ rho ((1-x-leftEdge l i)/width l)=0 := by
    by_contra! h
    have p:=lobe_pos w h.1
    have q:=lobe_pos w h.2
    linarith [(edge_bounds hl i).2]
  change ((_ + _)/Real.sqrt (2*width l*A))^2=_
  rw [div_pow,Real.sq_sqrt (by positivity)]
  unfold profile
  change (rho ((x-leftEdge l i)/width l)+rho ((1-x-leftEdge l i)/width l))^2/_=_
  rcases off with z|z <;> simp [z]

theorem bump_mirror (l : Nat) (i : Fin (2*l)) (x : ℝ) : bump l i (1-x)=bump l i x := by
  simp only [bump,show 1-(1-x)=x by ring]
  ac_rfl

theorem bump_normalized {l : Nat} (hl : 0<l) (i : Fin (2*l)) : (∫ x, (bump l i x)^2)=1 := by
  let a:=leftEdge l i
  let w:=width l
  let F : ℝ → ℝ := fun x => profile ((x-a)/w)
  have wp : 0<w := width_pos hl
  have Ap:=mass_bounds.1
  have hp : Integrable profile := (profile_smooth (n:=1)).continuous.integrable_of_hasCompactSupport profile_compact
  have iF : Integrable F := (hp.comp_div wp.ne').comp_sub_right a
  have intF : (∫ x,F x)=w*A := by
    calc _ = ∫ x:ℝ,profile (x/w) := integral_sub_right_eq_self (fun x:ℝ => profile (x/w)) a
         _ = |w| • (∫ x,profile x) := Measure.integral_comp_div profile w
         _ = _ := by rw [abs_of_pos wp]; rfl
  simp_rw [bump_sq_split hl]
  change (∫ x:ℝ, (F x+F (1-x))/(2*w*A))=1
  rw [integral_div,integral_add iF (iF.comp_sub_left 1), integral_sub_left_eq_self F volume 1,intF]
  field_simp
  <;> ring

theorem bump_support {l : Nat} (hl : 0<l) (i : Fin (2*l)) {x : ℝ} (nz : bump l i x≠0) :
    3/8<x ∧ x<5/8 ∧ x≠1/2 := by
  let a:=leftEdge l i
  let w:=width l
  have edge := edge_bounds hl i
  change 3/8≤a ∧ a+w≤1/2 at edge
  have active : rho ((x-a)/w)≠0 ∨ rho ((1-x-a)/w)≠0 := by
    by_contra! h
    apply nz
    change (rho ((x-a)/w)+rho ((1-x-a)/w))/_=0
    simp [h]
  rcases active with left|right
  · have b:=lobe_pos (width_pos hl) left
    exact ⟨by linarith,by linarith,by intro eq;linarith⟩
  · have b:=lobe_pos (width_pos hl) right
    exact ⟨by linarith,by linarith,by intro eq;linarith⟩

private theorem profile_peak (x : ℝ) : profile x≤Real.exp (-8) := by
  unfold profile
  by_cases h : 0<x ∧ x<1
  · rw [rho,if_pos h,show Real.exp (-8)=(Real.exp (-4))^2 by rw [←Real.exp_nat_mul];norm_num]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (LiLiuRank.SignedTail.peak h.1 h.2) 2
  · simp [rho,h,(Real.exp_pos _).le]

theorem peak_sq {l : Nat} (hl : 0<l) (i : Fin (2*l)) (x : ℝ) :
    (bump l i x)^2≤8*(l:ℝ)*Real.exp (-8)/A := by
  let w:=width l
  let a:=leftEdge l i
  have wp : 0<w := width_pos hl
  have Ap := mass_bounds.1
  have lp : (0:ℝ)<l := Nat.cast_pos.mpr hl
  have shape : profile ((x-a)/w)+profile ((1-x-a)/w)≤Real.exp (-8) := by
    by_cases left : rho ((x-a)/w)=0
    · simpa only [profile,left,zero_pow (by decide : 2≠0),zero_add] using profile_peak ((1-x-a)/w)
    · have right : rho ((1-x-a)/w)=0 := by
        by_contra nz
        have L:=lobe_pos wp left
        have R:=lobe_pos wp nz
        have top : a+w≤1/2 := (edge_bounds hl i).2
        linarith
      simpa only [profile,right,zero_pow (by decide : 2≠0),add_zero] using profile_peak ((x-a)/w)
  rw [bump_sq_split hl]
  apply (div_le_div_of_nonneg_right shape (by positivity : 0≤2*w*A)).trans_eq
  dsimp [w,width];field_simp;ring

#print axioms bump_normalized
end SignedDensity

