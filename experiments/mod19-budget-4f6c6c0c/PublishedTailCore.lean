import Conjectures.Cuts.Taskdda15d2a3c0302f0daf61302
/- Selected analytic support from the published Task1bf54398 (Apache-2.0). -/
noncomputable section
namespace ModSixteenSharpTail

open Real Complex Finset ArithmeticFunction MeasureTheory
open Conjectures.Goldbach.GmUnsmoothPsiApAux

def zeroTailPart2 (d:ℕ) (T₀ U Nlo:ℝ):ℝ := (1/π)*(Real.log ((d:ℝ)/(2*π*rexp 1))*(Real.log U-Real.log T₀) + (Real.log U^2-Real.log T₀^2)/2) + (0.35*Real.log (d:ℝ)+6.5)/T₀+0.35*(1+Real.log T₀)/T₀-Nlo/T₀
lemma integral_nUpper_div_sq_from_T0 (d:ℕ) (hd:1≤d) {T₀ U:ℝ} (hT₀:2≤T₀) (hU:T₀≤U) : ∫ v in T₀..U,nUpper d v/v^2 ≤ (1/π)*(Real.log ((d:ℝ)/(2*π*rexp 1))*(Real.log U-Real.log T₀) + (Real.log U^2-Real.log T₀^2)/2) + (0.35*Real.log (d:ℝ)+6.5)/T₀+0.35*(1+Real.log T₀)/T₀:=by
 have hd0:(0:ℝ)<(d:ℝ):=by exact_mod_cast hd
 have hT₀pos:0<T₀:=by linarith
 have hUpos:0<U:=by linarith
 let c0:=Real.log ((d:ℝ)/(2*π*rexp 1));let c1:=0.35*Real.log (d:ℝ)+6.5;have hsplit:∀ v∈Set.Icc T₀ U,nUpper d v/v^2 = (c0/π)*(1/v)+(1/π)*(Real.log v/v) + c1*(1/v^2)+0.35*(Real.log v/v^2):=by
  intro v hv;have hv0:0<v:=by linarith[hv.1]
  have hlog1:Real.log ((d:ℝ)*v/(2*π*rexp 1))=c0+Real.log v:=by
   rw[show (d:ℝ)*v/(2*π*rexp 1) = ((d:ℝ)/(2*π*rexp 1))*v by ring, Real.log_mul (by positivity) hv0.ne']
  have hlog2:Real.log ((d:ℝ)*v)=Real.log (d:ℝ)+Real.log v := Real.log_mul hd0.ne' hv0.ne';unfold nUpper;rw[hlog1,hlog2];dsimp [c0,c1];field_simp[hv0.ne'];ring
 have i1:IntervalIntegrable (fun v=>(c0/π)*(1/v)) volume T₀ U := ContinuousOn.intervalIntegrable_of_Icc hU (continuousOn_const.mul (continuousOn_const.div continuousOn_id (fun v hv=>ne_of_gt (by linarith[hv.1]))))
 have i2:IntervalIntegrable (fun v=>(1/π)*(Real.log v/v)) volume T₀ U := ContinuousOn.intervalIntegrable_of_Icc hU (continuousOn_const.mul ((Real.continuousOn_log.mono (fun v hv=>ne_of_gt (by linarith[hv.1]))).div continuousOn_id (fun v hv=>ne_of_gt (by linarith[hv.1]))))
 have i3:IntervalIntegrable (fun v=>c1*(1/v^2)) volume T₀ U := ContinuousOn.intervalIntegrable_of_Icc hU (continuousOn_const.mul (continuousOn_const.div (continuousOn_id.pow 2) (fun v hv=>ne_of_gt (sq_pos_of_pos (by linarith[hv.1])))))
 have i4:IntervalIntegrable (fun v=>0.35*(Real.log v/v^2)) volume T₀ U := ContinuousOn.intervalIntegrable_of_Icc hU (continuousOn_const.mul ((Real.continuousOn_log.mono (fun v hv=>ne_of_gt (by linarith[hv.1]))).div (continuousOn_id.pow 2) (fun v hv=>ne_of_gt (sq_pos_of_pos (by linarith[hv.1])))))
 have heq_int:∫ v in T₀..U,nUpper d v/v^2 = ∫ v in T₀..U,(c0/π)*(1/v)+(1/π)*(Real.log v/v) + c1*(1/v^2)+0.35*(Real.log v/v^2) := intervalIntegral.integral_congr (fun v hv=>by rw[Set.uIcc_of_le hU] at hv;exact hsplit v hv)
 rw[heq_int,intervalIntegral.integral_add ((i1.add i2).add i3) i4, intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul, integral_one_div T₀ U hT₀pos hU,integral_log_div T₀ U hT₀pos hU, ← inv_sub_inv_eq_integral hT₀pos hU,integral_log_div_sq T₀ U (by linarith) hU]
 have hc1_nn:0≤c1:=by
  dsimp [c1];linarith[Real.log_nonneg (by exact_mod_cast hd:(1:ℝ)≤(d:ℝ))]
 have hlogU_nn:0≤1+Real.log U:=by linarith[Real.log_nonneg (by linarith:1≤U)]
 have ht1:0≤c1/U:=div_nonneg hc1_nn hUpos.le;have ht2:0≤0.35*((1+Real.log U)/U):=mul_nonneg (by norm_num) (div_nonneg hlogU_nn hUpos.le)
 have halg:(c0/π)*(Real.log U-Real.log T₀) + (1/π)*((Real.log U^2-Real.log T₀^2)/2) + c1*(1/T₀-1/U)+0.35*((1+Real.log T₀)/T₀-(1+Real.log U)/U) + c1/U+0.35*((1+Real.log U)/U) = (1/π)*(c0*(Real.log U-Real.log T₀)+(Real.log U^2-Real.log T₀^2)/2) + c1/T₀+0.35*(1+Real.log T₀)/T₀:=by ring
 dsimp [c0,c1] at halg ht1 ht2 ⊢;linarith
lemma zero_sum_tail_above_T0 {q d:ℕ} [NeZero q] (hq:2≤q) (hqd:q≤d) (χ:DirichletCharacter ℂ q) (hχ:χ.IsPrimitive) {T₀ U T Cm Ct Nlo:ℝ} (hT₀:2≤T₀) (hT₀U:T₀≤U) (hU6:6≤U) (hUT:U≤T) (hCm:0≤Cm) (hCmCt:Cm≤Ct) (Z:Finset ℂ) (hZ:∀ s:ℂ,s∈Z↔0<s.re∧s.re<1∧|s.im|≤T∧DirichletCharacter.LFunction χ s=0) (hNlo:Nlo≤∑ ρ∈Z.filter (fun ρ=>|ρ.im|≤T₀),(analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ:ℝ)) (w:ℂ→ℝ) (hw2:∀ ρ∈Z,T₀ < |ρ.im|→|ρ.im|≤U → w ρ≤Cm*((analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ:ℝ)/|ρ.im|)) (hw3:∀ ρ∈Z,U < |ρ.im|→|ρ.im|≤T → w ρ≤Ct*(U^2*(analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ:ℝ)/|ρ.im|^3)) : (∑ ρ∈Z.filter (fun ρ=>T₀ < |ρ.im|),w ρ) ≤ Cm*zeroTailPart2 d T₀ U Nlo+Ct*(zeroSumPart3 d U+U^2*nUpper d T/T^3):=by
 have hd1:1≤d:=by omega
 have hT₀pos:0<T₀:=by linarith
 have hUpos:0<U:=by linarith
 have hTpos:0<T:=by linarith
 have hU2:2≤U:=hT₀.trans hT₀U;have hT2:2≤T:=hU2.trans hUT;have hqdR:(q:ℝ)≤(d:ℝ):=by exact_mod_cast hqd
 have hnUpper_mono:∀ {v:ℝ},2≤v→nUpper q v≤nUpper d v:=by
  intro v hv;unfold nUpper;have hv0:0<v:=by linarith
  have hq0:(0:ℝ)<(q:ℝ):=by exact_mod_cast (by omega:0<q)
  have h1:Real.log ((q:ℝ)*v/(2*π*rexp 1)) ≤ Real.log ((d:ℝ)*v/(2*π*rexp 1)):=by
   refine Real.log_le_log (by positivity) ?_;gcongr
  have h2:Real.log ((q:ℝ)*v)≤Real.log ((d:ℝ)*v) := Real.log_le_log (by positivity) (by gcongr)
  nlinarith[div_nonneg hv0.le Real.pi_pos.le]
 let m:ℂ→ℝ:=fun ρ=>(analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ:ℝ)
 let Nle:ℝ→ℝ:=fun v=>∑ ρ∈Z.filter (fun ρ=>|ρ.im|≤v),m ρ
 have hm_nn:∀ ρ,0 ≤ m ρ:=fun _=>Nat.cast_nonneg _
 have hNle_ub:∀ {v:ℝ},2≤v→v≤T→Nle v≤nUpper d v:=fun hv2 hvT =>
  (zeroCount_le_nUpper χ hχ Z hZ hv2 hvT).trans (hnUpper_mono hv2)
 let Z1:=Z.filter (fun ρ=>|ρ.im|≤T₀)
 let Z2:=Z.filter (fun ρ=>T₀ < |ρ.im|∧|ρ.im|≤U)
 let Z3:=Z.filter (fun ρ=>U < |ρ.im|∧|ρ.im|≤T)
 have hpart_hi:Z.filter (fun ρ=>T₀ < |ρ.im|)=Z2 ∪ Z3:=by
  ext ρ;simp only[Z2,Z3,Finset.mem_union,Finset.mem_filter];constructor
  ·rintro ⟨hρ,hgt⟩
   have him:=((hZ ρ).mp hρ).2.2.1;rcases le_or_gt |ρ.im| U with hU' | hU'
   ·exact Or.inl ⟨hρ,hgt,hU'⟩
   ·exact Or.inr ⟨hρ,hU',him⟩
  ·rintro (⟨hρ,hgt,_⟩ | ⟨hρ,hgt,_⟩)
   ·exact ⟨hρ,hgt⟩
   ·exact ⟨hρ,lt_of_le_of_lt hT₀U hgt⟩
 have hd12:Disjoint Z1 Z2:=by
  rw[Finset.disjoint_left];intro ρ h1 h2;simp only[Z1,Z2,Finset.mem_filter] at h1 h2;linarith
 have hd23:Disjoint Z2 Z3:=by
  rw[Finset.disjoint_left];intro ρ h2 h3;simp only[Z2,Z3,Finset.mem_filter] at h2 h3;linarith
 have hsum_split:∑ ρ∈Z.filter (fun ρ=>T₀ < |ρ.im|),w ρ=(∑ ρ∈Z2,w ρ)+(∑ ρ∈Z3,w ρ):=by
  rw[hpart_hi,Finset.sum_union hd23]
 have hZ2_sum:∑ ρ∈Z2,m ρ=Nle U-Nle T₀:=by
  have hu:Z.filter (fun ρ=>|ρ.im|≤U)=Z1 ∪ Z2:=by
   ext ρ;simp only[Z1,Z2,Finset.mem_union,Finset.mem_filter];constructor
   ·rintro ⟨hρ,hU'⟩
    rcases le_or_gt |ρ.im| T₀ with h1 | h1
    ·exact Or.inl ⟨hρ,h1⟩
    ·exact Or.inr ⟨hρ,h1,hU'⟩
   ·rintro (⟨hρ,h1⟩ | ⟨hρ,_,hU'⟩)
    ·exact ⟨hρ,h1.trans hT₀U⟩
    ·exact ⟨hρ,hU'⟩
  have hnu:Nle U=Nle T₀+∑ ρ∈Z2,m ρ:=by
   change ∑ ρ∈Z.filter (fun ρ=>|ρ.im|≤U),m ρ=_
   rw[hu,Finset.sum_union hd12]
  linarith
 have hZ2:∑ ρ∈Z2,w ρ ≤ Cm*((Nle U-Nle T₀)/U+∫ v in T₀..U,(nUpper d v-Nle T₀)*(1/v^2)):=by
  have hstep1:∑ ρ∈Z2,w ρ≤Cm*∑ ρ∈Z2,m ρ*(1/|ρ.im|):=by
   rw[Finset.mul_sum];refine Finset.sum_le_sum fun ρ hρ=>?_
   obtain ⟨hρZ,h1,hU'⟩:=Finset.mem_filter.mp hρ;exact (hw2 ρ hρZ h1 hU').trans_eq (by ring)
  have hg_cont2:ContinuousOn (fun v:ℝ=>1/v^2) (Set.Icc T₀ U):=fun v hv=>by
   have hv0:v≠0:=by linarith[hv.1]
   exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hv0)).continuousWithinAt
  have hst:∑ ρ∈Z2,m ρ*(1/|ρ.im|) ≤ (∑ ρ∈Z2,m ρ)*(1/U)+∫ v in T₀..U,(nUpper d v-Nle T₀)*(1/v^2):=by
   refine stieltjes_sum_le Z2 m (fun ρ _=>hm_nn ρ) T₀ U hT₀U (fun ρ hρ=>(Finset.mem_filter.mp hρ).2) (fun v=>1/v) (fun v=>1/v^2) hg_cont2 (fun v _=>by positivity) (fun ρ hρ=>by
     obtain ⟨_,h1,hU'⟩:=Finset.mem_filter.mp hρ;exact inv_sub_inv_eq_integral (by linarith) hU' |> fun eq=>by linarith)
    (fun v=>nUpper d v-Nle T₀)
    ((nUpper_continuousOn d hd1 (by linarith)).sub continuousOn_const)
    (fun v hv=>by
     have hsub:Z1 ∪ Z2.filter (fun ρ=>|ρ.im|<v)⊆Z.filter (fun ρ=>|ρ.im|≤v):=by
      intro ρ hρ;simp only[Finset.mem_union,Finset.mem_filter,Z1,Z2] at hρ ⊢;rcases hρ with ⟨hρZ,h1⟩ | ⟨⟨hρZ,_,_⟩,hlt⟩
      ·exact ⟨hρZ,h1.trans hv.1⟩
      ·exact ⟨hρZ,hlt.le⟩
     have hd_sub:Disjoint Z1 (Z2.filter (fun ρ=>|ρ.im|<v)) := Disjoint.mono_right (Finset.filter_subset _ _) hd12
     have hsum_le:Nle T₀+∑ ρ∈Z2.filter (fun ρ=>|ρ.im|<v),m ρ≤Nle v:=by
      calc Nle T₀+∑ ρ∈Z2.filter (fun ρ=>|ρ.im|<v),m ρ = ∑ ρ∈Z1 ∪ Z2.filter (fun ρ=>|ρ.im|<v),m ρ:=(Finset.sum_union hd_sub).symm
       _≤Nle v:=Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>hm_nn _)
     linarith[hNle_ub (hT₀.trans hv.1) (hv.2.trans hUT)])
  rw[hZ2_sum,mul_one_div] at hst;exact hstep1.trans (mul_le_mul_of_nonneg_left hst hCm)
 have hZ3_sum:∑ ρ∈Z3,m ρ=Nle T-Nle U:=by
  have hu:Z.filter (fun ρ=>|ρ.im|≤T)=Z.filter (fun ρ=>|ρ.im|≤U) ∪ Z3:=by
   ext ρ;simp only[Z3,Finset.mem_union,Finset.mem_filter];constructor
   ·rintro ⟨hρ,hT'⟩
    rcases le_or_gt |ρ.im| U with hU' | hU'
    ·exact Or.inl ⟨hρ,hU'⟩
    ·exact Or.inr ⟨hρ,hU',hT'⟩
   ·rintro (⟨hρ,hU'⟩ | ⟨hρ,_,hT'⟩)
    ·exact ⟨hρ,hU'.trans hUT⟩
    ·exact ⟨hρ,hT'⟩
  have hd_UT:Disjoint (Z.filter (fun ρ=>|ρ.im|≤U)) Z3:=by
   rw[Finset.disjoint_left];intro ρ h1 h3;simp only[Z3,Finset.mem_filter] at h1 h3;linarith
  have hnt:Nle T=Nle U+∑ ρ∈Z3,m ρ:=by
   change ∑ ρ∈Z.filter (fun ρ=>|ρ.im|≤T),m ρ=_
   rw[hu,Finset.sum_union hd_UT]
  linarith
 have hCt:0≤Ct:=hCm.trans hCmCt;have hZ3:∑ ρ∈Z3,w ρ ≤ Ct*(U^2*((Nle T-Nle U)/T^3 + ∫ v in U..T,(nUpper d v-Nle U)*(3/v^4))):=by
  have hstep1:∑ ρ∈Z3,w ρ≤Ct*(U^2*∑ ρ∈Z3,m ρ*(1/|ρ.im|^3)):=by
   rw[Finset.mul_sum,Finset.mul_sum];refine Finset.sum_le_sum fun ρ hρ=>?_
   obtain ⟨hρZ,hU',hT'⟩:=Finset.mem_filter.mp hρ;exact (hw3 ρ hρZ hU' hT').trans_eq (by ring)
  have hg_cont4:ContinuousOn (fun v:ℝ=>3/v^4) (Set.Icc U T):=fun v hv=>by
   have hv0:v≠0:=by linarith[hv.1]
   exact (continuousAt_const.div (continuousAt_id.pow 4) (pow_ne_zero 4 hv0)).continuousWithinAt
  have hst:∑ ρ∈Z3,m ρ*(1/|ρ.im|^3) ≤ (∑ ρ∈Z3,m ρ)*(1/T^3)+∫ v in U..T,(nUpper d v-Nle U)*(3/v^4):=by
   refine stieltjes_sum_le Z3 m (fun ρ _=>hm_nn ρ) U T hUT (fun ρ hρ=>(Finset.mem_filter.mp hρ).2) (fun v=>1/v^3) (fun v=>3/v^4) hg_cont4 (fun v _=>by positivity) (fun ρ hρ=>by
     obtain ⟨_,hU',hT'⟩:=Finset.mem_filter.mp hρ;exact inv_cube_sub_inv_cube_eq_integral (by linarith) hT' |> fun eq=>by linarith)
    (fun v=>nUpper d v-Nle U)
    ((nUpper_continuousOn d hd1 (by linarith)).sub continuousOn_const)
    (fun v hv=>by
     have hsub:Z.filter (fun ρ=>|ρ.im|≤U) ∪ Z3.filter (fun ρ=>|ρ.im|<v) ⊆ Z.filter (fun ρ=>|ρ.im|≤v):=by
      intro ρ hρ;simp only[Finset.mem_union,Finset.mem_filter,Z3] at hρ ⊢;rcases hρ with ⟨hρZ,hU'⟩ | ⟨⟨hρZ,_,_⟩,hlt⟩
      ·exact ⟨hρZ,hU'.trans hv.1⟩
      ·exact ⟨hρZ,hlt.le⟩
     have hd_sub:Disjoint (Z.filter (fun ρ=>|ρ.im|≤U)) (Z3.filter (fun ρ=>|ρ.im|<v)):=by
      rw[Finset.disjoint_left];intro ρ h1 h3;simp only[Finset.mem_filter,Z3] at h1 h3;linarith
     have hsum_le:Nle U+∑ ρ∈Z3.filter (fun ρ=>|ρ.im|<v),m ρ≤Nle v:=by
      calc Nle U+∑ ρ∈Z3.filter (fun ρ=>|ρ.im|<v),m ρ = ∑ ρ∈Z.filter (fun ρ=>|ρ.im|≤U) ∪ Z3.filter (fun ρ=>|ρ.im|<v),m ρ := (Finset.sum_union hd_sub).symm
       _≤Nle v:=Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>hm_nn _)
     linarith[hNle_ub (hU2.trans hv.1) hv.2])
  rw[hZ3_sum,mul_one_div] at hst;exact hstep1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hst (sq_nonneg U)) hCt)
 have hI2_int:∫ v in T₀..U,(nUpper d v-Nle T₀)*(1/v^2) = (∫ v in T₀..U,nUpper d v/v^2)-Nle T₀*(1/T₀-1/U):=by
  have hcont2:ContinuousOn (fun v:ℝ=>nUpper d v/v^2) (Set.Icc T₀ U) := (nUpper_continuousOn d hd1 (by linarith)).div (continuousOn_id.pow 2) (fun v hv=>ne_of_gt (sq_pos_of_pos (by linarith[hv.1])))
  have hc_cont2:ContinuousOn (fun v:ℝ=>Nle T₀/v^2) (Set.Icc T₀ U) := continuousOn_const.div (continuousOn_id.pow 2) (fun v hv=>ne_of_gt (sq_pos_of_pos (by linarith[hv.1])))
  have hfun:∀ v,(nUpper d v-Nle T₀)*(1/v^2)=nUpper d v/v^2-Nle T₀/v^2:=fun v=>by ring
  simp_rw [hfun];rw[intervalIntegral.integral_sub (hcont2.intervalIntegrable_of_Icc hT₀U) (hc_cont2.intervalIntegrable_of_Icc hT₀U)];have hconst:∫ v in T₀..U,Nle T₀/v^2=Nle T₀*(1/T₀-1/U):=by
   simp_rw [div_eq_mul_inv,intervalIntegral.integral_const_mul,← one_div];rw[← inv_sub_inv_eq_integral hT₀pos hT₀U];ring
  rw[hconst]
 have hI3_int:∫ v in U..T,(nUpper d v-Nle U)*(3/v^4) = 3*(∫ v in U..T,nUpper d v/v^4)-Nle U*(1/U^3-1/T^3):=by
  have hcont4:ContinuousOn (fun v:ℝ=>nUpper d v/v^4) (Set.Icc U T) := (nUpper_continuousOn d hd1 (by linarith)).div (continuousOn_id.pow 4) (fun v hv=>ne_of_gt (pow_pos (by linarith[hv.1]) 4))
  have hc_cont4:ContinuousOn (fun v:ℝ=>Nle U*(3/v^4)) (Set.Icc U T) := continuousOn_const.mul (continuousOn_const.div (continuousOn_id.pow 4) (fun v hv=>ne_of_gt (pow_pos (by linarith[hv.1]) 4)))
  have hfun:∀ v,(nUpper d v-Nle U)*(3/v^4)=3*(nUpper d v/v^4)-Nle U*(3/v^4) := fun v=>by ring
  simp_rw [hfun];rw[intervalIntegral.integral_sub ((hcont4.intervalIntegrable_of_Icc hUT).const_mul 3) (hc_cont4.intervalIntegrable_of_Icc hUT), intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul, ← inv_cube_sub_inv_cube_eq_integral hUpos hUT]
 have hn_sq:=integral_nUpper_div_sq_from_T0 d hd1 hT₀ hT₀U;have hn_quart:=integral_nUpper_div_quart d (hq.trans hqd) hU6 hUT;have hNU:0≤Nle U:=Finset.sum_nonneg fun _ _=>hm_nn _
 have hNT:Nle T≤nUpper d T:=hNle_ub hT2 le_rfl;have hcomb:∑ ρ∈Z.filter (fun ρ=>T₀ < |ρ.im|),w ρ ≤ Cm*((∫ v in T₀..U,nUpper d v/v^2)-Nle T₀/T₀) + Ct*(3*U^2*(∫ v in U..T,nUpper d v/v^4)+U^2*Nle T/T^3):=by
  have hsplit_bnd:∑ ρ∈Z.filter (fun ρ=>T₀ < |ρ.im|),w ρ ≤ Cm*((Nle U-Nle T₀)/U+∫ v in T₀..U,(nUpper d v-Nle T₀)*(1/v^2)) + Ct*(U^2*((Nle T-Nle U)/T^3 + ∫ v in U..T,(nUpper d v-Nle U)*(3/v^4))):=by
   rw[hsum_split];exact add_le_add hZ2 hZ3
  have hNu_drop:Cm*(Nle U/U)-Ct*(Nle U/U)≤0:=by
   have:0≤Nle U/U:=div_nonneg hNU hUpos.le;nlinarith only[this,hCmCt]
  have hId : Cm*((Nle U-Nle T₀)/U+((∫ v in T₀..U,nUpper d v/v^2)-Nle T₀*(1/T₀-1/U))) + Ct*(U^2*((Nle T-Nle U)/T^3 + (3*(∫ v in U..T,nUpper d v/v^4)-Nle U*(1/U^3-1/T^3)))) = Cm*((∫ v in T₀..U,nUpper d v/v^2)-Nle T₀/T₀) + Ct*(3*U^2*(∫ v in U..T,nUpper d v/v^4)+U^2*Nle T/T^3) + (Cm*(Nle U/U)-Ct*(Nle U/U)):=by
   field_simp[hT₀pos.ne',hUpos.ne',hTpos.ne'];ring
  rw[hI2_int,hI3_int] at hsplit_bnd;linarith only[hsplit_bnd,hNu_drop,hId]
 have hNlo_div:Nlo/T₀≤Nle T₀/T₀:=div_le_div_of_nonneg_right hNlo hT₀pos.le;have hNT_div:U^2*Nle T/T^3≤U^2*nUpper d T/T^3:=by gcongr
 have hp2:(∫ v in T₀..U,nUpper d v/v^2)-Nle T₀/T₀≤zeroTailPart2 d T₀ U Nlo:=by
  dsimp [zeroTailPart2];linarith only[hn_sq,hNlo_div]
 have hp3:3*U^2*(∫ v in U..T,nUpper d v/v^4)+U^2*Nle T/T^3 ≤ zeroSumPart3 d U+U^2*nUpper d T/T^3:=by
  dsimp [zeroSumPart3];linarith only[hn_quart,hNT_div]
 exact hcomb.trans (add_le_add (mul_le_mul_of_nonneg_left hp2 hCm) (mul_le_mul_of_nonneg_left hp3 hCt))
theorem primitiveCharacter_smooth_split_bound (hGRH:GRHHyp) {q:ℕ} [NeZero q] (hq2:2≤q) (χq:DirichletCharacter ℂ q) (hχq:χq.IsPrimitive) {x y δ T₀ Nlo:ℝ} (hx:340000≤x) (hq_lt:(q:ℝ)<√x) (hδ_lo:2/√x≤δ) (hδ_hi:δ≤32/√x) (hy_lo:x*rexp (-δ)≤y) (hy_hi:y≤x*rexp δ) (hT₀:2≤T₀) (hT₀U:T₀≤2/δ) (hNlo:∀ Z:Finset ℂ, (∀ s:ℂ,s∈Z↔0<s.re∧s.re<1∧|s.im|≤T₀∧DirichletCharacter.LFunction χq s=0) → Nlo≤∑ ρ∈Z,(analyticOrderNatAt (DirichletCharacter.LFunction χq) ρ:ℝ)) : ∃ Zlow:Finset ℂ, (∀ s:ℂ,s∈Zlow↔0<s.re∧s.re<1∧|s.im|≤T₀∧DirichletCharacter.LFunction χq s=0) ∧ ‖(∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χq (n:ZMod q)) + ∑ z∈Zlow,((analyticOrderNatAt χq.LFunction z:ℕ):ℂ)*(y:ℂ)^z*mellinKernel δ z/z‖ ≤ √y*((1+δ^2/32)*zeroTailPart2 q T₀ (2/δ) Nlo + (1+δ^2/8)*(zeroSumPart3 q (2/δ)+(2/δ)^2*nUpper q (x^2)/(x^2)^3)) + ((3/2:ℝ)*(2.62*Real.log (q:ℝ)+11.78)+0.012+5*(Real.log x+2*δ)):=by
 classical
 have hsx_ge:(583:ℝ)≤√x:=Real.le_sqrt_of_sq_le (by linarith only[hx])
 have hx0:0<x:=by linarith only[hx]
 have hδ0:0<δ:=lt_of_lt_of_le (by positivity) hδ_lo
 have hδ18:δ≤1/18:=hδ_hi.trans (by rw[div_le_iff₀ (by positivity)];linarith only[hsx_ge])
 have hδ12:δ≤1/2:=hδ18.trans (by norm_num)
 have hU36:36≤2/δ:=by rw[le_div_iff₀ hδ0];nlinarith only[hsx_ge,hδ18]
 have hy_pos:0<y:=lt_of_lt_of_le (by positivity) hy_lo
 have hexp_neg:1-δ≤rexp (-δ):=by linarith only[Real.add_one_le_exp (-δ)]
 have hy2:2≤y:=by
  have:17/18≤rexp (-δ):=by linarith only[hexp_neg,hδ18]
  nlinarith only[this,hy_lo,hx]
 let T:ℝ:=x^2;have hT2:2≤T:=by dsimp [T];nlinarith only[hx]
 obtain ⟨Z,hZ_mem,hZ_bnd⟩:=smoothed_explicit_sharp hGRH hq2 le_rfl χq hχq hy2 hδ0 hδ12 hT2;let U:=2/δ;have hU_le_sx:U≤√x:=by
  dsimp [U];rw[div_le_iff₀ hδ0];have:=(div_le_iff₀ (Real.sqrt_pos.mpr hx0)).mp hδ_lo;linarith only[this]
 have hUT:U≤T:=by
  have hsx_le_x:√x≤x:=Real.sqrt_le_iff.mpr ⟨hx0.le,by nlinarith only[hx]⟩
  have hx_le_T:x≤T:=by dsimp [T];nlinarith only[hx]
  exact hU_le_sx.trans (hsx_le_x.trans hx_le_T)
 have hT₀T:T₀≤T:=hT₀U.trans hUT;let Zlow:=Z.filter (fun ρ=>|ρ.im|≤T₀)
 let Zhi:=Z.filter (fun ρ=>T₀ < |ρ.im|)
 have hZlow_mem:∀ s:ℂ,s∈Zlow↔0<s.re∧s.re<1∧|s.im|≤T₀∧χq.LFunction s=0:=by
  intro s;simp only[Zlow,Finset.mem_filter,hZ_mem];constructor
  ·rintro ⟨⟨h0,h1,_,hz⟩,hle⟩;exact ⟨h0,h1,hle,hz⟩
  ·rintro ⟨h0,h1,hle,hz⟩;exact ⟨⟨h0,h1,hle.trans hT₀T,hz⟩,hle⟩
 refine ⟨Zlow,hZlow_mem,?_⟩;have hZpart:Z=Zlow ∪ Zhi:=by
  ext ρ;simp only[Zlow,Zhi,Finset.mem_union,Finset.mem_filter];constructor
  ·intro hρ;rcases le_or_gt |ρ.im| T₀ with h | h;exact Or.inl ⟨hρ,h⟩;exact Or.inr ⟨hρ,h⟩
  ·rintro (⟨hρ,_⟩ | ⟨hρ,_⟩)<;>exact hρ
 have hZdisj:Disjoint Zlow Zhi:=by
  rw[Finset.disjoint_left];intro ρ h1 h2;simp only[Zlow,Zhi,Finset.mem_filter] at h1 h2;linarith
 have hlog_y_ub:Real.log y+δ-1/8≤Real.log x+2*δ:=by
  have:Real.log y≤Real.log x+δ:=by
   calc Real.log y≤Real.log (x*rexp δ):=Real.log_le_log hy_pos hy_hi
    _=Real.log x+δ:=by rw[Real.log_mul hx0.ne' (Real.exp_pos _).ne',Real.log_exp]
  linarith only[this,hδ0]
 have hlow_ub:=zeroSum_bound_8 hq2;have hq_le_x:(q:ℝ)≤x:=by
  have hsx_le_x:√x≤x:=Real.sqrt_le_iff.mpr ⟨hx0.le,by nlinarith only[hx]⟩
  linarith only[hq_lt,hsx_le_x]
 have hgm_tail:=primitiveCharacter_gm_tail (by omega:1≤q) hx hq_le_x hδ0 hδ_lo hδ18 hy_pos hy_hi
 have hre_Z:∀ ρ∈Z,ρ.re=1/2:=fun ρ hρ=>by
  rcases (hZ_mem ρ).mp hρ with ⟨h0,h1,_,hzero⟩;exact GoldbachR581.Triangular.re_eq_half_of_grh hGRH hχq h0 h1 hzero
 let term:ℂ→ℂ:=fun z=>((analyticOrderNatAt χq.LFunction z:ℕ):ℂ)*(y:ℂ)^z*mellinKernel δ z/z
 let w0:ℂ→ℝ:=fun ρ=>(analyticOrderNatAt χq.LFunction ρ:ℝ)*‖mellinKernel δ ρ‖/‖ρ‖
 have hnorm_term:∀ ρ∈Z,‖term ρ‖=√y*w0 ρ:=by
  intro ρ hρ;have hyz:=norm_cpow_of_re_eq_half hy_pos (hre_Z ρ hρ);dsimp [term,w0];rw[norm_div,norm_mul,norm_mul,Complex.norm_natCast,hyz];ring
 have hw2:∀ ρ∈Z,T₀ < |ρ.im|→|ρ.im|≤U → w0 ρ≤(1+δ^2/32)*((analyticOrderNatAt χq.LFunction ρ:ℝ)/|ρ.im|):=by
  intro ρ hρ hgt _;have hre:=hre_Z ρ hρ;have hm:=(mellinKernel_bound_half hδ0 hδ12 hre).1;have hnorm:|ρ.im|≤‖ρ‖:=Complex.abs_im_le_norm ρ;have hinv:1/‖ρ‖≤1/|ρ.im|:=one_div_le_one_div_of_le (by linarith only[hgt,hT₀]) hnorm
  dsimp [w0]
  calc (analyticOrderNatAt χq.LFunction ρ:ℝ)*‖mellinKernel δ ρ‖/‖ρ‖ = ‖mellinKernel δ ρ‖*((analyticOrderNatAt χq.LFunction ρ:ℝ)*(1/‖ρ‖)):=by ring
   _≤(1+δ^2/32)*((analyticOrderNatAt χq.LFunction ρ:ℝ)*(1/|ρ.im|)):=by gcongr
   _=(1+δ^2/32)*((analyticOrderNatAt χq.LFunction ρ:ℝ)/|ρ.im|):=by ring
 have hw3:∀ ρ∈Z,U < |ρ.im|→|ρ.im|≤T → w0 ρ≤(1+δ^2/8)*(U^2*(analyticOrderNatAt χq.LFunction ρ:ℝ)/|ρ.im|^3):=by
  intro ρ hρ hU' _;have hre:=hre_Z ρ hρ;have him:0 < |ρ.im|:=by linarith only[hU',hU36]
  have hm:=(mellinKernel_bound_half hδ0 hδ12 hre).2 him;have hnorm:|ρ.im|≤‖ρ‖:=Complex.abs_im_le_norm ρ;have hUeq:4/δ^2=U^2:=by dsimp [U];ring
  have h_ub:4*(1+δ^2/8)/(δ^2*‖ρ‖^2)≤(1+δ^2/8)*U^2/|ρ.im|^2:=by
   have h1:4*(1+δ^2/8)/(δ^2*‖ρ‖^2)=(1+δ^2/8)*U^2/‖ρ‖^2:=by rw[← hUeq];ring
   rw[h1];gcongr
  have hm':‖mellinKernel δ ρ‖≤(1+δ^2/8)*U^2/|ρ.im|^2:=hm.trans h_ub;have hinv:1/‖ρ‖≤1/|ρ.im|:=one_div_le_one_div_of_le him hnorm;dsimp [w0]
  calc (analyticOrderNatAt χq.LFunction ρ:ℝ)*‖mellinKernel δ ρ‖/‖ρ‖ = ‖mellinKernel δ ρ‖*(1/‖ρ‖)*(analyticOrderNatAt χq.LFunction ρ:ℝ):=by ring
   _≤((1+δ^2/8)*U^2/|ρ.im|^2)*(1/|ρ.im|)*(analyticOrderNatAt χq.LFunction ρ:ℝ) := mul_le_mul_of_nonneg_right (mul_le_mul hm' hinv (by positivity) (by positivity)) (Nat.cast_nonneg _)
   _=(1+δ^2/8)*(U^2*(analyticOrderNatAt χq.LFunction ρ:ℝ)/|ρ.im|^3):=by ring
 have hCmCt:1+δ^2/32≤1+δ^2/8:=by linarith only[sq_nonneg δ]
 have htail:=zero_sum_tail_above_T0 hq2 le_rfl χq hχq hT₀ hT₀U (by linarith only[hU36]) hUT (by positivity) hCmCt Z hZ_mem (hNlo Zlow hZlow_mem) w0 hw2 hw3
 have hZhi_norm:‖∑ z∈Zhi,term z‖ ≤ √y*((1+δ^2/32)*zeroTailPart2 q T₀ U Nlo + (1+δ^2/8)*(zeroSumPart3 q U+U^2*nUpper q T/T^3)):=by
  calc ‖∑ z∈Zhi,term z‖ ≤ ∑ z∈Zhi,‖term z‖:=norm_sum_le _ _
   _=√y*∑ z∈Zhi,w0 z:=by
     rw[Finset.mul_sum];exact Finset.sum_congr rfl fun ρ hρ=>hnorm_term ρ (Finset.mem_filter.mp hρ).1
   _≤_:=mul_le_mul_of_nonneg_left htail (Real.sqrt_nonneg _)
 let S_prim:=∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χq (n:ZMod q);have hZsum_eq:(∑ z∈Z,term z)=(∑ z∈Zlow,term z)+(∑ z∈Zhi,term z):=by
  rw[hZpart,Finset.sum_union hZdisj]
 have hmain_bnd:‖S_prim+∑ z∈Z,term z‖ ≤ (3/2:ℝ)*(2.62*Real.log (q:ℝ)+11.78)+0.012+5*(Real.log x+2*δ):=by
  linarith only[hZ_bnd,hgm_tail,hlow_ub,hlog_y_ub]
 calc ‖S_prim+∑ z∈Zlow,term z‖ = ‖(S_prim+∑ z∈Z,term z)-∑ z∈Zhi,term z‖:=by
         congr 1;rw[hZsum_eq];ring
  _≤‖S_prim+∑ z∈Z,term z‖+‖∑ z∈Zhi,term z‖:=norm_sub_le _ _
  _≤_:=by linarith only[hmain_bnd,hZhi_norm]
end ModSixteenSharpTail

end
