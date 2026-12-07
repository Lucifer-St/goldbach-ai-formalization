import PublishedTailCore
/- Selected analytic support from the published Task1bf54398 (Apache-2.0). -/
noncomputable section
namespace ModSixteenZetaIBP

open Complex Real Finset Filter MeasureTheory Set Topology
open Conjectures.Goldbach.GmUnsmoothPsiApAux

lemma re_eq_half_of_rh_zero {hRH:∀ s:ℂ,1/2<s.re→s≠1 → riemannZeta s≠0} {ρ:ℂ} (h0:0<ρ.re) (h1:ρ.re<1) (hz:riemannZeta ρ=0):ρ.re=1/2:=by
 have hle:ρ.re≤1/2:=by
  by_contra hgt;push Not at hgt;exact hRH ρ hgt (fun h=>by rw[h] at h1;norm_num at h1) hz
 have hge:1/2≤ρ.re:=by
  by_contra hlt;push Not at hlt;have hρ0:ρ≠0:=fun h=>by rw[h] at h0;norm_num at h0
  have h1ρ0:1-ρ≠0:=fun h=>by
   have:=congr_arg Complex.re h;simp only[Complex.sub_re,Complex.one_re,Complex.zero_re] at this;linarith
  have h1ρ1:1-ρ≠1:=fun h=>hρ0 (by linear_combination -h)
  have hcomp0:completedRiemannZeta ρ=0:=by
   rw[riemannZeta_def_of_ne_zero hρ0,div_eq_zero_iff] at hz;exact hz.resolve_right (Gammaℝ_ne_zero_of_re_pos h0)
  have hcomp1:completedRiemannZeta (1-ρ)=0:=by
   rw[completedRiemannZeta_one_sub,hcomp0]
  have hz1:riemannZeta (1-ρ)=0:=by
   rw[riemannZeta_def_of_ne_zero h1ρ0,hcomp1,zero_div]
  have hre1:1/2<(1-ρ).re:=by simp only[Complex.sub_re,Complex.one_re];linarith
  exact hRH (1-ρ) hre1 h1ρ1 hz1
 linarith
def zetaNUpper (v:ℝ):ℝ := (v/π)*Real.log (v/(2*π*rexp 1))+0.4*Real.log v+11.75
def zetaTailPart2 (T₀ U:ℝ):ℝ := (1/π)*(Real.log (1/(2*π*rexp 1))*(Real.log U-Real.log T₀) + (Real.log U^2-Real.log T₀^2)/2) + 11.75/T₀+0.4*(1+Real.log T₀)/T₀
def zetaSumPart3 (U:ℝ):ℝ := (3/(2*π))*(Real.log (1/(2*π*rexp 1))+Real.log U+1/2) + (11.75+0.4*(Real.log U+1/3))/U
lemma zetaNUpper_continuousOn {a:ℝ} (ha:0<a) : ContinuousOn zetaNUpper (Set.Ici a):=by
 intro v hv;have hv0:0<v:=lt_of_lt_of_le ha hv;have h1:ContinuousAt (fun x:ℝ=>x/π) v:=continuousAt_id.div_const _
 have h2:ContinuousAt (fun x:ℝ=>Real.log (x/(2*π*rexp 1))) v := (Real.continuousAt_log (by positivity)).comp (continuousAt_id.div_const _)
 have h3:ContinuousAt (fun x:ℝ=>0.4*Real.log x) v := continuousAt_const.mul (Real.continuousAt_log hv0.ne')
 exact ((h1.mul h2).add h3 |>.add continuousAt_const).continuousWithinAt
lemma zeta_sym_zeroCount_le {T v:ℝ} (hv3:3≤v) (hvT:v≤T) (Z:Finset ℂ) (hZ:∀ s:ℂ,s∈Z↔0<s.re∧s.re<1∧|s.im|≤T∧riemannZeta s=0) : (∑ ρ∈Z.filter (fun ρ=>|ρ.im|≤v),(analyticOrderNatAt riemannZeta ρ:ℝ))≤zetaNUpper v:=by
 obtain ⟨Zv,hZv,hb⟩ := Conjectures.Goldbach.GmDirichletZeroCountAux.ZetaCaseQ1.zeta_zero_count (by linarith:(2:ℝ)≤v)
 have hfeq:Z.filter (fun ρ=>|ρ.im|≤v)=Zv:=by
  ext s;rw[Finset.mem_filter,hZ,hZv];constructor
  ·rintro ⟨⟨h1,h2,_,h4⟩,hsv⟩;exact ⟨h1,h2,hsv,h4⟩
  ·rintro ⟨h1,h2,hsv,h4⟩;exact ⟨⟨h1,h2,hsv.trans hvT,h4⟩,hsv⟩
 rw[hfeq];have h1:=(abs_sub_le_iff.mp hb).1;have hl:0≤Real.log v:=Real.log_nonneg (by linarith)
 push_cast at h1 ⊢;unfold zetaNUpper;linarith
lemma integral_zetaNUpper_div_sq {T₀ U:ℝ} (hT₀:3≤T₀) (hU:T₀≤U) : ∫ v in T₀..U,zetaNUpper v/v^2≤zetaTailPart2 T₀ U:=by
 have hT₀pos:0<T₀:=by linarith
 have hUpos:0<U:=by linarith
 let c0:=Real.log (1/(2*π*rexp 1));have hsplit:∀ v∈Set.Icc T₀ U,zetaNUpper v/v^2 = (c0/π)*(1/v)+(1/π)*(Real.log v/v) + 11.75*(1/v^2)+0.4*(Real.log v/v^2):=by
  intro v hv;have hv0:0<v:=by linarith[hv.1]
  have hlog1:Real.log (v/(2*π*rexp 1))=c0+Real.log v:=by
   rw[show v/(2*π*rexp 1)=(1/(2*π*rexp 1))*v by ring, Real.log_mul (by positivity) hv0.ne']
  unfold zetaNUpper;rw[hlog1];dsimp [c0];field_simp[hv0.ne'];ring
 have i1:IntervalIntegrable (fun v=>(c0/π)*(1/v)) volume T₀ U := ContinuousOn.intervalIntegrable_of_Icc hU (continuousOn_const.mul (continuousOn_const.div continuousOn_id (fun v hv=>ne_of_gt (by linarith[hv.1]))))
 have i2:IntervalIntegrable (fun v=>(1/π)*(Real.log v/v)) volume T₀ U := ContinuousOn.intervalIntegrable_of_Icc hU (continuousOn_const.mul ((Real.continuousOn_log.mono (fun v hv=>ne_of_gt (by linarith[hv.1]))).div continuousOn_id (fun v hv=>ne_of_gt (by linarith[hv.1]))))
 have i3:IntervalIntegrable (fun v=>11.75*(1/v^2)) volume T₀ U := ContinuousOn.intervalIntegrable_of_Icc hU (continuousOn_const.mul (continuousOn_const.div (continuousOn_id.pow 2) (fun v hv=>ne_of_gt (sq_pos_of_pos (by linarith[hv.1])))))
 have i4:IntervalIntegrable (fun v=>0.4*(Real.log v/v^2)) volume T₀ U := ContinuousOn.intervalIntegrable_of_Icc hU (continuousOn_const.mul ((Real.continuousOn_log.mono (fun v hv=>ne_of_gt (by linarith[hv.1]))).div (continuousOn_id.pow 2) (fun v hv=>ne_of_gt (sq_pos_of_pos (by linarith[hv.1])))))
 have heq_int:∫ v in T₀..U,zetaNUpper v/v^2 = ∫ v in T₀..U,(c0/π)*(1/v)+(1/π)*(Real.log v/v) + 11.75*(1/v^2)+0.4*(Real.log v/v^2) := intervalIntegral.integral_congr (fun v hv=>by rw[Set.uIcc_of_le hU] at hv;exact hsplit v hv)
 rw[heq_int,intervalIntegral.integral_add ((i1.add i2).add i3) i4, intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul, integral_one_div T₀ U hT₀pos hU,integral_log_div T₀ U hT₀pos hU, ← inv_sub_inv_eq_integral hT₀pos hU,integral_log_div_sq T₀ U (by linarith) hU]
 have hlogU_nn:0≤1+Real.log U:=by linarith[Real.log_nonneg (by linarith:1≤U)]
 have ht1:0≤11.75/U:=by positivity
 have ht2:0≤0.4*((1+Real.log U)/U):=mul_nonneg (by norm_num) (div_nonneg hlogU_nn hUpos.le)
 unfold zetaTailPart2;have halg:(c0/π)*(Real.log U-Real.log T₀) + (1/π)*((Real.log U^2-Real.log T₀^2)/2) + 11.75*(1/T₀-1/U)+0.4*((1+Real.log T₀)/T₀-(1+Real.log U)/U) + 11.75/U+0.4*((1+Real.log U)/U) = (1/π)*(c0*(Real.log U-Real.log T₀)+(Real.log U^2-Real.log T₀^2)/2) + 11.75/T₀+0.4*(1+Real.log T₀)/T₀:=by ring
 dsimp [c0] at halg ⊢;linarith
lemma integral_zetaNUpper_div_quart {U T:ℝ} (hU:20≤U) (hUT:U≤T) : U^2*∫ v in U..T,zetaNUpper v*(3/v^4)≤zetaSumPart3 U:=by
 have hUpos:0<U:=by linarith
 have hTpos:0<T:=by linarith
 let c0:=Real.log (1/(2*π*rexp 1));have hsplit:∀ v∈Set.Icc U T,zetaNUpper v*(3/v^4) = (3/π)*(c0*(1/v^3)+Real.log v/v^3) + 11.75*(3/v^4)+0.4*(3*Real.log v/v^4):=by
  intro v hv;have hv0:0<v:=by linarith[hv.1]
  have hlog1:Real.log (v/(2*π*rexp 1))=c0+Real.log v:=by
   rw[show v/(2*π*rexp 1)=(1/(2*π*rexp 1))*v by ring, Real.log_mul (by positivity) hv0.ne']
  unfold zetaNUpper;rw[hlog1];dsimp [c0];field_simp[hv0.ne'];ring
 have hI_v3:∫ v in U..T,(c0*(1/v^3)+Real.log v/v^3) = (c0+Real.log U+1/2)/(2*U^2)-(c0+Real.log T+1/2)/(2*T^2):=by
  have hftc:=intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun v:ℝ=>-((c0+Real.log v+1/2)/(2*v^2))) (f':=fun v:ℝ=>c0*(1/v^3)+Real.log v/v^3) (a:=U) (b:=T) (fun v hv=>by
    rw[Set.uIcc_of_le hUT] at hv;have hv0:0<v:=by linarith[hv.1]
    have hd1:HasDerivAt (fun x:ℝ=>c0+Real.log x+1/2) (1/v) v := (((Real.hasDerivAt_log hv0.ne').const_add c0).add_const (1/2:ℝ)).congr_deriv (by ring)
    have hd2:HasDerivAt (fun x:ℝ=>2*x^2) (4*v) v := ((hasDerivAt_pow 2 v).const_mul (2:ℝ)).congr_deriv (by ring)
    have hq:=(hd1.div hd2 (by positivity)).neg
    refine hq.congr_deriv ?_;field_simp[hv0.ne'];ring)
   (ContinuousOn.intervalIntegrable_of_Icc hUT fun v hv=>by
    have hv0:0<v:=by linarith[hv.1]
    have hv3:(id v)^3≠0:=pow_ne_zero 3 hv0.ne';have h1:ContinuousAt (fun x:ℝ=>c0*(1/x^3)) v := continuousAt_const.mul (continuousAt_const.div (continuousAt_id.pow 3) hv3)
    have h2:ContinuousAt (fun x:ℝ=>Real.log x/x^3) v := (Real.continuousAt_log hv0.ne').div (continuousAt_id.pow 3) hv3
    exact (h1.add h2).continuousWithinAt)
  rw[hftc];ring
 have hI_logv4:∫ v in U..T,(3*Real.log v/v^4) = (Real.log U+1/3)/U^3-(Real.log T+1/3)/T^3:=by
  have hftc:=intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun v:ℝ=>-((Real.log v+1/3)/v^3)) (f':=fun v:ℝ=>3*Real.log v/v^4) (a:=U) (b:=T) (fun v hv=>by
    rw[Set.uIcc_of_le hUT] at hv;have hv0:0<v:=by linarith[hv.1]
    have hd1:HasDerivAt (fun x:ℝ=>Real.log x+1/3) (1/v) v := ((Real.hasDerivAt_log hv0.ne').add_const (1/3:ℝ)).congr_deriv (by ring)
    have hd2:HasDerivAt (fun x:ℝ=>x^3) (3*v^2) v:=by
     simpa using hasDerivAt_pow 3 v
    have hq:=(hd1.div hd2 (pow_ne_zero 3 hv0.ne')).neg;refine hq.congr_deriv ?_;field_simp[hv0.ne'];ring)
   (ContinuousOn.intervalIntegrable_of_Icc hUT fun v hv=>by
    have hv0:0<v:=by linarith[hv.1]
    exact ((continuousAt_const.mul (Real.continuousAt_log hv0.ne')).div (continuousAt_id.pow 4) (pow_ne_zero 4 hv0.ne')).continuousWithinAt)
  rw[hftc];ring
 have i1:IntervalIntegrable (fun v=>(3/π)*(c0*(1/v^3)+Real.log v/v^3)) volume U T := ContinuousOn.intervalIntegrable_of_Icc hUT fun v hv=>by
   have hv0:0<v:=by linarith[hv.1]
   have hv3:(id v)^3≠0:=pow_ne_zero 3 hv0.ne';exact (continuousAt_const.mul ((continuousAt_const.mul (continuousAt_const.div (continuousAt_id.pow 3) hv3)).add ((Real.continuousAt_log hv0.ne').div (continuousAt_id.pow 3) hv3))).continuousWithinAt
 have i2:IntervalIntegrable (fun v=>11.75*(3/v^4)) volume U T := ContinuousOn.intervalIntegrable_of_Icc hUT fun v hv=>by
   have hv0:0<v:=by linarith[hv.1]
   exact (continuousAt_const.mul (continuousAt_const.div (continuousAt_id.pow 4) (pow_ne_zero 4 hv0.ne'))).continuousWithinAt
 have i3:IntervalIntegrable (fun v=>0.4*(3*Real.log v/v^4)) volume U T := ContinuousOn.intervalIntegrable_of_Icc hUT fun v hv=>by
   have hv0:0<v:=by linarith[hv.1]
   exact (continuousAt_const.mul ((continuousAt_const.mul (Real.continuousAt_log hv0.ne')).div (continuousAt_id.pow 4) (pow_ne_zero 4 hv0.ne'))).continuousWithinAt
 have heq:∫ v in U..T,zetaNUpper v*(3/v^4) = (3/π)*((c0+Real.log U+1/2)/(2*U^2)-(c0+Real.log T+1/2)/(2*T^2)) + 11.75*(1/U^3-1/T^3) + 0.4*((Real.log U+1/3)/U^3-(Real.log T+1/3)/T^3):=by
  have hc:∫ v in U..T,zetaNUpper v*(3/v^4) = ∫ v in U..T,(3/π)*(c0*(1/v^3)+Real.log v/v^3) + 11.75*(3/v^4)+0.4*(3*Real.log v/v^4) := intervalIntegral.integral_congr fun v hv=>by rw[Set.uIcc_of_le hUT] at hv;exact hsplit v hv
  rw[hc,intervalIntegral.integral_add (i1.add i2) i3,intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul, hI_v3,← inv_cube_sub_inv_cube_eq_integral hUpos hUT,hI_logv4]
 rw[heq];have hc0T:0≤c0+Real.log T+1/2:=by
  have h2pie:2*π*rexp 1≤20:=by
   have hp:π<3.15:=Real.pi_lt_d2;have he:rexp 1<2.72:=by linarith[Real.exp_one_lt_d9]
   nlinarith[Real.pi_pos,Real.exp_pos 1]
  have hlogT:0≤Real.log (T/(2*π*rexp 1)) := Real.log_nonneg (by rw[one_le_div (by positivity)];linarith)
  have hlog_eq:Real.log (T/(2*π*rexp 1))=c0+Real.log T:=by
   rw[show T/(2*π*rexp 1)=(1/(2*π*rexp 1))*T by ring, Real.log_mul (by positivity) hTpos.ne']
  linarith
 have hlogT_nn:0≤Real.log T+1/3:=by linarith[Real.log_nonneg (by linarith:1≤T)]
 have hdrop1:0≤(3/π)*((c0+Real.log T+1/2)/(2*T^2)):=by positivity
 have hdrop2:0≤11.75*(1/T^3):=by positivity
 have hdrop3:0≤0.4*((Real.log T+1/3)/T^3):=by positivity
 have hle:(3/π)*((c0+Real.log U+1/2)/(2*U^2)-(c0+Real.log T+1/2)/(2*T^2)) + 11.75*(1/U^3-1/T^3) + 0.4*((Real.log U+1/3)/U^3-(Real.log T+1/3)/T^3) ≤ (3/π)*((c0+Real.log U+1/2)/(2*U^2)) + 11.75*(1/U^3)+0.4*((Real.log U+1/3)/U^3):=by linarith
 calc U^2*_ ≤ U^2*((3/π)*((c0+Real.log U+1/2)/(2*U^2)) + 11.75*(1/U^3)+0.4*((Real.log U+1/3)/U^3)) := mul_le_mul_of_nonneg_left hle (sq_nonneg U)
  _=zetaSumPart3 U:=by unfold zetaSumPart3;dsimp [c0];field_simp[hUpos.ne'];ring
set_option maxHeartbeats 400000 in
lemma zeta_zero_sum_above_14 (hRH:∀ s:ℂ,1/2<s.re→s≠1 → riemannZeta s≠0) {U T Cm Ct:ℝ} (hU20:20≤U) (hUT:U≤T) (hCm:0≤Cm) (hCmCt:Cm≤Ct) (Z:Finset ℂ) (hZ:∀ s:ℂ,s∈Z↔0<s.re∧s.re<1∧|s.im|≤T∧riemannZeta s=0) (w:ℂ→ℝ) (hw2:∀ ρ∈Z,14 < |ρ.im|→|ρ.im|≤U → w ρ≤Cm*((analyticOrderNatAt riemannZeta ρ:ℝ)/|ρ.im|)) (hw3:∀ ρ∈Z,U < |ρ.im|→|ρ.im|≤T → w ρ≤Ct*(U^2*(analyticOrderNatAt riemannZeta ρ:ℝ)/|ρ.im|^3)) : (∑ ρ∈Z,w ρ) ≤ Cm*zetaTailPart2 14 U+Ct*(zetaSumPart3 U+U^2*zetaNUpper T/T^3):=by
 have h14U:(14:ℝ)≤U:=by linarith
 have hUpos:0<U:=by linarith
 have hTpos:0<T:=by linarith
 have h14_gt:∀ ρ∈Z,14 < |ρ.im|:=by
  intro ρ hρ;have hmem:=(hZ ρ).mp hρ;have hre:=re_eq_half_of_rh_zero (hRH:=hRH) hmem.1 hmem.2.1 hmem.2.2.2;by_contra hle;push Not at hle;have hρ_eq:ρ=(1/2:ℂ)+(ρ.im:ℂ)*Complex.I:=by
   apply Complex.ext<;>simp[hre]
  rw[hρ_eq] at hmem;exact ZetaLowHeightCert.riemannZeta_ne_zero_of_abs_im_le_14 hle hmem.2.2.2
 let m:ℂ→ℝ:=fun ρ=>(analyticOrderNatAt riemannZeta ρ:ℝ)
 let Nle:ℝ→ℝ:=fun v=>∑ ρ∈Z.filter (fun ρ=>|ρ.im|≤v),m ρ
 have hm_nn:∀ ρ,0 ≤ m ρ:=fun _=>Nat.cast_nonneg _
 have hNle_ub:∀ {v:ℝ},3≤v→v≤T→Nle v≤zetaNUpper v:=fun hv3 hvT =>
  zeta_sym_zeroCount_le hv3 hvT Z hZ
 let Z2:=Z.filter (fun ρ=>14 < |ρ.im|∧|ρ.im|≤U)
 let Z3:=Z.filter (fun ρ=>U < |ρ.im|∧|ρ.im|≤T)
 have hpart:Z=Z2 ∪ Z3:=by
  ext ρ;simp only[Z2,Z3,Finset.mem_union,Finset.mem_filter];constructor
  ·intro hρ
   have hgt14:=h14_gt ρ hρ;have him:=((hZ ρ).mp hρ).2.2.1;rcases le_or_gt |ρ.im| U with hU' | hU'
   ·exact Or.inl ⟨hρ,hgt14,hU'⟩
   ·exact Or.inr ⟨hρ,hU',him⟩
  ·rintro (⟨hρ,_,_⟩ | ⟨hρ,_,_⟩)<;>exact hρ
 have hd23:Disjoint Z2 Z3:=by
  rw[Finset.disjoint_left];intro ρ h2 h3;simp only[Z2,Z3,Finset.mem_filter] at h2 h3;linarith
 have hZ2_sum:∑ ρ∈Z2,m ρ=Nle U:=by
  change _=∑ ρ∈Z.filter (fun ρ=>|ρ.im|≤U),m ρ
  congr 1;ext ρ;simp only[Z2,Finset.mem_filter];exact ⟨fun ⟨hρ,_,hU'⟩=>⟨hρ,hU'⟩,fun ⟨hρ,hU'⟩=>⟨hρ,h14_gt ρ hρ,hU'⟩⟩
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
   change ∑ ρ∈Z.filter (fun ρ=>|ρ.im|≤T),m ρ=_;rw[hu,Finset.sum_union hd_UT]
  linarith
 have hZ2:∑ ρ∈Z2,w ρ≤Cm*(Nle U/U+∫ v in (14:ℝ)..U,zetaNUpper v/v^2):=by
  have hstep1:∑ ρ∈Z2,w ρ≤Cm*∑ ρ∈Z2,m ρ*(1/|ρ.im|):=by
   rw[Finset.mul_sum];refine Finset.sum_le_sum fun ρ hρ=>?_
   obtain ⟨hρZ,h1,hU'⟩:=Finset.mem_filter.mp hρ;exact (hw2 ρ hρZ h1 hU').trans_eq (by ring)
  have hg_cont2:ContinuousOn (fun v:ℝ=>1/v^2) (Set.Icc 14 U):=fun v hv =>
   (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 (by change v≠0;linarith[hv.1]))).continuousWithinAt
  have hst:∑ ρ∈Z2,m ρ*(1/|ρ.im|) ≤ (∑ ρ∈Z2,m ρ)*(1/U)+∫ v in (14:ℝ)..U,zetaNUpper v*(1/v^2):=by
   refine stieltjes_sum_le Z2 m (fun ρ _=>hm_nn ρ) 14 U h14U (fun ρ hρ=>(Finset.mem_filter.mp hρ).2) (fun v=>1/v) (fun v=>1/v^2) hg_cont2 (fun v _=>by positivity) (fun ρ hρ=>by
     obtain ⟨_,h1,hU'⟩:=Finset.mem_filter.mp hρ;exact inv_sub_inv_eq_integral (by linarith) hU' |> fun eq=>by linarith)
    zetaNUpper ((zetaNUpper_continuousOn (by norm_num:(0:ℝ)<14)).mono (fun v (hv:v∈Set.Icc 14 U)=>hv.1))
    (fun v hv=>by
     have hsub:Z2.filter (fun ρ=>|ρ.im|<v)⊆Z.filter (fun ρ=>|ρ.im|≤v):=by
      intro ρ hρ;simp only[Z2,Finset.mem_filter] at hρ ⊢;exact ⟨hρ.1.1,hρ.2.le⟩
     exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>hm_nn _)).trans (hNle_ub (by linarith[hv.1]) (hv.2.trans hUT)))
  rw[hZ2_sum,mul_one_div] at hst;have hint_eq:∫ v in (14:ℝ)..U,zetaNUpper v*(1/v^2)=∫ v in (14:ℝ)..U,zetaNUpper v/v^2 := intervalIntegral.integral_congr fun v _=>by ring
  rw[hint_eq] at hst;exact hstep1.trans (mul_le_mul_of_nonneg_left hst hCm)
 have hCt:0≤Ct:=hCm.trans hCmCt;have hZ3:∑ ρ∈Z3,w ρ ≤ Ct*(U^2*((Nle T-Nle U)/T^3+∫ v in U..T,(zetaNUpper v-Nle U)*(3/v^4))):=by
  have hstep1:∑ ρ∈Z3,w ρ≤Ct*(U^2*∑ ρ∈Z3,m ρ*(1/|ρ.im|^3)):=by
   rw[Finset.mul_sum,Finset.mul_sum];refine Finset.sum_le_sum fun ρ hρ=>?_
   obtain ⟨hρZ,hU',hT'⟩:=Finset.mem_filter.mp hρ;exact (hw3 ρ hρZ hU' hT').trans_eq (by ring)
  have hg_cont4:ContinuousOn (fun v:ℝ=>3/v^4) (Set.Icc U T):=fun v hv =>
   (continuousAt_const.div (continuousAt_id.pow 4) (pow_ne_zero 4 (by change v≠0;linarith[hv.1]))).continuousWithinAt
  have hst:∑ ρ∈Z3,m ρ*(1/|ρ.im|^3) ≤ (∑ ρ∈Z3,m ρ)*(1/T^3)+∫ v in U..T,(zetaNUpper v-Nle U)*(3/v^4):=by
   refine stieltjes_sum_le Z3 m (fun ρ _=>hm_nn ρ) U T hUT (fun ρ hρ=>(Finset.mem_filter.mp hρ).2) (fun v=>1/v^3) (fun v=>3/v^4) hg_cont4 (fun v _=>by positivity) (fun ρ hρ=>by
     obtain ⟨_,hU',hT'⟩:=Finset.mem_filter.mp hρ;exact inv_cube_sub_inv_cube_eq_integral (by linarith) hT' |> fun eq=>by linarith)
    (fun v=>zetaNUpper v-Nle U)
    (((zetaNUpper_continuousOn hUpos).mono (fun v (hv:v∈Set.Icc U T)=>hv.1)).sub continuousOn_const)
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
     linarith[hNle_ub (by linarith[hv.1]) hv.2])
  rw[hZ3_sum,mul_one_div] at hst;exact hstep1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hst (sq_nonneg U)) hCt)
 have hI3_int:∫ v in U..T,(zetaNUpper v-Nle U)*(3/v^4) = (∫ v in U..T,zetaNUpper v*(3/v^4))-Nle U*(1/U^3-1/T^3):=by
  have hc1:ContinuousOn (fun v:ℝ=>zetaNUpper v*(3/v^4)) (Set.Icc U T) := ((zetaNUpper_continuousOn hUpos).mono (fun v (hv:v∈Set.Icc U T)=>hv.1)).mul (continuousOn_const.div (continuousOn_id.pow 4) (fun v hv=>pow_ne_zero 4 (by change v≠0;linarith[hv.1])))
  have hc2:ContinuousOn (fun v:ℝ=>Nle U*(3/v^4)) (Set.Icc U T) := continuousOn_const.mul (continuousOn_const.div (continuousOn_id.pow 4) (fun v hv=>pow_ne_zero 4 (by change v≠0;linarith[hv.1])))
  have hsub:∫ v in U..T,(zetaNUpper v-Nle U)*(3/v^4) = ∫ v in U..T,(zetaNUpper v*(3/v^4)-Nle U*(3/v^4)) := intervalIntegral.integral_congr fun v _=>by ring
  rw[hsub,intervalIntegral.integral_sub (hc1.intervalIntegrable_of_Icc hUT) (hc2.intervalIntegrable_of_Icc hUT), intervalIntegral.integral_const_mul,← inv_cube_sub_inv_cube_eq_integral hUpos hUT]
 have hNleU_nn:0≤Nle U:=Finset.sum_nonneg fun ρ _=>hm_nn ρ
 have hcancel:Cm*(Nle U/U)+Ct*(U^2*((Nle T-Nle U)/T^3-Nle U*(1/U^3-1/T^3))) ≤ Ct*(U^2*zetaNUpper T/T^3):=by
  have h1:U^2*((Nle T-Nle U)/T^3-Nle U*(1/U^3-1/T^3)) = U^2*Nle T/T^3-Nle U/U:=by field_simp[hUpos.ne',hTpos.ne'];ring
  rw[h1];have hNT:U^2*Nle T/T^3≤U^2*zetaNUpper T/T^3 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hNle_ub (by linarith) le_rfl) (sq_nonneg U)) (by positivity)
  have hdiff:(Cm-Ct)*(Nle U/U)≤0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (div_nonneg hNleU_nn hUpos.le)
  nlinarith
 have hI2:=integral_zetaNUpper_div_sq (by norm_num:(3:ℝ)≤14) h14U
 have hI3:=integral_zetaNUpper_div_quart hU20 hUT;rw[hI3_int] at hZ3;rw[hpart,Finset.sum_union hd23];have hZ2':∑ ρ∈Z2,w ρ≤Cm*(Nle U/U)+Cm*zetaTailPart2 14 U:=by
  have:=mul_le_mul_of_nonneg_left hI2 hCm;linarith
 have hZ3':∑ ρ∈Z3,w ρ ≤ Ct*(U^2*((Nle T-Nle U)/T^3-Nle U*(1/U^3-1/T^3)))+Ct*zetaSumPart3 U:=by
  have h1:U^2*((Nle T-Nle U)/T^3+((∫ v in U..T,zetaNUpper v*(3/v^4)) - Nle U*(1/U^3-1/T^3))) = U^2*((Nle T-Nle U)/T^3-Nle U*(1/U^3-1/T^3)) + U^2*(∫ v in U..T,zetaNUpper v*(3/v^4)):=by ring
  rw[h1] at hZ3;have:=mul_le_mul_of_nonneg_left hI3 hCt;linarith
 linarith
lemma integral_finset_sum_gen {ι E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (s:Finset ι) (f:ι→ℝ→E) {a b:ℝ} (hf:∀ i∈s,IntervalIntegrable (f i) volume a b) : ∫ t in a..b,(∑ i∈s,f i t)=∑ i∈s,∫ t in a..b,f i t:=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp
 | @insert k s hks ih =>
  have hk:=hf k (Finset.mem_insert_self k s);have hs:∀ i∈s,IntervalIntegrable (f i) volume a b:=fun i hi=>hf i (Finset.mem_insert_of_mem hi)
  have hsum_int:IntervalIntegrable (fun t=>∑ i∈s,f i t) volume a b:=by
   clear hk ih hf hks;induction s using Finset.induction_on with
   | empty=>simp
   | @insert j t hjt iht =>
    have h1:=hs j (Finset.mem_insert_self j t);have h2:=iht (fun i hi=>hs i (Finset.mem_insert_of_mem hi))
    have heq:(fun x=>∑ i∈insert j t,f i x)=fun x=>f j x+∑ i∈t,f i x:=by
     ext x;rw[Finset.sum_insert hjt]
    rw[heq];exact h1.add h2
  have heq:(fun t=>∑ i∈insert k s,f i t)=fun t=>f k t+∑ i∈s,f i t:=by
   ext t;rw[Finset.sum_insert hks]
  rw[heq,intervalIntegral.integral_add hk hsum_int,ih hs,Finset.sum_insert hks]
lemma continuousOn_sum_gen {ι E:Type*} [NormedAddCommGroup E] (s:Finset ι) (f:ι→ℝ→E) (S:Set ℝ) (hf:∀ i∈s,ContinuousOn (f i) S) : ContinuousOn (fun t=>∑ i∈s,f i t) S:=by
 classical
 induction s using Finset.induction_on with
 | empty=>simpa using continuousOn_const (c:=(0:E))
 | @insert k s hks ih =>
  have heq:(fun t=>∑ i∈insert k s,f i t)=fun t=>f k t+∑ i∈s,f i t:=by
   ext t;rw[Finset.sum_insert hks]
  rw[heq];exact (hf k (Finset.mem_insert_self k s)).add (ih fun i hi=>hf i (Finset.mem_insert_of_mem hi))
def psi1 (t:ℝ):ℝ := ∑ n∈Finset.Icc 1 ⌊t⌋₊,(t-(n:ℝ))*ArithmeticFunction.vonMangoldt n
def gL (y δ t:ℝ):ℝ:=(1/δ)*(1+Real.log (t/y)/δ)/t
def gL' (y δ t:ℝ):ℝ:=(1/δ)*(1/δ-1-Real.log (t/y)/δ)/t^2
def gR (y δ t:ℝ):ℝ:=(1/δ)*(1-Real.log (t/y)/δ)/t
def gR' (y δ t:ℝ):ℝ:=(1/δ)*(-(1/δ)-1+Real.log (t/y)/δ)/t^2
lemma hasDerivAt_gL {y δ t:ℝ} (hy:0<y) (hδ:0<δ) (ht:0<t) : HasDerivAt (gL y δ) (gL' y δ t) t:=by
 have hd_log:HasDerivAt (fun x:ℝ=>Real.log (x/y)) (1/t) t:=by
  have h1:HasDerivAt (fun x:ℝ=>x/y) (1/y) t:=(hasDerivAt_id t).div_const y
  have h2:=h1.log (div_pos ht hy).ne';refine h2.congr_deriv ?_;field_simp[hy.ne',ht.ne']
 have hd_num:HasDerivAt (fun x:ℝ=>(1/δ)*(1+Real.log (x/y)/δ)) (1/(δ^2*t)) t:=by
  have h1:=((hd_log.div_const δ).const_add (1:ℝ)).const_mul (1/δ);refine h1.congr_deriv ?_;field_simp[hδ.ne',ht.ne']
 have hq:=hd_num.div (hasDerivAt_id' t) ht.ne';refine hq.congr_deriv ?_;unfold gL';field_simp[hδ.ne',ht.ne'];ring
lemma hasDerivAt_gR {y δ t:ℝ} (hy:0<y) (hδ:0<δ) (ht:0<t) : HasDerivAt (gR y δ) (gR' y δ t) t:=by
 have hd_log:HasDerivAt (fun x:ℝ=>Real.log (x/y)) (1/t) t:=by
  have h1:HasDerivAt (fun x:ℝ=>x/y) (1/y) t:=(hasDerivAt_id t).div_const y
  have h2:=h1.log (div_pos ht hy).ne';refine h2.congr_deriv ?_;field_simp[hy.ne',ht.ne']
 have hd_num:HasDerivAt (fun x:ℝ=>(1/δ)*(1-Real.log (x/y)/δ)) (-(1/(δ^2*t))) t:=by
  have h1:=((hd_log.div_const δ).const_sub (1:ℝ)).const_mul (1/δ);refine h1.congr_deriv ?_;field_simp[hδ.ne',ht.ne']
 have hq:=hd_num.div (hasDerivAt_id' t) ht.ne';refine hq.congr_deriv ?_;unfold gR';field_simp[hδ.ne',ht.ne'];ring
lemma gL_left {y δ:ℝ} (hy:0<y) (hδ:0<δ):gL y δ (y*rexp (-δ))=0:=by
 unfold gL;rw[mul_div_cancel_left₀ _ hy.ne',Real.log_exp];field_simp[hδ.ne'];ring
lemma gL_mid {y δ:ℝ} (hy:0<y) (hδ:0<δ):gL y δ y=1/(δ*y):=by
 unfold gL;rw[div_self hy.ne',Real.log_one];field_simp[hy.ne',hδ.ne'];ring
lemma gR_mid {y δ:ℝ} (hy:0<y) (hδ:0<δ):gR y δ y=1/(δ*y):=by
 unfold gR;rw[div_self hy.ne',Real.log_one];field_simp[hy.ne',hδ.ne'];ring
lemma gR_right {y δ:ℝ} (hy:0<y) (hδ:0<δ):gR y δ (y*rexp δ)=0:=by
 unfold gR;rw[mul_div_cancel_left₀ _ hy.ne',Real.log_exp];field_simp[hδ.ne'];ring
lemma gL'_nonneg {y δ t:ℝ} (hy:0<y) (hδ:0<δ) (hδ1:δ≤1/2) (ht0:0<t) (hty:t≤y):0≤gL' y δ t:=by
 unfold gL';have hlog:Real.log (t/y)≤0:=Real.log_nonpos (by positivity) ((div_le_one hy).mpr hty)
 have h1:1≤1/δ:=(le_div_iff₀ hδ).mpr (by linarith)
 have hnum:0≤1/δ-1-Real.log (t/y)/δ:=by
  have:Real.log (t/y)/δ≤0:=div_nonpos_of_nonpos_of_nonneg hlog hδ.le;linarith
 positivity
lemma gR'_nonpos {y δ t:ℝ} (hy:0<y) (hδ:0<δ) (ht0:0<t) (htb:t≤y*rexp δ):gR' y δ t≤0:=by
 unfold gR';have hlog:Real.log (t/y)≤δ:=by
  have:t/y≤rexp δ:=(div_le_iff₀ hy).mpr (by linarith)
  calc Real.log (t/y)≤Real.log (rexp δ):=Real.log_le_log (by positivity) this
   _=δ:=Real.log_exp δ
 have hnum:-(1/δ)-1+Real.log (t/y)/δ≤0:=by
  have:Real.log (t/y)/δ≤1:=(div_le_one hδ).mpr hlog;have:0<1/δ:=by positivity
  linarith
 exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hnum) (sq_nonneg t)
lemma continuousOn_gL {y δ a b:ℝ} (hy:0<y) (ha:0<a) : ContinuousOn (gL y δ) (Set.Icc a b):=fun t ht=>by
 have ht0:0<t:=lt_of_lt_of_le ha ht.1;have hty:t/y≠0:=(div_pos ht0 hy).ne';have hlog:ContinuousAt (fun x:ℝ=>Real.log (x/y)) t := (Real.continuousAt_log hty).comp (f:=fun x:ℝ=>x/y) ((continuousAt_id (x:=t)).div_const y)
 have hnum:ContinuousAt (fun x:ℝ=>1/δ*(1+Real.log (x/y)/δ)) t := continuousAt_const.mul (continuousAt_const.add (hlog.div_const δ))
 exact (hnum.div (continuousAt_id (x:=t)) ht0.ne').continuousWithinAt
lemma continuousOn_gL' {y δ a b:ℝ} (hy:0<y) (ha:0<a) : ContinuousOn (gL' y δ) (Set.Icc a b):=fun t ht=>by
 have ht0:0<t:=lt_of_lt_of_le ha ht.1;have hty:t/y≠0:=(div_pos ht0 hy).ne';have hlog:ContinuousAt (fun x:ℝ=>Real.log (x/y)) t := (Real.continuousAt_log hty).comp (f:=fun x:ℝ=>x/y) ((continuousAt_id (x:=t)).div_const y)
 have hnum:ContinuousAt (fun x:ℝ=>1/δ*(1/δ-1-Real.log (x/y)/δ)) t := continuousAt_const.mul (continuousAt_const.sub (hlog.div_const δ))
 have hden:ContinuousAt (fun x:ℝ=>x^2) t:=(continuousAt_id (x:=t)).pow 2
 exact (hnum.div hden (pow_ne_zero 2 ht0.ne')).continuousWithinAt
lemma continuousOn_gR {y δ a b:ℝ} (hy:0<y) (ha:0<a) : ContinuousOn (gR y δ) (Set.Icc a b):=fun t ht=>by
 have ht0:0<t:=lt_of_lt_of_le ha ht.1;have hty:t/y≠0:=(div_pos ht0 hy).ne';have hlog:ContinuousAt (fun x:ℝ=>Real.log (x/y)) t := (Real.continuousAt_log hty).comp (f:=fun x:ℝ=>x/y) ((continuousAt_id (x:=t)).div_const y)
 have hnum:ContinuousAt (fun x:ℝ=>1/δ*(1-Real.log (x/y)/δ)) t := continuousAt_const.mul (continuousAt_const.sub (hlog.div_const δ))
 exact (hnum.div (continuousAt_id (x:=t)) ht0.ne').continuousWithinAt
lemma continuousOn_gR' {y δ a b:ℝ} (hy:0<y) (ha:0<a) : ContinuousOn (gR' y δ) (Set.Icc a b):=fun t ht=>by
 have ht0:0<t:=lt_of_lt_of_le ha ht.1;have hty:t/y≠0:=(div_pos ht0 hy).ne';have hlog:ContinuousAt (fun x:ℝ=>Real.log (x/y)) t := (Real.continuousAt_log hty).comp (f:=fun x:ℝ=>x/y) ((continuousAt_id (x:=t)).div_const y)
 have hnum:ContinuousAt (fun x:ℝ=>1/δ*(-(1/δ)-1+Real.log (x/y)/δ)) t := continuousAt_const.mul (continuousAt_const.add (hlog.div_const δ))
 have hden:ContinuousAt (fun x:ℝ=>x^2) t:=(continuousAt_id (x:=t)).pow 2
 exact (hnum.div hden (pow_ne_zero 2 ht0.ne')).continuousWithinAt
lemma ibp_tent {y δ:ℝ} (hy:0<y) (hδ:0<δ) {F F':ℝ→ℂ} (hderiv:∀ t∈Set.Icc (y*rexp (-δ)) (y*rexp δ),HasDerivAt F (F' t) t) (hF'_cont:ContinuousOn F' (Set.Icc (y*rexp (-δ)) (y*rexp δ))) : -(∫ t in (y*rexp (-δ))..y,F t*(gL' y δ t:ℂ)) - (∫ t in y..(y*rexp δ),F t*(gR' y δ t:ℂ)) = (∫ t in (y*rexp (-δ))..y,F' t*(gL y δ t:ℂ)) + (∫ t in y..(y*rexp δ),F' t*(gR y δ t:ℂ)):=by
 set a:=y*rexp (-δ);set b:=y*rexp δ;have ha0:0<a:=by positivity
 have hay:a≤y:=mul_le_of_le_one_right hy.le (Real.exp_le_one_iff.mpr (by linarith))
 have hyb:y≤b:=le_mul_of_one_le_right hy.le (Real.one_le_exp hδ.le);have hF_cont:ContinuousOn F (Set.Icc a b):=fun t ht =>
  (hderiv t ht).continuousAt.continuousWithinAt
 have hF_contL:ContinuousOn F (Set.Icc a y):=hF_cont.mono (Set.Icc_subset_Icc_right hyb);have hF_contR:ContinuousOn F (Set.Icc y b):=hF_cont.mono (Set.Icc_subset_Icc_left hay);have hF'_contL:ContinuousOn F' (Set.Icc a y):=hF'_cont.mono (Set.Icc_subset_Icc_right hyb);have hF'_contR:ContinuousOn F' (Set.Icc y b):=hF'_cont.mono (Set.Icc_subset_Icc_left hay);have hgL_c:ContinuousOn (fun t:ℝ=>(gL y δ t:ℂ)) (Set.Icc a y) := Complex.continuous_ofReal.comp_continuousOn (continuousOn_gL hy ha0)
 have hgL'_c:ContinuousOn (fun t:ℝ=>(gL' y δ t:ℂ)) (Set.Icc a y) := Complex.continuous_ofReal.comp_continuousOn (continuousOn_gL' hy ha0)
 have hgR_c:ContinuousOn (fun t:ℝ=>(gR y δ t:ℂ)) (Set.Icc y b) := Complex.continuous_ofReal.comp_continuousOn (continuousOn_gR hy hy)
 have hgR'_c:ContinuousOn (fun t:ℝ=>(gR' y δ t:ℂ)) (Set.Icc y b) := Complex.continuous_ofReal.comp_continuousOn (continuousOn_gR' hy hy)
 have iL1:IntervalIntegrable (fun t=>F' t*(gL y δ t:ℂ)) volume a y := (hF'_contL.mul hgL_c).intervalIntegrable_of_Icc hay
 have iL2:IntervalIntegrable (fun t=>F t*(gL' y δ t:ℂ)) volume a y := (hF_contL.mul hgL'_c).intervalIntegrable_of_Icc hay
 have iR1:IntervalIntegrable (fun t=>F' t*(gR y δ t:ℂ)) volume y b := (hF'_contR.mul hgR_c).intervalIntegrable_of_Icc hyb
 have iR2:IntervalIntegrable (fun t=>F t*(gR' y δ t:ℂ)) volume y b := (hF_contR.mul hgR'_c).intervalIntegrable_of_Icc hyb
 have hL:(∫ t in a..y,F' t*(gL y δ t:ℂ))+(∫ t in a..y,F t*(gL' y δ t:ℂ)) = F y*(gL y δ y:ℂ)-F a*(gL y δ a:ℂ):=by
  rw[← intervalIntegral.integral_add iL1 iL2];exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun t=>F t*(gL y δ t:ℂ)) (fun t ht=>by
    rw[Set.uIcc_of_le hay] at ht;exact (hderiv t ⟨ht.1,ht.2.trans hyb⟩).mul ((hasDerivAt_gL hy hδ (lt_of_lt_of_le ha0 ht.1)).ofReal_comp))
   (iL1.add iL2)
 have hR:(∫ t in y..b,F' t*(gR y δ t:ℂ))+(∫ t in y..b,F t*(gR' y δ t:ℂ)) = F b*(gR y δ b:ℂ)-F y*(gR y δ y:ℂ):=by
  rw[← intervalIntegral.integral_add iR1 iR2];exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun t=>F t*(gR y δ t:ℂ)) (fun t ht=>by
    rw[Set.uIcc_of_le hyb] at ht;exact (hderiv t ⟨hay.trans ht.1,ht.2⟩).mul ((hasDerivAt_gR hy hδ (lt_of_lt_of_le hy ht.1)).ofReal_comp))
   (iR1.add iR2)
 rw[gL_left hy hδ,gL_mid hy hδ] at hL;rw[gR_right hy hδ,gR_mid hy hδ] at hR;simp only[Complex.ofReal_zero,mul_zero,sub_zero,zero_sub] at hL hR;linear_combination -(hL+hR)
lemma change_var_tent {y δ:ℝ} (hy:0<y) (hδ:0<δ) {H:ℝ→ℂ} (hH_cont:ContinuousOn H (Set.Icc (y*rexp (-δ)) (y*rexp δ))) : (∫ t in (y*rexp (-δ))..y,H t*(gL y δ t:ℂ)) + (∫ t in y..(y*rexp δ),H t*(gR y δ t:ℂ)) = ∫ v in (-δ)..δ,(((1/δ)*(1-|v|/δ):ℝ):ℂ)*H (y*rexp v):=by
 set a:=y*rexp (-δ);set b:=y*rexp δ;have ha0:0<a:=by positivity
 have hay:a≤y:=mul_le_of_le_one_right hy.le (Real.exp_le_one_iff.mpr (by linarith))
 have hyb:y≤b:=le_mul_of_one_le_right hy.le (Real.one_le_exp hδ.le);have hL:∫ t in a..y,H t*(gL y δ t:ℂ) = ∫ v in (-δ)..0,(((1/δ)*(1-|v|/δ):ℝ):ℂ)*H (y*rexp v):=by
  have hsub:=intervalIntegral.integral_deriv_smul_comp' (a:=-δ) (b:=0) (f:=fun v:ℝ=>y*rexp v) (f':=fun v:ℝ=>y*rexp v) (g:=fun t:ℝ=>H t*(gL y δ t:ℂ)) (fun v _=>(Real.hasDerivAt_exp v).const_mul y) ((continuous_const.mul Real.continuous_exp).continuousOn) (by
    have hcont:ContinuousOn (fun t:ℝ=>H t*(gL y δ t:ℂ)) (Set.Icc a y) := (hH_cont.mono (Set.Icc_subset_Icc_right hyb)).mul (Complex.continuous_ofReal.comp_continuousOn (continuousOn_gL hy ha0))
    refine hcont.mono ?_;rintro _ ⟨v,hv,rfl⟩;rw[Set.uIcc_of_le (by linarith)] at hv
    exact ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hv.1) hy.le, by simpa using mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hv.2) hy.le⟩)
  rw[show y*rexp 0=y by simp] at hsub
  rw[← hsub];refine intervalIntegral.integral_congr fun v hv=>?_
  rw[Set.uIcc_of_le (by linarith)] at hv
  have hg:y*rexp v*gL y δ (y*rexp v)=(1/δ)*(1-|v|/δ):=by
   unfold gL;rw[mul_div_cancel_left₀ _ hy.ne',Real.log_exp,abs_of_nonpos hv.2];have hpos:y*rexp v≠0:=by positivity
   field_simp[hpos,hδ.ne'];ring
  simp only[Function.comp_apply,Complex.real_smul];rw[mul_left_comm,← Complex.ofReal_mul,hg,mul_comm]
 have hR:∫ t in y..b,H t*(gR y δ t:ℂ) = ∫ v in (0:ℝ)..δ,(((1/δ)*(1-|v|/δ):ℝ):ℂ)*H (y*rexp v):=by
  have hsub:=intervalIntegral.integral_deriv_smul_comp' (a:=0) (b:=δ) (f:=fun v:ℝ=>y*rexp v) (f':=fun v:ℝ=>y*rexp v) (g:=fun t:ℝ=>H t*(gR y δ t:ℂ)) (fun v _=>(Real.hasDerivAt_exp v).const_mul y) ((continuous_const.mul Real.continuous_exp).continuousOn) (by
    have hcont:ContinuousOn (fun t:ℝ=>H t*(gR y δ t:ℂ)) (Set.Icc y b) := (hH_cont.mono (Set.Icc_subset_Icc_left hay)).mul (Complex.continuous_ofReal.comp_continuousOn (continuousOn_gR hy hy))
    refine hcont.mono ?_;rintro _ ⟨v,hv,rfl⟩;rw[Set.uIcc_of_le hδ.le] at hv;exact ⟨by simpa using mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hv.1) hy.le, mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hv.2) hy.le⟩)
  rw[show y*rexp 0=y by simp] at hsub
  rw[← hsub];refine intervalIntegral.integral_congr fun v hv=>?_
  rw[Set.uIcc_of_le hδ.le] at hv;have hg:y*rexp v*gR y δ (y*rexp v)=(1/δ)*(1-|v|/δ):=by
   unfold gR;rw[mul_div_cancel_left₀ _ hy.ne',Real.log_exp,abs_of_nonneg hv.1];have hpos:y*rexp v≠0:=by positivity
   field_simp[hpos,hδ.ne']
  simp only[Function.comp_apply,Complex.real_smul];rw[mul_left_comm,← Complex.ofReal_mul,hg,mul_comm]
 have hcont_v:ContinuousOn (fun v:ℝ=>(((1/δ)*(1-|v|/δ):ℝ):ℂ)*H (y*rexp v)) (Set.Icc (-δ) δ):=by
  have hK:Continuous (fun v:ℝ=>(((1/δ)*(1-|v|/δ):ℝ):ℂ)) := Complex.continuous_ofReal.comp (continuous_const.mul (continuous_const.sub (continuous_abs.div_const δ)))
  refine hK.continuousOn.mul (hH_cont.comp (continuous_const.mul Real.continuous_exp).continuousOn ?_);intro v hv;exact ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hv.1) hy.le, mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hv.2) hy.le⟩
 rw[hL,hR,intervalIntegral.integral_add_adjacent_intervals ((hcont_v.mono (Set.Icc_subset_Icc_right hδ.le)).intervalIntegrable_of_Icc (by linarith)) ((hcont_v.mono (Set.Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc hδ.le)]
lemma ibp_max_sub_eq_smoothPhi {y δ:ℝ} (hy:0<y) (hδ:0<δ) {n:ℕ} (hn:1≤n) : -(∫ t in (y*rexp (-δ))..y,max (t-(n:ℝ)) 0*gL' y δ t) - (∫ t in y..(y*rexp δ),max (t-(n:ℝ)) 0*gR' y δ t) = smoothPhi δ (Real.log ((n:ℝ)/y)):=by
 set a:=y*rexp (-δ);set b:=y*rexp δ;set nr:ℝ:=(n:ℝ);have ha0:0<a:=by positivity
 have hn0:0<nr:=by dsimp [nr];exact_mod_cast (by omega:0<n)
 have hay:a≤y:=mul_le_of_le_one_right hy.le (Real.exp_le_one_iff.mpr (by linarith))
 have hyb:y≤b:=le_mul_of_one_le_right hy.le (Real.one_le_exp hδ.le);let K:ℝ→ℝ:=fun v=>(1/δ)*(1-|v|/δ)
 have hcvL:∀ u v:ℝ,a≤u→u≤v→v≤y → ∫ t in u..v,gL y δ t=∫ w in Real.log (u/y)..Real.log (v/y),K w:=by
  intro u v hau huv hvy;have hu0:0<u:=lt_of_lt_of_le ha0 hau;have hv0:0<v:=lt_of_lt_of_le hu0 huv;have hlv:Real.log (v/y)≤0:=Real.log_nonpos (by positivity) ((div_le_one hy).mpr hvy)
  have hluv:Real.log (u/y)≤Real.log (v/y) := Real.log_le_log (by positivity) (div_le_div_of_nonneg_right huv hy.le)
  have hsub:=intervalIntegral.integral_comp_mul_deriv' (a:=Real.log (u/y)) (b:=Real.log (v/y)) (f:=fun w:ℝ=>y*rexp w) (f':=fun w:ℝ=>y*rexp w) (g:=gL y δ) (fun w _=>(Real.hasDerivAt_exp w).const_mul y) ((continuous_const.mul Real.continuous_exp).continuousOn) (by
    refine (continuousOn_gL (b:=v) hy hu0).mono ?_;rintro _ ⟨w,hw,rfl⟩;rw[Set.uIcc_of_le hluv] at hw;exact ⟨by calc u=y*rexp (Real.log (u/y)):=by rw[Real.exp_log (by positivity)];field_simp[hy.ne']
         _≤y*rexp w:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hw.1) hy.le, by calc y*rexp w≤y*rexp (Real.log (v/y)):=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hw.2) hy.le
         _=v:=by rw[Real.exp_log (by positivity)];field_simp[hy.ne']⟩)
  rw[Real.exp_log (by positivity),Real.exp_log (by positivity), mul_div_cancel₀ _ hy.ne',mul_div_cancel₀ _ hy.ne'] at hsub
  rw[← hsub];refine intervalIntegral.integral_congr fun w hw=>?_
  rw[Set.uIcc_of_le hluv] at hw;unfold gL K;simp only[Function.comp_apply];rw[mul_div_cancel_left₀ _ hy.ne',Real.log_exp,abs_of_nonpos (hw.2.trans hlv)];have hpos:y*rexp w≠0:=by positivity
  field_simp[hpos,hδ.ne'];ring
 have hcvR:∀ u v:ℝ,y≤u→u≤v→v≤b → ∫ t in u..v,gR y δ t=∫ w in Real.log (u/y)..Real.log (v/y),K w:=by
  intro u v hyu huv hvb;have hu0:0<u:=lt_of_lt_of_le hy hyu;have hv0:0<v:=lt_of_lt_of_le hu0 huv;have hlu:0≤Real.log (u/y):=Real.log_nonneg ((one_le_div hy).mpr hyu);have hluv:Real.log (u/y)≤Real.log (v/y) := Real.log_le_log (by positivity) (div_le_div_of_nonneg_right huv hy.le)
  have hsub:=intervalIntegral.integral_comp_mul_deriv' (a:=Real.log (u/y)) (b:=Real.log (v/y)) (f:=fun w:ℝ=>y*rexp w) (f':=fun w:ℝ=>y*rexp w) (g:=gR y δ) (fun w _=>(Real.hasDerivAt_exp w).const_mul y) ((continuous_const.mul Real.continuous_exp).continuousOn) (by
    refine (continuousOn_gR (b:=v) hy hu0).mono ?_;rintro _ ⟨w,hw,rfl⟩;rw[Set.uIcc_of_le hluv] at hw;exact ⟨by calc u=y*rexp (Real.log (u/y)):=by rw[Real.exp_log (by positivity)];field_simp[hy.ne']
         _≤y*rexp w:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hw.1) hy.le, by calc y*rexp w≤y*rexp (Real.log (v/y)):=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hw.2) hy.le
         _=v:=by rw[Real.exp_log (by positivity)];field_simp[hy.ne']⟩)
  rw[Real.exp_log (by positivity),Real.exp_log (by positivity), mul_div_cancel₀ _ hy.ne',mul_div_cancel₀ _ hy.ne'] at hsub
  rw[← hsub];refine intervalIntegral.integral_congr fun w hw=>?_
  rw[Set.uIcc_of_le hluv] at hw;unfold gR K;simp only[Function.comp_apply];rw[mul_div_cancel_left₀ _ hy.ne',Real.log_exp,abs_of_nonneg (hlu.trans hw.1)];have hpos:y*rexp w≠0:=by positivity
  field_simp[hpos,hδ.ne']
 have hK_tail:∀ w:ℝ,-δ≤w→w≤δ→∫ v in w..δ,K v=smoothPhi δ w:=by
  intro w hw1 hw2;rw[← tent_integral_eq_smoothPhi hδ (w:=w)];have hi1:=intervalIntegrable_tent_step (a:=(1:ℝ)) hδ hw1 w;have hi2:=intervalIntegrable_tent_step (a:=(1:ℝ)) hδ hw2 w;rw[← intervalIntegral.integral_add_adjacent_intervals hi1 hi2];have h0:∫ v in (-δ)..w,K v*(if w≤v then (1:ℝ) else 0)=0:=by
   have:∫ v in (-δ)..w,K v*(if w≤v then (1:ℝ) else 0)=∫ v in (-δ)..w,(0:ℝ):=by
    refine intervalIntegral.integral_congr_ae ?_;filter_upwards [ae_iff.mpr (by simp:volume {v:ℝ | ¬ v≠w}=0)] with v hne hmem
    rw[Set.uIoc_of_le hw1] at hmem;rw[ite_eq_right (not_le_of_gt (lt_of_le_of_ne hmem.2 hne)),mul_zero]
   rw[this,intervalIntegral.integral_zero]
  have hpos:∫ v in w..δ,K v*(if w≤v then (1:ℝ) else 0)=∫ v in w..δ,K v:=by
   refine intervalIntegral.integral_congr fun v hv=>?_
   rw[Set.uIcc_of_le hw2] at hv;rw[ite_eq_left hv.1,mul_one]
  dsimp [K] at h0 hpos ⊢;rw[h0,zero_add,hpos]
 have hftcL:∀ u v:ℝ,a≤u→u≤v→v≤y → -(∫ t in u..v,(t-nr)*gL' y δ t)=(u-nr)*gL y δ u-(v-nr)*gL y δ v+∫ t in u..v,gL y δ t:=by
  intro u v hau huv _;have hu0:0<u:=lt_of_lt_of_le ha0 hau;have i1:IntervalIntegrable (fun t=>gL y δ t) volume u v := (continuousOn_gL hy hu0).intervalIntegrable_of_Icc huv
  have i2:IntervalIntegrable (fun t=>(t-nr)*gL' y δ t) volume u v := ((continuousOn_id.sub continuousOn_const).mul (continuousOn_gL' hy hu0)).intervalIntegrable_of_Icc huv
  have h1:=intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun t=>(t-nr)*gL y δ t) (f':=fun t=>gL y δ t+(t-nr)*gL' y δ t) (a:=u) (b:=v) (fun t ht=>by
    rw[Set.uIcc_of_le huv] at ht;have h:=((hasDerivAt_id' t).sub_const nr).mul (hasDerivAt_gL hy hδ (lt_of_lt_of_le hu0 ht.1));exact h.congr_deriv (by ring))
   (i1.add i2)
  rw[intervalIntegral.integral_add i1 i2] at h1;linarith
 have hftcR:∀ u v:ℝ,y≤u→u≤v→v≤b → -(∫ t in u..v,(t-nr)*gR' y δ t)=(u-nr)*gR y δ u-(v-nr)*gR y δ v+∫ t in u..v,gR y δ t:=by
  intro u v hyu huv _;have hu0:0<u:=lt_of_lt_of_le hy hyu;have i1:IntervalIntegrable (fun t=>gR y δ t) volume u v := (continuousOn_gR hy hu0).intervalIntegrable_of_Icc huv
  have i2:IntervalIntegrable (fun t=>(t-nr)*gR' y δ t) volume u v := ((continuousOn_id.sub continuousOn_const).mul (continuousOn_gR' hy hu0)).intervalIntegrable_of_Icc huv
  have h1:=intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun t=>(t-nr)*gR y δ t) (f':=fun t=>gR y δ t+(t-nr)*gR' y δ t) (a:=u) (b:=v) (fun t ht=>by
    rw[Set.uIcc_of_le huv] at ht;have h:=((hasDerivAt_id' t).sub_const nr).mul (hasDerivAt_gR hy hδ (lt_of_lt_of_le hu0 ht.1));exact h.congr_deriv (by ring))
   (i1.add i2)
  rw[intervalIntegral.integral_add i1 i2] at h1;linarith
 have hmax_cont:Continuous (fun t:ℝ=>max (t-nr) 0) := (continuous_id.sub continuous_const).max continuous_const
 by_cases hna:nr≤a
 ·have hL:∫ t in a..y,max (t-nr) 0*gL' y δ t=∫ t in a..y,(t-nr)*gL' y δ t := intervalIntegral.integral_congr fun t ht=>by
    rw[Set.uIcc_of_le hay] at ht;rw[max_eq_left (by linarith[ht.1])]
  have hR:∫ t in y..b,max (t-nr) 0*gR' y δ t=∫ t in y..b,(t-nr)*gR' y δ t := intervalIntegral.integral_congr fun t ht=>by
    rw[Set.uIcc_of_le hyb] at ht;rw[max_eq_left (by linarith[ht.1])]
  rw[hL,hR];have e1:=hftcL a y le_rfl hay le_rfl;have e2:=hftcR y b le_rfl hyb le_rfl;rw[gL_left hy hδ,gL_mid hy hδ] at e1;rw[gR_right hy hδ,gR_mid hy hδ] at e2;have hI1:=hcvL a y le_rfl hay le_rfl;have hI2:=hcvR y b le_rfl hyb le_rfl;rw[show Real.log (a/y)=-δ by dsimp [a];rw[mul_div_cancel_left₀ _ hy.ne',Real.log_exp], show Real.log (y/y)=0 by rw[div_self hy.ne',Real.log_one]] at hI1
  rw[show Real.log (y/y)=0 by rw[div_self hy.ne',Real.log_one], show Real.log (b/y)=δ by dsimp [b];rw[mul_div_cancel_left₀ _ hy.ne',Real.log_exp]] at hI2
  have hKc:Continuous K:=continuous_const.mul (continuous_const.sub (continuous_abs.div_const δ));have hsumK:(∫ w in (-δ)..0,K w)+(∫ w in (0:ℝ)..δ,K w)=1:=by
   rw[intervalIntegral.integral_add_adjacent_intervals (hKc.intervalIntegrable _ _) (hKc.intervalIntegrable _ _)];exact Conjectures.Goldbach.GmSmoothingKernelMellin_aux.integral_ker δ hδ
  have hlog_le:Real.log (nr/y)≤-δ:=by
   calc Real.log (nr/y)≤Real.log (a/y):=Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hna hy.le)
    _=-δ:=by dsimp [a];rw[mul_div_cancel_left₀ _ hy.ne',Real.log_exp]
  rw[smoothPhi_eq_one_of_le hlog_le];linarith
 ·push Not at hna
  by_cases hny:nr≤y
  ·have hcontL:ContinuousOn (fun t=>max (t-nr) 0*gL' y δ t) (Set.Icc a y) := hmax_cont.continuousOn.mul (continuousOn_gL' hy ha0)
   have hsplitL:∫ t in a..y,max (t-nr) 0*gL' y δ t = (∫ t in a..nr,max (t-nr) 0*gL' y δ t)+∫ t in nr..y,max (t-nr) 0*gL' y δ t := (intervalIntegral.integral_add_adjacent_intervals ((hcontL.mono (Set.Icc_subset_Icc_right hny)).intervalIntegrable_of_Icc hna.le) ((hcontL.mono (Set.Icc_subset_Icc_left hna.le)).intervalIntegrable_of_Icc hny)).symm;have hL0:∫ t in a..nr,max (t-nr) 0*gL' y δ t=0:=by
    have:∫ t in a..nr,max (t-nr) 0*gL' y δ t=∫ t in a..nr,(0:ℝ) := intervalIntegral.integral_congr fun t ht=>by
      rw[Set.uIcc_of_le hna.le] at ht;rw[max_eq_right (by linarith[ht.2]),zero_mul]
    rw[this,intervalIntegral.integral_zero]
   have hL1:∫ t in nr..y,max (t-nr) 0*gL' y δ t=∫ t in nr..y,(t-nr)*gL' y δ t := intervalIntegral.integral_congr fun t ht=>by
     rw[Set.uIcc_of_le hny] at ht;rw[max_eq_left (by linarith[ht.1])]
   have hR:∫ t in y..b,max (t-nr) 0*gR' y δ t=∫ t in y..b,(t-nr)*gR' y δ t := intervalIntegral.integral_congr fun t ht=>by
     rw[Set.uIcc_of_le hyb] at ht;rw[max_eq_left (by linarith[ht.1])]
   rw[hsplitL,hL0,zero_add,hL1,hR];have e1:=hftcL nr y hna.le hny le_rfl;have e2:=hftcR y b le_rfl hyb le_rfl;rw[sub_self,zero_mul,zero_sub,gL_mid hy hδ] at e1;rw[gR_right hy hδ,gR_mid hy hδ] at e2;have hI1:=hcvL nr y hna.le hny le_rfl;have hI2:=hcvR y b le_rfl hyb le_rfl;rw[show Real.log (y/y)=0 by rw[div_self hy.ne',Real.log_one]] at hI1 hI2
   rw[show Real.log (b/y)=δ by dsimp [b];rw[mul_div_cancel_left₀ _ hy.ne',Real.log_exp]] at hI2
   have hKc:Continuous K:=continuous_const.mul (continuous_const.sub (continuous_abs.div_const δ));have hlog1:-δ≤Real.log (nr/y):=by
    calc -δ=Real.log (a/y):=by dsimp [a];rw[mul_div_cancel_left₀ _ hy.ne',Real.log_exp]
     _≤Real.log (nr/y):=Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hna.le hy.le)
   have hlog2:Real.log (nr/y)≤δ:=by
    have:Real.log (nr/y)≤0:=Real.log_nonpos (by positivity) ((div_le_one hy).mpr hny)
    linarith
   have hsumK:(∫ w in Real.log (nr/y)..0,K w)+(∫ w in (0:ℝ)..δ,K w)=smoothPhi δ (Real.log (nr/y)):=by
    rw[intervalIntegral.integral_add_adjacent_intervals (hKc.intervalIntegrable _ _) (hKc.intervalIntegrable _ _)];exact hK_tail _ hlog1 hlog2
   linarith
  ·push Not at hny
   have hL0:∫ t in a..y,max (t-nr) 0*gL' y δ t=0:=by
    have:∫ t in a..y,max (t-nr) 0*gL' y δ t=∫ t in a..y,(0:ℝ) := intervalIntegral.integral_congr fun t ht=>by
      rw[Set.uIcc_of_le hay] at ht;rw[max_eq_right (by linarith[ht.2]),zero_mul]
    rw[this,intervalIntegral.integral_zero]
   by_cases hnb:nr≤b
   ·have hcontR:ContinuousOn (fun t=>max (t-nr) 0*gR' y δ t) (Set.Icc y b) := hmax_cont.continuousOn.mul (continuousOn_gR' hy hy)
    have hsplitR:∫ t in y..b,max (t-nr) 0*gR' y δ t = (∫ t in y..nr,max (t-nr) 0*gR' y δ t)+∫ t in nr..b,max (t-nr) 0*gR' y δ t := (intervalIntegral.integral_add_adjacent_intervals ((hcontR.mono (Set.Icc_subset_Icc_right hnb)).intervalIntegrable_of_Icc hny.le) ((hcontR.mono (Set.Icc_subset_Icc_left hny.le)).intervalIntegrable_of_Icc hnb)).symm;have hR0:∫ t in y..nr,max (t-nr) 0*gR' y δ t=0:=by
     have:∫ t in y..nr,max (t-nr) 0*gR' y δ t=∫ t in y..nr,(0:ℝ) := intervalIntegral.integral_congr fun t ht=>by
       rw[Set.uIcc_of_le hny.le] at ht;rw[max_eq_right (by linarith[ht.2]),zero_mul]
     rw[this,intervalIntegral.integral_zero]
    have hR1:∫ t in nr..b,max (t-nr) 0*gR' y δ t=∫ t in nr..b,(t-nr)*gR' y δ t := intervalIntegral.integral_congr fun t ht=>by
      rw[Set.uIcc_of_le hnb] at ht;rw[max_eq_left (by linarith[ht.1])]
    rw[hL0,hsplitR,hR0,zero_add,hR1];have e2:=hftcR nr b hny.le hnb le_rfl;rw[sub_self,zero_mul,gR_right hy hδ] at e2;have hI2:=hcvR nr b hny.le hnb le_rfl;rw[show Real.log (b/y)=δ by dsimp [b];rw[mul_div_cancel_left₀ _ hy.ne',Real.log_exp]] at hI2
    have hlog1:-δ≤Real.log (nr/y):=by
     have:0≤Real.log (nr/y):=Real.log_nonneg ((one_le_div hy).mpr hny.le);linarith
    have hlog2:Real.log (nr/y)≤δ:=by
     calc Real.log (nr/y)≤Real.log (b/y):=Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hnb hy.le)
      _=δ:=by dsimp [b];rw[mul_div_cancel_left₀ _ hy.ne',Real.log_exp]
    rw[hK_tail _ hlog1 hlog2] at hI2;linarith
   ·push Not at hnb
    have hR0:∫ t in y..b,max (t-nr) 0*gR' y δ t=0:=by
     have:∫ t in y..b,max (t-nr) 0*gR' y δ t=∫ t in y..b,(0:ℝ) := intervalIntegral.integral_congr fun t ht=>by
       rw[Set.uIcc_of_le hyb] at ht;rw[max_eq_right (by linarith[ht.2]),zero_mul]
     rw[this,intervalIntegral.integral_zero]
    have hlog_ge:δ≤Real.log (nr/y):=by
     calc δ=Real.log (b/y):=by dsimp [b];rw[mul_div_cancel_left₀ _ hy.ne',Real.log_exp]
      _≤Real.log (nr/y):=Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hnb.le hy.le)
    rw[hL0,hR0,smoothPhi_eq_zero_of_ge hδ hlog_ge];ring
lemma smoothPsi_eq_ibp_psi1 {y δ:ℝ} (hy:0<y) (hδ:0<δ) : (∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y))) = -(∫ t in (y*rexp (-δ))..y,psi1 t*gL' y δ t) - (∫ t in y..(y*rexp δ),psi1 t*gR' y δ t):=by
 set a:=y*rexp (-δ);set b:=y*rexp δ;set N:=⌊rexp δ*y⌋₊;have ha0:0<a:=by positivity
 have hay:a≤y:=mul_le_of_le_one_right hy.le (Real.exp_le_one_iff.mpr (by linarith))
 have hyb:y≤b:=le_mul_of_one_le_right hy.le (Real.one_le_exp hδ.le);have hpsi1_eq:∀ t∈Set.Icc a b, psi1 t=∑ n∈Finset.Icc 1 N,max (t-(n:ℝ)) 0*ArithmeticFunction.vonMangoldt n:=by
  intro t ht;have ht0:0≤t:=le_trans ha0.le ht.1;have hfl_le:⌊t⌋₊≤N:=Nat.floor_mono (by linarith[ht.2,show rexp δ*y=b by dsimp [b];ring])
  unfold psi1;symm;rw[← Finset.sum_subset (Finset.Icc_subset_Icc_right hfl_le)]
  ·refine Finset.sum_congr rfl fun n hn=>by
    rw[max_eq_left (by linarith[(Nat.le_floor_iff ht0).mp (Finset.mem_Icc.mp hn).2])]
  ·intro n hn hnot
   have hgt:⌊t⌋₊<n:=by simp only[Finset.mem_Icc] at hn hnot;omega
   rw[max_eq_right (by linarith[(Nat.floor_lt ht0).mp hgt]),zero_mul]
 have hL:∫ t in a..y,psi1 t*gL' y δ t = ∑ n∈Finset.Icc 1 N,ArithmeticFunction.vonMangoldt n * ∫ t in a..y,max (t-(n:ℝ)) 0*gL' y δ t:=by
  have heq:∫ t in a..y,psi1 t*gL' y δ t = ∫ t in a..y,∑ n∈Finset.Icc 1 N,ArithmeticFunction.vonMangoldt n*(max (t-(n:ℝ)) 0*gL' y δ t):=by
   refine intervalIntegral.integral_congr fun t ht=>?_
   rw[Set.uIcc_of_le hay] at ht;rw[hpsi1_eq t ⟨ht.1,ht.2.trans hyb⟩,Finset.sum_mul];refine Finset.sum_congr rfl fun n _=>by ring
  rw[heq,integral_finset_sum_gen]
  ·refine Finset.sum_congr rfl fun n _=>intervalIntegral.integral_const_mul _ _
  ·intro n _
   have hm:Continuous (fun t:ℝ=>max (t-(n:ℝ)) 0) := (continuous_id.sub continuous_const).max continuous_const
   exact (continuousOn_const.mul (hm.continuousOn.mul (continuousOn_gL' hy ha0))).intervalIntegrable_of_Icc hay
 have hR:∫ t in y..b,psi1 t*gR' y δ t = ∑ n∈Finset.Icc 1 N,ArithmeticFunction.vonMangoldt n * ∫ t in y..b,max (t-(n:ℝ)) 0*gR' y δ t:=by
  have heq:∫ t in y..b,psi1 t*gR' y δ t = ∫ t in y..b,∑ n∈Finset.Icc 1 N,ArithmeticFunction.vonMangoldt n*(max (t-(n:ℝ)) 0*gR' y δ t):=by
   refine intervalIntegral.integral_congr fun t ht=>?_
   rw[Set.uIcc_of_le hyb] at ht;rw[hpsi1_eq t ⟨hay.trans ht.1,ht.2⟩,Finset.sum_mul];refine Finset.sum_congr rfl fun n _=>by ring
  rw[heq,integral_finset_sum_gen]
  ·refine Finset.sum_congr rfl fun n _=>intervalIntegral.integral_const_mul _ _
  ·intro n _
   have hm:Continuous (fun t:ℝ=>max (t-(n:ℝ)) 0) := (continuous_id.sub continuous_const).max continuous_const
   exact (continuousOn_const.mul (hm.continuousOn.mul (continuousOn_gR' hy hy))).intervalIntegrable_of_Icc hyb
 rw[hL,hR,← Finset.sum_neg_distrib,← Finset.sum_sub_distrib];refine Finset.sum_congr rfl fun n hn=>?_
 rw[← ibp_max_sub_eq_smoothPhi hy hδ (Finset.mem_Icc.mp hn).1];ring
lemma ibp_tail_le_one {x y δ:ℝ} (hx:10000000000≤x) (hδ_lo:2/√x≤δ) (hδ_hi:δ≤32/√x) (hy_lo:x*rexp (-δ)≤y) (hy_hi:y≤x*rexp δ) : 4*rexp (2*δ)*(2*Real.log y+5)/(δ*y)≤1:=by
 have hx0:0<x:=by linarith only[hx]
 have hsx_ge:(100000:ℝ)≤√x:=Real.le_sqrt_of_sq_le (by linarith only[hx])
 have hsx_pos:0<√x:=by linarith only[hsx_ge]
 have hδ0:0<δ:=lt_of_lt_of_le (by positivity) hδ_lo
 have hδ_small:δ≤1/1000:=by
  have:32/√x≤32/100000:=div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsx_ge
  linarith only[hδ_hi,this]
 have hexp_neg:0.99≤rexp (-δ):=by linarith only[Real.add_one_le_exp (-δ),hδ_small]
 have hexp_pos:rexp δ≤1.01:=by
  have h1:=Real.add_one_le_exp (-δ);have h2:rexp δ*rexp (-δ)=1:=by rw[← Real.exp_add,add_neg_cancel,Real.exp_zero]
  nlinarith only[h1,h2,hδ_small,Real.exp_pos δ]
 have hy_ge:9000000000≤y:=by nlinarith only[hx,hy_lo,hexp_neg]
 have hy_pos:0<y:=by linarith only[hy_ge]
 have hlog_ub:Real.log y≤4*y^(1/4:ℝ):=by
  have h1:(1/4:ℝ)*Real.log y≤rexp ((1/4:ℝ)*Real.log y) := (Real.add_one_le_exp _).trans' (by linarith)
  rw[mul_comm,← Real.rpow_def_of_pos hy_pos] at h1;linarith only[h1]
 have hy4_le:y^(1/4:ℝ)≤(√x)^(1/2:ℝ)*1.1:=by
  have hy_le:y≤1.01*x:=by nlinarith only[hy_hi,hexp_pos,hx0]
  have h1:y^(1/4:ℝ)≤(1.01*x)^(1/4:ℝ) := Real.rpow_le_rpow hy_pos.le hy_le (by norm_num)
  have h2:(1.01*x)^(1/4:ℝ)=(1.01:ℝ)^(1/4:ℝ)*(√x)^(1/2:ℝ):=by
   rw[Real.mul_rpow (by norm_num) hx0.le,Real.sqrt_eq_rpow,← Real.rpow_mul hx0.le];norm_num
  have h3:(1.01:ℝ)^(1/4:ℝ)≤1.1:=by
   have hpow:((1.01:ℝ)^(1/4:ℝ))^4≤(1.1:ℝ)^4:=by
    rw[← Real.rpow_natCast,← Real.rpow_mul (by norm_num)];norm_num
   have hnn:0≤(1.01:ℝ)^(1/4:ℝ):=Real.rpow_nonneg (by norm_num) _
   by_contra hgt;push Not at hgt;have:(1.1:ℝ)^4<((1.01:ℝ)^(1/4:ℝ))^4:=pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
   linarith only[hpow,this]
  have hnn:=Real.rpow_nonneg hsx_pos.le (1/2:ℝ);nlinarith only[h1,h2,h3,hnn]
 have hδy_ge:1.98*√x≤δ*y:=by
  have h1:2/√x*(0.99*x)≤δ*y := mul_le_mul hδ_lo (by nlinarith only[hy_lo,hexp_neg,hx0]) (by positivity) hδ0.le
  have h2:2/√x*(0.99*x)=1.98*√x:=by
   have hsq:√x*√x=x:=Real.mul_self_sqrt hx0.le;field_simp[hsx_pos.ne'];nlinarith only[hsq]
  linarith only[h1,h2]
 have hexp2:rexp (2*δ)≤1.05:=by
  rw[show 2*δ=δ+δ by ring,Real.exp_add];nlinarith only[hexp_pos,Real.exp_pos δ]
 have hsq_sx:(316:ℝ)≤(√x)^(1/2:ℝ):=by
  rw[← Real.sqrt_eq_rpow];exact Real.le_sqrt_of_sq_le (by linarith only[hsx_ge])
 have hsq_eq:(√x)^(1/2:ℝ)*(√x)^(1/2:ℝ)=√x:=by
  rw[← Real.rpow_add hsx_pos];norm_num
 have hlog_nn:0≤2*Real.log y+5:=by linarith only[Real.log_nonneg (by linarith only[hy_ge]:1≤y)]
 have hlog_y:2*Real.log y+5≤8.8*(√x)^(1/2:ℝ)+5:=by linarith only[hlog_ub,hy4_le]
 have hprod:4*rexp (2*δ)*(2*Real.log y+5)≤4.2*(8.8*(√x)^(1/2:ℝ)+5):=by
  nlinarith only[hexp2,hlog_y,hlog_nn,Real.exp_pos (2*δ)]
 have hnum_le:4*rexp (2*δ)*(2*Real.log y+5)≤δ*y:=by
  nlinarith only[hprod,hδy_ge,hsq_sx,hsq_eq]
 exact (div_le_one (by positivity)).mpr hnum_le
set_option maxHeartbeats 600000 in
theorem smooth_principal_sharp_bounds (hGRH:GRHHyp) {d:ℕ} [NeZero d] (hd:3≤d) {x y δ:ℝ} (hx:10000000000≤x) (hδ_lo:2/√x≤δ) (hδ_hi:δ≤32/√x) (hy_lo:x*rexp (-δ)≤y) (hy_hi:y≤x*rexp δ) : let S_princ:=(∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ) * (1:DirichletCharacter ℂ d) (n:ZMod d)).re
  let U:=2/δ;let E_zeta:=√y * ((1+δ^2/32)*zetaTailPart2 14 U + (1+δ^2/8)*(zetaSumPart3 U+0.002)) + 8*rexp δ/δ+1;let L_euler:=(d.primeFactors.card:ℝ)*Real.log (rexp δ*y);y*((rexp (δ/2)-rexp (-(δ/2)))/δ)^2-E_zeta-L_euler≤S_princ ∧ S_princ≤y*((rexp (δ/2)-rexp (-(δ/2)))/δ)^2+E_zeta:=by
 classical
 intro S_princ U E_zeta L_euler;have hRH:=grh_implies_rh hGRH;have hx0:0<x:=by linarith only[hx]
 have hsx_ge:(100000:ℝ)≤√x:=Real.le_sqrt_of_sq_le (by linarith only[hx])
 have hsx_pos:0<√x:=by linarith only[hsx_ge]
 have hδ0:0<δ:=lt_of_lt_of_le (by positivity) hδ_lo
 have hδ_small:δ≤1/1000:=by
  have:32/√x≤32/100000:=div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsx_ge
  linarith only[hδ_hi,this]
 have hδ12:δ≤1/2:=by linarith only[hδ_small]
 have hU20:20≤U:=by dsimp [U];rw[le_div_iff₀ hδ0];linarith only[hδ_small]
 have hU_le_sx:U≤√x:=by
  dsimp [U];rw[div_le_iff₀ hδ0];have:=(div_le_iff₀ hsx_pos).mp hδ_lo;linarith only[this]
 set a:=y*rexp (-δ);set b:=y*rexp δ;have hexp_neg:0.99≤rexp (-δ):=by linarith only[Real.add_one_le_exp (-δ),hδ_small]
 have hy_ge:9000000000≤y:=by nlinarith only[hx,hy_lo,hexp_neg]
 have hy_pos:0<y:=by linarith only[hy_ge]
 have ha_ge2:2≤a:=by dsimp [a];nlinarith only[hy_ge,hexp_neg]
 have ha0:0<a:=by linarith only[ha_ge2]
 have hay:a≤y:=mul_le_of_le_one_right hy_pos.le (Real.exp_le_one_iff.mpr (by linarith only[hδ0]))
 have hyb:y≤b:=le_mul_of_one_le_right hy_pos.le (Real.one_le_exp hδ0.le);let N:=⌊rexp δ*y⌋₊;let S_zeta:=∑ n∈Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y));have hN1:1≤N:=Nat.le_floor (by push_cast;nlinarith only[hy_ge,Real.one_le_exp hδ0.le])
 have hS_princ_eq:S_princ=∑ n∈Finset.Icc 1 N, (if Nat.Coprime n d then ArithmeticFunction.vonMangoldt n else (0:ℝ)) * smoothPhi δ (Real.log ((n:ℝ)/y)):=by
  dsimp [S_princ,N];rw[Complex.re_sum];refine Finset.sum_congr rfl fun n _=>?_
  by_cases hc:Nat.Coprime n d
  ·rw[ite_eq_left hc,MulChar.one_apply ((ZMod.isUnit_iff_coprime n d).mpr hc),mul_one,Complex.ofReal_re]
  ·have hz:(1:DirichletCharacter ℂ d) (n:ZMod d)=0:=by
    simpa using ((1:DirichletCharacter ℂ d).apply_eq_zero_iff (n:ℤ)).2 (fun h=>hc (Nat.isCoprime_iff_coprime.mp h))
   rw[ite_eq_right hc,hz,mul_zero,Complex.zero_re,zero_mul]
 have hS_le:S_princ≤S_zeta:=by
  rw[hS_princ_eq];refine Finset.sum_le_sum fun n _=>?_
  have hphi_nn:0 ≤ smoothPhi δ (Real.log ((n:ℝ)/y)):=by
   rw[← tent_integral_eq_smoothPhi hδ0];refine intervalIntegral.integral_nonneg (by linarith only[hδ0]) fun v hv=>?_
   have hK_nn:0≤(1/δ)*(1-|v|/δ):=by
    have:|v|/δ≤1:=(div_le_one hδ0).mpr (abs_le.mpr hv);exact mul_nonneg (by positivity) (by linarith only[this])
   split_ifs<;>positivity
  split_ifs
  ·exact le_rfl
  ·rw[zero_mul];exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg hphi_nn
 have hS_diff:S_zeta-S_princ≤L_euler:=by
  rw[hS_princ_eq];have hsub_eq:S_zeta-∑ n∈Finset.Icc 1 N, (if Nat.Coprime n d then ArithmeticFunction.vonMangoldt n else (0:ℝ)) * smoothPhi δ (Real.log ((n:ℝ)/y)) = ∑ n∈(Finset.Icc 1 N).filter (fun n=>¬ Nat.Coprime n d), ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):=by
   dsimp [S_zeta];rw[← Finset.sum_sub_distrib,Finset.sum_filter];refine Finset.sum_congr rfl fun n _=>by split_ifs<;>ring
  rw[hsub_eq];have hphi_le1:∀ n:ℕ,smoothPhi δ (Real.log ((n:ℝ)/y))≤1:=fun n=>by
   calc smoothPhi δ (Real.log ((n:ℝ)/y)) = ∫ v in (-δ)..δ,((1/δ)*(1-|v|/δ))*(if Real.log ((n:ℝ)/y)≤v then (1:ℝ) else 0) := (tent_integral_eq_smoothPhi hδ0).symm
    _≤∫ v in (-δ)..δ,(1/δ)*(1-|v|/δ):=by
      refine intervalIntegral.integral_mono_on (by linarith only[hδ0]) (intervalIntegrable_tent_step (a:=(1:ℝ)) hδ0 (by linarith only[hδ0]) _) ((continuous_const.mul (continuous_const.sub (continuous_abs.div_const δ))).intervalIntegrable _ _) fun v hv=>?_
      have hK_nn:0≤(1/δ)*(1-|v|/δ):=by
       have:|v|/δ≤1:=(div_le_one hδ0).mpr (abs_le.mpr hv);exact mul_nonneg (by positivity) (by linarith only[this])
      split_ifs<;>linarith only[hK_nn]
    _=1:=Conjectures.Goldbach.GmSmoothingKernelMellin_aux.integral_ker δ hδ0
  have hle1:∑ n∈(Finset.Icc 1 N).filter (fun n=>¬ Nat.Coprime n d), ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)) ≤ ∑ n∈(Finset.range (N+1)).filter (fun n=>¬ Nat.Coprime n d), ArithmeticFunction.vonMangoldt n:=by
   calc _≤∑ n∈(Finset.Icc 1 N).filter (fun n=>¬ Nat.Coprime n d),ArithmeticFunction.vonMangoldt n := Finset.sum_le_sum fun n _=>mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (hphi_le1 n)
    _≤_:=Finset.sum_le_sum_of_subset_of_nonneg (fun n hn=>by
      simp only[Finset.mem_filter,Finset.mem_Icc,Finset.mem_range] at hn ⊢;exact ⟨by omega,hn.2⟩)
      (fun _ _ _=>ArithmeticFunction.vonMangoldt_nonneg)
  refine hle1.trans ((Conjectures.Goldbach.FiniteFixedNonunitMangoldt d N (by omega) hN1).trans ?_)
  have hNpos:(0:ℝ)<(N:ℝ):=by exact_mod_cast hN1
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hNpos (Nat.floor_le (by positivity))) (Nat.cast_nonneg _)
 let T:ℝ:=y^2;have hT3:3≤T:=by dsimp [T];nlinarith only[hy_ge]
 have hUT:U≤T:=by
  have hsq:√x*√x=x:=Real.mul_self_sqrt hx0.le;have hsx_le_y:√x≤y:=by nlinarith only[hsq,hsx_ge,hy_lo,hexp_neg]
  have hy_le_T:y≤T:=by dsimp [T];nlinarith only[hy_ge]
  exact hU_le_sx.trans (hsx_le_y.trans hy_le_T)
 obtain ⟨Z,hZ_mem,_⟩:=Conjectures.Goldbach.ZetaTruncatedExplicitPsi 2 T le_rfl hT3;let M_term:ℝ→ℂ:=fun t=>((t^2/2:ℝ):ℂ)
 let Z_term:ℝ→ℂ:=fun t =>
  ∑ ρ∈Z,((analyticOrderNatAt riemannZeta ρ:ℕ):ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1))
 let E1:ℝ→ℂ:=fun t=>(psi1 t:ℂ)-(M_term t-Z_term t)
 have hE1_bnd:∀ t∈Set.Icc a b,‖E1 t‖≤2*b^2*(Real.log T+5)/T+4*b:=by
  intro t ht;obtain ⟨Zt,hZt_mem,hZt_bnd⟩:=Conjectures.Goldbach.ZetaTruncatedExplicitPsi t T (ha_ge2.trans ht.1) hT3;have hZ_eq:Zt=Z:=by ext s;rw[hZt_mem,hZ_mem]
  rw[hZ_eq] at hZt_bnd;have ht0:0≤t:=ha0.le.trans ht.1;have hlog_nn:0≤Real.log T+5:=by linarith only[Real.log_nonneg (by linarith only[hT3]:1≤T)]
  have hsq:t^2≤b^2:=pow_le_pow_left₀ ht0 ht.2 2;refine hZt_bnd.trans ?_;gcongr;exact ht.2
 have hpsi1_cont:ContinuousOn (fun t:ℝ=>(psi1 t:ℂ)) (Set.Icc a b):=by
  refine Complex.continuous_ofReal.comp_continuousOn ?_;have heq:Set.EqOn psi1 (fun t=>∑ n∈Finset.Icc 1 N,max (t-(n:ℝ)) 0*ArithmeticFunction.vonMangoldt n) (Set.Icc a b):=fun t ht=>by
   have ht0:0≤t:=ha0.le.trans ht.1;have hfl_le:⌊t⌋₊≤N:=Nat.floor_mono (by linarith only[ht.2,show rexp δ*y=b by dsimp [b];ring])
   unfold psi1;dsimp only;symm;rw[← Finset.sum_subset (Finset.Icc_subset_Icc_right hfl_le)]
   ·refine Finset.sum_congr rfl fun n hn=>by
     rw[max_eq_left (by linarith[(Nat.le_floor_iff ht0).mp (Finset.mem_Icc.mp hn).2])]
   ·intro n hn hnot
    have hgt:⌊t⌋₊<n:=by simp only[Finset.mem_Icc] at hn hnot;omega
    rw[max_eq_right (by linarith[(Nat.floor_lt ht0).mp hgt]),zero_mul]
  exact (continuousOn_sum_gen _ _ _ fun n _ =>
   (((continuous_id.sub continuous_const).max continuous_const).continuousOn).mul continuousOn_const).congr heq
 have hM_cont:ContinuousOn M_term (Set.Icc a b) := Complex.continuous_ofReal.comp_continuousOn ((continuousOn_id.pow 2).div_const 2);have hZ_cont:ContinuousOn Z_term (Set.Icc a b) := continuousOn_sum_gen _ _ _ fun ρ _=>fun t ht =>
   ((continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const t (ρ+1) (Or.inr (lt_of_lt_of_le ha0 ht.1).ne'))).div_const _).continuousWithinAt
 have hE1_cont:ContinuousOn E1 (Set.Icc a b):=hpsi1_cont.sub (hM_cont.sub hZ_cont);have hM_ibp:-(∫ t in a..y,M_term t*(gL' y δ t:ℂ))-(∫ t in y..b,M_term t*(gR' y δ t:ℂ)) = ((y*((rexp (δ/2)-rexp (-(δ/2)))/δ)^2:ℝ):ℂ):=by
  have h1:=ibp_tent hy_pos hδ0 (F:=M_term) (F':=fun t:ℝ=>(t:ℂ)) (fun t _=>by
    have hd:HasDerivAt (fun u:ℝ=>u^2/2) t t:=by
     simpa using ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
    exact hd.ofReal_comp)
   (Complex.continuous_ofReal.continuousOn)
  rw[h1,change_var_tent hy_pos hδ0 Complex.continuous_ofReal.continuousOn];have hm1:=(Conjectures.Goldbach.GmSmoothingKernelMellin δ (1:ℂ) hδ0 one_ne_zero).1;have hfun:(fun v:ℝ=>(((1/δ)*(1-|v|/δ):ℝ):ℂ)*((y*rexp v:ℝ):ℂ)) = fun v:ℝ=>(y:ℂ)*((((1/δ)*(1-|v|/δ):ℝ):ℂ)*Complex.exp ((1:ℂ)*(v:ℂ))):=by
   ext v;simp only[one_mul,Complex.ofReal_mul,Complex.ofReal_exp];ring
  rw[hfun,intervalIntegral.integral_const_mul,hm1];have hexp1:Complex.exp (((δ/2:ℝ):ℂ)*1)=(rexp (δ/2):ℂ):=by
   rw[mul_one,Complex.ofReal_exp]
  have hexp2:Complex.exp (((-(δ/2):ℝ):ℂ)*1)=(rexp (-(δ/2)):ℂ):=by
   rw[mul_one,Complex.ofReal_exp]
  rw[hexp1,hexp2];push_cast;ring
 have hZ_ibp:-(∫ t in a..y,Z_term t*(gL' y δ t:ℂ))-(∫ t in y..b,Z_term t*(gR' y δ t:ℂ)) = ∑ ρ∈Z,((analyticOrderNatAt riemannZeta ρ:ℕ):ℂ) * (y:ℂ)^ρ*mellinKernel δ ρ/ρ:=by
  have hL_sum:∫ t in a..y,Z_term t*(gL' y δ t:ℂ) = ∑ ρ∈Z,∫ t in a..y,(((analyticOrderNatAt riemannZeta ρ:ℕ):ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1))) * (gL' y δ t:ℂ):=by
   have:∫ t in a..y,Z_term t*(gL' y δ t:ℂ) = ∫ t in a..y,∑ ρ∈Z,(((analyticOrderNatAt riemannZeta ρ:ℕ):ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1))) * (gL' y δ t:ℂ):=intervalIntegral.integral_congr fun t _=>by dsimp [Z_term];rw[Finset.sum_mul]
   rw[this,integral_finset_sum_gen];intro ρ _;have hc:ContinuousOn (fun t:ℝ =>
     ((analyticOrderNatAt riemannZeta ρ:ℕ):ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1))) (Set.Icc a y) := fun t ht=>((continuousAt_const.mul
     (Complex.continuousAt_ofReal_cpow_const t (ρ+1) (Or.inr (lt_of_lt_of_le ha0 ht.1).ne'))).div_const _).continuousWithinAt
   exact (hc.mul (Complex.continuous_ofReal.comp_continuousOn (continuousOn_gL' hy_pos ha0))).intervalIntegrable_of_Icc hay
  have hR_sum:∫ t in y..b,Z_term t*(gR' y δ t:ℂ) = ∑ ρ∈Z,∫ t in y..b,(((analyticOrderNatAt riemannZeta ρ:ℕ):ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1))) * (gR' y δ t:ℂ):=by
   have:∫ t in y..b,Z_term t*(gR' y δ t:ℂ) = ∫ t in y..b,∑ ρ∈Z,(((analyticOrderNatAt riemannZeta ρ:ℕ):ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1))) * (gR' y δ t:ℂ):=intervalIntegral.integral_congr fun t _=>by dsimp [Z_term];rw[Finset.sum_mul]
   rw[this,integral_finset_sum_gen];intro ρ _;have hc:ContinuousOn (fun t:ℝ =>
     ((analyticOrderNatAt riemannZeta ρ:ℕ):ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1))) (Set.Icc y b) := fun t ht=>((continuousAt_const.mul
     (Complex.continuousAt_ofReal_cpow_const t (ρ+1) (Or.inr (lt_of_lt_of_le hy_pos ht.1).ne'))).div_const _).continuousWithinAt
   exact (hc.mul (Complex.continuous_ofReal.comp_continuousOn (continuousOn_gR' hy_pos hy_pos))).intervalIntegrable_of_Icc hyb
  rw[hL_sum,hR_sum,← Finset.sum_neg_distrib,← Finset.sum_sub_distrib];refine Finset.sum_congr rfl fun ρ hρ=>?_
  have hmem:=(hZ_mem ρ).mp hρ;have hρne:ρ≠0:=fun h=>by rw[h] at hmem;norm_num at hmem
  have hρ1ne:ρ+1≠0:=fun h=>by
   have:=congr_arg Complex.re h;simp only[Complex.add_re,Complex.one_re,Complex.zero_re] at this;linarith only[this,hmem.1]
  have hF'_cont:ContinuousOn (fun t:ℝ =>
    ((analyticOrderNatAt riemannZeta ρ:ℕ):ℂ)*(t:ℂ)^ρ/ρ) (Set.Icc a b) := fun t ht=>((continuousAt_const.mul
    (Complex.continuousAt_ofReal_cpow_const t ρ (Or.inr (lt_of_lt_of_le ha0 ht.1).ne'))).div_const ρ).continuousWithinAt
  have h1:=ibp_tent hy_pos hδ0 (F:=fun t:ℝ=>((analyticOrderNatAt riemannZeta ρ:ℕ):ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1))) (F':=fun t:ℝ=>((analyticOrderNatAt riemannZeta ρ:ℕ):ℂ)*(t:ℂ)^ρ/ρ) (fun t ht=>by
    have ht0:0<t:=lt_of_lt_of_le ha0 ht.1;have hcp:HasDerivAt (fun u:ℝ=>(u:ℂ)^(ρ+1)) ((ρ+1)*(t:ℂ)^ρ) t:=by
     have hslit:(t:ℂ)∈Complex.slitPlane:=Complex.ofReal_mem_slitPlane.mpr ht0;have h1:HasDerivAt (fun z:ℂ=>z^(ρ+1)) ((ρ+1)*(t:ℂ)^(ρ+1-1)) (t:ℂ):=by
      simpa[mul_one] using (hasDerivAt_id (t:ℂ)).cpow_const hslit (c:=ρ+1)
     simpa[add_sub_cancel_right] using h1.comp_ofReal
    have hd:=(hcp.const_mul ((analyticOrderNatAt riemannZeta ρ:ℕ):ℂ)).div_const (ρ*(ρ+1));refine hd.congr_deriv ?_;field_simp[hρne,hρ1ne])
   hF'_cont
  rw[h1,change_var_tent hy_pos hδ0 hF'_cont];have hmρ:=(Conjectures.Goldbach.GmSmoothingKernelMellin δ ρ hδ0 hρne).1;have hfun:(fun v:ℝ=>(((1/δ)*(1-|v|/δ):ℝ):ℂ) * (((analyticOrderNatAt riemannZeta ρ:ℕ):ℂ)*((y*rexp v:ℝ):ℂ)^ρ/ρ)) = fun v:ℝ=>(((analyticOrderNatAt riemannZeta ρ:ℕ):ℂ)*(y:ℂ)^ρ/ρ) * ((((1/δ)*(1-|v|/δ):ℝ):ℂ)*Complex.exp (ρ*(v:ℂ))):=by
   ext v;have hpow:((y*rexp v:ℝ):ℂ)^ρ=(y:ℂ)^ρ*Complex.exp (ρ*(v:ℂ)):=by
    rw[Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg hy_pos.le (Real.exp_pos v).le, Complex.ofReal_exp,Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _)];have hlog:Complex.log (Complex.exp (v:ℂ))=(v:ℂ):=by
     rw[← Complex.ofReal_exp,← Complex.ofReal_log (Real.exp_pos v).le,Real.log_exp]
    rw[hlog,show (v:ℂ)*ρ=ρ*(v:ℂ) by ring]
   rw[hpow];ring
  rw[hfun,intervalIntegral.integral_const_mul,hmρ];unfold mellinKernel;push_cast;ring
 have hE1_ibp:‖-(∫ t in a..y,E1 t*(gL' y δ t:ℂ))-(∫ t in y..b,E1 t*(gR' y δ t:ℂ))‖ ≤ 8*rexp δ/δ+1:=by
  set Emax:=2*b^2*(Real.log T+5)/T+4*b;have hL_norm:‖∫ t in a..y,E1 t*(gL' y δ t:ℂ)‖≤Emax*(1/(δ*y)):=by
   have hi1:IntervalIntegrable (fun t=>‖E1 t*(gL' y δ t:ℂ)‖) volume a y := ((hE1_cont.mono (Set.Icc_subset_Icc_right hyb)).mul (Complex.continuous_ofReal.comp_continuousOn (continuousOn_gL' hy_pos ha0))).norm.intervalIntegrable_of_Icc hay
   have hi2:IntervalIntegrable (fun t=>Emax*gL' y δ t) volume a y := (continuousOn_const.mul (continuousOn_gL' hy_pos ha0)).intervalIntegrable_of_Icc hay
   have h1:=intervalIntegral.norm_integral_le_integral_norm (μ:=volume) hay (f:=fun t=>E1 t*(gL' y δ t:ℂ))
   have h2:∫ t in a..y,‖E1 t*(gL' y δ t:ℂ)‖≤∫ t in a..y,Emax*gL' y δ t:=by
    refine intervalIntegral.integral_mono_on hay hi1 hi2 fun t ht=>?_
    have hgnn:=gL'_nonneg hy_pos hδ0 hδ12 (lt_of_lt_of_le ha0 ht.1) ht.2;rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg hgnn];exact mul_le_mul_of_nonneg_right (hE1_bnd t ⟨ht.1,ht.2.trans hyb⟩) hgnn
   have h3:∫ t in a..y,gL' y δ t=1/(δ*y):=by
    rw[intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=gL y δ) (fun t ht=>by rw[Set.uIcc_of_le hay] at ht;exact hasDerivAt_gL hy_pos hδ0 (lt_of_lt_of_le ha0 ht.1)) ((continuousOn_gL' hy_pos ha0).intervalIntegrable_of_Icc hay),gL_mid hy_pos hδ0,gL_left hy_pos hδ0,sub_zero]
   rw[intervalIntegral.integral_const_mul,h3] at h2;exact h1.trans h2
  have hR_norm:‖∫ t in y..b,E1 t*(gR' y δ t:ℂ)‖≤Emax*(1/(δ*y)):=by
   have hi1:IntervalIntegrable (fun t=>‖E1 t*(gR' y δ t:ℂ)‖) volume y b := ((hE1_cont.mono (Set.Icc_subset_Icc_left hay)).mul (Complex.continuous_ofReal.comp_continuousOn (continuousOn_gR' hy_pos hy_pos))).norm.intervalIntegrable_of_Icc hyb
   have hi2:IntervalIntegrable (fun t=>Emax*(-gR' y δ t)) volume y b := (continuousOn_const.mul (continuousOn_gR' hy_pos hy_pos).neg).intervalIntegrable_of_Icc hyb
   have h1:=intervalIntegral.norm_integral_le_integral_norm (μ:=volume) hyb (f:=fun t=>E1 t*(gR' y δ t:ℂ))
   have h2:∫ t in y..b,‖E1 t*(gR' y δ t:ℂ)‖≤∫ t in y..b,Emax*(-gR' y δ t):=by
    refine intervalIntegral.integral_mono_on hyb hi1 hi2 fun t ht=>?_
    have hgnp:=gR'_nonpos hy_pos hδ0 (lt_of_lt_of_le hy_pos ht.1) ht.2;rw[norm_mul,Complex.norm_real,Real.norm_of_nonpos hgnp];exact mul_le_mul_of_nonneg_right (hE1_bnd t ⟨hay.trans ht.1,ht.2⟩) (by linarith only[hgnp])
   have h3:∫ t in y..b,-gR' y δ t=1/(δ*y):=by
    rw[intervalIntegral.integral_neg,intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=gR y δ) (fun t ht=>by rw[Set.uIcc_of_le hyb] at ht;exact hasDerivAt_gR hy_pos hδ0 (lt_of_lt_of_le hy_pos ht.1)) ((continuousOn_gR' hy_pos hy_pos).intervalIntegrable_of_Icc hyb),gR_right hy_pos hδ0,gR_mid hy_pos hδ0]
    ring
   rw[intervalIntegral.integral_const_mul,h3] at h2;exact h1.trans h2
  have htri:‖-(∫ t in a..y,E1 t*(gL' y δ t:ℂ))-(∫ t in y..b,E1 t*(gR' y δ t:ℂ))‖ ≤ Emax*(2/(δ*y)):=by
   have h1:=norm_sub_le (-(∫ t in a..y,E1 t*(gL' y δ t:ℂ))) (∫ t in y..b,E1 t*(gR' y δ t:ℂ));rw[norm_neg] at h1;have h2:Emax*(1/(δ*y))+Emax*(1/(δ*y))=Emax*(2/(δ*y)):=by ring
   linarith only[h1,h2,hL_norm,hR_norm]
  refine htri.trans ?_;have halg:Emax*(2/(δ*y)) = 8*rexp δ/δ+4*rexp (2*δ)*(2*Real.log y+5)/(δ*y):=by
   dsimp [Emax,b,T];rw[mul_pow,show Real.log (y^2)=2*Real.log y by rw[Real.log_pow];norm_num, show (rexp δ)^2=rexp (2*δ) by rw[← Real.exp_nat_mul];norm_num]
   field_simp[hδ0.ne',hy_pos.ne'];ring
  rw[halg];linarith only[ibp_tail_le_one hx hδ_lo hδ_hi hy_lo hy_hi]
 have hre_Z:∀ ρ∈Z,ρ.re=1/2:=fun ρ hρ=>by
  have hmem:=(hZ_mem ρ).mp hρ;exact re_eq_half_of_rh_zero (hRH:=hRH) hmem.1 hmem.2.1 hmem.2.2.2
 let term:ℂ→ℂ:=fun ρ =>
  ((analyticOrderNatAt riemannZeta ρ:ℕ):ℂ)*(y:ℂ)^ρ*mellinKernel δ ρ/ρ
 let w0:ℂ→ℝ:=fun ρ =>
  (analyticOrderNatAt riemannZeta ρ:ℝ)*‖mellinKernel δ ρ‖/‖ρ‖
 have hZ_norm:‖∑ ρ∈Z,term ρ‖ ≤ √y*((1+δ^2/32)*zetaTailPart2 14 U + (1+δ^2/8)*(zetaSumPart3 U+0.002)):=by
  have hnorm_term:∀ ρ∈Z,‖term ρ‖=√y*w0 ρ:=fun ρ hρ=>by
   have hyz:=norm_cpow_of_re_eq_half hy_pos (hre_Z ρ hρ);dsimp [term,w0];rw[norm_div,norm_mul,norm_mul,Complex.norm_natCast,hyz];ring
  have hw2:∀ ρ∈Z,14 < |ρ.im|→|ρ.im|≤U → w0 ρ≤(1+δ^2/32)*((analyticOrderNatAt riemannZeta ρ:ℝ)/|ρ.im|):=by
   intro ρ hρ hgt _;have hm:=(mellinKernel_bound_half hδ0 hδ12 (hre_Z ρ hρ)).1;have hinv:1/‖ρ‖≤1/|ρ.im|:=one_div_le_one_div_of_le (by linarith only[hgt]) (Complex.abs_im_le_norm ρ)
   dsimp [w0]
   calc (analyticOrderNatAt riemannZeta ρ:ℝ)*‖mellinKernel δ ρ‖/‖ρ‖ = ‖mellinKernel δ ρ‖*((analyticOrderNatAt riemannZeta ρ:ℝ)*(1/‖ρ‖)):=by ring
    _≤(1+δ^2/32)*((analyticOrderNatAt riemannZeta ρ:ℝ)*(1/|ρ.im|)):=by gcongr
    _=(1+δ^2/32)*((analyticOrderNatAt riemannZeta ρ:ℝ)/|ρ.im|):=by ring
  have hw3:∀ ρ∈Z,U < |ρ.im|→|ρ.im|≤T → w0 ρ≤(1+δ^2/8)*(U^2*(analyticOrderNatAt riemannZeta ρ:ℝ)/|ρ.im|^3):=by
   intro ρ hρ hU' _;have him:0 < |ρ.im|:=by linarith only[hU',hU20]
   have hm:=(mellinKernel_bound_half hδ0 hδ12 (hre_Z ρ hρ)).2 him;have hUeq:4/δ^2=U^2:=by dsimp [U];ring
   have hm':‖mellinKernel δ ρ‖≤(1+δ^2/8)*U^2/|ρ.im|^2:=by
    refine hm.trans ?_;have h1:4*(1+δ^2/8)/(δ^2*‖ρ‖^2)=(1+δ^2/8)*U^2/‖ρ‖^2:=by rw[← hUeq];ring
    rw[h1];gcongr;exact Complex.abs_im_le_norm ρ
   have hinv:1/‖ρ‖≤1/|ρ.im|:=one_div_le_one_div_of_le him (Complex.abs_im_le_norm ρ);dsimp [w0]
   calc (analyticOrderNatAt riemannZeta ρ:ℝ)*‖mellinKernel δ ρ‖/‖ρ‖ = ‖mellinKernel δ ρ‖*(1/‖ρ‖)*(analyticOrderNatAt riemannZeta ρ:ℝ):=by ring
    _≤((1+δ^2/8)*U^2/|ρ.im|^2)*(1/|ρ.im|)*(analyticOrderNatAt riemannZeta ρ:ℝ) := mul_le_mul_of_nonneg_right (mul_le_mul hm' hinv (by positivity) (by positivity)) (Nat.cast_nonneg _)
    _=(1+δ^2/8)*(U^2*(analyticOrderNatAt riemannZeta ρ:ℝ)/|ρ.im|^3):=by ring
  have htail:=zeta_zero_sum_above_14 hRH hU20 hUT (by positivity) (by linarith only[sq_nonneg δ]) Z hZ_mem w0 hw2 hw3
  have htiny:U^2*zetaNUpper T/T^3≤0.002:=by
   have hTpos:0<T:=by linarith only[hT3]
   have hlogT_le:Real.log T≤T:=(Real.log_le_sub_one_of_pos hTpos).trans (by linarith only[hTpos])
   have hlog2:Real.log (T/(2*π*rexp 1))≤Real.log T := Real.log_le_log (by positivity) (div_le_self hTpos.le (by nlinarith only[Real.pi_gt_three,Real.exp_one_gt_d9]))
   have hlog_div_nn:0≤Real.log (T/(2*π*rexp 1)):=by
    refine Real.log_nonneg ?_;rw[one_le_div (by positivity)]
    have hp:=Real.pi_lt_d2;have he:=Real.exp_one_lt_d9;have hT20:20≤T:=hU20.trans hUT;nlinarith only[hp,he,Real.pi_pos,Real.exp_pos 1,hT20]
   have hlogT_nn:0≤Real.log T:=Real.log_nonneg (by linarith only[hT3])
   have hNU_nn:0≤zetaNUpper T:=by unfold zetaNUpper;positivity
   have hNU_le:zetaNUpper T≤T^2:=by
    unfold zetaNUpper;have h1:(T/π)*Real.log (T/(2*π*rexp 1))≤T*T/3:=by
     have:T/π≤T/3:=div_le_div_of_nonneg_left hTpos.le (by norm_num) Real.pi_gt_three.le
     calc (T/π)*Real.log (T/(2*π*rexp 1)) ≤ (T/3)*T:=mul_le_mul this (hlog2.trans hlogT_le) hlog_div_nn (by positivity)
      _=T*T/3:=by ring
    have hT20:20≤T:=hU20.trans hUT;nlinarith only[h1,hlogT_le,hT20]
   have hU2_le:U^2≤x:=by
    calc U^2≤(√x)^2:=pow_le_pow_left₀ (by positivity) hU_le_sx 2
     _=x:=Real.sq_sqrt hx0.le
   calc U^2*zetaNUpper T/T^3 ≤ x*T^2/T^3:=div_le_div_of_nonneg_right (mul_le_mul hU2_le hNU_le hNU_nn hx0.le) (by positivity)
    _=x/T:=by field_simp[hTpos.ne']
    _≤0.002:=by rw[div_le_iff₀ hTpos];dsimp [T];nlinarith only[hx,hy_ge,hy_lo,hexp_neg]
  calc ‖∑ ρ∈Z,term ρ‖ ≤ ∑ ρ∈Z,‖term ρ‖:=norm_sum_le _ _
   _=√y*∑ ρ∈Z,w0 ρ:=by
     rw[Finset.mul_sum];exact Finset.sum_congr rfl hnorm_term
   _≤√y*((1+δ^2/32)*zetaTailPart2 14 U + (1+δ^2/8)*(zetaSumPart3 U+U^2*zetaNUpper T/T^3)) := mul_le_mul_of_nonneg_left htail (Real.sqrt_nonneg _)
   _≤_:=by gcongr
 have hS_zeta_ibp:(S_zeta:ℂ) = -(∫ t in a..y,(psi1 t:ℂ)*(gL' y δ t:ℂ)) - (∫ t in y..b,(psi1 t:ℂ)*(gR' y δ t:ℂ)):=by
  have h1:=smoothPsi_eq_ibp_psi1 hy_pos hδ0;change S_zeta=_ at h1;rw[h1];push_cast;rw[show ((∫ t in a..y,psi1 t*gL' y δ t:ℝ):ℂ)=∫ t in a..y,(psi1 t:ℂ)*(gL' y δ t:ℂ) by
     rw[← intervalIntegral.integral_ofReal];congr 1;ext t;push_cast;rfl, show ((∫ t in y..b,psi1 t*gR' y δ t:ℝ):ℂ)=∫ t in y..b,(psi1 t:ℂ)*(gR' y δ t:ℂ) by
     rw[← intervalIntegral.integral_ofReal];congr 1;ext t;push_cast;rfl]
 have hdiff_complex:(S_zeta:ℂ)-((y*((rexp (δ/2)-rexp (-(δ/2)))/δ)^2:ℝ):ℂ) = -(∑ ρ∈Z,term ρ) + (-(∫ t in a..y,E1 t*(gL' y δ t:ℂ))-(∫ t in y..b,E1 t*(gR' y δ t:ℂ))):=by
  have hL_split:∫ t in a..y,(psi1 t:ℂ)*(gL' y δ t:ℂ) = (∫ t in a..y,M_term t*(gL' y δ t:ℂ)) - (∫ t in a..y,Z_term t*(gL' y δ t:ℂ)) + (∫ t in a..y,E1 t*(gL' y δ t:ℂ)):=by
   have h1:∀ t,(psi1 t:ℂ)*(gL' y δ t:ℂ) = (M_term t*(gL' y δ t:ℂ)-Z_term t*(gL' y δ t:ℂ))+E1 t*(gL' y δ t:ℂ):=fun t=>by
    dsimp [E1];ring
   have hgL':ContinuousOn (fun t:ℝ=>(gL' y δ t:ℂ)) (Set.Icc a y) := Complex.continuous_ofReal.comp_continuousOn (continuousOn_gL' hy_pos ha0)
   have iM:IntervalIntegrable (fun t=>M_term t*(gL' y δ t:ℂ)) volume a y := ((hM_cont.mono (Set.Icc_subset_Icc_right hyb)).mul hgL').intervalIntegrable_of_Icc hay
   have iZ:IntervalIntegrable (fun t=>Z_term t*(gL' y δ t:ℂ)) volume a y := ((hZ_cont.mono (Set.Icc_subset_Icc_right hyb)).mul hgL').intervalIntegrable_of_Icc hay
   have iE:IntervalIntegrable (fun t=>E1 t*(gL' y δ t:ℂ)) volume a y := ((hE1_cont.mono (Set.Icc_subset_Icc_right hyb)).mul hgL').intervalIntegrable_of_Icc hay
   rw[intervalIntegral.integral_congr fun t _=>h1 t, intervalIntegral.integral_add (iM.sub iZ) iE,intervalIntegral.integral_sub iM iZ]
  have hR_split:∫ t in y..b,(psi1 t:ℂ)*(gR' y δ t:ℂ) = (∫ t in y..b,M_term t*(gR' y δ t:ℂ)) - (∫ t in y..b,Z_term t*(gR' y δ t:ℂ)) + (∫ t in y..b,E1 t*(gR' y δ t:ℂ)):=by
   have h1:∀ t,(psi1 t:ℂ)*(gR' y δ t:ℂ) = (M_term t*(gR' y δ t:ℂ)-Z_term t*(gR' y δ t:ℂ))+E1 t*(gR' y δ t:ℂ):=fun t=>by
    dsimp [E1];ring
   have hgR':ContinuousOn (fun t:ℝ=>(gR' y δ t:ℂ)) (Set.Icc y b) := Complex.continuous_ofReal.comp_continuousOn (continuousOn_gR' hy_pos hy_pos)
   have iM:IntervalIntegrable (fun t=>M_term t*(gR' y δ t:ℂ)) volume y b := ((hM_cont.mono (Set.Icc_subset_Icc_left hay)).mul hgR').intervalIntegrable_of_Icc hyb
   have iZ:IntervalIntegrable (fun t=>Z_term t*(gR' y δ t:ℂ)) volume y b := ((hZ_cont.mono (Set.Icc_subset_Icc_left hay)).mul hgR').intervalIntegrable_of_Icc hyb
   have iE:IntervalIntegrable (fun t=>E1 t*(gR' y δ t:ℂ)) volume y b := ((hE1_cont.mono (Set.Icc_subset_Icc_left hay)).mul hgR').intervalIntegrable_of_Icc hyb
   rw[intervalIntegral.integral_congr fun t _=>h1 t, intervalIntegral.integral_add (iM.sub iZ) iE,intervalIntegral.integral_sub iM iZ]
  rw[hS_zeta_ibp,hL_split,hR_split];linear_combination hM_ibp-hZ_ibp
 have hS_zeta_err:|S_zeta-y*((rexp (δ/2)-rexp (-(δ/2)))/δ)^2|≤E_zeta:=by
  have hnorm:‖((S_zeta-y*((rexp (δ/2)-rexp (-(δ/2)))/δ)^2:ℝ):ℂ)‖≤E_zeta:=by
   rw[Complex.ofReal_sub,hdiff_complex];refine (norm_add_le _ _).trans ?_;rw[norm_neg];dsimp [E_zeta];linarith only[hZ_norm,hE1_ibp]
  rw[Complex.norm_real,Real.norm_eq_abs] at hnorm;exact hnorm
 rcases abs_le.mp hS_zeta_err with ⟨hlo,hhi⟩;exact ⟨by linarith only[hlo,hS_diff],by linarith only[hhi,hS_le]⟩
end ModSixteenZetaIBP
end
