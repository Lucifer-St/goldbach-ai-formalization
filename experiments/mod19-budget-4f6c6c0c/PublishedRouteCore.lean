import PublishedZetaCore
/- Selected analytic support from the published Task1bf54398 (Apache-2.0). -/
noncomputable section
namespace ModSixteenLowFinal
open Complex
theorem prim_ne_one {n:ℕ} [NeZero n] {χ:DirichletCharacter ℂ n} (hc:χ.conductor≠1) [NeZero χ.conductor]:χ.primitiveCharacter≠1:=by
 intro h;have h1:=χ.primitiveCharacter_isPrimitive;rw[h,DirichletCharacter.isPrimitive_def,DirichletCharacter.conductor_one] at h1;exact hc h1.symm
end ModSixteenLowFinal
namespace ModSixteenRoute

open Classical
open Real Complex Finset
open Conjectures.Goldbach.GmUnsmoothPsiApAux ModSixteenSharpTail
open ModSixteenZetaIBP

lemma psiAP_nat_eq_range (x1 x2 x3:ℕ) : psiAP (x3:ℝ) x1 x2 = ∑ x11∈Finset.range (x3+1) with x11 % x1=x2 % x1,ArithmeticFunction.vonMangoldt x11:=by
 unfold psiAP;rw[Nat.floor_natCast];have hsub:(Finset.Icc 1 x3).filter (fun n=>Nat.ModEq x1 n x2) ⊆ (Finset.range (x3+1)).filter (fun n=>n % x1=x2 % x1):=by
  intro n hn;obtain ⟨hmem,hmod⟩:=Finset.mem_filter.mp hn;obtain ⟨_,hle⟩:=Finset.mem_Icc.mp hmem;exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hmod⟩
 refine Finset.sum_subset hsub fun n hn hnot=>?_
 obtain ⟨hmem,hmod⟩:=Finset.mem_filter.mp hn;have hlt:n<x3+1:=Finset.mem_range.mp hmem;have hn0:n=0:=by
  by_contra hne;exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hmod⟩)
 subst hn0;simp
lemma log_ge_nine_of_ge_20000 {U:ℝ} (hU:20000≤U):(9:ℝ)≤Real.log U:=by
 have h9:rexp 9≤(2.7183:ℝ)^9:=by
  rw[show (9:ℝ)=(9:ℕ)*1 by norm_num,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith[Real.exp_one_lt_d9]) 9
 have h20:(2.7183:ℝ)^9≤20000:=by norm_num
 calc (9:ℝ)=Real.log (rexp 9):=(Real.log_exp 9).symm
  _≤Real.log U:=Real.log_le_log (Real.exp_pos 9) (by linarith)
lemma log_le_three_of_le_14 {v:ℝ} (hv0:0<v) (hv14:v≤14):Real.log v≤3:=by
 have h14:(14:ℝ)≤rexp 3:=by
  have he:=Real.exp_one_gt_d9;rw[show (3:ℝ)=(3:ℕ)*1 by norm_num,Real.exp_nat_mul]
  have hpow:(2.718:ℝ)^3≤(rexp 1)^3:=pow_le_pow_left₀ (by norm_num) (by linarith) 3
  linarith[show (14:ℝ)≤(2.718:ℝ)^3 by norm_num]
 calc Real.log v≤Real.log (rexp 3):=Real.log_le_log hv0 (hv14.trans h14)
  _=3:=Real.log_exp 3
lemma log_ge_two_of_ge_14:(2:ℝ)≤Real.log 14:=by
 have h14:rexp 2≤14:=by
  have he:=Real.exp_one_lt_d9;rw[show (2:ℝ)=(2:ℕ)*1 by norm_num,Real.exp_nat_mul]
  have hpow:(rexp 1)^2≤(2.719:ℝ)^2:=pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith) 2
  linarith[show (2.719:ℝ)^2≤14 by norm_num]
 calc (2:ℝ)=Real.log (rexp 2):=(Real.log_exp 2).symm
  _≤Real.log 14:=Real.log_le_log (Real.exp_pos 2) h14
lemma zetaTailPart2_nonneg {U:ℝ} (hU:20000≤U):0≤zetaTailPart2 14 U:=by
 unfold zetaTailPart2;have hK:=log_two_pi_e_bounds.2;have hlU:=log_ge_nine_of_ge_20000 hU;have hl14_lo:=log_ge_two_of_ge_14;have hl14_hi:Real.log 14≤3:=log_le_three_of_le_14 (by norm_num) le_rfl
 have hdiv:-3≤Real.log (1/(2*π*rexp 1)):=by
  rw[Real.log_div one_ne_zero (by positivity),Real.log_one];linarith only[hK]
 have hmul:-3*(Real.log U-Real.log 14) ≤ Real.log (1/(2*π*rexp 1))*(Real.log U-Real.log 14) := mul_le_mul_of_nonneg_right hdiv (by linarith only[hlU,hl14_hi])
 have hquad:0≤-3*(Real.log U-Real.log 14)+((Real.log U)^2-(Real.log 14)^2)/2:=by
  nlinarith only[hlU,hl14_lo,hl14_hi]
 have h1:0≤(1/π)*(Real.log (1/(2*π*rexp 1))*(Real.log U-Real.log 14) + ((Real.log U)^2-(Real.log 14)^2)/2) := mul_nonneg (by positivity) (by linarith only[hmul,hquad])
 linarith only[h1,hl14_lo]
lemma zetaSumPart3_nonneg {U:ℝ} (hU:20000≤U):0≤zetaSumPart3 U:=by
 unfold zetaSumPart3;have hK:=log_two_pi_e_bounds.2;have hlU:=log_ge_nine_of_ge_20000 hU;have h1:0≤Real.log (1/(2*π*rexp 1))+Real.log U+1/2:=by
  rw[Real.log_div one_ne_zero (by positivity),Real.log_one];linarith only[hK,hlU]
 have h2:0≤(3/(2*π))*(Real.log (1/(2*π*rexp 1))+Real.log U+1/2) := mul_nonneg (by positivity) h1
 have h3:0≤(11.75+0.4*(Real.log U+1/3))/U:=by
  have:0<U:=by linarith only[hU]
  have:0≤Real.log U:=by linarith only[hlU]
  positivity
 linarith only[h2,h3]
lemma zeroTailPart2_nonneg_gen {q:ℕ} (hq:2≤q) {T₀ U:ℝ} (hT2:2≤T₀) (hT8:T₀≤8) (hU:20000≤U) : 0≤zeroTailPart2 q T₀ U 0:=by
 unfold zeroTailPart2;have hK:=log_two_pi_e_bounds.2;have hlU:=log_ge_nine_of_ge_20000 hU;have hlT_lo:(0.693:ℝ)≤Real.log T₀:=by
  have:Real.log 2≤Real.log T₀:=Real.log_le_log (by norm_num) hT2
  linarith only[this,Real.log_two_gt_d9]
 have hlT_hi:Real.log T₀≤3:=log_le_three_of_le_14 (by linarith only[hT2]) (by linarith only[hT8])
 have hqpos:(0:ℝ)<(q:ℝ):=by exact_mod_cast (by omega:0<q)
 have hq1:0≤Real.log (q:ℝ):=Real.log_nonneg (by exact_mod_cast (by omega:1≤q))
 have hdiv:-3≤Real.log ((q:ℝ)/(2*π*rexp 1)):=by
  rw[Real.log_div hqpos.ne' (by positivity)];linarith only[hq1,hK]
 have hmul:-3*(Real.log U-Real.log T₀) ≤ Real.log ((q:ℝ)/(2*π*rexp 1))*(Real.log U-Real.log T₀) := mul_le_mul_of_nonneg_right hdiv (by linarith only[hlU,hlT_hi])
 have hquad:0≤-3*(Real.log U-Real.log T₀)+((Real.log U)^2-(Real.log T₀)^2)/2:=by
  nlinarith only[hlU,hlT_lo,hlT_hi]
 have h1:0≤(1/π)*(Real.log ((q:ℝ)/(2*π*rexp 1))*(Real.log U-Real.log T₀) + ((Real.log U)^2-(Real.log T₀)^2)/2) := mul_nonneg (by positivity) (by linarith only[hmul,hquad])
 have h2:0≤(0.35*Real.log (q:ℝ)+6.5)/T₀:=div_nonneg (by linarith only[hq1]) (by linarith only[hT2])
 have h3:0≤0.35*(1+Real.log T₀)/T₀:=div_nonneg (by linarith only[hlT_lo]) (by linarith only[hT2])
 rw[zero_div,sub_zero];linarith only[h1,h2,h3]
lemma zeroSumPart3_nonneg_gen {q:ℕ} (hq:2≤q) {U:ℝ} (hU:20000≤U) : 0≤zeroSumPart3 q U:=by
 unfold zeroSumPart3;have hK:=log_two_pi_e_bounds.2;have hlU:=log_ge_nine_of_ge_20000 hU;have hqpos:(0:ℝ)<(q:ℝ):=by exact_mod_cast (by omega:0<q)
 have hq1:0≤Real.log (q:ℝ):=Real.log_nonneg (by exact_mod_cast (by omega:1≤q))
 have h1:0≤Real.log ((q:ℝ)/(2*π*rexp 1))+Real.log U+1/2:=by
  rw[Real.log_div hqpos.ne' (by positivity)];linarith only[hq1,hK,hlU]
 have h2:0≤(3/(2*π))*(Real.log ((q:ℝ)/(2*π*rexp 1))+Real.log U+1/2) := mul_nonneg (by positivity) h1
 have h3:0≤(0.35*Real.log (q:ℝ)+6.5+0.35*(Real.log U+1/3))/U:=by
  have:0<U:=by linarith only[hU]
  have:0≤Real.log U:=by linarith only[hlU]
  positivity
 linarith only[h2,h3]
noncomputable def zetaTerm (x:ℝ) (c:ℕ):ℝ := let δ:ℝ:=(c:ℝ)/√x
 let U:ℝ:=2/δ;rexp (δ/2)*((1+δ^2/32)*zetaTailPart2 14 U + (1+δ^2/8)*(zetaSumPart3 U+0.002)) + 8*rexp δ/(c:ℝ) + (1+2*(Real.log x+2*δ))/√x
noncomputable def chiTerm (x:ℝ) (c:ℕ) (q:ℕ) (T₀:ℝ):ℝ := let δ:ℝ:=(c:ℝ)/√x
 let U:ℝ:=2/δ;rexp (δ/2)*((1+δ^2/32)*zeroTailPart2 q T₀ U 0 + (1+δ^2/8)*(zeroSumPart3 q U+0.002)) + ((3/2:ℝ)*(2.62*Real.log (q:ℝ)+11.78)+0.012 + 7*(Real.log x+2*δ))/√x
noncomputable def chiTermP (x:ℝ) (c q:ℕ) (T₀ P:ℝ):ℝ := chiTerm x c q T₀+rexp ((c:ℝ)/√x/2)*(1+((c:ℝ)/√x)^2/32)*P
set_option maxHeartbeats 1000000 in
theorem psi_err (hGRH:GRHHyp) {d a c:ℕ} [NeZero d] (hd3:3≤d) (hd16:d≤16) (hpf:d.primeFactors.card≤2) (ha:Nat.Coprime a d) (hc2:2≤c) (hc32:c≤32) {x:ℝ} (hx:300000000000≤x) (TH PN:DirichletCharacter ℂ d→ℝ) (hT2:∀ χ,2≤TH χ) (hT8:∀ χ,TH χ≤8) (hPN:∀ χ,0≤PN χ) (hlow:∀ χ:DirichletCharacter ℂ d,χ≠1→∀ Z:Finset ℂ,∀ _:NeZero χ.conductor, (∀ s:ℂ,s∈Z↔0<s.re∧s.re<1∧|s.im|≤TH χ ∧ DirichletCharacter.LFunction χ.primitiveCharacter s=0) → ∑ z∈Z,(analyticOrderNatAt (DirichletCharacter.LFunction χ.primitiveCharacter) z:ℝ)/‖z‖ ≤ PN χ) : let ph:ℝ:=(d.totient:ℝ)
  |psiAP x d a-x/ph|/√x ≤ (((c:ℝ)+2*(c:ℝ)^2/√x) + zetaTerm x c + ∑ χ∈(Finset.univ:Finset (DirichletCharacter ℂ d)).erase 1, chiTermP x c χ.conductor (TH χ) (PN χ))/ph:=by
 intro ph;have hx0:0<x:=by linarith only[hx]
 have hsx_ge:(547722:ℝ)≤√x:=Real.le_sqrt_of_sq_le (by linarith only[hx])
 have hsx_pos:0<√x:=by linarith only[hsx_ge]
 have hc2R:(2:ℝ)≤(c:ℝ):=by exact_mod_cast hc2
 have hc32R:(c:ℝ)≤32:=by exact_mod_cast hc32
 have hc0:(0:ℝ)<(c:ℝ):=by linarith only[hc2R]
 set δ:ℝ:=(c:ℝ)/√x;set U:ℝ:=2/δ;have hδ0:0<δ:=div_pos hc0 hsx_pos;have hδ_lo:2/√x≤δ:=div_le_div_of_nonneg_right hc2R hsx_pos.le;have hδ_hi:δ≤32/√x:=div_le_div_of_nonneg_right hc32R hsx_pos.le;have hδ_small:δ≤1/10000:=by
  have:32/√x≤32/547722:=div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsx_ge
  linarith only[hδ_hi,this]
 have hU_ge:20000≤U:=by dsimp [U];rw[le_div_iff₀ hδ0];linarith only[hδ_small]
 have hph_ge2:(2:ℝ)≤ph:=by dsimp [ph];exact_mod_cast totient_ge_two_of_three_le hd3
 have hph_pos:0<ph:=by linarith only[hph_ge2]
 have hd_lt_sx:(d:ℝ)<√x:=by
  have:(d:ℝ)≤16:=by exact_mod_cast hd16
  linarith only[this,hsx_ge]
 have hω:(d.primeFactors.card:ℝ)≤2:=by exact_mod_cast hpf
 have hlog_expy:∀ y:ℝ,x*rexp (-δ)≤y→y≤x*rexp δ → Real.log (rexp δ*y)≤Real.log x+2*δ:=by
  intro y _ hy_hi;have h1:rexp δ*y≤x*rexp (2*δ):=by
   calc rexp δ*y≤rexp δ*(x*rexp δ):=mul_le_mul_of_nonneg_left hy_hi (Real.exp_pos _).le
    _=x*(rexp δ*rexp δ):=by ring
    _=x*rexp (2*δ):=by rw[← Real.exp_add];ring_nf
  have hy0:0<y:=lt_of_lt_of_le (by positivity) ‹x*rexp (-δ)≤y›
  calc Real.log (rexp δ*y)≤Real.log (x*rexp (2*δ)) := Real.log_le_log (by positivity) h1
   _=Real.log x+2*δ:=by rw[Real.log_mul hx0.ne' (Real.exp_pos _).ne',Real.log_exp]
 have hsqy_le:∀ y:ℝ,y≤x*rexp δ→√y≤√x*rexp (δ/2):=by
  intro y hy_hi
  calc √y≤√(x*rexp δ):=Real.sqrt_le_sqrt hy_hi
   _=√x*√(rexp δ):=Real.sqrt_mul hx0.le _
   _=√x*rexp (δ/2):=by rw[← Real.exp_half δ]
 have hnonprinc_bnd:∀ (y:ℝ),x*rexp (-δ)≤y→y≤x*rexp δ → ∀ (χ:DirichletCharacter ℂ d),χ≠1 → ‖∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χ (n:ZMod d)‖ ≤ √x*chiTermP x c χ.conductor (TH χ) (PN χ):=by
  intro y hy_lo hy_hi χ hχ1;set q:=χ.conductor;have:NeZero q:=⟨χ.conductor_ne_zero⟩;have hq2:2≤q:=two_le_conductor_of_ne_one χ hχ1;have hq_le_d:q≤d:=Nat.le_of_dvd (by omega) χ.conductor_dvd_level
  have hq_lt_sx:(q:ℝ)<√x:=lt_of_le_of_lt (by exact_mod_cast hq_le_d) hd_lt_sx
  set χq:=χ.primitiveCharacter;have hχq:χq.IsPrimitive:=χ.primitiveCharacter_isPrimitive;have hagree:∀ n:ℕ,Nat.Coprime n d→χ (n:ZMod d)=χq (n:ZMod q):=fun n hn=>by
   dsimp [χq];simpa using (χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime).symm
  have hy2:2≤y:=by
   have h1:1-δ≤rexp (-δ):=by linarith only[Real.add_one_le_exp (-δ)]
   nlinarith only[h1,hδ_small,hy_lo,hx]
  have heuler:=smoothed_euler_loss χ χq hagree hy2 hδ0;set T₀:ℝ:=TH χ;have hT2:2≤T₀:=hT2 χ;have hT8:T₀≤8:=hT8 χ;obtain ⟨Zlow,hZlow_mem,hprim_bnd⟩:=primitiveCharacter_smooth_split_bound hGRH hq2 χq hχq (by linarith only[hx]:(340000:ℝ)≤x) hq_lt_sx hδ_lo hδ_hi hy_lo hy_hi hT2 (by linarith only[hT8,hU_ge]:T₀≤2/δ) (fun Z _=>Finset.sum_nonneg fun _ _=>Nat.cast_nonneg _)
  have hterm:∀ z∈Zlow,‖((analyticOrderNatAt χq.LFunction z:ℕ):ℂ)*(y:ℂ)^z * mellinKernel δ z/z‖≤√y*(1+δ^2/32) * ((analyticOrderNatAt χq.LFunction z:ℝ)/‖z‖):=by
   intro z hz;have hy0:0<y:=by linarith only[hy2]
   obtain ⟨hre0,hre1,-,hzero⟩:=(hZlow_mem z).mp hz;have hre:z.re=1/2:=zero_re_eq_half hGRH χq hχq hre0 hre1 hzero;have hyz:‖(y:ℂ)^z‖=√y:=by
    rw[Complex.norm_cpow_eq_rpow_re_of_pos hy0,hre,Real.sqrt_eq_rpow]
   have hk:=(mellinKernel_bound_half hδ0 (by linarith only[hδ_small]) hre).1
   rw[norm_div,norm_mul,norm_mul,hyz,Complex.norm_natCast]
   calc (analyticOrderNatAt χq.LFunction z:ℝ)*√y*‖mellinKernel δ z‖/‖z‖ ≤ (analyticOrderNatAt χq.LFunction z:ℝ)*√y*(1+δ^2/32)/‖z‖:=by
         gcongr
    _=_:=by ring
  have hlowb:‖∑ z∈Zlow,((analyticOrderNatAt χq.LFunction z:ℕ):ℂ)*(y:ℂ)^z * mellinKernel δ z/z‖≤√y*(1+δ^2/32)*PN χ := calc _≤∑ z∈Zlow,√y*(1+δ^2/32) * ((analyticOrderNatAt χq.LFunction z:ℝ)/‖z‖) := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _=√y*(1+δ^2/32) * ∑ z∈Zlow,(analyticOrderNatAt χq.LFunction z:ℝ)/‖z‖:=by rw[Finset.mul_sum]
    _≤_:=mul_le_mul_of_nonneg_left (hlow χ hχ1 Zlow inferInstance hZlow_mem) (by positivity)
  have hztail_le:U^2*nUpper q (x^2)/(x^2)^3≤0.002:=by
   have hqm1:1≤qmaxNat d:=by unfold qmaxNat;split_ifs<;>omega
   have hqm_d:qmaxNat d≤d:=by unfold qmaxNat;split_ifs<;>omega
   have hq_qm:q≤qmaxNat d:=conductor_le_qmaxNat hd3 χ;have hmono:nUpper q (x^2)≤nUpper (qmaxNat d) (x^2):=by
    unfold nUpper;have hqpos:(0:ℝ)<(q:ℝ):=by exact_mod_cast (by omega:0<q)
    have hqdR:(q:ℝ)≤(qmaxNat d:ℝ):=by exact_mod_cast hq_qm
    have h1:Real.log ((q:ℝ)*x^2/(2*π*rexp 1)) ≤ Real.log ((qmaxNat d:ℝ)*x^2/(2*π*rexp 1)) := Real.log_le_log (by positivity) (by gcongr)
    have h2:Real.log ((q:ℝ)*x^2)≤Real.log ((qmaxNat d:ℝ)*x^2) := Real.log_le_log (by positivity) (by gcongr)
    nlinarith[div_nonneg (sq_nonneg x) Real.pi_pos.le]
   have h2:=primitiveCharacter_zero_tail hqm1 hqm_d (by linarith only[hx]:(340000:ℝ)≤x) hd_lt_sx hδ0 hδ_lo
   have h3:U^2*nUpper q (x^2)/(x^2)^3≤U^2*nUpper (qmaxNat d) (x^2)/(x^2)^3:=by gcongr
   dsimp only[U] at h3 ⊢;linarith only[h3,h2]
  have heuler2:(d.primeFactors.card:ℝ)*Real.log (rexp δ*y)≤2*(Real.log x+2*δ) := mul_le_mul hω (hlog_expy y hy_lo hy_hi) (Real.log_nonneg (by nlinarith only[hy2,Real.one_le_exp hδ0.le])) (by norm_num)
  have hsum_nn:0≤(1+δ^2/32)*zeroTailPart2 q T₀ U 0 + (1+δ^2/8)*(zeroSumPart3 q U+0.002):=by
   have hp2_nn:=zeroTailPart2_nonneg_gen hq2 hT2 hT8 hU_ge;have hp3_nn:=zeroSumPart3_nonneg_gen hq2 hU_ge;positivity
  have htri:‖∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χ (n:ZMod d)‖ ≤ ‖(∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χ (n:ZMod d)) - (∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χq (n:ZMod q))‖ + ‖∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χq (n:ZMod q)‖:=by
   set A:=∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χ (n:ZMod d);set B:=∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χq (n:ZMod q)
   calc ‖A‖=‖(A-B)+B‖:=by ring_nf
    _≤‖A-B‖+‖B‖:=norm_add_le _ _
  have hsqrt_part:√y*((1+δ^2/32)*zeroTailPart2 q T₀ U 0 + (1+δ^2/8)*(zeroSumPart3 q U+U^2*nUpper q (x^2)/(x^2)^3)) ≤ √x*(rexp (δ/2)*((1+δ^2/32)*zeroTailPart2 q T₀ U 0 + (1+δ^2/8)*(zeroSumPart3 q U+0.002))):=by
   have hmid:(1+δ^2/32)*zeroTailPart2 q T₀ U 0 + (1+δ^2/8)*(zeroSumPart3 q U+U^2*nUpper q (x^2)/(x^2)^3) ≤ (1+δ^2/32)*zeroTailPart2 q T₀ U 0+(1+δ^2/8)*(zeroSumPart3 q U+0.002):=by
    have hb:(1+δ^2/8)*(zeroSumPart3 q U+U^2*nUpper q (x^2)/(x^2)^3) ≤ (1+δ^2/8)*(zeroSumPart3 q U+0.002) := mul_le_mul_of_nonneg_left (by linarith only[hztail_le]) (by positivity)
    linarith only[hb]
   calc √y*_ ≤ √y*((1+δ^2/32)*zeroTailPart2 q T₀ U 0 + (1+δ^2/8)*(zeroSumPart3 q U+0.002)) := mul_le_mul_of_nonneg_left hmid (Real.sqrt_nonneg _)
    _≤(√x*rexp (δ/2))*((1+δ^2/32)*zeroTailPart2 q T₀ U 0 + (1+δ^2/8)*(zeroSumPart3 q U+0.002)) := mul_le_mul_of_nonneg_right (hsqy_le y hy_hi) hsum_nn
    _=_:=by ring
  have hchi_eq:√x*chiTermP x c q T₀ (PN χ) = √x*(rexp (δ/2)*((1+δ^2/32)*zeroTailPart2 q T₀ U 0 + (1+δ^2/8)*(zeroSumPart3 q U+0.002))) + ((3/2:ℝ)*(2.62*Real.log (q:ℝ)+11.78)+0.012+7*(Real.log x+2*δ)) + √x*rexp (δ/2)*(1+δ^2/32)*PN χ:=by
   unfold chiTermP chiTerm;dsimp only[δ,U];field_simp[hsx_pos.ne']
  have hpen:√y*(1+δ^2/32)*PN χ ≤ √x*rexp (δ/2)*(1+δ^2/32)*PN χ:=by
   have:=hsqy_le y hy_hi;have:=hPN χ;gcongr
  have hsplit:=norm_sub_le ((∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χq (n:ZMod q)) + ∑ z∈Zlow,((analyticOrderNatAt χq.LFunction z:ℕ):ℂ)*(y:ℂ)^z*mellinKernel δ z/z) (∑ z∈Zlow,((analyticOrderNatAt χq.LFunction z:ℕ):ℂ)*(y:ℂ)^z*mellinKernel δ z/z);rw[add_sub_cancel_right] at hsplit;rw[hchi_eq];linarith only[htri,heuler,heuler2,hprim_bnd,hsqrt_part,hlowb,hpen,hsplit]
 set S_np:ℝ:=∑ χ∈(Finset.univ:Finset (DirichletCharacter ℂ d)).erase 1, chiTermP x c χ.conductor (TH χ) (PN χ);have horth_diff:∀ y:ℝ,x*rexp (-δ)≤y→y≤x*rexp δ → let S_ap:ℝ:=∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, if Nat.ModEq d n a then ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)) else 0
   let S_pr:ℝ:=(∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ) * (1:DirichletCharacter ℂ d) (n:ZMod d)).re
   |ph*S_ap-S_pr|≤√x*S_np:=by
  intro y hy_lo hy_hi S_ap S_pr;have horth:=smooth_orthogonality ha y δ;have hre_lhs:((d.totient:ℂ) * (∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, if Nat.ModEq d n a then
      ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)
     else 0)).re=ph*S_ap:=by
   have hcast:(∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, if Nat.ModEq d n a then
      ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)
     else 0)=((S_ap:ℝ):ℂ):=by
    dsimp [S_ap];rw[Complex.ofReal_sum];refine Finset.sum_congr rfl fun n _=>by split_ifs<;>simp
   rw[hcast,show (d.totient:ℂ)=((ph:ℝ):ℂ) from (Complex.ofReal_natCast d.totient).symm, ← Complex.ofReal_mul,Complex.ofReal_re]
  have hsplit:(∑ χ:DirichletCharacter ℂ d,χ (a:ZMod d)⁻¹ * ∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χ (n:ZMod d)) = (∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ) * (1:DirichletCharacter ℂ d) (n:ZMod d)) + ∑ χ∈(Finset.univ:Finset (DirichletCharacter ℂ d)).erase 1,χ (a:ZMod d)⁻¹ * ∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χ (n:ZMod d):=by
   rw[← Finset.add_sum_erase _ _ (Finset.mem_univ (1:DirichletCharacter ℂ d))];congr 1;have hunit:IsUnit (a:ZMod d)⁻¹:=by
    obtain ⟨u,hu⟩:=(ZMod.isUnit_iff_coprime a d).mpr ha;rw[← hu,ZMod.inv_coe_unit];exact (u⁻¹).isUnit
   rw[MulChar.one_apply hunit,one_mul]
  have hsub_eq:ph*S_ap-S_pr = (∑ χ∈(Finset.univ:Finset (DirichletCharacter ℂ d)).erase 1,χ (a:ZMod d)⁻¹ * ∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χ (n:ZMod d)).re:=by
   have hre:=congrArg Complex.re horth;rw[hre_lhs,hsplit,Complex.add_re] at hre;dsimp [S_pr];linarith only[hre]
  rw[hsub_eq];refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  calc ∑ χ∈(Finset.univ:Finset (DirichletCharacter ℂ d)).erase 1, ‖χ (a:ZMod d)⁻¹*∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χ (n:ZMod d)‖ ≤ ∑ χ∈(Finset.univ:Finset (DirichletCharacter ℂ d)).erase 1, √x*chiTermP x c χ.conductor (TH χ) (PN χ):=by
        refine Finset.sum_le_sum fun χ hχ=>?_
        rw[norm_mul];have h1:‖χ (a:ZMod d)⁻¹‖≤1:=χ.norm_le_one _;have h2:=hnonprinc_bnd y hy_lo hy_hi χ (Finset.ne_of_mem_erase hχ)
        calc ‖χ (a:ZMod d)⁻¹‖*_≤1*_:=mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _=_:=one_mul _
      _≤√x*chiTermP x c χ.conductor (TH χ) (PN χ):=h2
   _=√x*S_np:=by rw[← Finset.mul_sum]
 have hpr_err_le:∀ y:ℝ,x*rexp (-δ)≤y→y≤x*rexp δ → √y*((1+δ^2/32)*zetaTailPart2 14 U+(1+δ^2/8)*(zetaSumPart3 U+0.002)) + 8*rexp δ/δ+1+(d.primeFactors.card:ℝ)*Real.log (rexp δ*y) ≤ √x*zetaTerm x c:=by
  intro y hy_lo hy_hi;have hy2:2≤y:=by
   have h1:1-δ≤rexp (-δ):=by linarith only[Real.add_one_le_exp (-δ)]
   nlinarith only[h1,hδ_small,hy_lo,hx]
  have hsum_nn:0≤(1+δ^2/32)*zetaTailPart2 14 U+(1+δ^2/8)*(zetaSumPart3 U+0.002):=by
   have hp2_nn:=zetaTailPart2_nonneg hU_ge;have hp3_nn:=zetaSumPart3_nonneg hU_ge;positivity
  have hsq_bnd:√y*((1+δ^2/32)*zetaTailPart2 14 U + (1+δ^2/8)*(zetaSumPart3 U+0.002)) ≤ √x*rexp (δ/2)*((1+δ^2/32)*zetaTailPart2 14 U + (1+δ^2/8)*(zetaSumPart3 U+0.002)) := mul_le_mul_of_nonneg_right (hsqy_le y hy_hi) hsum_nn;have heuler2:(d.primeFactors.card:ℝ)*Real.log (rexp δ*y)≤2*(Real.log x+2*δ) := mul_le_mul hω (hlog_expy y hy_lo hy_hi) (Real.log_nonneg (by nlinarith only[hy2,Real.one_le_exp hδ0.le])) (by norm_num)
  have hzeta_eq:√x*zetaTerm x c = √x*rexp (δ/2)*((1+δ^2/32)*zetaTailPart2 14 U + (1+δ^2/8)*(zetaSumPart3 U+0.002)) + 8*rexp δ/δ+1+2*(Real.log x+2*δ):=by
   unfold zetaTerm;dsimp only[δ,U];field_simp[hc0.ne',hsx_pos.ne'];ring
  rw[hzeta_eq];linarith only[hsq_bnd,heuler2]
 obtain ⟨hsand_lo,hsand_hi⟩:=smoothPhi_ap_sandwich (by linarith only[hx]:(2:ℝ)≤x) hδ0 d a
 have hy_lo_le_hi:x*rexp (-δ)≤x*rexp δ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only[hδ0])) hx0.le
 have hpr_lo:=(smooth_principal_sharp_bounds hGRH hd3 (by linarith only[hx]) hδ_lo hδ_hi le_rfl hy_lo_le_hi).1
 have hpr_hi:=(smooth_principal_sharp_bounds hGRH hd3 (by linarith only[hx]) hδ_lo hδ_hi hy_lo_le_hi le_rfl).2
 have hpr_err_lo:=hpr_err_le (x*rexp (-δ)) le_rfl hy_lo_le_hi;have hpr_err_hi:=hpr_err_le (x*rexp δ) hy_lo_le_hi le_rfl;have horth_lo:=horth_diff (x*rexp (-δ)) le_rfl hy_lo_le_hi;have horth_hi:=horth_diff (x*rexp δ) hy_lo_le_hi le_rfl;have hsinh_ge1:1≤((rexp (δ/2)-rexp (-(δ/2)))/δ)^2:=by
  have h:=sinh_div_sq_ge_one (show 0<δ/2 by linarith only[hδ0])
  simpa[show 2*(δ/2)=δ by ring] using h
 have hsinh_le:((rexp (δ/2)-rexp (-(δ/2)))/δ)^2≤1+δ^2/8:=by
  have h:=sinh_div_sq_le (show 0<δ/2 by linarith only[hδ0]) (by linarith only[hδ_small])
  simpa[show 2*(δ/2)=δ by ring,show (δ/2)^2/2=δ^2/8 by ring] using h
 have hexp_ub:rexp δ≤1+δ+δ^2:=by
  linarith only[exp_sub_one_le_of_nonneg_le_half hδ0.le (by linarith only[hδ_small]:δ≤1/2)]
 have hshift_hi:(x*rexp δ)*((rexp (δ/2)-rexp (-(δ/2)))/δ)^2-x ≤ ((c:ℝ)+2*(c:ℝ)^2/√x)*√x:=by
  have hprod:rexp δ*((rexp (δ/2)-rexp (-(δ/2)))/δ)^2≤1+δ+2*δ^2:=by
   have h1:rexp δ*((rexp (δ/2)-rexp (-(δ/2)))/δ)^2≤(1+δ+δ^2)*(1+δ^2/8) := mul_le_mul hexp_ub hsinh_le (by positivity) (by positivity)
   have hδ3:δ^3≤δ^2:=by nlinarith only[hδ0,hδ_small]
   have hδ4:δ^4≤δ^2:=by nlinarith only[hδ0,hδ_small,hδ3]
   nlinarith only[h1,hδ0,hδ_small,hδ3,hδ4]
  have hdx:(δ+2*δ^2)*x=((c:ℝ)+2*(c:ℝ)^2/√x)*√x:=by
   dsimp [δ];have hsq:√x*√x=x:=Real.mul_self_sqrt hx0.le;field_simp[hsx_pos.ne'];nlinarith only[hsq]
  have hxm:x*(rexp δ*((rexp (δ/2)-rexp (-(δ/2)))/δ)^2)≤x*(1+δ+2*δ^2) := mul_le_mul_of_nonneg_left hprod hx0.le;rw[mul_assoc];linarith only[hxm,hdx]
 have hshift_lo:x-(x*rexp (-δ))*((rexp (δ/2)-rexp (-(δ/2)))/δ)^2 ≤ ((c:ℝ)+2*(c:ℝ)^2/√x)*√x:=by
  have h1:x*rexp (-δ)≤(x*rexp (-δ))*((rexp (δ/2)-rexp (-(δ/2)))/δ)^2 := le_mul_of_one_le_right (by positivity) hsinh_ge1
  have h2:x-x*rexp (-δ)≤δ*x:=by
   have h3:=one_sub_exp_neg_le_of_nonneg (u:=δ);nlinarith only[h3,hx0]
  have hdx:δ*x=(c:ℝ)*√x:=by
   dsimp [δ];have hsq:√x*√x=x:=Real.mul_self_sqrt hx0.le;field_simp[hsx_pos.ne'];nlinarith only[hsq]
  have hpos2:0≤(2*(c:ℝ)^2/√x)*√x:=by positivity
  linarith only[h1,h2,hdx,hpos2]
 have habs_ph:|ph*psiAP x d a-x| ≤ (((c:ℝ)+2*(c:ℝ)^2/√x)+zetaTerm x c+S_np)*√x:=by
  have hhi_psi:ph*psiAP x d a-x ≤ (((c:ℝ)+2*(c:ℝ)^2/√x)+zetaTerm x c+S_np)*√x:=by
   have h1:ph*psiAP x d a≤ph*_:=mul_le_mul_of_nonneg_left hsand_hi hph_pos.le;have h2:=(abs_le.mp horth_hi).2;have heu_nn:0≤(d.primeFactors.card:ℝ)*Real.log (rexp δ*(x*rexp δ)):=by
    have he1:1≤rexp δ:=Real.one_le_exp hδ0.le;have hxe:1≤x*rexp δ:=by nlinarith only[hx,he1]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by nlinarith only[hxe,he1]))
   dsimp only[U] at hpr_err_hi;linarith only[h1,h2,hpr_hi,hpr_err_hi,hshift_hi,heu_nn]
  have hlo_psi:x-ph*psiAP x d a ≤ (((c:ℝ)+2*(c:ℝ)^2/√x)+zetaTerm x c+S_np)*√x:=by
   have h1:ph*_≤ph*psiAP x d a:=mul_le_mul_of_nonneg_left hsand_lo hph_pos.le;have h2:=(abs_le.mp horth_lo).1;dsimp only[U] at hpr_err_lo;linarith only[h1,h2,hpr_lo,hpr_err_lo,hshift_lo]
  rw[abs_le];constructor<;>linarith only[hhi_psi,hlo_psi]
 have hdiv:|psiAP x d a-x/ph|/√x=|ph*psiAP x d a-x|/(ph*√x):=by
  have heq:psiAP x d a-x/ph=(ph*psiAP x d a-x)/ph:=by field_simp[hph_pos.ne']
  rw[heq,abs_div,abs_of_pos hph_pos,div_div]
 rw[hdiv];have hrhs_eq : ((((c:ℝ)+2*(c:ℝ)^2/√x)+zetaTerm x c+S_np)*√x)/(ph*√x) = (((c:ℝ)+2*(c:ℝ)^2/√x)+zetaTerm x c+S_np)/ph:=by
  field_simp[hph_pos.ne',hsx_pos.ne']
 rw[← hrhs_eq];exact div_le_div_of_nonneg_right habs_ph (by positivity)
noncomputable def zetaTermBox (A B c:ℕ):ℝ := let sA_lo:ℝ:=(Nat.sqrt A:ℝ)
 let logA_lo:ℝ:=(logLo A:ℝ)/1000000;let logB_hi:ℝ:=(logHi B:ℝ)/1000000;let logc_lo:ℝ:=(logLo c:ℝ)/1000000;let logc_hi:ℝ:=(logHi c:ℝ)/1000000;let log14_lo:ℝ:=(logLo 14:ℝ)/1000000;let log14_hi:ℝ:=(logHi 14:ℝ)/1000000;let d_hi:ℝ:=(c:ℝ)/sA_lo;let exp_d:ℝ:=1+d_hi+d_hi^2;let exp_dh:ℝ:=1+d_hi/2+(d_hi/2)^2;let logU_hi:ℝ:=0.693148+logB_hi/2-logc_lo;let logU_lo:ℝ:=0.693147+logA_lo/2-logc_hi;let U_lo:ℝ:=2*sA_lo/(c:ℝ);let p2:ℝ:=(1/3.1415)*((-2.8377)*(logU_lo-log14_hi) + (logU_hi^2-log14_lo^2)/2) + 11.75/14+0.4*(1+log14_hi)/14;let p3:ℝ:=(3/(2*3.1415))*(-2.8377+logU_hi+0.5) + (11.75+0.4*(logU_hi+1/3))/U_lo;exp_dh*((1+d_hi^2/32)*p2+(1+d_hi^2/8)*(p3+0.002)) + 8*exp_d/(c:ℝ)+(1+2*(logB_hi+2*d_hi))/sA_lo
noncomputable def chiTermBox (A B c q pT:ℕ):ℝ := let sA_lo:ℝ:=(Nat.sqrt A:ℝ)
 let logA_lo:ℝ:=(logLo A:ℝ)/1000000;let logB_hi:ℝ:=(logHi B:ℝ)/1000000;let logQ_hi:ℝ:=(logHi q:ℝ)/1000000;let logc_lo:ℝ:=(logLo c:ℝ)/1000000;let logc_hi:ℝ:=(logHi c:ℝ)/1000000;let logT_lo:ℝ:=((logLo pT:ℝ)-(logHi 10:ℝ))/1000000;let logT_hi:ℝ:=((logHi pT:ℝ)-(logLo 10:ℝ))/1000000;let T0:ℝ:=(pT:ℝ)/10;let d_hi:ℝ:=(c:ℝ)/sA_lo;let exp_dh:ℝ:=1+d_hi/2+(d_hi/2)^2;let logU_hi:ℝ:=0.693148+logB_hi/2-logc_lo;let logU_lo:ℝ:=0.693147+logA_lo/2-logc_hi;let U_lo:ℝ:=2*sA_lo/(c:ℝ);let p2:ℝ:=(1/3.1415)*((logQ_hi-2.8377)*(logU_lo-logT_hi) + (logU_hi^2-logT_lo^2)/2) + (0.35*logQ_hi+6.5)/T0+0.35*(1+logT_hi)/T0;let p3:ℝ:=(3/(2*3.1415))*(logQ_hi-2.8377+logU_hi+0.5) + (0.35*logQ_hi+6.5+0.35*(logU_hi+1/3))/U_lo;exp_dh*((1+d_hi^2/32)*p2+(1+d_hi^2/8)*(p3+0.002)) + ((3/2:ℝ)*(2.62*logQ_hi+11.78)+0.012+7*(logB_hi+2*d_hi))/sA_lo
lemma logHi_le_28377 {q:ℕ} (hq2:2≤q) (hq10:q≤16) : (logHi q:ℝ)/1000000≤2.8377:=by
 interval_cases q<;>norm_num[logHi]
lemma zetaTerm_le_box {A B c:ℕ} {x:ℝ} (hA:300000000000≤A) (hAx:(A:ℝ)≤x) (hxB:x≤(B:ℝ)) (hc2:2≤c) (hc32:c≤32) : zetaTerm x c≤zetaTermBox A B c:=by
 unfold zetaTerm zetaTermBox;set sA_lo:ℝ:=(Nat.sqrt A:ℝ);set logA_lo:ℝ:=(logLo A:ℝ)/1000000;set logB_hi:ℝ:=(logHi B:ℝ)/1000000;set logc_lo:ℝ:=(logLo c:ℝ)/1000000;set logc_hi:ℝ:=(logHi c:ℝ)/1000000;set log14_lo:ℝ:=(logLo 14:ℝ)/1000000;set log14_hi:ℝ:=(logHi 14:ℝ)/1000000;set δ:ℝ:=(c:ℝ)/√x;set U:ℝ:=2/δ;set d_hi:ℝ:=(c:ℝ)/sA_lo;set exp_d:ℝ:=1+d_hi+d_hi^2;set exp_dh:ℝ:=1+d_hi/2+(d_hi/2)^2;set logU_hi:ℝ:=0.693148+logB_hi/2-logc_lo;set logU_lo:ℝ:=0.693147+logA_lo/2-logc_hi;set U_lo:ℝ:=2*sA_lo/(c:ℝ);have hApos:(0:ℝ)<(A:ℝ):=by exact_mod_cast (by omega:0<A)
 have hx3e11:(300000000000:ℝ)≤x:=(by exact_mod_cast hA:(300000000000:ℝ)≤(A:ℝ)).trans hAx
 have hx0:0<x:=by linarith only[hx3e11]
 have hsA_ge:(547722:ℝ) ≤ sA_lo:=by
  dsimp [sA_lo];exact_mod_cast Nat.le_sqrt.mpr (by omega)
 have hsA_pos:0<sA_lo:=by linarith only[hsA_ge]
 have hsx_ge_sA:sA_lo≤√x:=(isqrt_le_sqrt A).trans (Real.sqrt_le_sqrt hAx);have hsx_pos:0<√x:=lt_of_lt_of_le hsA_pos hsx_ge_sA;have hAB:A≤B:=by
  have:(A:ℝ)≤(B:ℝ):=hAx.trans hxB;exact_mod_cast this
 have hlogx_lo:logA_lo≤Real.log x := (logLo_le_log_le_logHi (by omega:1≤A)).1.trans (Real.log_le_log hApos hAx)
 have hlogx_hi:Real.log x≤logB_hi := (Real.log_le_log hx0 hxB).trans (logLo_le_log_le_logHi (by omega:1≤B)).2
 have hlogx_pos:0<Real.log x:=Real.log_pos (by linarith only[hx3e11])
 have hlogc_lo:logc_lo≤Real.log (c:ℝ):=(logLo_le_log_le_logHi (by omega:1≤c)).1
 have hlogc_hi:Real.log (c:ℝ)≤logc_hi:=(logLo_le_log_le_logHi (by omega:1≤c)).2
 have hlog14_lo:log14_lo≤Real.log 14:=by simpa using (logLo_le_log_le_logHi (by norm_num:1≤14)).1
 have hlog14_hi:Real.log 14≤log14_hi:=by simpa using (logLo_le_log_le_logHi (by norm_num:1≤14)).2
 have hlog14_lo_nn:0≤log14_lo:=by dsimp [log14_lo];norm_num[logLo]
 have hc0:(0:ℝ)<(c:ℝ):=by exact_mod_cast (by omega:0<c)
 have hc32R:(c:ℝ)≤32:=by exact_mod_cast hc32
 have hδ0:0<δ:=div_pos hc0 hsx_pos;have hδ_le:δ≤d_hi:=div_le_div_of_nonneg_left hc0.le hsA_pos hsx_ge_sA;have hδ_half:δ≤1/2:=by
  dsimp [δ];rw[div_le_iff₀ hsx_pos];linarith only[hsA_ge,hsx_ge_sA,hc32R]
 have hexp_d_le:rexp δ≤exp_d:=by
  have h1:=exp_sub_one_le_of_nonneg_le_half hδ0.le hδ_half;dsimp [exp_d];nlinarith only[h1,hδ0,hδ_le]
 have hexp_dh_le:rexp (δ/2)≤exp_dh:=by
  have h1:=exp_sub_one_le_of_nonneg_le_half (by linarith only[hδ0]:0≤δ/2) (by linarith only[hδ_half]:δ/2≤1/2)
  dsimp [exp_dh];nlinarith only[h1,hδ0,hδ_le]
 have hU_eq:U=2*√x/(c:ℝ):=by dsimp [U,δ];field_simp[hc0.ne',hsx_pos.ne']
 have hU_ge20k:(20000:ℝ)≤U:=by
  rw[hU_eq,le_div_iff₀ hc0];linarith only[hsA_ge,hsx_ge_sA,hc32R]
 have hU_lo_le:U_lo≤U:=by rw[hU_eq];dsimp [U_lo];gcongr
 have hU_lo_pos:0<U_lo:=by dsimp [U_lo];positivity
 have hlogU_eq:Real.log U=Real.log 2+Real.log x/2-Real.log (c:ℝ):=by
  rw[hU_eq,Real.log_div (by positivity) hc0.ne',Real.log_mul (by norm_num) hsx_pos.ne',Real.log_sqrt hx0.le]
 have hl2_lo:(0.693147:ℝ)≤Real.log 2:=by linarith only[Real.log_two_gt_d9]
 have hl2_hi:Real.log 2≤(0.693148:ℝ):=by linarith only[Real.log_two_lt_d9]
 have hlogU_le:Real.log U≤logU_hi:=by dsimp [logU_hi];linarith only[hlogU_eq,hl2_hi,hlogx_hi,hlogc_lo]
 have hlogU_ge:logU_lo≤Real.log U:=by dsimp [logU_lo];linarith only[hlogU_eq,hl2_lo,hlogx_lo,hlogc_hi]
 have hpi_lo:(3.1415:ℝ)≤π:=Real.pi_gt_d4.le;have hK_lo:(2.8377:ℝ)≤Real.log (2*π*rexp 1):=log_two_pi_e_bounds.1;have hK_hi:Real.log (2*π*rexp 1)≤3:=by linarith only[log_two_pi_e_bounds.2]
 have hlog1K:Real.log (1/(2*π*rexp 1))≤-2.8377:=by
  rw[Real.log_div one_ne_zero (by positivity),Real.log_one];linarith only[hK_lo]
 have hU20:=log_ge_nine_of_ge_20000 hU_ge20k;have hl14_hi3:Real.log 14≤3:=log_le_three_of_le_14 (by norm_num) le_rfl
 set p2:ℝ:=(1/3.1415)*((-2.8377)*(logU_lo-log14_hi)+(logU_hi^2-log14_lo^2)/2) + 11.75/14+0.4*(1+log14_hi)/14;have hp2_bnd:zetaTailPart2 14 U≤p2:=by
  unfold zetaTailPart2;dsimp [p2];have hlogU_sub_nn:0≤Real.log U-Real.log 14:=by linarith only[hU20,hl14_hi3]
  have hprod_le:Real.log (1/(2*π*rexp 1))*(Real.log U-Real.log 14) ≤ (-2.8377)*(logU_lo-log14_hi):=by
   have h1:=mul_le_mul_of_nonneg_right hlog1K hlogU_sub_nn;have h2:(-2.8377:ℝ)*(Real.log U-Real.log 14)≤(-2.8377)*(logU_lo-log14_hi):=by
    nlinarith only[hlogU_ge,hlog14_hi]
   exact h1.trans h2
  have hsq_le:((Real.log U)^2-(Real.log 14)^2)/2≤(logU_hi^2-log14_lo^2)/2:=by
   have h1:(Real.log U)^2≤logU_hi^2:=by nlinarith only[hU20,hlogU_le]
   have h2:log14_lo^2≤(Real.log 14)^2:=by nlinarith only[hlog14_lo,hlog14_lo_nn]
   linarith only[h1,h2]
  have hbr_le:Real.log (1/(2*π*rexp 1))*(Real.log U-Real.log 14) + ((Real.log U)^2-(Real.log 14)^2)/2 ≤ (-2.8377)*(logU_lo-log14_hi)+(logU_hi^2-log14_lo^2)/2:=by linarith only[hprod_le,hsq_le]
  have hbr_nn:0≤(-2.8377)*(logU_lo-log14_hi)+(logU_hi^2-log14_lo^2)/2:=by
   have hdiv:-3≤Real.log (1/(2*π*rexp 1)):=by
    rw[Real.log_div one_ne_zero (by positivity),Real.log_one];linarith only[hK_hi]
   have hm:=mul_le_mul_of_nonneg_right hdiv hlogU_sub_nn;have hl14_lo2:=log_ge_two_of_ge_14;nlinarith only[hU20,hl14_lo2,hl14_hi3,hm,hbr_le]
  have hinv_pi:1/π≤1/(3.1415:ℝ):=one_div_le_one_div_of_le (by norm_num) hpi_lo
  have hfirst:(1/π)*(Real.log (1/(2*π*rexp 1))*(Real.log U-Real.log 14) + ((Real.log U)^2-(Real.log 14)^2)/2) ≤ (1/3.1415)*((-2.8377)*(logU_lo-log14_hi)+(logU_hi^2-log14_lo^2)/2):=by
   calc (1/π)*_≤(1/π)*((-2.8377)*(logU_lo-log14_hi)+(logU_hi^2-log14_lo^2)/2) := mul_le_mul_of_nonneg_left hbr_le (by positivity)
    _≤(1/3.1415)*_:=mul_le_mul_of_nonneg_right hinv_pi hbr_nn
  linarith only[hfirst,hlog14_hi]
 set p3:ℝ:=(3/(2*3.1415))*(-2.8377+logU_hi+0.5)+(11.75+0.4*(logU_hi+1/3))/U_lo;have hp3_bnd:zetaSumPart3 U≤p3:=by
  unfold zetaSumPart3;dsimp [p3];have harg_le:Real.log (1/(2*π*rexp 1))+Real.log U+1/2≤-2.8377+logU_hi+0.5:=by
   linarith only[hlog1K,hlogU_le]
  have harg_nn:0≤-2.8377+logU_hi+0.5:=by linarith only[hU20,hlogU_le]
  have h1:(3/(2*π))*(Real.log (1/(2*π*rexp 1))+Real.log U+1/2) ≤ (3/(2*3.1415))*(-2.8377+logU_hi+0.5):=by
   have hpi3:3/(2*π)≤3/(2*3.1415) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only[hpi_lo])
   calc (3/(2*π))*_≤(3/(2*π))*(-2.8377+logU_hi+0.5) := mul_le_mul_of_nonneg_left harg_le (by positivity)
    _≤_:=mul_le_mul_of_nonneg_right hpi3 harg_nn
  have h2:(11.75+0.4*(Real.log U+1/3))/U≤(11.75+0.4*(logU_hi+1/3))/U_lo := div_le_div₀ (by linarith only[hU20,hlogU_le]) (by linarith only[hlogU_le]) hU_lo_pos hU_lo_le
  linarith only[h1,h2]
 have hp2_nn:0≤p2:=(zetaTailPart2_nonneg hU_ge20k).trans hp2_bnd;have hp3_nn:0≤p3+0.002:=by linarith only[zetaSumPart3_nonneg hU_ge20k,hp3_bnd]
 have hmain:rexp (δ/2)*((1+δ^2/32)*zetaTailPart2 14 U+(1+δ^2/8)*(zetaSumPart3 U+0.002)) ≤ exp_dh*((1+d_hi^2/32)*p2+(1+d_hi^2/8)*(p3+0.002)):=by
  have hsq:δ^2≤d_hi^2:=pow_le_pow_left₀ hδ0.le hδ_le 2;have h1:(1+δ^2/32)*zetaTailPart2 14 U≤(1+d_hi^2/32)*p2 := (mul_le_mul_of_nonneg_left hp2_bnd (by positivity)).trans (mul_le_mul_of_nonneg_right (by linarith only[hsq]) hp2_nn)
  have h2:(1+δ^2/8)*(zetaSumPart3 U+0.002)≤(1+d_hi^2/8)*(p3+0.002) := (mul_le_mul_of_nonneg_left (by linarith only[hp3_bnd]) (by positivity)).trans (mul_le_mul_of_nonneg_right (by linarith only[hsq]) hp3_nn)
  calc rexp (δ/2)*_≤rexp (δ/2)*((1+d_hi^2/32)*p2+(1+d_hi^2/8)*(p3+0.002)) := mul_le_mul_of_nonneg_left (by linarith only[h1,h2]) (Real.exp_pos _).le
   _≤exp_dh*_:=mul_le_mul_of_nonneg_right hexp_dh_le (by positivity)
 have h8:8*rexp δ/(c:ℝ)≤8*exp_d/(c:ℝ) := div_le_div_of_nonneg_right (by linarith only[hexp_d_le]) hc0.le
 have htail:(1+2*(Real.log x+2*δ))/√x≤(1+2*(logB_hi+2*d_hi))/sA_lo := div_le_div₀ (by linarith only[hlogx_pos,hlogx_hi,hδ0,hδ_le]) (by linarith only[hlogx_hi,hδ_le]) hsA_pos hsx_ge_sA
 exact add_le_add (add_le_add hmain h8) htail
set_option maxHeartbeats 400000 in
lemma chiTerm_le_box {A B c q pT:ℕ} {x:ℝ} (hA:300000000000≤A) (hAx:(A:ℝ)≤x) (hxB:x≤(B:ℝ)) (hc2:2≤c) (hc32:c≤32) (hq2:2≤q) (hq10:q≤16) (hpT20:20≤pT) (hpT80:pT≤80) (hpT_lo:logHi 10≤logLo pT) : chiTerm x c q ((pT:ℝ)/10)≤chiTermBox A B c q pT:=by
 unfold chiTerm chiTermBox;set sA_lo:ℝ:=(Nat.sqrt A:ℝ);set logA_lo:ℝ:=(logLo A:ℝ)/1000000;set logB_hi:ℝ:=(logHi B:ℝ)/1000000;set logQ_hi:ℝ:=(logHi q:ℝ)/1000000;set logc_lo:ℝ:=(logLo c:ℝ)/1000000;set logc_hi:ℝ:=(logHi c:ℝ)/1000000;set logT_lo:ℝ:=((logLo pT:ℝ)-(logHi 10:ℝ))/1000000;set logT_hi:ℝ:=((logHi pT:ℝ)-(logLo 10:ℝ))/1000000;set T0:ℝ:=(pT:ℝ)/10;set δ:ℝ:=(c:ℝ)/√x;set U:ℝ:=2/δ;set d_hi:ℝ:=(c:ℝ)/sA_lo;set exp_dh:ℝ:=1+d_hi/2+(d_hi/2)^2;set logU_hi:ℝ:=0.693148+logB_hi/2-logc_lo;set logU_lo:ℝ:=0.693147+logA_lo/2-logc_hi;set U_lo:ℝ:=2*sA_lo/(c:ℝ);have hApos:(0:ℝ)<(A:ℝ):=by exact_mod_cast (by omega:0<A)
 have hx3e11:(300000000000:ℝ)≤x:=(by exact_mod_cast hA:(300000000000:ℝ)≤(A:ℝ)).trans hAx
 have hx0:0<x:=by linarith only[hx3e11]
 have hsA_ge:(547722:ℝ) ≤ sA_lo:=by
  dsimp [sA_lo];exact_mod_cast Nat.le_sqrt.mpr (by omega)
 have hsA_pos:0<sA_lo:=by linarith only[hsA_ge]
 have hsx_ge_sA:sA_lo≤√x:=(isqrt_le_sqrt A).trans (Real.sqrt_le_sqrt hAx);have hsx_pos:0<√x:=lt_of_lt_of_le hsA_pos hsx_ge_sA;have hAB:A≤B:=by
  have:(A:ℝ)≤(B:ℝ):=hAx.trans hxB;exact_mod_cast this
 have hlogx_lo:logA_lo≤Real.log x := (logLo_le_log_le_logHi (by omega:1≤A)).1.trans (Real.log_le_log hApos hAx)
 have hlogx_hi:Real.log x≤logB_hi := (Real.log_le_log hx0 hxB).trans (logLo_le_log_le_logHi (by omega:1≤B)).2
 have hlogx_pos:0<Real.log x:=Real.log_pos (by linarith only[hx3e11])
 have hlogc_lo:logc_lo≤Real.log (c:ℝ):=(logLo_le_log_le_logHi (by omega:1≤c)).1
 have hlogc_hi:Real.log (c:ℝ)≤logc_hi:=(logLo_le_log_le_logHi (by omega:1≤c)).2
 have hlogQ_hi:Real.log (q:ℝ)≤logQ_hi:=(logLo_le_log_le_logHi (by omega:1≤q)).2
 have hlogQ_lt:logQ_hi≤2.8377:=logHi_le_28377 hq2 hq10;have hq_pos:(0:ℝ)<(q:ℝ):=by exact_mod_cast (by omega:0<q)
 have hq_log_nn:0≤Real.log (q:ℝ):=Real.log_nonneg (by exact_mod_cast (by omega:1≤q))
 have hT2:(2:ℝ)≤T0:=by
  dsimp [T0];have:(20:ℝ)≤(pT:ℝ):=by exact_mod_cast hpT20
  linarith only[this]
 have hT8:T0≤8:=by
  dsimp [T0];have:(pT:ℝ)≤80:=by exact_mod_cast hpT80
  linarith only[this]
 have hT_pos:0<T0:=by linarith only[hT2]
 have hlogT_eq:Real.log T0=Real.log (pT:ℝ)-Real.log (10:ℝ):=by
  dsimp [T0];exact Real.log_div (by exact_mod_cast (by omega:pT≠0)) (by norm_num)
 have hlogT_lo:logT_lo≤Real.log T0:=by
  have h1:=(logLo_le_log_le_logHi (by omega:1≤pT)).1
  have h2:=(logLo_le_log_le_logHi (by norm_num:1≤10)).2
  rw[hlogT_eq];dsimp [logT_lo];norm_num at h2;linarith only[h1,h2]
 have hlogT_hi:Real.log T0≤logT_hi:=by
  have h1:=(logLo_le_log_le_logHi (by omega:1≤pT)).2
  have h2:=(logLo_le_log_le_logHi (by norm_num:1≤10)).1
  rw[hlogT_eq];dsimp [logT_hi];norm_num at h2;linarith only[h1,h2]
 have hlogT_lo_nn:0≤logT_lo:=by
  dsimp [logT_lo];have:(logHi 10:ℝ)≤(logLo pT:ℝ):=by exact_mod_cast hpT_lo
  linarith only[this]
 have hc0:(0:ℝ)<(c:ℝ):=by exact_mod_cast (by omega:0<c)
 have hc32R:(c:ℝ)≤32:=by exact_mod_cast hc32
 have hδ0:0<δ:=div_pos hc0 hsx_pos;have hδ_le:δ≤d_hi:=div_le_div_of_nonneg_left hc0.le hsA_pos hsx_ge_sA;have hδ_half:δ≤1/2:=by
  dsimp [δ];rw[div_le_iff₀ hsx_pos];linarith only[hsA_ge,hsx_ge_sA,hc32R]
 have hexp_dh_le:rexp (δ/2)≤exp_dh:=by
  have h1:=exp_sub_one_le_of_nonneg_le_half (by linarith only[hδ0]:0≤δ/2) (by linarith only[hδ_half]:δ/2≤1/2)
  dsimp [exp_dh];nlinarith only[h1,hδ0,hδ_le]
 have hU_eq:U=2*√x/(c:ℝ):=by dsimp [U,δ];field_simp[hc0.ne',hsx_pos.ne']
 have hU_ge20k:(20000:ℝ)≤U:=by
  rw[hU_eq,le_div_iff₀ hc0];linarith only[hsA_ge,hsx_ge_sA,hc32R]
 have hU_lo_le:U_lo≤U:=by rw[hU_eq];dsimp [U_lo];gcongr
 have hU_lo_pos:0<U_lo:=by dsimp [U_lo];positivity
 have hlogU_eq:Real.log U=Real.log 2+Real.log x/2-Real.log (c:ℝ):=by
  rw[hU_eq,Real.log_div (by positivity) hc0.ne',Real.log_mul (by norm_num) hsx_pos.ne',Real.log_sqrt hx0.le]
 have hl2_lo:(0.693147:ℝ)≤Real.log 2:=by linarith only[Real.log_two_gt_d9]
 have hl2_hi:Real.log 2≤(0.693148:ℝ):=by linarith only[Real.log_two_lt_d9]
 have hlogU_le:Real.log U≤logU_hi:=by dsimp [logU_hi];linarith only[hlogU_eq,hl2_hi,hlogx_hi,hlogc_lo]
 have hlogU_ge:logU_lo≤Real.log U:=by dsimp [logU_lo];linarith only[hlogU_eq,hl2_lo,hlogx_lo,hlogc_hi]
 have hpi_lo:(3.1415:ℝ)≤π:=Real.pi_gt_d4.le;have hK_lo:(2.8377:ℝ)≤Real.log (2*π*rexp 1):=log_two_pi_e_bounds.1;have hK_hi:Real.log (2*π*rexp 1)≤3:=by linarith only[log_two_pi_e_bounds.2]
 have hlogQ_neg:Real.log ((q:ℝ)/(2*π*rexp 1))≤logQ_hi-2.8377:=by
  rw[Real.log_div hq_pos.ne' (by positivity)];linarith only[hlogQ_hi,hK_lo]
 have hU20:=log_ge_nine_of_ge_20000 hU_ge20k;have hlT_hi3:Real.log T0≤3:=log_le_three_of_le_14 hT_pos (by linarith only[hT8])
 set p2:ℝ:=(1/3.1415)*((logQ_hi-2.8377)*(logU_lo-logT_hi)+(logU_hi^2-logT_lo^2)/2) + (0.35*logQ_hi+6.5)/T0+0.35*(1+logT_hi)/T0;have hp2_bnd:zeroTailPart2 q T0 U 0≤p2:=by
  unfold zeroTailPart2;dsimp [p2];have hlogU_sub_nn:0≤Real.log U-Real.log T0:=by linarith only[hU20,hlT_hi3]
  have hprod_le:Real.log ((q:ℝ)/(2*π*rexp 1))*(Real.log U-Real.log T0) ≤ (logQ_hi-2.8377)*(logU_lo-logT_hi):=by
   have h1:=mul_le_mul_of_nonneg_right hlogQ_neg hlogU_sub_nn;have h2:(logQ_hi-2.8377)*(Real.log U-Real.log T0)≤(logQ_hi-2.8377)*(logU_lo-logT_hi):=by
    nlinarith only[hlogQ_lt,hlogU_ge,hlogT_hi]
   exact h1.trans h2
  have hsq_le:((Real.log U)^2-(Real.log T0)^2)/2≤(logU_hi^2-logT_lo^2)/2:=by
   have h1:(Real.log U)^2≤logU_hi^2:=by nlinarith only[hU20,hlogU_le]
   have h2:logT_lo^2≤(Real.log T0)^2:=by nlinarith only[hlogT_lo,hlogT_lo_nn]
   linarith only[h1,h2]
  have hbr_le:Real.log ((q:ℝ)/(2*π*rexp 1))*(Real.log U-Real.log T0) + ((Real.log U)^2-(Real.log T0)^2)/2 ≤ (logQ_hi-2.8377)*(logU_lo-logT_hi)+(logU_hi^2-logT_lo^2)/2:=by linarith only[hprod_le,hsq_le]
  have hbr_nn:0≤(logQ_hi-2.8377)*(logU_lo-logT_hi)+(logU_hi^2-logT_lo^2)/2:=by
   have hd:-3≤Real.log ((q:ℝ)/(2*π*rexp 1)):=by
    rw[Real.log_div hq_pos.ne' (by positivity)];linarith only[hq_log_nn,hK_hi]
   have hm:=mul_le_mul_of_nonneg_right hd hlogU_sub_nn;have hlT_lo0:(0.693:ℝ)≤Real.log T0:=by
    have:=Real.log_le_log (by norm_num) hT2;linarith only[this,Real.log_two_gt_d9]
   nlinarith only[hU20,hlT_lo0,hlT_hi3,hm,hbr_le]
  have hinv_pi:1/π≤1/(3.1415:ℝ):=one_div_le_one_div_of_le (by norm_num) hpi_lo
  have hfirst:(1/π)*(Real.log ((q:ℝ)/(2*π*rexp 1))*(Real.log U-Real.log T0) + ((Real.log U)^2-(Real.log T0)^2)/2) ≤ (1/3.1415)*((logQ_hi-2.8377)*(logU_lo-logT_hi)+(logU_hi^2-logT_lo^2)/2):=by
   calc (1/π)*_≤(1/π)*((logQ_hi-2.8377)*(logU_lo-logT_hi)+(logU_hi^2-logT_lo^2)/2) := mul_le_mul_of_nonneg_left hbr_le (by positivity)
    _≤(1/3.1415)*_:=mul_le_mul_of_nonneg_right hinv_pi hbr_nn
  have hdiv1:(0.35*Real.log (q:ℝ)+6.5)/T0≤(0.35*logQ_hi+6.5)/T0 := div_le_div_of_nonneg_right (by linarith only[hlogQ_hi]) hT_pos.le
  have hdiv2:0.35*(1+Real.log T0)/T0≤0.35*(1+logT_hi)/T0 := div_le_div_of_nonneg_right (by linarith only[hlogT_hi]) hT_pos.le
  rw[zero_div,sub_zero];linarith only[hfirst,hdiv1,hdiv2]
 set p3:ℝ:=(3/(2*3.1415))*(logQ_hi-2.8377+logU_hi+0.5) + (0.35*logQ_hi+6.5+0.35*(logU_hi+1/3))/U_lo;have hp3_bnd:zeroSumPart3 q U≤p3:=by
  unfold zeroSumPart3;dsimp [p3];have harg_le:Real.log ((q:ℝ)/(2*π*rexp 1))+Real.log U+1/2 ≤ logQ_hi-2.8377+logU_hi+0.5:=by linarith only[hlogQ_neg,hlogU_le]
  have harg_nn:0≤logQ_hi-2.8377+logU_hi+0.5:=by
   have hd:-3≤Real.log ((q:ℝ)/(2*π*rexp 1)):=by
    rw[Real.log_div hq_pos.ne' (by positivity)];linarith only[hq_log_nn,hK_hi]
   linarith only[hd,hU20,harg_le]
  have h1:(3/(2*π))*(Real.log ((q:ℝ)/(2*π*rexp 1))+Real.log U+1/2) ≤ (3/(2*3.1415))*(logQ_hi-2.8377+logU_hi+0.5):=by
   have hpi3:3/(2*π)≤3/(2*3.1415) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only[hpi_lo])
   calc (3/(2*π))*_≤(3/(2*π))*(logQ_hi-2.8377+logU_hi+0.5) := mul_le_mul_of_nonneg_left harg_le (by positivity)
    _≤_:=mul_le_mul_of_nonneg_right hpi3 harg_nn
  have h2:(0.35*Real.log (q:ℝ)+6.5+0.35*(Real.log U+1/3))/U ≤ (0.35*logQ_hi+6.5+0.35*(logU_hi+1/3))/U_lo := div_le_div₀ (by linarith only[hq_log_nn,hlogQ_hi,hU20,hlogU_le]) (by linarith only[hlogQ_hi,hlogU_le]) hU_lo_pos hU_lo_le
  linarith only[h1,h2]
 have hp2_nn:0≤p2:=(zeroTailPart2_nonneg_gen hq2 hT2 hT8 hU_ge20k).trans hp2_bnd;have hp3_nn:0≤p3+0.002:=by linarith only[zeroSumPart3_nonneg_gen hq2 hU_ge20k,hp3_bnd]
 have hmain:rexp (δ/2)*((1+δ^2/32)*zeroTailPart2 q T0 U 0+(1+δ^2/8)*(zeroSumPart3 q U+0.002)) ≤ exp_dh*((1+d_hi^2/32)*p2+(1+d_hi^2/8)*(p3+0.002)):=by
  have hsq:δ^2≤d_hi^2:=pow_le_pow_left₀ hδ0.le hδ_le 2;have h1:(1+δ^2/32)*zeroTailPart2 q T0 U 0≤(1+d_hi^2/32)*p2 := (mul_le_mul_of_nonneg_left hp2_bnd (by positivity)).trans (mul_le_mul_of_nonneg_right (by linarith only[hsq]) hp2_nn)
  have h2:(1+δ^2/8)*(zeroSumPart3 q U+0.002)≤(1+d_hi^2/8)*(p3+0.002) := (mul_le_mul_of_nonneg_left (by linarith only[hp3_bnd]) (by positivity)).trans (mul_le_mul_of_nonneg_right (by linarith only[hsq]) hp3_nn)
  calc rexp (δ/2)*_≤rexp (δ/2)*((1+d_hi^2/32)*p2+(1+d_hi^2/8)*(p3+0.002)) := mul_le_mul_of_nonneg_left (by linarith only[h1,h2]) (Real.exp_pos _).le
   _≤exp_dh*_:=mul_le_mul_of_nonneg_right hexp_dh_le (by positivity)
 have htail:((3/2:ℝ)*(2.62*Real.log (q:ℝ)+11.78)+0.012+7*(Real.log x+2*δ))/√x ≤ ((3/2:ℝ)*(2.62*logQ_hi+11.78)+0.012+7*(logB_hi+2*d_hi))/sA_lo := div_le_div₀ (by linarith only[hq_log_nn,hlogQ_hi,hlogx_pos,hlogx_hi,hδ0,hδ_le]) (by linarith only[hlogQ_hi,hlogx_hi,hδ_le]) hsA_pos hsx_ge_sA
 exact add_le_add hmain htail
end ModSixteenRoute

namespace ModSixteenAnalyticTail
open ModSixteenRoute Conjectures.Goldbach.GmUnsmoothPsiApAux
noncomputable def okBox (A B c φ:ℕ) (S:ℝ):Prop := (((c:ℝ)+2*(c:ℝ)^2/(Nat.sqrt A:ℝ))+zetaTermBox A B c+S)/(φ:ℝ) ≤ (Nat.sqrt A:ℝ)/(840*((logHi B:ℝ)/1000000))
end ModSixteenAnalyticTail

end
