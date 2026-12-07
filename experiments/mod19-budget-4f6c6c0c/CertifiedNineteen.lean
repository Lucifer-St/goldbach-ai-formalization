import MassNineteen
import BoxesNineteen
noncomputable section
namespace ModNineteenCertified
open Classical Real Complex Finset RootsNineteen BoxesNineteen MassNineteen SharpNineteen
open Conjectures.Goldbach.GmUnsmoothPsiApAux ModSixteenRoute ModSixteenAnalyticTail
def reserveBox (A B c φ:ℕ) (S:ℝ):Prop :=
  (((c:ℝ)+2*(c:ℝ)^2/(Nat.sqrt A:ℝ))+zetaTermBox A B c+S)/(φ:ℝ)+0.07 ≤ (Nat.sqrt A:ℝ)/(840*((logHi B:ℝ)/1000000))
theorem from_sum_margin (hGRH:GRHHyp) {d a c A B φ:ℕ} [NeZero d] (hd3:3≤d) (hd19:d≤19) (hpf:d.primeFactors.card≤2) (ha:Nat.Coprime a d) (hc2:2≤c) (hc32:c≤32) (hA:300000000000≤A) (hφ:d.totient=φ) (TH PN:DirichletCharacter ℂ d→ℝ) (hT2:∀ χ,2≤TH χ) (hT8:∀ χ,TH χ≤8) (hPN:∀ χ,0≤PN χ) (hlow:∀ χ:DirichletCharacter ℂ d,χ≠1→∀ Z:Finset ℂ,∀ _:NeZero χ.conductor, (∀ s:ℂ,s∈Z↔0<s.re∧s.re<1∧|s.im|≤TH χ ∧ DirichletCharacter.LFunction χ.primitiveCharacter s=0) → ∑ z∈Z,(analyticOrderNatAt (DirichletCharacter.LFunction χ.primitiveCharacter) z:ℝ)/‖z‖ ≤ PN χ) {S_box:ℝ} (hsum_le:∀ x:ℝ,(A:ℝ)≤x→x≤(B:ℝ) → (∑ χ∈(Finset.univ:Finset (DirichletCharacter ℂ d)).erase 1, chiTermP x c χ.conductor (TH χ) (PN χ))≤S_box) (hnum:(((c:ℝ)+2*(c:ℝ)^2/(Nat.sqrt A:ℝ))+zetaTermBox A B c+S_box)/(φ:ℝ)+0.07 ≤ (Nat.sqrt A:ℝ)/(840*((logHi B:ℝ)/1000000))) : ∀ n:ℕ,A≤n→n≤B → |∑ m∈Finset.range (n+1) with m % d=a % d,ArithmeticFunction.vonMangoldt m - (n:ℝ)/(φ:ℝ)|+0.07*√(n:ℝ)≤(n:ℝ)/(840*Real.log (n:ℝ)):=by
 intro n hxA hxB;subst hφ;rw[← psiAP_nat_eq_range];set x:ℝ:=(n:ℝ);have hxA_R:(A:ℝ)≤x:=by dsimp [x];exact_mod_cast hxA
 have hxB_R:x≤(B:ℝ):=by dsimp [x];exact_mod_cast hxB
 have hx3e11:(300000000000:ℝ)≤x := (by exact_mod_cast hA:(300000000000:ℝ)≤(A:ℝ)).trans hxA_R
 have hx0:0<x:=by linarith only[hx3e11]
 have hsA_ge:(547722:ℝ)≤(Nat.sqrt A:ℝ):=by exact_mod_cast Nat.le_sqrt.mpr (by omega)
 have hsA_pos:(0:ℝ)<(Nat.sqrt A:ℝ):=by linarith only[hsA_ge]
 have hsx_ge_sA:(Nat.sqrt A:ℝ)≤√x := (isqrt_le_sqrt A).trans (Real.sqrt_le_sqrt hxA_R);have hsx_pos:0<√x:=lt_of_lt_of_le hsA_pos hsx_ge_sA;have hlogx_hi:Real.log x≤(logHi B:ℝ)/1000000 := (Real.log_le_log hx0 hxB_R).trans (logLo_le_log_le_logHi (by omega:1≤B)).2
 have hlogx_pos:0<Real.log x:=Real.log_pos (by linarith only[hx3e11])
 suffices hdiv:|psiAP x d a-x/(d.totient:ℝ)|/√x+0.07 ≤ √x/(840*Real.log x) by
  have hmul:=mul_le_mul_of_nonneg_right hdiv hsx_pos.le;rw[add_mul,div_mul_cancel₀ _ hsx_pos.ne'] at hmul;refine hmul.trans_eq ?_;have hsq:√x*√x=x:=Real.mul_self_sqrt hx0.le;field_simp[hlogx_pos.ne'];nlinarith only[hsq]
 have hcore:=psi19 hGRH hd3 hd19 hpf ha hc2 hc32 hx3e11 TH PN hT2 hT8 hPN hlow;dsimp only at hcore;have hph_pos:(0:ℝ)<(d.totient:ℝ):=by
  have:=totient_ge_two_of_three_le hd3;exact_mod_cast (by omega:0<d.totient)
 have hsh:(c:ℝ)+2*(c:ℝ)^2/√x ≤ (c:ℝ)+2*(c:ℝ)^2/(Nat.sqrt A:ℝ):=by
  have h1:2*(c:ℝ)^2/√x≤2*(c:ℝ)^2/(Nat.sqrt A:ℝ) := div_le_div_of_nonneg_left (by positivity) hsA_pos hsx_ge_sA
  linarith only[h1]
 have hz:=zetaTerm_le_box hA hxA_R hxB_R hc2 hc32;have hs:=hsum_le x hxA_R hxB_R;have hcomb:(((c:ℝ)+2*(c:ℝ)^2/√x)+zetaTerm x c + ∑ χ∈(Finset.univ:Finset (DirichletCharacter ℂ d)).erase 1, chiTermP x c χ.conductor (TH χ) (PN χ))/(d.totient:ℝ) ≤ (((c:ℝ)+2*(c:ℝ)^2/(Nat.sqrt A:ℝ))+zetaTermBox A B c+S_box) / (d.totient:ℝ) := div_le_div_of_nonneg_right (by linarith only[hsh,hz,hs]) hph_pos.le
 have htgt:(Nat.sqrt A:ℝ)/(840*((logHi B:ℝ)/1000000)) ≤ √x/(840*Real.log x) := div_le_div₀ (Real.sqrt_nonneg x) hsx_ge_sA (by positivity) (by linarith only[hlogx_hi])
 linarith only[hcore,hcomb,hnum,htgt]
end ModNineteenCertified
end
noncomputable section
namespace ModNineteenCertified
open Real Complex Finset RootsNineteen BoxesNineteen MassNineteen SharpNineteen Conjectures.Goldbach.GmUnsmoothPsiApAux ModSixteenRoute ModSixteenAnalyticTail
theorem checked_box {A B : ℕ} (start : 300000000000≤A) (budget : reserveBox A B 32 18 (box A B 19 17 79))
    (a n : ℕ) (ha : a.Coprime 19) (lo : A≤n) (hi : n≤B) :
    |∑ m∈Finset.range (n+1) with m % 19=a % 19,ArithmeticFunction.vonMangoldt m - (n:ℝ)/18|+0.07*√(n:ℝ)≤(n:ℝ)/(840*Real.log (n:ℝ)) := by
  have pf : (Nat.primeFactors 19).card≤2 := by rw [Nat.Prime.primeFactors (by decide : Nat.Prime 19)];decide
  have card : ((univ:Finset Ch).erase 1).card=17 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,←Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity];decide
  exact from_sum_margin LFunction_ne_zero_of_half_lt_re (d:=19) (a:=a) (c:=32) (A:=A) (B:=B) (φ:=18)
    (by decide) (by decide) pf ha (by decide) (by decide) start (by decide)
    (fun _=>2) (fun χ=>fee (label χ)) (fun _=>le_rfl) (fun _=>by norm_num) (fun χ=>fee_nn _)
    (hlow LFunction_ne_zero_of_half_lt_re) (fun x l u=>by convert sum_box (K:=17) (P:=79) (by decide) (by decide) start x l u (fun χ=>fee (label χ)) (fun _ h=>cond h) card (fun χ=>fee_nn (label χ)) total using 1; exact Finset.sum_congr (Finset.ext (by simp)) (fun _ _=>rfl)) budget n lo hi
theorem margin0 : reserveBox 595000000000 600000000000 32 18 (BoxesNineteen.box 595000000000 600000000000 19 17 79) := by
  norm_num [reserveBox,BoxesNineteen.box,zetaTermBox,SharpNineteen.chiTermBox19,logLo,logHi,Nat.sqrt]
theorem margin1 : reserveBox 600000000000 627000000000 32 18 (BoxesNineteen.box 600000000000 627000000000 19 17 79) := by
  norm_num [reserveBox,BoxesNineteen.box,zetaTermBox,SharpNineteen.chiTermBox19,logLo,logHi,Nat.sqrt]
theorem margin2 : reserveBox 627000000000 791000000000 32 18 (BoxesNineteen.box 627000000000 791000000000 19 17 79) := by
  norm_num [reserveBox,BoxesNineteen.box,zetaTermBox,SharpNineteen.chiTermBox19,logLo,logHi,Nat.sqrt]
theorem margin3 : reserveBox 791000000000 1000000000000 32 18 (BoxesNineteen.box 791000000000 1000000000000 19 17 79) := by
  norm_num [reserveBox,BoxesNineteen.box,zetaTermBox,SharpNineteen.chiTermBox19,logLo,logHi,Nat.sqrt]
theorem reserved (a n:ℕ) (ha:a.Coprime 19) (lo:595000000000≤n) (hi:n≤1000000000000) :
    |∑ m∈Finset.range (n+1) with m % 19=a % 19,ArithmeticFunction.vonMangoldt m - (n:ℝ)/18|+0.07*√(n:ℝ)≤(n:ℝ)/(840*Real.log (n:ℝ)) := by
  by_cases t0 : n≤600000000000
  · exact checked_box (by decide) margin0 a n ha (by omega) t0
  by_cases t1 : n≤627000000000
  · exact checked_box (by decide) margin1 a n ha (by omega) t1
  by_cases t2 : n≤791000000000
  · exact checked_box (by decide) margin2 a n ha (by omega) t2
  exact checked_box (by decide) margin3 a n ha (by omega) hi

theorem actual (a n : ℕ) (ha : a.Coprime 19) (lo : 595000000000 ≤ n) (hi : n ≤ 1000000000000) :
    |∑ m∈Finset.range (n+1) with m % 19=a % 19,ArithmeticFunction.vonMangoldt m - (n:ℝ)/(19:ℕ).totient|≤(n:ℝ)/(840*Real.log (n:ℝ)) := by
  have h:=reserved a n ha lo hi
  rw [show (19:ℕ).totient=18 by decide, Nat.cast_ofNat]
  linarith only [h,mul_nonneg (by norm_num : (0:ℝ)≤0.07) (Real.sqrt_nonneg n)]

#print axioms reserved
#print axioms actual
end ModNineteenCertified
end
