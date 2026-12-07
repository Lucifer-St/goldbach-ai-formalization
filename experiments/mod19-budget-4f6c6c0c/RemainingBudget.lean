import BoxesNineteen

namespace FourFCheck
open Real Conjectures.Goldbach.GmUnsmoothPsiApAux ModSixteenRoute ModSixteenAnalyticTail
def zetaQ (A B c:ℕ):ℚ := let sA_lo:ℚ:=(Nat.sqrt A:ℚ)
 let logA_lo:ℚ:=(logLo A:ℚ)/1000000;let logB_hi:ℚ:=(logHi B:ℚ)/1000000;let logc_lo:ℚ:=(logLo c:ℚ)/1000000;let logc_hi:ℚ:=(logHi c:ℚ)/1000000;let log14_lo:ℚ:=(logLo 14:ℚ)/1000000;let log14_hi:ℚ:=(logHi 14:ℚ)/1000000;let d_hi:ℚ:=(c:ℚ)/sA_lo;let exp_d:ℚ:=1+d_hi+d_hi^2;let exp_dh:ℚ:=1+d_hi/2+(d_hi/2)^2;let logU_hi:ℚ:=0.693148+logB_hi/2-logc_lo;let logU_lo:ℚ:=0.693147+logA_lo/2-logc_hi;let U_lo:ℚ:=2*sA_lo/(c:ℚ);let p2:ℚ:=(1/3.1415)*((-2.8377)*(logU_lo-log14_hi) + (logU_hi^2-log14_lo^2)/2) + 11.75/14+0.4*(1+log14_hi)/14;let p3:ℚ:=(3/(2*3.1415))*(-2.8377+logU_hi+0.5) + (11.75+0.4*(logU_hi+1/3))/U_lo;exp_dh*((1+d_hi^2/32)*p2+(1+d_hi^2/8)*(p3+0.002)) + 8*exp_d/(c:ℚ)+(1+2*(logB_hi+2*d_hi))/sA_lo
private theorem zetaQ_cast (A B c : ℕ) : ((zetaQ A B c:ℚ):ℝ)=zetaTermBox A B c := by
  unfold zetaQ zetaTermBox
  push_cast
  norm_num

def chiQ (A B c q pT:ℕ):ℚ := let sA_lo:ℚ:=(Nat.sqrt A:ℚ)
 let logA_lo:ℚ:=(logLo A:ℚ)/1000000;let logB_hi:ℚ:=(logHi B:ℚ)/1000000;let logQ_hi:ℚ:=(logHi q:ℚ)/1000000;let logc_lo:ℚ:=(logLo c:ℚ)/1000000;let logc_hi:ℚ:=(logHi c:ℚ)/1000000;let logT_lo:ℚ:=((logLo pT:ℚ)-(logHi 10:ℚ))/1000000;let logT_hi:ℚ:=((logHi pT:ℚ)-(logLo 10:ℚ))/1000000;let T0:ℚ:=(pT:ℚ)/10;let d_hi:ℚ:=(c:ℚ)/sA_lo;let exp_dh:ℚ:=1+d_hi/2+(d_hi/2)^2;let logU_hi:ℚ:=0.693148+logB_hi/2-logc_lo;let logU_lo:ℚ:=0.693147+logA_lo/2-logc_hi;let U_lo:ℚ:=2*sA_lo/(c:ℚ);let p2:ℚ:=(1/3.1415)*((logQ_hi-2.8377)*(logU_lo-logT_hi) + (logU_hi^2-logT_lo^2)/2) + (0.35*logQ_hi+6.5)/T0+0.35*(1+logT_hi)/T0;let p3:ℚ:=(3/(2*3.1415))*(logQ_hi-2.8377+logU_hi+0.5) + (0.35*logQ_hi+6.5+0.35*(logU_hi+1/3))/U_lo;exp_dh*((1+d_hi^2/32)*p2+(1+d_hi^2/8)*(p3+0.002)) + ((3/2:ℚ)*(2.62*logQ_hi+11.78)+0.012+7*(logB_hi+2*d_hi))/sA_lo
private theorem chiQ_cast (A B c q pT : ℕ) : ((chiQ A B c q pT:ℚ):ℝ)=chiTermBox A B c q pT := by
  unfold chiQ chiTermBox
  push_cast
  norm_num

def chi19Q (A B c q pT:ℕ):ℚ := let sA_lo:ℚ:=(Nat.sqrt A:ℚ)
 let logA_lo:ℚ:=(logLo A:ℚ)/1000000;let logB_hi:ℚ:=(logHi B:ℚ)/1000000;let logQ_hi:ℚ:=(logHi q:ℚ)/1000000;let logc_lo:ℚ:=(logLo c:ℚ)/1000000;let logc_hi:ℚ:=(logHi c:ℚ)/1000000;let logT_lo:ℚ:=((logLo pT:ℚ)-(logHi 10:ℚ))/1000000;let logT_hi:ℚ:=((logHi pT:ℚ)-(logLo 10:ℚ))/1000000;let T0:ℚ:=(pT:ℚ)/10;let d_hi:ℚ:=(c:ℚ)/sA_lo;let exp_dh:ℚ:=1+d_hi/2+(d_hi/2)^2;let logU_hi:ℚ:=0.693148+logB_hi/2-logc_lo;let logU_lo:ℚ:=0.693147+logA_lo/2-logc_hi;let U_lo:ℚ:=2*sA_lo/(c:ℚ);let p2:ℚ:=(1/3.1415)*((0.1223:ℚ)*(logU_hi-logT_lo) + (logU_hi^2-logT_lo^2)/2) + (0.35*logQ_hi+6.5)/T0+0.35*(1+logT_hi)/T0;let p3:ℚ:=(3/(2*3.1415))*(logQ_hi-2.8377+logU_hi+0.5) + (0.35*logQ_hi+6.5+0.35*(logU_hi+1/3))/U_lo;exp_dh*((1+d_hi^2/32)*p2+(1+d_hi^2/8)*(p3+0.002)) + ((3/2:ℚ)*(2.62*logQ_hi+11.78)+0.012+7*(logB_hi+2*d_hi))/sA_lo
private theorem chi19Q_cast (A B c q pT : ℕ) : ((chi19Q A B c q pT:ℚ):ℝ)=SharpNineteen.chiTermBox19 A B c q pT := by
  unfold chi19Q SharpNineteen.chiTermBox19
  push_cast
  norm_num

def costQ (q c A : ℕ) (term P : ℚ) : ℚ :=
  ((c:ℚ)+2*(c:ℚ)^2/(Nat.sqrt A:ℚ) + zetaQ A A c + ((q:ℚ)-2)*term + 1.001*P)/((q:ℚ)-1)
def allowedQ (A:ℕ) : ℚ := (Nat.sqrt A:ℚ)/(840*((logHi A:ℚ)/1000000))
noncomputable def book (q c A : ℕ) (term P : ℝ) : ℝ :=
  ((c:ℝ)+2*(c:ℝ)^2/(Nat.sqrt A:ℝ) + zetaTermBox A A c +
    ((q:ℝ)-2)*term+1.001*P)/((q:ℝ)-1)
noncomputable def allowed (A:ℕ) : ℝ := (Nat.sqrt A:ℝ)/(840*((logHi A:ℝ)/1000000))
private theorem cost_cast (q c A : ℕ) (t P:ℚ) :
    ((costQ q c A t P:ℚ):ℝ)=book q c A (t:ℝ) (P:ℝ) := by
  unfold costQ book
  push_cast
  rw [zetaQ_cast]
private theorem allow_cast (A : ℕ) : ((allowedQ A:ℚ):ℝ)=allowed A := by unfold allowedQ allowed;push_cast;rfl
set_option maxRecDepth 8000 in
private theorem test19 : ∀ c : Fin 65, 2≤c.val →
    allowedQ 300000000000 + 2.61 ≤ costQ 19 c.val 300000000000 (chi19Q 300000000000 300000000000 c.val 19 20) 0 := by decide +kernel
set_option maxRecDepth 8000 in
private theorem test17 : ∀ c : Fin 65, 2≤c.val →
    allowedQ 500000000000 + 1.13 ≤ costQ 17 c.val 500000000000 (chiQ 500000000000 500000000000 c.val 17 20) 68 := by decide +kernel
theorem q19_box_at_300b (c : ℕ) (lower : 2≤c) (upper : c≤64) :
    allowed 300000000000 + 2.61 ≤
      book 19 c 300000000000 (SharpNineteen.chiTermBox19 300000000000 300000000000 c 19 20) 0 := by
  have h := Rat.cast_le (K:=ℝ) |>.2 (test19 ⟨c,by omega⟩ lower)
  simpa only [Rat.cast_add,Rat.cast_ofScientific, allow_cast,cost_cast,chi19Q_cast,Rat.cast_zero] using h
theorem q17_box_at_500b (c : ℕ) (lower : 2≤c) (upper : c≤64) :
    allowed 500000000000 + 1.13 ≤
      book 17 c 500000000000 (chiTermBox 500000000000 500000000000 c 17 20) 68 := by
  have h := Rat.cast_le (K:=ℝ) |>.2 (test17 ⟨c,by omega⟩ lower)
  simpa only [Rat.cast_add,Rat.cast_ofScientific, allow_cast,cost_cast,chiQ_cast,Rat.cast_ofNat] using h
#print axioms q19_box_at_300b
#print axioms q17_box_at_500b
end FourFCheck
