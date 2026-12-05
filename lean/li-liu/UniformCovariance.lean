import CovarianceBudget

set_option maxRecDepth 6000
namespace SignedDensity
open LiLiuRank.SignedBinFacts Filter
open scoped Topology

noncomputable def scale (X : Nat) : ℝ := (X:ℝ)^(1/120:ℝ)
noncomputable def cutoff (X : Nat) : Nat := ⌊(scale X)^40/2⌋₊

private theorem pmono {y : ℝ} (y1 : 1≤y) {i j : Nat} (h : i≤j) : y^i≤y^j := pow_le_pow_right₀ y1 h

private theorem monomial_budget {y v W P δ σ N : ℝ} (yB : 512≤y) (nn : N=y^120)
    (σ1 : 1≤σ) (v0 : 0≤v) (vB : v≤y^5) (w0 : 0≤W) (wB : W≤y^43)
    (p0 : 0≤P) (pB : P≤y^65) (d0 : 0≤δ) (dB : δ*y^18≤2) :
    2*v*(2*W*P+W^2)+δ*(N+v)+σ*v ≤ 11*σ*y^119 := by
  have y1 : 1≤y := by linarith
  have y0 : 0<y := by linarith
  have mulWP : W*P≤y^108 := by simpa only [←pow_add] using mul_le_mul wB pB p0 (pow_nonneg y0.le 43)
  have sqW : W^2≤y^108 := (pow_le_pow_left₀ w0 wB 2).trans (by rw [←pow_mul];exact pmono y1 (by norm_num))
  have cw : 2*W*P+W^2 ≤3*y^108 := by linarith
  have core : 2*v*(2*W*P+W^2)≤6*y^113 := by
    have h:=mul_le_mul vB cw (by positivity) (pow_nonneg y0.le 5)
    calc _ = 2*(v*(2*W*P+W^2)) := by ring
         _ ≤ 2*(y^5*(3*y^108)) := mul_le_mul_of_nonneg_left h (by norm_num)
         _ = _ := by ring
  have vv : v≤N := vB.trans (nn ▸ pmono y1 (by decide))
  have dn : δ*(N+v)≤4*y^102 := by
    calc _ ≤ δ*(2*N) := mul_le_mul_of_nonneg_left (by linarith) d0
         _ = 2*((δ*y^18)*y^102) := by rw [nn];ring
         _ ≤ 2*(2*y^102) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right dB (by positivity)) (by norm_num)
         _ = _ := by ring
  have p113:=pmono y1 (i:=113) (j:=119) (by decide)
  have p102:=pmono y1 (i:=102) (j:=119) (by decide)
  have p5:=pmono y1 (i:=5) (j:=119) (by decide)
  have σ0 : 0≤σ := by linarith
  have increase : y^119≤σ*y^119 := le_mul_of_one_le_left (by positivity) σ1
  have uv:=mul_le_mul_of_nonneg_left (vB.trans p5) σ0
  linarith only [core,dn,p113,p102,increase,uv]

private theorem scale_facts {X : Nat} (x1 : 1≤X) :
    0<scale X ∧ (X:ℝ)=(scale X)^120 ∧ Real.sqrt X=(scale X)^60 := by
  have xr : 0<(X:ℝ) := Nat.cast_pos.mpr x1
  have powers (m : Nat) : (scale X)^m = (X:ℝ)^((1/120:ℝ)*m) := by
    rw [scale,←Real.rpow_natCast,←Real.rpow_mul xr.le]
  have big:=powers 120
  have half:=powers 60
  norm_num at big half
  exact ⟨Real.rpow_pos_of_pos xr _,big.symm, (Real.sqrt_eq_rpow _).trans half.symm⟩

/-- For each dyadic scale the same cutoff works for every modulus and every bin. -/
theorem uniform_covariance (grh : GRH) :
    ∀ᶠ X : Nat in atTop, ∀ N : Nat, X≤2*N → N≤X → Even N →
      ∀ i : Fin (2*count N),
        |binMass N (count N) i-binCovariance N (cutoff X) (count N) i-sigma N| ≤ 22*sigma N/scale X := by
  let ε:ℝ:=1/120
  have ep : 0<ε := by norm_num [ε]
  obtain ⟨C,K,H,c1,k0,h0,budget⟩:=actual_window_budget grh ep
  have grows : Tendsto scale atTop atTop := (tendsto_rpow_atTop ep).comp tendsto_natCast_atTop_atTop
  have smallLog := (isLittleO_log_rpow_atTop ep).bound (show (0:ℝ)<1 by norm_num)
  have small := tendsto_natCast_atTop_atTop.eventually smallLog
  filter_upwards [small,grows.eventually_ge_atTop (512:ℝ),grows.eventually_ge_atTop C,
    grows.eventually_ge_atTop K,grows.eventually_ge_atTop H,eventually_ge_atTop (4:Nat)]
    with X small y512 cY kY hY x4
  intro N xN nx even i
  let y:=scale X
  let R:=cutoff X
  let l:=count N
  let v:=K*(l:ℝ)^2
  let W:=weightMass R
  let P:=C*Real.sqrt X*(XL X)^2+W
  let δ:=H*(N:ℝ)^ε/Real.sqrt R
  have x1 : 1≤X := by omega
  obtain ⟨yp,xpow,sqrtpow⟩:=scale_facts x1
  have y1 : 1≤y := by dsimp [y];linarith
  have y0 : 0<y := yp
  have xr : 0<(X:ℝ) := Nat.cast_pos.mpr x1
  have np : 0<N := by omega
  have nr : 0<(N:ℝ) := Nat.cast_pos.mpr np
  have nl := Real.log_le_log nr (Nat.cast_le.mpr nx)
  have logX : Real.log X≤y := by
    change Real.log X≤(X:ℝ)^ε
    simpa only [one_mul,Real.norm_eq_abs,abs_of_nonneg (Real.log_natCast_nonneg _),
      abs_of_nonneg (Real.rpow_nonneg xr.le _)] using small
  have y40 := pmono y1 (i:=1) (j:=40) (by decide)
  rw [pow_one] at y40
  have rb : (R:ℝ)≤y^40/2 := Nat.floor_le (by positivity)
  have rlow : y^40/4≤(R:ℝ) := by
    have fl:=Nat.lt_floor_add_one (y^40/2)
    change y^40/2<(R:ℝ)+1 at fl
    linarith only [fl,y40,y512]
  have rp : 0<R := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity : (0:ℝ)<y^40/4) rlow)
  have boundR : (R:ℝ)≤Real.sqrt X := by rw [sqrtpow];exact rb.trans ((by linarith only [pow_nonneg y0.le 40] : y^40/2≤y^40).trans (pmono y1 (by decide)))
  have c0 : 0≤C := by linarith
  have v0 : 0≤v := mul_nonneg k0.le (sq_nonneg _)
  have lB : (l:ℝ)≤y^2 := by
    change ((max 1 ⌊(Real.log N)^2⌋₊ : Nat):ℝ)≤_
    rw [Nat.cast_max,Nat.cast_one]
    exact max_le (one_le_pow₀ y1) ((Nat.floor_le (sq_nonneg _)).trans (pow_le_pow_left₀ (Real.log_natCast_nonneg _) (nl.trans logX) 2))
  have vB : v≤y^5 := by
    calc _ ≤ y*(y^2)^2 := mul_le_mul kY (pow_le_pow_left₀ (Nat.cast_nonneg l) lB 2) (sq_nonneg _) y0.le
         _ = _ := by ring
  have ratio := model_total_log rp
  have w0 : 0≤W := Finset.sum_nonneg (fun _ _=>abs_nonneg _)
  have rX : (R:ℝ)≤X := boundR.trans (Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast x1)))
  have lr:=Real.log_le_log (Nat.cast_pos.mpr rp) rX
  have two : 1/Real.log 2≤2 := (div_le_iff₀ (Real.log_pos (by norm_num))).mpr (by linarith [Real.log_two_gt_d9])
  have lpB : logPrice R≤6*y^2 := by
    have xB : Real.log R/Real.log 2≤2*y := by
      rw [div_eq_mul_one_div]
      exact (mul_le_mul (lr.trans logX) two (by positivity) y0.le).trans_eq (by ring)
    unfold logPrice
    calc _ ≤ (3*y)*(2*y) := mul_le_mul (by linarith) (by linarith)
                     (by linarith [Real.log_natCast_nonneg R]) (by positivity)
         _ = _ := by ring
  have wB : W≤y^43 := by
    apply ratio.trans
    calc _ ≤ (y^40/2)*(6*y^2) := mul_le_mul rb lpB (by dsimp [logPrice];positivity [Real.log_natCast_nonneg R]) (by positivity)
         _ = 3*y^42 := by ring
         _ ≤ y*y^42 := mul_le_mul_of_nonneg_right (by linarith only [y512] : 3≤y) (by positivity)
         _ = _ := by ring
  have log2 := Real.log_two_lt_d9
  have xlB : XL X≤4*y := by
    unfold XL
    rw [Real.log_mul (by positivity) xr.ne',Real.log_mul (by norm_num) xr.ne']
    linarith
  have xl0 : 0≤XL X := by
    have xx : (1:ℝ)≤X := by exact_mod_cast x1
    exact add_nonneg (Real.log_nonneg (by nlinarith : 1≤2*(X:ℝ)*X)) zero_le_one
  have p0 : 0≤P := add_nonneg (by positivity) w0
  have pB : P≤y^65 := by
    have part:=mul_le_mul (mul_le_mul_of_nonneg_right cY (Real.sqrt_nonneg X))
      (pow_le_pow_left₀ xl0 xlB 2) (sq_nonneg _) (mul_nonneg y0.le (Real.sqrt_nonneg X))
    rw [sqrtpow] at part
    have core : C*y^60*(XL X)^2≤16*y^63 := part.trans_eq (by ring)
    have w63:=wB.trans (pmono y1 (i:=43) (j:=63) (by decide))
    change C*Real.sqrt X*(XL X)^2+W≤_
    rw [sqrtpow]
    calc _ ≤ 17*y^63 := by linarith only [w63,core]
         _ ≤ y*y^63 := mul_le_mul_of_nonneg_right (by linarith only [y512] : 17≤y) (by positivity)
         _ = y^64 := by ring
         _ ≤ _ := pmono y1 (by decide)
  have ds0 : 0≤δ := by dsimp [δ];positivity
  have dB : δ*y^18≤2 := by
    have den : y^20/2≤Real.sqrt R := (Real.le_sqrt (by positivity) (Nat.cast_nonneg R)).mpr
      ((show (y^20/2)^2=y^40/4 by ring) ▸ rlow)
    have num : (N:ℝ)^ε≤y := Real.rpow_le_rpow nr.le (Nat.cast_le.mpr nx) ep.le
    have hsqr : 0<Real.sqrt R := Real.sqrt_pos_of_pos (Nat.cast_pos.mpr rp)
    change (H*(N:ℝ)^ε / Real.sqrt R)*y^18 ≤ 2
    rw [div_mul_eq_mul_div,div_le_iff₀ hsqr]
    calc _ ≤ (y*y)*y^18 := mul_le_mul_of_nonneg_right (mul_le_mul hY num (Real.rpow_nonneg nr.le _) y0.le) (by positivity)
         _ = y^20 := by ring
         _ ≤ _ := by linarith only [den]
  have lpos : 1≤count N := le_max_left ..
  have main := budget (by omega : 2≤X) nx np even rp boundR lpos i
  have sig:=sigma_lower N
  have full := monomial_budget (y:=y) y512 xpow sig v0 vB w0 wB p0 pB ds0 dB
  have xn : (X:ℝ)≤2*(N:ℝ) := by exact_mod_cast xN
  have result : |(N:ℝ)*binMass N l i-(N:ℝ)*binCovariance N R l i-(N:ℝ)*sigma N|≤(N:ℝ)*(22*sigma N/y) := by
    calc _ ≤ 2*v*(2*W*P+W^2)+δ*((N:ℝ)+v)+sigma N*v := main
         _ ≤ 2*v*(2*W*P+W^2)+δ*((X:ℝ)+v)+sigma N*v := by gcongr
         _ ≤ 11*sigma N*y^119 := full
         _ ≤ _ := by
           rw [mul_div_assoc',le_div_iff₀ y0]
           calc _ = 11*sigma N*(X:ℝ) := by rw [xpow];ring
                _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right xn (zero_le_one.trans sig)]
  rw [←mul_sub,←mul_sub,abs_mul,abs_of_pos nr] at result
  exact (le_of_mul_le_mul_left result nr)

#print axioms uniform_covariance
end SignedDensity
