import Mathlib

namespace MertensGrid
noncomputable def δ : ℝ := 2964/1000000000
noncomputable def H (x : ℝ) := Real.log (Real.log x) - δ / Real.log x

private theorem log_inc {a b : ℝ} (ap : 0<a) (bp : 0<b) :
    Real.log b-Real.log a ≤ (b-a)/a := by
  rw [←Real.log_div bp.ne' ap.ne']
  exact (Real.log_le_sub_one_of_pos (div_pos bp ap)).trans_eq (by field_simp)

/-- The variation to the right endpoint costs at most 0.03126 after normalization. -/
theorem grid_cost {a b : ℝ} (asq : 10^9≤a) (ab : a≤b)
    (loglo : 20.72≤Real.log a) (len : b≤(Real.sqrt a+1/64)^2) :
    (Real.sqrt a*Real.log a)*(H b-H a) ≤ 0.03126 := by
  have ap : 0<a := by linarith
  have bp : 0<b := ap.trans_le ab
  have A : 0<Real.log a := by linarith
  have AB:=Real.log_le_log ap ab
  have B:=A.trans_le AB
  have y:=Real.sqrt_pos.mpr ap
  have yy:=Real.sq_sqrt ap.le
  have yl : 31622≤Real.sqrt a := (Real.le_sqrt (by norm_num) ap.le).2 (by linarith)
  have uv:=log_inc ap bp
  have logs:=log_inc A B
  have dp : 0≤δ := by norm_num [δ]
  have invB : δ/Real.log b≤δ/Real.log a := div_le_div_of_nonneg_left dp A AB
  have diff : H b-H a≤((Real.log b-Real.log a)/Real.log a)*(1+δ/Real.log a) := by
    have ident : δ/Real.log a-δ/Real.log b =
        ((Real.log b-Real.log a)/Real.log a)*(δ/Real.log b) := by field_simp
    have m:=mul_le_mul_of_nonneg_left invB (div_nonneg (sub_nonneg.mpr AB) A.le)
    unfold H
    linarith only [ident,logs,m]
  have scaled : (Real.sqrt a*Real.log a)*(H b-H a)≤
      ((b-a)/Real.sqrt a)*(1+δ/Real.log a) := by
    apply (mul_le_mul_of_nonneg_left diff (mul_nonneg y.le A.le)).trans
    calc _ = Real.sqrt a*(Real.log b-Real.log a)*(1+δ/Real.log a) := by field_simp
         _ ≤ Real.sqrt a*((b-a)/a)*(1+δ/Real.log a) := by gcongr
         _ = _ := by field_simp; rw [yy]
  have width : (b-a)/Real.sqrt a ≤ (1/32:ℝ)+1/(4096*31622) := by
    have u : b-a≤Real.sqrt a/32+1/4096 := by nlinarith only [len,yy]
    calc _ ≤ (Real.sqrt a/32+1/4096)/Real.sqrt a := div_le_div_of_nonneg_right u y.le
         _ = 1/32+1/(4096*Real.sqrt a) := by field_simp
         _ ≤ _ := by gcongr
  have yerr : 1+δ/Real.log a≤1+δ/20.72 := by gcongr
  exact scaled.trans ((mul_le_mul width yerr (by positivity) (by norm_num)).trans (by norm_num [δ]))

theorem integral_credit {x : ℝ} (large : 31622≤Real.sqrt x) (lg : 20.72≤Real.log x) :
    (1+1/Real.log x)/20+2.01/Real.sqrt x≤0.0525 := by
  calc _ ≤ ((1+1/20.72)/20+2.01/31622 : ℝ) := by gcongr
       _ ≤ _ := by norm_num

theorem no_finite_tail_needed {y L : ℝ} (lo : 350000≤y) (lg : L≤28) :
    0.94+0.0525+0.03126+L/y≤δ*y := by
  have yp : 0<y := by linarith
  have small : L/y≤28/350000 := (div_le_div_of_nonneg_right lg yp.le).trans
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) lo)
  unfold δ
  linarith

/-- Clipping on either side preserves the actual grid width. -/
theorem clipped_width (j : ℕ) :
    min ((10:ℝ)^12) ((((j:ℝ)+1)/64)^2) ≤
      (Real.sqrt (max (Real.exp 10) (((j:ℝ)/64)^2))+1/64)^2 := by
  apply (min_le_right ..).trans
  have ja : 0≤(j:ℝ)/64 := by positivity
  have root := Real.sqrt_le_sqrt (le_max_right (Real.exp 10) (((j:ℝ)/64)^2))
  rw [Real.sqrt_sq ja] at root
  apply pow_le_pow_left₀ (by positivity)
  linarith

#print axioms grid_cost
#print axioms integral_credit
#print axioms no_finite_tail_needed
#print axioms clipped_width
end MertensGrid

