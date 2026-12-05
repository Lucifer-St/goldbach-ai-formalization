import SignedTailBridge
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.NoncommRing

namespace LiLiuRank.ClipStability
open MeasureTheory Set
open scoped Interval

/-- The exact mixed difference, with X=B-A between the two resolvents. No
commutation of A and B is used. The four input inequalities are the usual
off-axis resolvent bounds. -/
theorem mixed_difference {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]
    (R S U V X : E) {t d y : ℝ} (ht : 0≤t) (hd : 0≤d) (hy : 0<y)
    (hR : ‖R‖≤1/y) (hS : ‖S‖≤1/y) (hU : ‖U‖≤1/y) (hV : ‖V‖≤1/y)
    (hX : ‖X‖≤d) (rs : R-S=R*X*S) (uv : U-V=U*X*V)
    (ru : R-U=(-t) • (R*U)) (sv : S-V=(-t) • (S*V)) :
    ‖(R-S)-(U-V)‖≤2*t*d/y^3 := by
  have step {a b : E} (a1 : ‖a‖≤1/y) (b1 : ‖b‖≤1/y) (ab : a-b=(-t) • (a*b)) :
      ‖a-b‖≤t*(1/y)*(1/y) := by
    rw [ab,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg ht]
    have z := (norm_mul_le a b).trans (mul_le_mul a1 b1 (norm_nonneg _) (by positivity))
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left z ht
  have triple {a b c : E} {l m n : ℝ} (al : ‖a‖≤l) (bm : ‖b‖≤m) (cn : ‖c‖≤n) :
      ‖a*b*c‖≤l*m*n := by
    have l0 := (norm_nonneg _).trans al
    have m0 := (norm_nonneg _).trans bm
    exact (norm_mul_le ..).trans (mul_le_mul
      ((norm_mul_le ..).trans (mul_le_mul al bm (norm_nonneg _) l0)) cn (norm_nonneg _) (mul_nonneg l0 m0))
  rw [rs,uv, show R*X*S-U*X*V=(R-U)*X*S+U*X*(S-V) by noncomm_ring]
  apply (norm_add_le ..).trans
  calc _ ≤ (t*(1/y)*(1/y))*d*(1/y)+(1/y)*d*(t*(1/y)*(1/y)) :=
          add_le_add (triple (step hR hU ru) hX hS) (triple hU hX (step hS hV sv))
       _ = _ := by ring

/-- Integrating the three uniform estimates on [0,d], [d,t] and [t,infinity). -/
theorem three_integrals {d t : ℝ} (hd : 0<d) (ht : 0<t) :
    (∫ _y in (0:ℝ)..d, (2:ℝ)) + (∫ y in d..t, (2*d)*y⁻¹) +
      (∫ y in Ioi t, (2*t*d)*y^(-2:ℝ)) = 2*d*(2+Real.log (t/d)) := by
  rw [intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
      integral_inv_of_pos hd ht,MeasureTheory.integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) ht]
  norm_num [Real.rpow_neg_one,ht.ne']
  field_simp
  <;> ring

/-- A sufficient quantitative relative budget. q=d/t and t=sigma/(4U). -/
theorem margin {q : ℝ} (hq : 0<q) (upper : q≤1/1024) :
    q/4*(1+(2/Real.pi)*(2+Real.log (1/q))) < 1/512 := by
  have lp := Real.log_le_sub_one_of_pos (show 0<(1/1024:ℝ)/q by positivity)
  have log2 : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
  have l1024 : Real.log (1024:ℝ) < 7 := by
    rw [show (1024:ℝ)=2^10 by norm_num,Real.log_pow]; norm_num; linarith
  have eq : Real.log (1/q) = Real.log 1024 + Real.log ((1/1024:ℝ)/q) := by
    rw [←Real.log_mul (by norm_num) (by positivity : (1/1024:ℝ)/q≠0)]
    congr 1
    ring
  have h0 := mul_le_mul_of_nonneg_left lp hq.le
  have cancel : q*((1/1024:ℝ)/q-1) = 1/1024-q := by field_simp
  rw [cancel] at h0
  have qlog : q*Real.log (1/q) ≤ 6*q+1/1024 := by
    rw [eq,mul_add]
    linarith [mul_le_mul_of_nonneg_left l1024.le hq.le]
  have qpos : 0≤q*(2+Real.log (1/q)) := by
    apply mul_nonneg hq.le
    have := Real.log_nonneg (show 1≤1/q by apply (le_div_iff₀ hq).2; linarith)
    linarith
  have c : 2/Real.pi ≤ 2/3 := (div_le_div_iff_of_pos_left (by norm_num) Real.pi_pos (by norm_num)).2 Real.pi_gt_three.le
  nlinarith [mul_le_mul_of_nonneg_right c qpos]

end LiLiuRank.ClipStability
