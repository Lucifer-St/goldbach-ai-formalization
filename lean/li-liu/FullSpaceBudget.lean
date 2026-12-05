import ControlledLine
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace LiLiuRank.FullSpaceBudget
open MeasureTheory Finset
open scoped BigOperators InnerProductSpace

/-- Norm-square bound for the part of the exponential atom remaining between
two neighboring cutoffs, after the shared half-line has been cancelled. -/
theorem atom_step {N r x y : ℝ} (n0 : 0<N) (r0 : 0<r) (lo : 3*N/8≤x) (xy : x≤y)
    (step : y-x≤N/(4*r)) :
    2*Real.pi*(1-(x/y)^2) ≤ 8*Real.pi/(3*r) := by
  have xp : 0<x := by linarith
  have yp : 0<y := xp.trans_le xy
  have gr : (y-x)*(3*r) ≤ 2*y := by
    have z := (le_div_iff₀ (by positivity : 0<4*r)).mp step
    linarith
  have ratio : (y-x)/y ≤ 2/(3*r) := (div_le_div_iff₀ yp (by positivity)).2 gr
  have delta : 1-x/y = (y-x)/y := by field_simp
  have a : 1-(x/y)^2 ≤ 2*((y-x)/y) := by rw [←delta]; nlinarith [sq_nonneg (1-x/y)]
  calc
    _ ≤ (2*Real.pi)*(2*(2/(3*r))) := by gcongr; exact a.trans (by linarith)
    _ = _ := by ring

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Bessel's inequality on the full trial frame; the finite measure contains the
nonnegative line weights. No restriction to central Hardy trial vectors. -/
theorem frame_budget {d : Nat} (ν : Measure X) [IsFiniteMeasure ν]
    (e : Fin d → H) (on : Orthonormal ℂ e) (L R : X → H) (D t : ℝ)
    (hL : ∀ x, ‖L x‖^2≤D) (hR : ∀ x, ‖R x‖^2≤D)
    (integrable : ∀ i, Integrable (fun x => ‖inner ℂ (e i) (L x)‖*‖inner ℂ (e i) (R x)‖) ν)
    (price : ∀ i, t ≤ ∫ x, ‖inner ℂ (e i) (L x)‖*‖inner ℂ (e i) (R x)‖ ∂ν) :
    (d:ℝ)*t ≤ ν.real Set.univ*D := by
  calc
    _ = ∑ _i : Fin d, t := by simp
    _ ≤ ∑ i : Fin d, ∫ x, ‖inner ℂ (e i) (L x)‖*‖inner ℂ (e i) (R x)‖ ∂ν :=
      Finset.sum_le_sum (fun i _ => price i)
    _ = ∫ x, ∑ i : Fin d, ‖inner ℂ (e i) (L x)‖*‖inner ℂ (e i) (R x)‖ ∂ν := by
      rw [integral_finsetSum _ (fun i _ => integrable i)]
    _ ≤ ∫ _x : X, D ∂ν := integral_mono (integrable_finsetSum _ (fun i _ => integrable i))
      (integrable_const _) (fun x => ControlledLine.bessel_cross on (L x) (R x) D (hL x) (hR x))
    _ = _ := by simp

/-- The first sqrt(k) symmetric sine modes fit at the high cutoff when their
first-scale Hardy norm has the derivative bound stated in the research note. -/
theorem sine_price {sigma c R k m : ℝ} (hs : 0≤sigma) (hc : 0<c) (cap : c≤1.177)
    (hR : 22≤R) (hk : 1≤k) (dim : m^2≤k) :
    sigma/(4*Real.sqrt (c*(1+256*k^2*R))) * (c*(3/4+17*Real.pi^2*m^2)) ≤ 5*sigma/8 := by
  let U := c*(1+256*k^2*R)
  have rpos : 0<R := by linarith
  have up : 0<U := by dsimp [U]; positivity
  have low : 16*k*Real.sqrt (c*R) ≤ Real.sqrt U := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,Real.sq_sqrt (mul_pos hc rpos).le]
    dsimp [U]; nlinarith
  have compare : 170*c ≤ 40*Real.sqrt (c*R) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2≠0)).mp
    rw [mul_pow 40,Real.sq_sqrt (mul_pos hc rpos).le]
    have z := mul_le_mul_of_nonneg_left (show 28900*c≤1600*R by linarith) hc.le
    nlinarith
  have pi2 := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2
  have a := mul_le_mul pi2 dim (sq_nonneg m) (by norm_num)
  have pay : c*(3/4+17*Real.pi^2*m^2) ≤ (5/2)*Real.sqrt U := by
    have b := mul_le_mul_of_nonneg_left (show 3/4+17*Real.pi^2*m^2 ≤ 170*k by linarith) hc.le
    nlinarith [mul_le_mul_of_nonneg_right compare (by linarith : 0≤k)]
  change sigma/(4*Real.sqrt U) * _ ≤ _
  calc _ ≤ sigma/(4*Real.sqrt U)*((5/2)*Real.sqrt U) :=
          mul_le_mul_of_nonneg_left pay (by positivity)
       _ = _ := by field_simp; ring

end LiLiuRank.FullSpaceBudget
