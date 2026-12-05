import RankCriterion
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace LiLiuRank
open MeasureTheory Set
open scoped Interval

private noncomputable abbrev l : ℝ := 3/8
private noncomputable abbrev r : ℝ := 5/8

/-- Integration by parts for precisely Df = f/2 - u f' from the frozen family. -/
theorem energy_identity (f g : ℝ → ℝ) (cf : Continuous f) (cg : Continuous g)
    (df : ∀ x, HasDerivAt f (g x) x) (left : f l=0) (right : f r=0) :
    (∫ x in l..r, (f x/2-x*g x)^2) =
      (3/4:ℝ)*(∫ x in l..r, f x^2) + ∫ x in l..r, x^2*g x^2 := by
  let h := fun x : ℝ => f x^2+2*x*f x*g x
  have hc : Continuous h := by dsimp [h]; fun_prop
  have d (x : ℝ) : HasDerivAt (fun y : ℝ => y*f y^2) (h x) x := by
    convert (hasDerivAt_id x).mul ((df x).pow 2) using 1
    · funext y
      simp
    · dsimp [h]
      ring
  have z := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=l) (b:=r)
    (fun x _ => d x) (hc.intervalIntegrable ..)
  rw [left,right] at z
  norm_num at z
  have eq (x : ℝ) : (f x/2-x*g x)^2+1/2*h x=3/4*(f x)^2+x^2*g x^2 := by dsimp [h]; ring
  have ii (q : ℝ → ℝ) (c : Continuous q) : IntervalIntegrable q volume l r := c.intervalIntegrable ..
  have q1 := ii (fun x => (f x/2-x*g x)^2) (by fun_prop)
  have q2 := ii (fun x => 1/2*h x) (by fun_prop)
  have q3 := ii (fun x => 3/4*(f x)^2) (by fun_prop)
  have q4 := ii (fun x:ℝ => x^2*g x^2) (by fun_prop)
  have e : (∫ x in l..r, (f x/2-x*g x)^2 + 1/2*h x) =
      ∫ x in l..r, 3/4*(f x)^2 + x^2*g x^2 :=
    intervalIntegral.integral_congr (fun x _ => eq x)
  rw [intervalIntegral.integral_add q1 q2,intervalIntegral.integral_add q3 q4,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at e
  change (∫ x in l..r, h x)=0 at z
  linarith

/-- Reflection makes the derivative pay at least a quarter of its unweighted energy. -/
theorem reflection_price (g : ℝ → ℝ) (cg : Continuous g)
    (symm : ∀ x ∈ Icc l r, g (1-x)^2 = g x^2) :
    (1/4:ℝ)*(∫ x in l..r, g x^2) ≤ ∫ x in l..r, x^2*g x^2 := by
  have lr : l≤r := by norm_num [l,r]
  have mirror := intervalIntegral.integral_comp_sub_left (a:=l) (b:=r) (fun x:ℝ => x^2*g x^2) 1
  have revL : 1-r=l := by norm_num [l,r]
  have revR : 1-l=r := by norm_num [l,r]
  rw [revL, revR] at mirror
  have changeWeight : (∫ x in l..r, (1-x)^2*g (1-x)^2) = ∫ x in l..r, (1-x)^2*g x^2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    change (1-x)^2*g (1-x)^2=(1-x)^2*g x^2
    rw [symm x (by simpa [Set.uIcc_of_le lr] using hx)]
  rw [changeWeight] at mirror
  have p : Continuous (fun x:ℝ => 1/2*g x^2) := by fun_prop
  have q : Continuous (fun x:ℝ => x^2*g x^2) := by fun_prop
  have z : Continuous (fun x:ℝ => (1-x)^2*g x^2) := by fun_prop
  have comp : (∫ x in l..r, 1/2*g x^2) ≤ ∫ x in l..r, x^2*g x^2+(1-x)^2*g x^2 := by
    apply intervalIntegral.integral_mono_on lr (p.intervalIntegrable ..) ((q.add z).intervalIntegrable ..)
    intro x _
    change 1/2*g x^2 ≤ x^2*g x^2+(1-x)^2*g x^2
    nlinarith [mul_nonneg (sq_nonneg (x-1/2)) (sq_nonneg (g x))]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (q.intervalIntegrable ..) (z.intervalIntegrable ..),mirror] at comp
  linarith

/-- The baseline rank theorem can use fewer bumps at the original HIGH cutoff. -/
theorem square_root_trade {c d sigma : ℝ} {m k : Nat} {mu : Nat → ℝ}
    (hc : 0<c) (hd : 0<d) (hs : 0<sigma) (hm : 1≤m)
    (fit : c*(1+d)*(m:ℝ)^2 ≤ (k:ℝ)*Real.sqrt (c*d))
    (low : rankAtLeast mu m (sigma/(4*(c*(1+d*(m:ℝ)^2))))) :
    rankAtLeast mu m (sigma/(4*Real.sqrt (c*(1+d*(k:ℝ)^2)))) := by
  have h1 : (1:ℝ)≤(m:ℝ) := by exact_mod_cast hm
  have q : c*(1+d*(m:ℝ)^2) ≤ c*(1+d)*(m:ℝ)^2 := by
    nlinarith [mul_nonneg hc.le (show 0≤(m:ℝ)^2-1 by nlinarith)]
  have root : (k:ℝ)*Real.sqrt (c*d) ≤ Real.sqrt (c*(1+d*(k:ℝ)^2)) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,Real.sq_sqrt (mul_pos hc hd).le]
    nlinarith
  obtain ⟨ix,inj,hix⟩ := low
  exact ⟨ix,inj,fun i => (div_le_div_of_nonneg_left hs.le (by positivity)
    (mul_le_mul_of_nonneg_left (q.trans (fit.trans root)) (by norm_num : (0:ℝ)≤4))).trans_lt (hix i)⟩

end LiLiuRank
