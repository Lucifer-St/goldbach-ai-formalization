import CentralBudget
import SignedTailBridge

namespace LiLiuRank.SignedTail
open MeasureTheory Set Finset
open scoped Interval BigOperators

theorem reflection_upper (g : ℝ → ℝ) (cg : Continuous g)
    (sym : ∀ x ∈ Icc (3/8:ℝ) (5/8), g (1-x)^2=g x^2) :
    (∫ x in (3/8:ℝ)..(5/8), x^2*g x^2) ≤ (17/64:ℝ)*(∫ x in (3/8:ℝ)..(5/8), g x^2) := by
  let l := (3/8:ℝ)
  let r := (5/8:ℝ)
  have lr : l≤r := by norm_num [l,r]
  have mirror := intervalIntegral.integral_comp_sub_left (a:=l) (b:=r) (fun x:ℝ => x^2*g x^2) 1
  have leq : 1-r=l := by norm_num [l,r]
  have req : 1-l=r := by norm_num [l,r]
  rw [leq,req] at mirror
  have changeWeight : (∫ x in l..r, (1-x)^2*g (1-x)^2) = ∫ x in l..r, (1-x)^2*g x^2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    change _ * g (1-x)^2 = _ * g x^2
    rw [sym x (by simpa only [Set.uIcc_of_le lr] using hx)]
  rw [changeWeight] at mirror
  have p : Continuous (fun x:ℝ => x^2*g x^2) := by fun_prop
  have q : Continuous (fun x:ℝ => (1-x)^2*g x^2) := by fun_prop
  have z : Continuous (fun x:ℝ => (17/32)*g x^2) := by fun_prop
  have comp : (∫ x in l..r, x^2*g x^2+(1-x)^2*g x^2) ≤ ∫ x in l..r, 17/32*g x^2 := by
    apply intervalIntegral.integral_mono_on lr ((p.add q).intervalIntegrable ..) (z.intervalIntegrable ..)
    intro x hx
    have h := mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)
    dsimp [l,r] at h
    have hh : x^2+(1-x)^2 ≤ 17/32 := by nlinarith
    change x^2*g x^2+(1-x)^2*g x^2 ≤ 17/32*g x^2
    nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg (g x))]
  rw [intervalIntegral.integral_add (p.intervalIntegrable ..) (q.intervalIntegrable ..),
      intervalIntegral.integral_const_mul,mirror] at comp
  change (∫ x in l..r, x^2*g x^2) ≤ (17/64)*(∫ x in l..r, g x^2)
  linarith

/-- Sharp necessary bin budget, including the finite correction in the frozen U. -/
theorem bin_floor {n : Nat} (a G Q : Fin n → ℝ) {c D sigma z : ℝ}
    (unit : ∑ i, a i^2=1) (hc : 0<c) (hD : 0≤D) (hs : 0≤sigma)
    (norms : ∀ i, Q i ≤ c*(3/4+17*D/64))
    (budget : sigma - (∑ i, a i^2*G i) - sigma/(4*(c*(1+D)))*(∑ i, a i^2*Q i) ≤ z)
    (win : z≤sigma/8) :
    ∃ i, (207/256-31/(256*(1+D)))*sigma ≤ G i := by
  obtain ⟨i,hi⟩:=necessary_bin a G Q _ _ _ unit budget win
  have q:=price_fraction hc hD hs (norms i)
  exact ⟨i,by linarith⟩

end LiLiuRank.SignedTail
