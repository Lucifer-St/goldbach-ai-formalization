import SignedBinFacts
import ControlledLine
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace LiLiuRank.SignedBinFacts
open MeasureTheory Set Filter
open scoped Topology Interval

noncomputable def energy : ℝ := ∫ x : ℝ, (deriv rho x)^2

private theorem inside_derivative {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) :
    deriv rho x = (1-2*x)/(x*(1-x))^2 * Real.exp (-(1/(x*(1-x)))) := by
  have vp : 0<x*(1-x) := mul_pos hx.1 (by linarith [hx.2])
  have vderiv : HasDerivAt (fun y : ℝ => y*(1-y)) (1-2*x) x := by
    convert (hasDerivAt_id x).mul ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)) using 1 <;>
      first | rfl | (funext y; simp) | (simp; ring)
  have ex := (vderiv.inv vp.ne').neg.exp
  have H : HasDerivAt rho ((1-2*x)/(x*(1-x))^2 * Real.exp (-(1/(x*(1-x))))) x := by
    apply HasDerivAt.congr_of_eventuallyEq (f:=fun y:ℝ => Real.exp (-((y*(1-y))⁻¹)))
    · convert ex using 1 <;> first | rfl | (simp [div_eq_mul_inv]; ring)
    · filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      simp [rho,show 0<y ∧ y<1 from hy,one_div]
  exact H.deriv

private theorem outside_derivative {x : ℝ} (hx : x<0 ∨ 1<x) : deriv rho x=0 := by
  apply HasDerivAt.deriv
  apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
  rcases hx with h|h
  · filter_upwards [Iio_mem_nhds h] with y hy
    change y<0 at hy
    simp [rho,not_lt_of_ge hy.le]
  · filter_upwards [Ioi_mem_nhds h] with y hy
    change 1<y at hy
    simp [rho,not_lt_of_ge hy.le]

theorem energy_upper : energy≤(256/3:ℝ)*Real.exp (-8) := by
  let g := fun x : ℝ => 256*Real.exp (-8)*(1-2*x)^2
  let M := (Ioc (0:ℝ) 1).indicator g
  have cg : Continuous g := by dsimp [g]; fun_prop
  have im : Integrable M := (integrable_indicator_iff measurableSet_Ioc).2
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ)≤1)).1 (cg.intervalIntegrable ..))
  have bound : (fun x => (deriv rho x)^2) ≤ᵐ[volume] M := by
    filter_upwards [(volume : Measure ℝ).ae_ne 0,(volume : Measure ℝ).ae_ne 1] with x h0 h1
    by_cases h : x ∈ Ioo (0:ℝ) 1
    · rw [inside_derivative h]
      have here : x ∈ Ioc (0:ℝ) 1 := ⟨h.1,h.2.le⟩
      change _ ≤ (Ioc (0:ℝ) 1).indicator g x
      rw [Set.indicator_of_mem here]
      let q := 1/(x*(1-x))
      have xp : 0<x*(1-x) := mul_pos h.1 (by linarith [h.2])
      have q4 : 4≤q := (le_div_iff₀ xp).2 (by nlinarith [sq_nonneg (x-1/2)])
      have e : q/4 ≤ Real.exp ((q-4)/4) := by linarith [Real.add_one_le_exp ((q-4)/4)]
      have sq := pow_le_pow_left₀ (show 0≤q/4 by linarith) e 2
      rw [←Real.exp_nat_mul] at sq
      have emono : Real.exp ((2:Nat)*((q-4)/4)) ≤ Real.exp (q-4) := Real.exp_le_exp.mpr (by norm_num; linarith)
      have prod := mul_le_mul_of_nonneg_right (sq.trans emono) (Real.exp_pos (-q)).le
      rw [←Real.exp_add,show q-4+-q=-4 by ring] at prod
      have qcap : q^2*Real.exp (-q)≤16*Real.exp (-4) := by linarith
      have fourth := pow_le_pow_left₀ (mul_nonneg (sq_nonneg q) (Real.exp_pos _).le) qcap 2
      have comb := mul_le_mul_of_nonneg_left fourth (sq_nonneg (1-2*x))
      have h8 : (Real.exp (-4))^2 = Real.exp (-8) := by rw [←Real.exp_nat_mul]; norm_num
      simp only [mul_pow,h8] at comb
      dsimp [g]
      change (((1-2*x)/(x*(1-x))^2)*Real.exp (-q))^2 ≤ _
      have inv : (1-2*x)/(x*(1-x))^2=(1-2*x)*q^2 := by dsimp [q]; field_simp
      rw [inv]
      nlinarith only [comb]
    · have out : x<0 ∨ 1<x := by
        by_contra! no
        exact h ⟨lt_of_le_of_ne no.1 (Ne.symm h0),lt_of_le_of_ne no.2 h1⟩
      have notin : x∉Ioc (0:ℝ) 1 := by
        intro hm
        exact h ⟨hm.1,lt_of_le_of_ne hm.2 h1⟩
      simp [M,Set.indicator_of_notMem notin,outside_derivative out]
  have ub := integral_mono_of_nonneg (f:=fun x => (deriv rho x)^2)
    (Eventually.of_forall (fun x => sq_nonneg _)) im bound
  unfold energy
  apply ub.trans_eq
  rw [show (∫ x, M x)=∫ x in Ioc (0:ℝ) 1, g x from integral_indicator measurableSet_Ioc,
      ←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  change (∫ x in (0:ℝ)..1, (256*Real.exp (-8))*(1-2*x)^2) = _
  rw [intervalIntegral.integral_const_mul]
  have h : (∫ x in (0:ℝ)..1, (1-2*x)^2) = 1/3 := by
    let F := fun x:ℝ => x-2*x^2+4/3*x^3
    have d (x : ℝ) : HasDerivAt F ((1-2*x)^2) x := by
      convert ((hasDerivAt_id x).sub (((hasDerivAt_id x).pow 2).const_mul 2)).add
        (((hasDerivAt_id x).pow 3).const_mul (4/3)) using 1 <;>
        first | rfl | (funext y; simp [F]; ring) | (simp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
      (Continuous.intervalIntegrable (by fun_prop) ..)]
    norm_num [F]
  rw [h]; ring

noncomputable def C0 : ℝ := Real.exp 2 / (2*Real.pi)
noncomputable def U (k : ℝ) : ℝ := C0*(1+256*k^2*(energy/A))

theorem literal_constant : 0<C0 ∧ C0≤1.177 := by
  constructor
  · unfold C0; positivity
  · unfold C0
    apply (div_le_iff₀ (by positivity : 0<2*Real.pi)).2
    have e:=pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 2
    rw [←Real.exp_nat_mul] at e
    norm_num at e
    linarith [Real.pi_gt_d4]

theorem literal_upper {k : ℝ} (hk : 1≤k) :
    A*Real.sqrt (U k) ≤ 161*k*Real.exp (-8) := by
  have a0 := mass_bounds.1
  have E0 : 0≤energy := integral_nonneg (fun x => sq_nonneg _)
  have up : 0≤U k := by unfold U; have := literal_constant.1; positivity
  have k2 : 1≤k^2 := by nlinarith [sq_nonneg (k-1)]
  let b := Real.exp (-8)
  have b0 : 0<b := Real.exp_pos _
  have a2 : A^2 ≤ b^2 := pow_le_pow_left₀ a0.le mass_bounds.2 2
  have ae : A*energy ≤ (256/3)*b^2 := by
    have m := mul_le_mul mass_bounds.2 energy_upper E0 b0.le
    dsimp [b] at *
    nlinarith only [m]
  have id : (A*Real.sqrt (U k))^2 = C0*(A^2+256*k^2*(A*energy)) := by
    rw [mul_pow,Real.sq_sqrt up,U]
    field_simp [a0.ne']
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2≠0)).mp
  rw [id]
  have bound : A^2+256*k^2*(A*energy) ≤ (1+256*(256/3))*(k^2*b^2) := by
    nlinarith only [a2,mul_le_mul_of_nonneg_right k2 (sq_nonneg b),
      mul_le_mul_of_nonneg_left ae (mul_nonneg (by norm_num : 0≤(256:ℝ)) (sq_nonneg k))]
  have m := mul_le_mul literal_constant.2 bound (by positivity) (by norm_num)
  change _ ≤ (161*k*b)^2
  nlinarith only [m,mul_nonneg (sq_nonneg k) (sq_nonneg b)]

theorem analytic_line_eighth {x k sigma : ℝ} (hk : 1≤k) (hs : 0<sigma)
    (small : x ≤ (16*Real.pi/3)*(A*sigma/(32*k))) :
    x < (sigma/(4*Real.sqrt (U k)))/8 := by
  have kp : 0<k := by linarith
  have ep : 0≤energy := integral_nonneg (fun _ => sq_nonneg _)
  have a0:=mass_bounds.1
  have cc:=literal_constant.1
  have up : 0<U k := by unfold U; positivity
  have el : 2.7≤Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have eight := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2.7) el 8
  rw [←Real.exp_nat_mul] at eight
  norm_num at eight
  have tiny : (2*Real.pi/3)*161*Real.exp (-8) < 1/8 := by
    rw [Real.exp_neg,←div_eq_mul_inv,div_lt_iff₀ (Real.exp_pos _)]
    linarith [Real.pi_lt_d2]
  have left := mul_le_mul_of_nonneg_right small (show 0≤4*Real.sqrt (U k) by positivity)
  have algebra : (16*Real.pi/3)*(A*sigma/(32*k))*(4*Real.sqrt (U k)) =
      ((2*Real.pi/3)*sigma/k)*(A*Real.sqrt (U k)) := by ring
  rw [algebra] at left
  have bound := left.trans (mul_le_mul_of_nonneg_left (literal_upper hk) (by positivity))
  have cancel : ((2*Real.pi/3)*sigma/k)*(161*k*Real.exp (-8)) =
      ((2*Real.pi/3)*161*Real.exp (-8))*sigma := by field_simp
  rw [cancel] at bound
  rw [show sigma/(4*Real.sqrt (U k))/8=(sigma/8)/(4*Real.sqrt (U k)) by ring]
  apply (lt_div_iff₀ (by positivity)).2
  exact bound.trans_lt (by linarith only [mul_lt_mul_of_pos_right tiny hs])

end LiLiuRank.SignedBinFacts
