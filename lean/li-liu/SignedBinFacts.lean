import SignedTailBridge
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.Complex.ExponentialBounds

namespace LiLiuRank.SignedBinFacts
open Finset MeasureTheory Set

noncomputable def rho (u : ℝ) :=
  if 0<u ∧ u<1 then Real.exp (-(1/(u*(1-u)))) else 0
noncomputable def A : ℝ := ∫ u : ℝ, rho u^2

theorem mass_bounds : 0<A ∧ A≤Real.exp (-8) := by
  let S := Ioo (0:ℝ) 1
  let major := S.indicator (fun _ : ℝ => Real.exp (-8))
  have bound (x : ℝ) : rho x^2 ≤ major x := by
    by_cases h : x∈S
    · change rho x^2 ≤ S.indicator (fun _ : ℝ => Real.exp (-8)) x
      rw [Set.indicator_of_mem h, rho,ite_eq_left (show 0<x ∧ x<1 from h)]
      have a := SignedTail.peak h.1 h.2
      have b := pow_le_pow_left₀ (Real.exp_pos _).le a 2
      exact b.trans_eq (by rw [←Real.exp_nat_mul]; norm_num)
    · rw [rho,ite_eq_right (show ¬(0<x ∧ x<1) from h),show major x=0 from Set.indicator_of_notMem h _]; norm_num
  have μ : volume S ≠ ⊤ := by simp [S,Real.volume_Ioo]
  have iM : Integrable major := (integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_const μ)
  have meas : Measurable rho := by
    unfold rho
    apply Measurable.ite (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))
    · fun_prop
    · fun_prop
  have integ : Integrable (fun x => rho x ^ 2) :=
    iM.mono' (meas.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall
      fun x => by simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (rho x))] using bound x)
  have support_eq : Function.support (fun x => rho x^2) = S := by
    ext x
    change (rho x^2≠0) ↔ 0<x ∧ x<1
    by_cases h : (0<x ∧ x<1) <;> simp [rho,h]
  have whole : (∫ x, major x) = Real.exp (-8) := by
    rw [show (∫ x, major x) = ∫ x in S, Real.exp (-8) from integral_indicator measurableSet_Ioo]
    simp [S,measureReal_def,Real.volume_Ioo]
  constructor
  · apply (integral_pos_iff_support_of_nonneg (fun x => sq_nonneg _) integ).2
    rw [support_eq]
    simp [S,Real.volume_Ioo]
  · exact (integral_mono integ iM bound).trans_eq whole

noncomputable def correction (p : Nat) : ℝ :=
  if p.Prime ∧ 2<p then 1/((p:ℝ)-1)^2 else 0
noncomputable def twin (p : Nat) : ℝ :=
  if p.Prime ∧ 2<p then 1-1/((p:ℝ)-1)^2 else 1

private theorem correction_bounds (n : Nat) :
    0 ≤ correction n ∧ correction n ≤ 4*(1/(n:ℝ)^2) := by
  unfold correction
  split
  next h =>
    have r : 2 < (n:ℝ) := by exact_mod_cast h.2
    constructor
    · positivity
    · have p : 0<(n:ℝ)-1 := by linarith
      rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (show 0≤(n:ℝ)-2 by linarith) (show 0≤3*(n:ℝ)-2 by linarith)]
  next => exact ⟨le_rfl,by positivity⟩

theorem twin_product : Multipliable twin := by
  have summ := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left 4
  have abs_sum : Summable (fun n => ‖correction n‖) := .of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
    rw [Real.norm_eq_abs,abs_of_nonneg (correction_bounds n).1]
    exact (correction_bounds n).2) summ
  apply (multipliable_one_sub_of_summable abs_sum).congr
  intro i
  by_cases h : (i.Prime ∧ 2 < i) <;> simp [twin,correction,h]

theorem twin_upper : ∏' n, twin n ≤ 1 := by
  apply le_of_tendsto' twin_product.hasProd
  intro s
  apply Finset.prod_le_one₀
  · intro n _
    unfold twin
    split
    next h =>
      have r : 2 < (n:ℝ) := by exact_mod_cast h.2
      have den : 1≤((n:ℝ)-1)^2 := by nlinarith [sq_nonneg ((n:ℝ)-2)]
      linarith [(one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) den)]
    next => norm_num
  · intro n _
    unfold twin
    split <;> first | exact le_rfl | exact sub_le_self _ (by positivity)

end LiLiuRank.SignedBinFacts
