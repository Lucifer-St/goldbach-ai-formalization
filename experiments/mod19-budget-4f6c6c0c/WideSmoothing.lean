import Mathlib
import Main
import Conjectures.Goldbach.GmUnsmoothPsiAp

/- Adapted from the published GmUnsmoothPsiAp and the project's VariableSmoothing17.
The wider cap is valid for sqrt(x) >= 1152, which keeps delta at most 1/18.
The hypotheses on the primitive L-functions and actual arithmetic sum are retained. -/
noncomputable section
namespace Conjectures.Goldbach.GmUnsmoothPsiApAux.WideFourF
open Real Complex MeasureTheory Set Filter Finset ArithmeticFunction
open scoped Topology

lemma primitiveWide (hGRH : GRHHyp) {q d : ℕ} [NeZero q] (hq2 : 2 ≤ q)
    (hqm : q ≤ qmaxNat d) (hqm2 : 2 ≤ qmaxNat d) (hqm_le_d : qmaxNat d ≤ d)
    (χq : DirichletCharacter ℂ q) (hχq : χq.IsPrimitive) {x y δ : ℝ}
    (hx : 340000 ≤ x) (hd_lt : (d : ℝ) < Real.sqrt x)
    (hδ_lo : 2 / Real.sqrt x ≤ δ) (hδ18 : δ ≤ 1 / 18)
    (hy_lo : x * Real.exp (-δ) ≤ y) (hy_hi : y ≤ x * Real.exp δ) :
    ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χq (n : ZMod q)‖ ≤
      Real.sqrt y * (1 + δ ^ 2 / 8) *
        ((1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (qmaxNat d : ℝ) * Real.log (2 / δ)) -
          0.416 * Real.log (2 / δ) + 1.922 * Real.log (qmaxNat d : ℝ) + 11.232) +
      ((3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.012 +
        5 * (Real.log x + 2 * δ)) := by
  have hsx_ge : (583 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith only [hx])
  have hx0 : 0 < x := by linarith only [hx]
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ_lo
  have hδ12 : δ ≤ 1 / 2 := hδ18.trans (by norm_num)
  have hU36 : 36 ≤ 2 / δ := by rw [le_div_iff₀ hδ0]; nlinarith only [hsx_ge, hδ18]
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_lo
  have hexp_neg : 1 - δ ≤ Real.exp (-δ) := by linarith only [Real.add_one_le_exp (-δ)]
  have hy2 : 2 ≤ y := by
    have : 17 / 18 ≤ Real.exp (-δ) := by linarith only [hexp_neg, hδ18]
    nlinarith only [this, hy_lo, hx]
  let T : ℝ := x ^ 2
  have hT2 : 2 ≤ T := by dsimp [T]; nlinarith only [hx]
  obtain ⟨Z, hZ_mem, hZ_bnd⟩ := smoothed_explicit_sharp hGRH hq2 hqm χq hχq hy2 hδ0 hδ12 hT2
  have hlog_y_ub : Real.log y + δ - 1 / 8 ≤ Real.log x + 2 * δ := by
    have : Real.log y ≤ Real.log x + δ := by
      calc Real.log y ≤ Real.log (x * Real.exp δ) := Real.log_le_log hy_pos hy_hi
        _ = Real.log x + δ := by rw [Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp]
    linarith only [this, hδ0]
  have hlow_ub := zeroSum_bound_8 hqm2
  have hq_le_x : (q : ℝ) ≤ x := by
    have hqd : (q : ℝ) ≤ (d : ℝ) := by exact_mod_cast (hqm.trans hqm_le_d)
    have hsx_le_x : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨hx0.le, by nlinarith only [hx]⟩
    linarith only [hqd, hd_lt, hsx_le_x]
  have hgm_tail := primitiveCharacter_gm_tail (by omega : 1 ≤ q) hx hq_le_x hδ0 hδ_lo hδ18 hy_pos hy_hi
  let U := 2 / δ
  have hU_le_sx : U ≤ Real.sqrt x := by
    dsimp [U]; rw [div_le_iff₀ hδ0]
    have := (div_le_iff₀ (Real.sqrt_pos.mpr hx0)).mp hδ_lo
    linarith only [this]
  have hUT : U ≤ T := by
    have hsx_le_x : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨hx0.le, by nlinarith only [hx]⟩
    have hx_le_T : x ≤ T := by dsimp [T]; nlinarith only [hx]
    exact hU_le_sx.trans (hsx_le_x.trans hx_le_T)
  let w : ℂ → ℝ := fun z =>
    ‖((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z‖
  have hre_Z : ∀ ρ ∈ Z, ρ.re = 1 / 2 := fun ρ hρ => by
    rcases (hZ_mem ρ).mp hρ with ⟨h0, h1, _, hzero⟩
    exact GoldbachR581.Triangular.re_eq_half_of_grh hGRH hχq h0 h1 hzero
  have hw_eq : ∀ ρ ∈ Z, w ρ =
      Real.sqrt y * ((analyticOrderNatAt χq.LFunction ρ : ℝ) * ‖mellinKernel δ ρ‖ / ‖ρ‖) := by
    intro ρ hρ
    have hyz := norm_cpow_of_re_eq_half hy_pos (hre_Z ρ hρ)
    dsimp [w]; rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast, hyz]; ring
  let w0 : ℂ → ℝ := fun ρ => (analyticOrderNatAt χq.LFunction ρ : ℝ) * ‖mellinKernel δ ρ‖ / ‖ρ‖
  have hw1 : ∀ ρ ∈ Z, |ρ.im| ≤ 2 →
      w0 ρ ≤ (1 + δ ^ 2 / 32) * (2 * (analyticOrderNatAt χq.LFunction ρ : ℝ)) := by
    intro ρ hρ _
    have hre := hre_Z ρ hρ
    have hm := (mellinKernel_bound_half hδ0 hδ12 hre).1
    have hnorm := half_le_norm_of_re_eq_half hre
    have hinv : 1 / ‖ρ‖ ≤ 2 := by rw [div_le_iff₀ (by linarith only [hnorm])]; linarith only [hnorm]
    dsimp [w0]
    calc (analyticOrderNatAt χq.LFunction ρ : ℝ) * ‖mellinKernel δ ρ‖ / ‖ρ‖
        = ‖mellinKernel δ ρ‖ * ((analyticOrderNatAt χq.LFunction ρ : ℝ) * (1 / ‖ρ‖)) := by ring
      _ ≤ (1 + δ ^ 2 / 32) * ((analyticOrderNatAt χq.LFunction ρ : ℝ) * 2) := by gcongr
      _ = (1 + δ ^ 2 / 32) * (2 * (analyticOrderNatAt χq.LFunction ρ : ℝ)) := by ring
  have hw2 : ∀ ρ ∈ Z, 2 < |ρ.im| → |ρ.im| ≤ U →
      w0 ρ ≤ (1 + δ ^ 2 / 32) * ((analyticOrderNatAt χq.LFunction ρ : ℝ) / |ρ.im|) := by
    intro ρ hρ h2 _
    have hre := hre_Z ρ hρ
    have hm := (mellinKernel_bound_half hδ0 hδ12 hre).1
    have hnorm : |ρ.im| ≤ ‖ρ‖ := Complex.abs_im_le_norm ρ
    have hinv : 1 / ‖ρ‖ ≤ 1 / |ρ.im| := one_div_le_one_div_of_le (by linarith only [h2]) hnorm
    dsimp [w0]
    calc (analyticOrderNatAt χq.LFunction ρ : ℝ) * ‖mellinKernel δ ρ‖ / ‖ρ‖
        = ‖mellinKernel δ ρ‖ * ((analyticOrderNatAt χq.LFunction ρ : ℝ) * (1 / ‖ρ‖)) := by ring
      _ ≤ (1 + δ ^ 2 / 32) * ((analyticOrderNatAt χq.LFunction ρ : ℝ) * (1 / |ρ.im|)) := by gcongr
      _ = (1 + δ ^ 2 / 32) * ((analyticOrderNatAt χq.LFunction ρ : ℝ) / |ρ.im|) := by ring
  have hw3 : ∀ ρ ∈ Z, U < |ρ.im| → |ρ.im| ≤ T →
      w0 ρ ≤ (1 + δ ^ 2 / 8) * (U ^ 2 * (analyticOrderNatAt χq.LFunction ρ : ℝ) / |ρ.im| ^ 3) := by
    intro ρ hρ hU' _
    have hre := hre_Z ρ hρ
    have him : 0 < |ρ.im| := by linarith only [hU', hU36]
    have hm := (mellinKernel_bound_half hδ0 hδ12 hre).2 him
    have hnorm : |ρ.im| ≤ ‖ρ‖ := Complex.abs_im_le_norm ρ
    have hUeq : 4 / δ ^ 2 = U ^ 2 := by dsimp [U]; ring
    have h_ub : 4 * (1 + δ ^ 2 / 8) / (δ ^ 2 * ‖ρ‖ ^ 2) ≤ (1 + δ ^ 2 / 8) * U ^ 2 / |ρ.im| ^ 2 := by
      have h1 : 4 * (1 + δ ^ 2 / 8) / (δ ^ 2 * ‖ρ‖ ^ 2) = (1 + δ ^ 2 / 8) * U ^ 2 / ‖ρ‖ ^ 2 := by rw [← hUeq]; ring
      rw [h1]; gcongr
    have hm' : ‖mellinKernel δ ρ‖ ≤ (1 + δ ^ 2 / 8) * U ^ 2 / |ρ.im| ^ 2 := hm.trans h_ub
    have hinv : 1 / ‖ρ‖ ≤ 1 / |ρ.im| := one_div_le_one_div_of_le him hnorm
    dsimp [w0]
    calc (analyticOrderNatAt χq.LFunction ρ : ℝ) * ‖mellinKernel δ ρ‖ / ‖ρ‖
        = ‖mellinKernel δ ρ‖ * (1 / ‖ρ‖) * (analyticOrderNatAt χq.LFunction ρ : ℝ) := by ring
      _ ≤ ((1 + δ ^ 2 / 8) * U ^ 2 / |ρ.im| ^ 2) * (1 / |ρ.im|) * (analyticOrderNatAt χq.LFunction ρ : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hm' hinv (by positivity) (by positivity)) (Nat.cast_nonneg _)
      _ = (1 + δ ^ 2 / 8) * (U ^ 2 * (analyticOrderNatAt χq.LFunction ρ : ℝ) / |ρ.im| ^ 3) := by ring
  have hCmCt : 1 + δ ^ 2 / 32 ≤ 1 + δ ^ 2 / 8 := by linarith only [sq_nonneg δ]
  have hzsum := zero_sum_weight_bound hq2 hqm χq hχq (U := U) (T := T)
    (Cm := 1 + δ ^ 2 / 32) (Ct := 1 + δ ^ 2 / 8) (by linarith only [hU36]) hUT (by positivity) hCmCt Z hZ_mem w0 hw1 hw2 hw3
  have hztail := primitiveCharacter_zero_tail (by omega : 1 ≤ qmaxNat d) hqm_le_d hx hd_lt hδ0 hδ_lo
  have hzs_ub := primitiveCharacter_zero_sum_le hqm2 le_rfl hqm2 hδ0 hU36 (by positivity) hztail
  have hzero_le : ‖∑ z ∈ Z, ((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z‖ ≤
      Real.sqrt y * (1 + δ ^ 2 / 8) *
        ((1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (qmaxNat d : ℝ) * Real.log (2 / δ)) -
          0.416 * Real.log (2 / δ) + 1.922 * Real.log (qmaxNat d : ℝ) + 11.232) := by
    calc ‖∑ z ∈ Z, ((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z‖
        ≤ ∑ z ∈ Z, w z := norm_sum_le _ _
      _ = Real.sqrt y * ∑ z ∈ Z, w0 z := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ρ hρ => hw_eq ρ hρ
      _ ≤ Real.sqrt y * ((1 + δ ^ 2 / 32) * zeroSumPart12 (qmaxNat d) U + (1 + δ ^ 2 / 8) * (zeroSumPart3 (qmaxNat d) U + U ^ 2 * nUpper (qmaxNat d) T / T ^ 3)) :=
          mul_le_mul_of_nonneg_left hzsum (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt y * ((1 + δ ^ 2 / 8) * ((1 / Real.pi) * ((Real.log U) ^ 2 / 2 + Real.log (qmaxNat d : ℝ) * Real.log U) -
            0.416 * Real.log U + 1.922 * Real.log (qmaxNat d : ℝ) + 11.232)) :=
          mul_le_mul_of_nonneg_left hzs_ub (Real.sqrt_nonneg _)
      _ = _ := by ring
  let S_prim := ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
    ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χq (n : ZMod q)
  let Zs := ∑ z ∈ Z, ((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z
  calc ‖S_prim‖
      = ‖(S_prim + Zs) - Zs‖ := by congr 1; ring
    _ ≤ ‖S_prim + Zs‖ + ‖Zs‖ := norm_sub_le _ _
    _ ≤ (0.002 + ((3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.01 + 5 * (Real.log x + 2 * δ))) +
          Real.sqrt y * (1 + δ ^ 2 / 8) *
            ((1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (qmaxNat d : ℝ) * Real.log (2 / δ)) -
              0.416 * Real.log (2 / δ) + 1.922 * Real.log (qmaxNat d : ℝ) + 11.232) := by
        have h2 : ‖S_prim + Zs‖ ≤ 0.002 + ((3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.01 + 5 * (Real.log x + 2 * δ)) := by
          linarith only [hZ_bnd, hgm_tail, hlow_ub, hlog_y_ub]
        linarith only [h2, hzero_le]
    _ = _ := by ring

lemma nonprincipalWide (hGRH : GRHHyp) {d : ℕ} [NeZero d] (hd : 3 ≤ d)
    (χ : DirichletCharacter ℂ d) (hχ1 : χ ≠ 1) {x y δ : ℝ}
    (hx : 340000 ≤ x) (hd_lt : (d : ℝ) < Real.sqrt x)
    (hδ_lo : 2 / Real.sqrt x ≤ δ) (hδ18 : δ ≤ 1 / 18)
    (hy_lo : x * Real.exp (-δ) ≤ y) (hy_hi : y ≤ x * Real.exp δ) :
    ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)‖ ≤
      Real.sqrt y * (1 + δ ^ 2 / 8) *
        ((1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (qmaxNat d : ℝ) * Real.log (2 / δ)) -
          0.416 * Real.log (2 / δ) + 1.922 * Real.log (qmaxNat d : ℝ) + 11.232) +
      ((3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.012 +
        5 * (Real.log x + 2 * δ) + (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ)) := by
  have hx0 : 0 < x := by linarith
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ_lo
  have hexp_neg : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
  have hy2 : 2 ≤ y := by
    have : 17 / 18 ≤ Real.exp (-δ) := by linarith
    nlinarith
  set q := χ.conductor
  have hq2 : 2 ≤ q := two_le_conductor_of_ne_one χ hχ1
  haveI : NeZero q := ⟨by omega⟩
  have hqm : q ≤ qmaxNat d := conductor_le_qmaxNat hd χ
  have hqm2 : 2 ≤ qmaxNat d := hq2.trans hqm
  have hqm_le_d : qmaxNat d ≤ d := by
    unfold qmaxNat
    split_ifs <;> omega
  let χq := χ.primitiveCharacter
  have hχq : χq.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hagree : ∀ n : ℕ, Nat.Coprime n d → χ (n : ZMod d) = χq (n : ZMod q) := fun n hn => by
    dsimp [χq]; simpa using (χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime).symm
  have heuler := smoothed_euler_loss χ χq hagree hy2 hδ0
  have heuler_ub : (d.primeFactors.card : ℝ) * Real.log (Real.exp δ * y) ≤
      (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ) := by
    have hcard := card_primeFactors_le_log_div_log2 d (by omega)
    have hlog_y : Real.log (Real.exp δ * y) ≤ Real.log x + 2 * δ := by
      have hle : Real.exp δ * y ≤ x * Real.exp (2 * δ) := by
        calc Real.exp δ * y ≤ Real.exp δ * (x * Real.exp δ) := mul_le_mul_of_nonneg_left hy_hi (Real.exp_pos _).le
          _ = x * (Real.exp δ * Real.exp δ) := by ring
          _ = x * Real.exp (2 * δ) := by rw [← Real.exp_add, two_mul]
      calc Real.log (Real.exp δ * y) ≤ Real.log (x * Real.exp (2 * δ)) := Real.log_le_log (by positivity) hle
        _ = Real.log x + 2 * δ := by rw [Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp]
    have hlog_nn : 0 ≤ Real.log (Real.exp δ * y) := Real.log_nonneg (by
      have : 1 ≤ Real.exp δ := Real.one_le_exp hδ0.le
      nlinarith)
    exact mul_le_mul hcard hlog_y hlog_nn (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d)))
      (Real.log_pos (by norm_num)).le)
  have hprim := primitiveWide hGRH hq2 hqm hqm2 hqm_le_d χq hχq hx hd_lt hδ_lo hδ18 hy_lo hy_hi
  let S_χ := ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)
  let S_prim := ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χq (n : ZMod q)
  have htri : ‖S_χ‖ ≤ ‖S_χ - S_prim‖ + ‖S_prim‖ := by
    calc ‖S_χ‖ = ‖(S_χ - S_prim) + S_prim‖ := by ring_nf
      _ ≤ ‖S_χ - S_prim‖ + ‖S_prim‖ := norm_add_le _ _
  have h1 : ‖S_χ - S_prim‖ ≤ (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ) := heuler.trans heuler_ub
  linarith only [htri, h1, hprim]

lemma part2_orth_sum_bound (c : ℝ) (hc2 : 2 ≤ c) (hc64 : c ≤ 64) (hGRH : GRHHyp) {d a : ℕ} (hd : 3 ≤ d) (ha : Nat.Coprime a d)
    {x : ℝ} (hx : 340000 ≤ x) (hw : 1152 ≤ Real.sqrt x) (hd_lt : (d : ℝ) < Real.sqrt x) {y : ℝ}
    (hsy_ratio : Real.sqrt y / Real.sqrt x ≤ Real.exp ((c / Real.sqrt x) / 2))
    (hyl : x * Real.exp (-(c / Real.sqrt x)) ≤ y)
    (hyh : y ≤ x * Real.exp (c / Real.sqrt x)) :
    let δ : ℝ := c / Real.sqrt x
    let p123 : ℝ := (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (qmaxNat d : ℝ) * Real.log (2 / δ)) -
      0.416 * Real.log (2 / δ) + 1.922 * Real.log (qmaxNat d : ℝ) + 11.232
    let extra : ℝ := (3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.012 +
      5 * (Real.log x + 2 * δ) + (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ)
    let φ : ℝ := (d.totient : ℝ)
    let S_ap := ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      if Nat.ModEq d n a then ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) else (0 : ℝ)
    let S_princ := (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) *
        (1 : DirichletCharacter ℂ d) (n : ZMod d)).re
    |φ * S_ap - S_princ| ≤ (φ - 1) * (Real.sqrt y * (1 + δ ^ 2 / 8) * p123 + extra) := by
  haveI : NeZero d := ⟨by omega⟩
  intro δ p123 extra φ S_ap S_princ
  have hx0 : 0 < x := by linarith only [hx]
  have hsx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hφ2 : (2 : ℝ) ≤ φ := by dsimp [φ]; exact_mod_cast totient_ge_two_of_three_le hd
  have hδ_lo : 2 / Real.sqrt x ≤ δ := by dsimp [δ]; gcongr
  have hδ_hi : δ ≤ 64 / Real.sqrt x := by dsimp [δ]; gcongr
  have smallDelta : δ ≤ 1/18 := hδ_hi.trans (by rw [div_le_iff₀ hsx_pos]; linarith only [hw])
  have hcards : ((Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1)).card : ℝ) = φ - 1 := by
    classical
    have hc1 := Finset.card_filter_add_card_filter_not (fun χ : DirichletCharacter ℂ d => χ ≠ 1) (s := Finset.univ)
    have heq1 : (Finset.univ.filter (fun χ : DirichletCharacter ℂ d => ¬ χ ≠ 1)) = {1} := by ext χ; simp
    rw [heq1, Finset.card_singleton] at hc1
    have hcard_univ : (Finset.univ : Finset (DirichletCharacter ℂ d)).card = d.totient := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    have hsub : ((Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1)).card : ℕ) + 1 = d.totient := by omega
    have hsubR : ((Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1)).card : ℝ) + 1 = φ := by
      dsimp [φ]; exact_mod_cast hsub
    linarith only [hsubR]
  have horth := smooth_orthogonality (d := d) ha y δ
  have hS_ap_re : (φ * S_ap : ℝ) = ((d.totient : ℂ) *
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        if Nat.ModEq d n a then
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ)
        else 0)).re := by
    rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun n _ => ?_; split_ifs <;> simp
  have hsplit_char :
      ∑ χ : DirichletCharacter ℂ d, χ (a : ZMod d)⁻¹ *
        ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d) =
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) *
          (1 : DirichletCharacter ℂ d) (n : ZMod d)) +
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1), χ (a : ZMod d)⁻¹ *
        ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d) := by
    have ha1 : (1 : DirichletCharacter ℂ d) (a : ZMod d)⁻¹ = 1 := by
      have hu : IsUnit (a : ZMod d)⁻¹ := by
        obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime a d).mpr ha
        rw [← hu, ZMod.inv_coe_unit]; exact (u⁻¹).isUnit
      exact MulChar.one_apply hu
    have h1 := Finset.add_sum_erase Finset.univ (fun χ : DirichletCharacter ℂ d => χ (a : ZMod d)⁻¹ *
      ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d))
      (Finset.mem_univ 1)
    have heq_f : Finset.univ.erase (1 : DirichletCharacter ℂ d) =
        Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1) := by ext χ; simp
    rw [← h1, ha1, one_mul, heq_f]
  have hdiff_eq : |φ * S_ap - S_princ| =
      |(∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1), χ (a : ZMod d)⁻¹ *
        ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)).re| := by
    rw [hS_ap_re, horth, hsplit_char, Complex.add_re]; congr 1; dsimp [S_princ]; ring
  rw [hdiff_eq]
  calc |(∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1), χ (a : ZMod d)⁻¹ *
        ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)).re|
      ≤ ‖∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1), χ (a : ZMod d)⁻¹ *
          ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
            ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)‖ :=
        Complex.abs_re_le_norm _
    _ ≤ ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
          ‖χ (a : ZMod d)⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
            ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)‖ :=
        norm_sum_le (Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1))
          (fun χ => χ (a : ZMod d)⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
            ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d))
    _ ≤ ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
          (Real.sqrt y * (1 + δ ^ 2 / 8) * p123 + extra) := by
        refine Finset.sum_le_sum fun χ hχ => ?_
        have hχ1 : χ ≠ 1 := (Finset.mem_filter.mp hχ).2
        rw [norm_mul]
        have h1 : ‖χ (a : ZMod d)⁻¹‖ *
            ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
              ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)‖ ≤
            ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
              ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)‖ :=
          mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one (a : ZMod d)⁻¹)
        exact h1.trans (nonprincipalWide hGRH hd χ hχ1 hx hd_lt hδ_lo smallDelta hyl hyh)
    _ = (φ - 1) * (Real.sqrt y * (1 + δ ^ 2 / 8) * p123 + extra) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcards]

lemma part2_norm_error_lo (c : ℝ) (hc2 : 2 ≤ c) (hc64 : c ≤ 64) (hGRH : GRHHyp) {d a : ℕ} (hd : 3 ≤ d) (ha : Nat.Coprime a d)
    {x : ℝ} (hx : 340000 ≤ x) (hw : 1152 ≤ Real.sqrt x) (hd_lt : (d : ℝ) < Real.sqrt x) :
    let δ : ℝ := c / Real.sqrt x
    let p123 : ℝ := (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (qmaxNat d : ℝ) * Real.log (2 / δ)) -
      0.416 * Real.log (2 / δ) + 1.922 * Real.log (qmaxNat d : ℝ) + 11.232
    let extra : ℝ := (3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.012 +
      5 * (Real.log x + 2 * δ) + (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ)
    let φ : ℝ := (d.totient : ℝ)
    let err_lo : ℝ := ((φ - 1) / φ) * ((1 + δ ^ 2 / 8) * p123 + extra / Real.sqrt x) +
      (1 / φ) * (Real.log x) ^ 2 / (8 * Real.pi) +
      (1 / φ) * (Real.log (d : ℝ) / Real.log 2) * Real.log x / Real.sqrt x + c / φ
    x / φ - Real.sqrt x * err_lo ≤ psiAP x d a := by
  haveI : NeZero d := ⟨by omega⟩
  intro δ p123 extra φ err_lo
  have hx0 : 0 < x := by linarith only [hx]
  have hsx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsx_ge : (583 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith only [hx])
  have hφ2 : (2 : ℝ) ≤ φ := by dsimp [φ]; exact_mod_cast totient_ge_two_of_three_le hd
  have hφpos : 0 < φ := by linarith only [hφ2]
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ_lo : 2 / Real.sqrt x ≤ δ := by dsimp [δ]; gcongr
  have hδ_hi : δ ≤ 64 / Real.sqrt x := by dsimp [δ]; gcongr
  have hδ18 : δ ≤ 1 / 18 := hδ_hi.trans (by rw [div_le_iff₀ hsx_pos]; linarith only [hw])
  have hsw_lo := (smoothPhi_ap_sandwich (by linarith only [hx] : 2 ≤ x) hδ0 d a).1
  have hx_ge100 : (300000 : ℝ) ≤ x * Real.exp (-2 * δ) := by
    have h1 : 1 - 2 * δ ≤ Real.exp (-2 * δ) := by linarith only [Real.add_one_le_exp (-2 * δ)]
    nlinarith only [h1, hδ0, hδ18, hx]
  obtain ⟨y, hy_def⟩ : ∃ y : ℝ, y = x * Real.exp (-δ) := ⟨_, rfl⟩
  have hy_pos : 0 < y := by rw [hy_def]; positivity
  have hyl : x * Real.exp (-δ) ≤ y := hy_def.symm.le
  have hyh : y ≤ x * Real.exp δ := by rw [hy_def]; gcongr; linarith only [hδ0]
  have hsy_sq : Real.sqrt y = Real.sqrt x * Real.exp (-δ / 2) := by
    rw [hy_def, Real.sqrt_mul hx0.le]
    congr 1
    refine (Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le).mpr ?_
    rw [← Real.exp_add]; ring_nf
  have hsy_le : Real.sqrt y ≤ Real.sqrt x := by
    rw [hsy_sq]; exact mul_le_of_le_one_right hsx_pos.le (Real.exp_le_one_iff.mpr (by linarith only [hδ0]))
  have hsy_ratio : Real.sqrt y / Real.sqrt x ≤ Real.exp (δ / 2) := by
    rw [hsy_sq, mul_div_cancel_left₀ _ hsx_pos.ne']
    exact Real.exp_le_exp.mpr (by linarith only [hδ0])
  have ho_raw := part2_orth_sum_bound c hc2 hc64 hGRH hd ha hx hw hd_lt hsy_ratio hyl hyh
  change |φ * (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      if Nat.ModEq d n a then ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) else (0 : ℝ)) -
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) *
          (1 : DirichletCharacter ℂ d) (n : ZMod d)).re| ≤
      (φ - 1) * (Real.sqrt y * (1 + δ ^ 2 / 8) * p123 + extra) at ho_raw
  have ho := (abs_le.mp ho_raw).1
  have hylo : 73.2 ≤ y * Real.exp (-δ) := by
    have : y * Real.exp (-δ) = x * Real.exp (-2 * δ) := by rw [hy_def, mul_assoc, ← Real.exp_add]; ring_nf
    linarith only [this, hx_ge100]
  have hprinc := (smooth_principal_avg_bounds hGRH hd hylo hδ0).1
  have hyexp_x : y * Real.exp δ = x := by
    rw [hy_def, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hlog_ey : Real.log (Real.exp δ * y) = Real.log x := by rw [mul_comm, hyexp_x]
  conv at hprinc => lhs; rw [hyexp_x, hlog_ey]
  have hsinh1 : 1 ≤ ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 := by
    have heq : (Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ =
        (Real.exp (δ / 2) - Real.exp (-(δ / 2))) / (2 * (δ / 2)) := by ring
    rw [heq]; exact sinh_div_sq_ge_one (by positivity)
  have hmain_lo : y ≤ y * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 :=
    le_mul_of_one_le_right hy_pos.le hsinh1
  have hx_sub_y : x - y ≤ Real.sqrt x * c := by
    have h1 : 1 - Real.exp (-δ) ≤ δ := one_sub_exp_neg_le_of_nonneg
    calc x - y = x * (1 - Real.exp (-δ)) := by rw [hy_def]; ring
      _ ≤ x * δ := mul_le_mul_of_nonneg_left h1 hx0.le
      _ = (Real.sqrt x * Real.sqrt x) * (c / Real.sqrt x) := by rw [Real.mul_self_sqrt hx0.le]
      _ = Real.sqrt x * c := by field_simp [hsx_pos.ne']
  have hcard_le : (d.primeFactors.card : ℝ) * Real.log x ≤ (Real.log (d : ℝ) / Real.log 2) * Real.log x :=
    mul_le_mul_of_nonneg_right (card_primeFactors_le_log_div_log2 d (by omega)) (Real.log_nonneg (by linarith only [hx]))
  have hp123_pos : 0 ≤ (1 + δ ^ 2 / 8) * p123 := by
    have hdq0 : 0 ≤ Real.log (qmaxNat d : ℝ) := by
      apply Real.log_nonneg; unfold qmaxNat; split_ifs <;> exact_mod_cast (by omega : 1 ≤ _)
    have hU36 : 36 ≤ 2 / δ := by rw [le_div_iff₀ hδ0]; nlinarith only [hsx_ge, hδ18]
    have hlU0 : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by linarith only [hU36])
    have hp_nn : 0 ≤ p123 := by
      dsimp [p123]
      have hpi4 : Real.pi ≤ 4 := Real.pi_lt_d4.le.trans (by norm_num)
      have hinv4 : (1 / 4 : ℝ) ≤ 1 / Real.pi := one_div_le_one_div_of_le Real.pi_pos hpi4
      have hquad : (Real.log (2 / δ)) ^ 2 / 8 ≤ (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (qmaxNat d : ℝ) * Real.log (2 / δ)) := by
        have h1 : (Real.log (2 / δ)) ^ 2 / 2 ≤ (Real.log (2 / δ)) ^ 2 / 2 + Real.log (qmaxNat d : ℝ) * Real.log (2 / δ) := by
          linarith only [mul_nonneg hdq0 hlU0]
        calc (Real.log (2 / δ)) ^ 2 / 8 = (1 / 4 : ℝ) * ((Real.log (2 / δ)) ^ 2 / 2) := by ring
          _ ≤ (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (qmaxNat d : ℝ) * Real.log (2 / δ)) :=
              mul_le_mul hinv4 h1 (by positivity) (by positivity)
      have hlin_u : 0 ≤ (Real.log (2 / δ)) ^ 2 / 8 - 0.416 * Real.log (2 / δ) + 11.232 := by
        have : 0 ≤ (Real.log (2 / δ) - 1.664) ^ 2 := sq_nonneg _; linarith only [this]
      linarith only [hquad, hlin_u, hdq0]
    positivity
  have hnonp_le : Real.sqrt y * (1 + δ ^ 2 / 8) * p123 ≤ Real.sqrt x * (1 + δ ^ 2 / 8) * p123 := by
    calc Real.sqrt y * (1 + δ ^ 2 / 8) * p123 = Real.sqrt y * ((1 + δ ^ 2 / 8) * p123) := by ring
      _ ≤ Real.sqrt x * ((1 + δ ^ 2 / 8) * p123) := mul_le_mul_of_nonneg_right hsy_le hp123_pos
      _ = Real.sqrt x * (1 + δ ^ 2 / 8) * p123 := by ring
  have hcombine : x - φ * psiAP x d a ≤ Real.sqrt x * (φ * err_lo) := by
    have hsw' : (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        if Nat.ModEq d n a then ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) else (0 : ℝ)) ≤ psiAP x d a := by
      simpa only [← hy_def] using hsw_lo
    have hmul_phi := mul_le_mul_of_nonneg_left hsw' hφpos.le
    have hnonp_mul : (φ - 1) * (Real.sqrt y * (1 + δ ^ 2 / 8) * p123 + extra) ≤
        (φ - 1) * (Real.sqrt x * (1 + δ ^ 2 / 8) * p123 + extra) :=
      mul_le_mul_of_nonneg_left (by linarith only [hnonp_le]) (by linarith only [hφ2])
    have h1 : φ * psiAP x d a ≥ x - Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) -
        (Real.log (d : ℝ) / Real.log 2) * Real.log x - Real.sqrt x * c -
        (φ - 1) * (Real.sqrt x * (1 + δ ^ 2 / 8) * p123 + extra) :=
      by linarith only [hmul_phi, ho, hprinc, hmain_lo, hx_sub_y, hcard_le, hnonp_mul]
    have halg : Real.sqrt x * (φ * err_lo) =
        (φ - 1) * (Real.sqrt x * (1 + δ ^ 2 / 8) * p123 + extra) +
        Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) +
        (Real.log (d : ℝ) / Real.log 2) * Real.log x + Real.sqrt x * c := by
      dsimp [err_lo]; field_simp [hφpos.ne', hsx_pos.ne']
    linarith only [h1, halg]
  rw [sub_le_iff_le_add]
  have hdiv : x / φ ≤ psiAP x d a + Real.sqrt x * err_lo := by
    refine (div_le_iff₀ hφpos).mpr ?_
    calc x = (x - φ * psiAP x d a) + φ * psiAP x d a := by ring
      _ ≤ Real.sqrt x * (φ * err_lo) + φ * psiAP x d a := add_le_add hcombine le_rfl
      _ = (psiAP x d a + Real.sqrt x * err_lo) * φ := by ring
  linarith only [hdiv]

lemma part2_norm_error_hi (c : ℝ) (hc2 : 2 ≤ c) (hc64 : c ≤ 64) (hGRH : GRHHyp) {d a : ℕ} (hd : 3 ≤ d) (ha : Nat.Coprime a d)
    {x : ℝ} (hx : 340000 ≤ x) (hw : 1152 ≤ Real.sqrt x) (hd_lt : (d : ℝ) < Real.sqrt x) :
    let δ : ℝ := c / Real.sqrt x
    let p123 : ℝ := (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (qmaxNat d : ℝ) * Real.log (2 / δ)) -
      0.416 * Real.log (2 / δ) + 1.922 * Real.log (qmaxNat d : ℝ) + 11.232
    let extra : ℝ := (3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.012 +
      5 * (Real.log x + 2 * δ) + (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ)
    let φ : ℝ := (d.totient : ℝ)
    let err_hi : ℝ := ((φ - 1) / φ) * (Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * p123 + extra / Real.sqrt x) +
      (1 / φ) * Real.exp δ * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi) +
      (c / φ) * (1 + 1.2 * δ)
    psiAP x d a ≤ x / φ + Real.sqrt x * err_hi := by
  haveI : NeZero d := ⟨by omega⟩
  intro δ p123 extra φ err_hi
  have hx0 : 0 < x := by linarith only [hx]
  have hsx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsx_ge : (583 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith only [hx])
  have hφ2 : (2 : ℝ) ≤ φ := by dsimp [φ]; exact_mod_cast totient_ge_two_of_three_le hd
  have hφpos : 0 < φ := by linarith only [hφ2]
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ_lo : 2 / Real.sqrt x ≤ δ := by dsimp [δ]; gcongr
  have hδ_hi : δ ≤ 64 / Real.sqrt x := by dsimp [δ]; gcongr
  have hδ18 : δ ≤ 1 / 18 := hδ_hi.trans (by rw [div_le_iff₀ hsx_pos]; linarith only [hw])
  have hsw_hi := (smoothPhi_ap_sandwich (by linarith only [hx] : 2 ≤ x) hδ0 d a).2
  obtain ⟨y, hy_def⟩ : ∃ y : ℝ, y = x * Real.exp δ := ⟨_, rfl⟩
  have hy_pos : 0 < y := by rw [hy_def]; positivity
  have hyl : x * Real.exp (-δ) ≤ y := by rw [hy_def]; gcongr; linarith only [hδ0]
  have hyh : y ≤ x * Real.exp δ := hy_def.le
  have hsy_sq : Real.sqrt y = Real.sqrt x * Real.exp (δ / 2) := by
    rw [hy_def, Real.sqrt_mul hx0.le]
    congr 1
    refine (Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le).mpr ?_
    rw [← Real.exp_add]; ring_nf
  have hsy_ratio : Real.sqrt y / Real.sqrt x ≤ Real.exp (δ / 2) := by
    rw [hsy_sq]; field_simp [hsx_pos.ne']; exact le_rfl
  have ho_raw := part2_orth_sum_bound c hc2 hc64 hGRH hd ha hx hw hd_lt hsy_ratio hyl hyh
  change |φ * (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      if Nat.ModEq d n a then ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) else (0 : ℝ)) -
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) *
          (1 : DirichletCharacter ℂ d) (n : ZMod d)).re| ≤
      (φ - 1) * (Real.sqrt y * (1 + δ ^ 2 / 8) * p123 + extra) at ho_raw
  have ho := (abs_le.mp ho_raw).2
  have hylo : 73.2 ≤ y * Real.exp (-δ) := by
    have : y * Real.exp (-δ) = x := by rw [hy_def, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    linarith only [this, hx]
  have hprinc := (smooth_principal_avg_bounds hGRH hd hylo hδ0).2
  have hyexp_x : y * Real.exp δ = x * Real.exp (2 * δ) := by rw [hy_def, mul_assoc, ← Real.exp_add, two_mul]
  have hsqrt_x2 : Real.sqrt (x * Real.exp (2 * δ)) = Real.sqrt x * Real.exp δ := by
    rw [Real.sqrt_mul hx0.le]
    congr 1
    refine (Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le).mpr ?_
    rw [← Real.exp_add]; ring_nf
  have hlog_x2 : Real.log (x * Real.exp (2 * δ)) = Real.log x + 2 * δ := by
    rw [Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp]
  conv at hprinc => rhs; rw [hyexp_x, hsqrt_x2, hlog_x2]
  have hsinh2 : ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 ≤ 1 + δ ^ 2 / 8 := by
    have heq : (Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ =
        (Real.exp (δ / 2) - Real.exp (-(δ / 2))) / (2 * (δ / 2)) := by ring
    rw [heq]
    have hs := sinh_div_sq_le (by positivity : 0 < δ / 2) (by linarith only [hδ18])
    linarith only [hs]
  have hexp_12 : Real.exp δ * (1 + δ ^ 2 / 8) - 1 ≤ δ * (1 + 1.2 * δ) := by
    have he1 : Real.exp δ - 1 ≤ δ + δ ^ 2 := exp_sub_one_le_of_nonneg_le_half hδ0.le (by linarith only [hδ18])
    have h18_sq : δ ^ 2 ≤ 1 / 324 := by nlinarith only [hδ0, hδ18]
    have hprod : Real.exp δ * (1 + δ ^ 2 / 8) ≤ (1 + δ + δ ^ 2) * (1 + δ ^ 2 / 8) :=
      mul_le_mul (by linarith only [he1]) le_rfl (by positivity) (by positivity)
    have hexp_ring : (1 + δ + δ ^ 2) * (1 + δ ^ 2 / 8) - 1 =
        δ + (9 / 8 : ℝ) * δ ^ 2 + (δ ^ 2 * (δ + δ ^ 2)) / 8 := by ring
    have hdeg : δ ^ 2 * (δ + δ ^ 2) ≤ δ ^ 2 * (1 / 18 + 1 / 324) :=
      mul_le_mul_of_nonneg_left (by linarith only [hδ18, h18_sq]) (sq_nonneg δ)
    linarith only [hprod, hexp_ring, hdeg, sq_nonneg δ]
  have hsh_hi : y * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 - x ≤ Real.sqrt x * c * (1 + 1.2 * δ) := by
    calc y * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 - x
        ≤ y * (1 + δ ^ 2 / 8) - x := by gcongr
      _ = x * (Real.exp δ * (1 + δ ^ 2 / 8) - 1) := by rw [hy_def]; ring
      _ ≤ x * (δ * (1 + 1.2 * δ)) := mul_le_mul_of_nonneg_left hexp_12 hx0.le
      _ = (Real.sqrt x * Real.sqrt x) * (c / Real.sqrt x * (1 + 1.2 * δ)) := by rw [Real.mul_self_sqrt hx0.le]
      _ = Real.sqrt x * c * (1 + 1.2 * δ) := by field_simp [hsx_pos.ne']
  have hsw' : psiAP x d a ≤ ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      if Nat.ModEq d n a then ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) else (0 : ℝ) := by
    simpa only [← hy_def] using hsw_hi
  have h1 : φ * psiAP x d a - x ≤
      Real.sqrt x * c * (1 + 1.2 * δ) +
      Real.sqrt x * Real.exp δ * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi) +
      (φ - 1) * (Real.sqrt x * Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * p123 + extra) := by
    have hmul_sy : Real.sqrt y * (1 + δ ^ 2 / 8) * p123 =
        Real.sqrt x * Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * p123 := by rw [hsy_sq]
    rw [hmul_sy] at ho
    have hmul_phi := mul_le_mul_of_nonneg_left hsw' hφpos.le
    linarith only [hmul_phi, ho, hprinc, hsh_hi]
  have halg : Real.sqrt x * (φ * err_hi) =
      (φ - 1) * (Real.sqrt x * Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * p123 + extra) +
      Real.sqrt x * Real.exp δ * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi) +
      Real.sqrt x * c * (1 + 1.2 * δ) := by
    dsimp [err_hi]; field_simp [hφpos.ne', hsx_pos.ne']
  have hdiv_eq : x / φ + Real.sqrt x * err_hi = (x + φ * (Real.sqrt x * err_hi)) / φ := by
    field_simp [hφpos.ne']
  rw [hdiv_eq]
  refine (le_div_iff₀' hφpos).mpr ?_
  calc φ * psiAP x d a = (φ * psiAP x d a - x) + x := by ring
    _ ≤ Real.sqrt x * (φ * err_hi) + x := add_le_add (by linarith only [h1, halg]) le_rfl
    _ = x + φ * (Real.sqrt x * err_hi) := by ring

lemma part2_norm_error_bound (c : ℝ) (hc2 : 2 ≤ c) (hc64 : c ≤ 64) (hGRH : GRHHyp) {d a : ℕ} (hd : 3 ≤ d) (ha : Nat.Coprime a d)
    {x : ℝ} (hx : 340000 ≤ x) (hw : 1152 ≤ Real.sqrt x) (hd_lt : (d : ℝ) < Real.sqrt x) :
    let δ : ℝ := c / Real.sqrt x
    let p123 : ℝ := (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (qmaxNat d : ℝ) * Real.log (2 / δ)) -
      0.416 * Real.log (2 / δ) + 1.922 * Real.log (qmaxNat d : ℝ) + 11.232
    let extra : ℝ := (3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.012 +
      5 * (Real.log x + 2 * δ) + (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ)
    let φ : ℝ := (d.totient : ℝ)
    let err_lo : ℝ := ((φ - 1) / φ) * ((1 + δ ^ 2 / 8) * p123 + extra / Real.sqrt x) +
      (1 / φ) * (Real.log x) ^ 2 / (8 * Real.pi) +
      (1 / φ) * (Real.log (d : ℝ) / Real.log 2) * Real.log x / Real.sqrt x + c / φ
    let err_hi : ℝ := ((φ - 1) / φ) * (Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * p123 + extra / Real.sqrt x) +
      (1 / φ) * Real.exp δ * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi) +
      (c / φ) * (1 + 1.2 * δ)
    x / φ - Real.sqrt x * err_lo ≤ psiAP x d a ∧ psiAP x d a ≤ x / φ + Real.sqrt x * err_hi :=
  ⟨part2_norm_error_lo c hc2 hc64 hGRH hd ha hx hw hd_lt, part2_norm_error_hi c hc2 hc64 hGRH hd ha hx hw hd_lt⟩



#print axioms part2_norm_error_bound
end Conjectures.Goldbach.GmUnsmoothPsiApAux.WideFourF
end
