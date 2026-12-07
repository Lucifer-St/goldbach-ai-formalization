import cad899.abel.RealAbel

open private MertensGrid.Abel.strict_endpoint MertensGrid.Abel.prime_sum_increment
  MertensGrid.Abel.decay MertensGrid.Abel.constant_eq from cad899.abel.RealAbel

namespace MertensGrid.Abel.Pilot784
open Finset Filter Topology Real MeasureTheory Asymptotics Mertens GoldbachMertensSum
open scoped Interval
noncomputable section

/-- The verified Abel argument, keeping the one-sided endpoint coefficient free. -/
theorem strict_lower_with_powers_at (c : ℝ) {u : ℝ} (hu : (10 : ℝ) ^ 9 ≤ u)
    (hpsi : u - Chebyshev.psi u ≤ c * Real.sqrt u)
    (P : Finset (ℕ × ℕ))
    (valid : ∀ z ∈ P, z.1.Prime ∧ 2 ≤ z.2 ∧ u < ((z.1 ^ z.2 : ℕ) : ℝ)) :
    -(c + 0.0525) / (Real.sqrt u * log u) - 1 / u +
        (∑ z ∈ P, 1 / ((z.2 : ℝ) * (z.1 : ℝ) ^ z.2)) ≤
      strictSum u - log (log u) - mertensConstant := by
  have hu2 : 2 ≤ u := by linarith only [hu]
  have hu0 : 0 < u := by linarith only [hu2]
  have hln : 0 < log u := log_pos (by linarith only [hu2])
  have hpos := Real.sqrt_pos.mpr hu0
  have hsmall : -c / (Real.sqrt u * log u) ≤ (Chebyshev.psi u - u) * w u := by
    calc
      _ = -(c * Real.sqrt u) / ((Real.sqrt u * Real.sqrt u) * log u) := by
        field_simp [hpos.ne', hln.ne']
      _ = -(c * Real.sqrt u) / (u * log u) := by rw [Real.mul_self_sqrt hu0.le]
      _ ≤ (Chebyshev.psi u - u) / (u * log u) := by
        exact div_le_div_of_nonneg_right (by linarith only [hpsi]) (mul_pos hu0 hln).le
      _ = _ := by rw [w]; ring
  have hlarge {b : ℝ} (hb : u ≤ b) :
      (Chebyshev.psi b - b) * w b ≤ (log 4 + 4) / log b := by
    have hb0 := hu0.trans_le hb
    have hlb := hln.trans_le (log_le_log hu0 hb)
    rw [w, ← div_eq_mul_one_div, div_le_div_iff₀ (mul_pos hb0 hlb) hlb]
    have hψb := Chebyshev.psi_le_const_mul_self hb0.le
    exact (mul_le_mul_of_nonneg_right ((sub_le_self _ hb0.le).trans hψb) hlb.le).trans_eq (by ring)
  have hE : Tendsto E₂p atTop (𝓝 0) := (isLittleO_one_iff ℝ).mp E₂p.bound'
  have hinv : Tendsto (fun b : ℝ => (log 4 + 4) / log b) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hlim := (hE.sub hinv).sub MertensGrid.Abel.decay
  simp only [sub_zero] at hlim
  apply sub_nonneg.mp
  apply le_of_tendsto hlim
  let last := P.sup (fun z => z.1 ^ z.2)
  filter_upwards [eventually_ge_atTop u, eventually_ge_atTop (last : ℝ)] with b hub hlast
  have hcor := finite_powers_credit ⌊u⌋₊ ⌊b⌋₊ P (fun z hz => by
    obtain ⟨hp, hk, hgt⟩ := valid z hz
    have hlow : (⌊u⌋₊ : ℝ) < ((z.1 ^ z.2 : ℕ) : ℝ) := (Nat.floor_le hu0.le).trans_lt hgt
    exact ⟨hp, hk, mem_Ioc.mpr ⟨by exact_mod_cast hlow,
      (Finset.le_sup (f := fun z : ℕ × ℕ => z.1 ^ z.2) hz).trans (Nat.le_floor hlast)⟩⟩)
  rw [MertensGrid.Abel.prime_sum_increment hub] at hcor
  have hinc := harmonic_increment hu2 hub
  have htail := (abs_le.mp (Analytic.psi_tail_integral_abs_bound hu hub)).2
  change (∫ t in u..b, (Chebyshev.psi t - t) * g t) ≤ _ at htail
  have hbias : E₂p b = primeSum b - log (log b) - mertensConstant := by
    rw [MertensGrid.Abel.constant_eq]; rfl
  rw [hbias]
  linear_combination hcor + hinc + hsmall + MertensGrid.Abel.strict_endpoint u hu0 + htail + hlarge hub


private theorem log_ten_le : Real.log (10 : ℝ) ≤ 2.303 := by
  have h : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [h]
  linarith only [Real.log_two_lt_d9, Real.log_five_lt_d9]

/-- The exact strict-cut target with an explicit reserve, conditional only on
the indicated pointwise Chebyshev estimate, throughout the requested band. -/
theorem margin (c x : ℝ) (hlo : (10 : ℝ)^12 < x) (hhi : x ≤ (10 : ℝ)^13)
    (hψ : x - Chebyshev.psi x ≤ c * Real.sqrt x) :
    Real.log (Real.log x) + mertensConstant - 2964e-9 / Real.log x +
        (2.91147 - c) / (Real.sqrt x * Real.log x) ≤ strictSum x := by
  have hx9 : (10 : ℝ)^9 ≤ x := le_trans (by norm_num) hlo.le
  have hxpos : 0 < x := lt_trans (by norm_num) hlo
  have hlog : 0 < Real.log x := Real.log_pos (lt_trans (by norm_num) hlo)
  have hs : (1000000 : ℝ) ≤ Real.sqrt x := by
    calc
      (1000000 : ℝ) = Real.sqrt ((1000000 : ℝ)^2) := by rw [Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt (by calc
        (1000000 : ℝ)^2 = (10 : ℝ)^12 := by norm_num
        _ ≤ x := hlo.le)
  have hspos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
  have hden : 0 < Real.sqrt x * Real.log x := mul_pos hspos hlog
  have hlog30 : Real.log x ≤ 30 := by
    calc
      Real.log x ≤ Real.log ((10 : ℝ)^13) := Real.log_le_log hxpos hhi
      _ = 13 * Real.log 10 := by rw [Real.log_pow]; norm_num
      _ ≤ 30 := by linarith only [log_ten_le]
  have hfee : 1 / x ≤ 0.00003 / (Real.sqrt x * Real.log x) := by
    rw [div_le_div_iff₀ hxpos hden]
    have hsmall : Real.log x ≤ 0.00003 * Real.sqrt x := by linarith only [hlog30, hs]
    nlinarith only [mul_le_mul_of_nonneg_left hsmall hspos.le, Real.mul_self_sqrt hxpos.le]
  have hallow : 2.964 / (Real.sqrt x * Real.log x) ≤ 2964e-9 / Real.log x := by
    rw [div_le_div_iff₀ hden hlog]
    have hh : 2.964 ≤ 2964e-9 * Real.sqrt x := by linarith only [hs]
    nlinarith only [mul_le_mul_of_nonneg_right hh hlog.le]
  have hbase := strict_lower_with_powers_at c hx9 hψ ∅ (by simp)
  simp only [Finset.sum_empty, add_zero] at hbase
  have hcost : (c + 0.0525) / (Real.sqrt x * Real.log x) + 1/x +
      (2.91147 - c) / (Real.sqrt x * Real.log x) ≤ 2964e-9 / Real.log x := calc
    _ ≤ (c + 0.0525) / (Real.sqrt x * Real.log x) + 0.00003 / (Real.sqrt x * Real.log x) +
        (2.91147 - c) / (Real.sqrt x * Real.log x) := by linarith only [hfee]
    _ = 2.964 / (Real.sqrt x * Real.log x) := by ring
    _ ≤ _ := hallow
  rw [neg_div] at hbase
  linarith only [hbase, hcost]

#print axioms margin
end
end MertensGrid.Abel.Pilot784
